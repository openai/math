module

public import OAI.NumberTheory.Langlands.AG.Gr.List
public import OAI.NumberTheory.Langlands.AG.Gr.FreeRep

import OAI.NumberTheory.Langlands.AG.DimensionExtension
import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.Spectral
import OAI.NumberTheory.Langlands.AG.AffSpace.Geometry

/-!
# High codimension for pilot-based free approximations

Prove codimension by explicit chains of generalizations, freeing one
copy of the representation at a time.
-/

open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Gr.Pilot
open Space

variable {k : Type} [Field k] {G : Space k} [Gr G] (D : Pilot G)
  {A B : CommAlgCat.{0} k} {n : ℕ}

private abbrev V (n : ℕ) := AffSpace (pt k) (Fin n × D.ι)

private def many (n : ℕ) : Rep G (Fin n × D.ι) where
  act g :=
    { toFun x := fun (j,i) => D.rep.act g (x ⟨j, ·⟩) i
      map_add' x y := funext fun (j,i) => congrFun
        (map_add (D.rep.act g) (x ⟨j, ·⟩) (y ⟨j, ·⟩)) i
      map_smul' r x := funext fun (j,i) => congrFun
        (map_smul (D.rep.act g) r (x ⟨j, ·⟩)) i }
  one _ := funext fun (_,_) => congrFun (D.rep.one _) _
  mul _ _ _ := funext fun (_,_) => congrFun (D.rep.mul ..) _
  map _ _ _ := funext fun (_,_) => congrFun (D.rep.map ..) _

private def play (n : ℕ) : Ac G (D.V n) where
  act g x := ((), (D.many n).act g x.2)
  one_act _ := Prod.ext rfl ((D.many n).one _)
  mul_act _ _ _ := Prod.ext rfl ((D.many n).mul ..)
  natural _ _ _ := Prod.ext rfl ((D.many n).map ..).symm

private def pitch (n : ℕ) : Controls (D.play n) (Fin n) where
  test j x := D.P (x.2 ⟨j, ·⟩)
  map_test _ _ _ := D.map_P ..
  semi g _ := ⟨(D.χ_unit g).unit,fun _ => D.semi ..⟩
  gauge _ _ h := D.gauge _ h
  map_gauge _ _ _ _ _ := D.map_gauge ..
  equiv _ _ _ _ _ := D.equiv ..

private lemma court : Court (D.V n) := by
  let e : D.V n ≅ cards k D.ι n := {
    hom := { app x := Function.curry x.2, naturality := fun _ _ => rfl }
    inv := { app x := ((),Function.uncurry x), naturality := fun _ _ => rfl } }
  obtain ⟨⟨_,⟨i⟩⟩,_,_⟩ := cards_court k D.ι n
  exact ⟨⟨_,⟨i ≪≫ e.symm⟩⟩,AffSpace.smooth_π ..,
    (ptHomeo e.symm).surjective.preirreducibleSpace (ptHomeo e.symm).continuous⟩

private lemma pureV : PureDim (D.V n) (Nat.card (Fin n × D.ι)) :=
  (fibersPureDim_toPt_iff
    D.court.smooth.locallyFinitePresentation.locallyFiniteType.locallyFiniteExpansion _).mp
    (AffSpace.fibersPureDim_π ..)

private def clearAt (j : Fin n) : Set (D.V n).Pt := ((D.pitch n).function j).nonvanishing

private lemma clear_iff [IsDomain A] (j : Fin n) (x : D.V n A) :
    point x ⊥ ∈ D.clearAt j ↔ (D.pitch n).test j x ≠ 0 := by
  rw [clearAt,Controls.point_mem]
  rfl

open Polynomial in
private lemma released [IsDomain A] (x : D.V n A) (j : Fin n) :
    ∃ (B : CommAlgCat.{0} k) (_ : IsDomain B) (y : D.V n B),
      point y ⊥ ≤ point x ⊥ ∧ point y ⊥ ∈ D.clearAt j ∧
        ∀ i, i ≠ j → point x ⊥ ∉ D.clearAt i → point y ⊥ ∉ D.clearAt i := by
  let B := CommAlgCat.of k A[X]
  let c : A ⟶ B := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A A[X])
  let b := fromBase A ∘ D.base
  have good : D.P b ≠ 0 :=
    (D.map_P .. ▸ D.good.map (fromBase A).hom : IsUnit (D.P b)).ne_zero
  let y : D.V n B := ((),fun (i,h) =>
    C (x.2 (i,h)) + C (if i = j then b h - x.2 (i,h) else 0) * X)
  let ev (r : A) : B ⟶ A := CommAlgCat.ofHom ((aeval r).restrictScalars k)
  have : IsDomain B := inferInstanceAs (IsDomain A[X])
  refine ⟨B,this,y,?_,?_,?_⟩
  · have zero : (D.V n).map (ev 0) y = x := Prod.ext rfl (funext fun (i,h) => by
      change aeval (0 : A) (C _ + C _ * X) = _
      simp)
    rw [←zero,point_map]
    exact ((PrimeSpectrum.le_iff_specializes ..).mp bot_le).map (continuous_point y)
  · have t : ev 1 ((D.pitch n).test j y) = D.P b := by
      rw [← (D.pitch n).map_test]
      exact congrArg D.P (funext fun h => by
        change aeval (1 : A) (C _ + C _ * X) = _
        simp)
    rw [D.clear_iff]
    intro m
    exact good (by rw [←t,m,map_zero])
  · intro i hi
    rw [D.clear_iff,D.clear_iff,not_not,not_not]
    intro h
    have v := (D.pitch n).map_test c i x
    rw [h,map_zero] at v
    refine Eq.trans ?_ v
    exact congrArg D.P (funext fun s => by
      change C _ + C _ * X = C (x.2 (i,s))
      simp [hi])

private lemma chain [IsDomain A] (s : Finset (Fin n)) (x : D.V n A)
    (e : ∀ i ∈ s, point x ⊥ ∉ D.clearAt i) :
    dimCl (point x ⊥) + s.card ≤ (Nat.card (Fin n × D.ι) : ℕ∞) := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    have := (D.court (n := n)).affine.scheme
    have := pt_quasiSober (D.V n)
    simpa using D.pureV.dimCl_le (point x ⊥)
  | @insert j s h ih =>
    obtain ⟨_,_,y,l,c,f⟩ := D.released x j
    have lt : point y ⊥ < point x ⊥ := by
      have o : IsOpen (D.clearAt j) :=
        QC.Sec.isOpen_nonvanishing _ (QC.Line.one _).isLine.isBundle
      exact lt_of_le_not_ge l (fun m => e j (by simp) (Specializes.mem_open m o c))
    rw [Finset.card_insert_of_notMem h,Nat.cast_add,Nat.cast_one,add_comm _ 1,← add_assoc]
    exact (add_le_add_left (dimCl_add_one_le lt) _).trans
      (ih y (fun i hi => f i (by rintro rfl; contradiction)
        (e i (Finset.mem_insert_of_mem hi))))

private lemma topPt (p : (D.V n).Pt) :
    ∃ (A : CommAlgCat.{0} k) (_ : IsDomain A) (x : D.V n A), point x ⊥ = p := by
  induction p with
  | _ A x q =>
    let B := CommAlgCat.of k (A ⧸ q.asIdeal)
    let φ : A ⟶ B := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k q.asIdeal)
    have : IsDomain B := inferInstanceAs (IsDomain (A ⧸ q.asIdeal))
    have : primeMap φ ⊥ = q := PrimeSpectrum.ext (Ideal.ext fun _ =>
      Ideal.Quotient.eq_zero_iff_mem)
    exact ⟨B,_,(D.V n).map φ x,by rw [point_map,this]⟩


private lemma high :
    dimSet (Set.range (ptMap (D.pitch n).instant.ι))ᶜ ≤
      dimBound ((Nat.card (Fin n × D.ι) : ℤ) - n) := by
  apply iSup₂_le
  intro p bad
  obtain ⟨A,_,x,rfl⟩ := D.topPt p
  change point x ⊥ ∉ Set.range (ptMap ((D.V n).onSet (⋃ j, D.clearAt j)).ι) at bad
  rw [range_ptMap_onSet] at bad
  have c := D.chain Finset.univ x (fun i _ h => bad (Set.mem_iUnion.mpr ⟨_,h⟩))
  rw [Finset.card_univ,Fintype.card_fin] at c
  generalize dimCl (point x ⊥) = d at c ⊢
  cases d with
  | top => rw [top_add] at c; exact (not_le.mpr (ENat.natCast_lt_top _) c).elim
  | coe d =>
    norm_cast at c
    exact (dimBound_natCast d).ge.trans (dimBound_mono (by omega))

include D in
public lemma exists_high [Zariski G] [Grass.API] [StadiumAPI k] (N : ℤ) :
    ∃ r : FreeRep G, r.High N ∧ Stadium r.B := by
  let n := N.toNat
  let c := D.pitch n
  have := D.court (n := n)
  have := this.affine.scheme
  have := c.instant_open.scheme
  have h := c.stadium D.court
  let r : FreeRep G := {
    ι := Fin n × D.ι
    rep := D.many n
    U := c.instant.space
    j := _
    isOpen := c.instant_open
    a := c.display
    eqv := fun _ _ => rfl
    B := _
    qp := h.qp
    π := _
    torsor := c.free.quot }
  exact ⟨r,D.high.trans (dimBound_mono (sub_le_sub_left (Int.self_le_toNat _) _)),h⟩

end OAI.NumberTheory.Langlands.AG.Gr.Pilot
