module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cover
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Ink
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.PaneTop
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.IntegralChart
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Carousel.PacketRetract
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Carousel.Cover.Report
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spatial

/-!
# Surjectivity of marked classes on the geometric projective line
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Site Function Sh
set_option autoImplicit false

private lemma split_H {X : Spc} {A B : Sh etale X} {f : A.Hom B} {g : B.Hom A}
    (e : g.comp f = A.id) : LeftInverse (g.H 2) (f.H 2) :=
  DFunLike.congr_fun (show (g.H 2).comp (f.H 2) = AddMonoidHom.id _ by
    rw [← Hom.comp_H,e,id_H])

lemma Ink.Full.iso {X Z : Spc} {i : Z ⟶ X} {n : ℕ} [NeZero n] {a : Ink i n}
    {A B : Sh etale X} (h : a.Full A) (e : A.Iso B) : a.Full B :=
  let ⟨f,b⟩ := e
  h.forward f (b.H 2).surjective

variable [IntegralBC] [Concrete] [LynFacts]
variable {K : Type} [Field K] [IsAlgClosed K] {Z U : Spc}

variable {j : U ⟶ (Lyn (spec K))} {i : Z ⟶ (Lyn (spec K))}
variable (hj : OpenImm j) (hu : Nonempty U.Pt)
include hj hu
variable {ℓ n : ℕ} [Fact ℓ.Prime]
variable [CurveBeam] [CurveAPI] (inv : InvertibleOn (spec K) ℓ)
include inv

private lemma residue_count :
    Nat.card (((residue etale U ℓ).extend (open_border hj)).H 2) = ℓ := by
  let R := residue etale (Lyn (spec K)) ℓ
  obtain ⟨f,e⟩ := (open_border hj).unique ((R.pull j).extension (open_border hj))
    (R.cut_extension (Spatial.chart hj))
  have count : Nat.card (R.H 2) = ℓ := by
    have := (Lyn.facts (spec K)).irreducible inferInstance inferInstance
    exact CurveBeam.top (CurveAPI.lyn _) inferInstance inv
  exact (Nat.card_congr (Equiv.ofBijective _ ((uncut_line hj hu R).comp (e.H 2)))).trans count

variable [CoverCompactAPI] [CarouselTheory]

private theorem split_residue {p : etale.Pt U} (h : etale.PathBase U)
    {I : Type 1} [Finite I] (C : Carousel p I)
    (ht : C.Transitive) (k : ¬ ℓ ∣ Nat.card I) :
    ∃ f : ((residue etale U ℓ).extend (open_border hj)).Hom
        ((C.packet h (Peel.Mod ℓ)).extend (open_border hj)),
      Surjective (f.H 2) := by
  have := (Lyn.facts (spec K)).proper.finiteType.representable.scheme
  have := hj.scheme
  obtain ⟨D⟩ := CarouselTheory.cover h C
  let M := C.packet h (Peel.Mod ℓ)
  have d : M.Iso ((residue etale D.Y ℓ).image D.f 0) :=
    ⟨_,D.report_iso (Peel.Mod ℓ)⟩
  have u := M.extension (open_border hj)
  have count : Nat.card ((M.extend (open_border hj)).H 2) = ℓ :=
    pane_top inv hj hu D.finite D.etale' (D.connected ht) ⟨u.support,u.iso.trans d⟩
  let hp : ℓ.Prime := Fact.out
  obtain ⟨f,g,e⟩ := C.constant_summand h (Peel.Mod ℓ)
    (hp.coprime_iff_not_dvd.mpr k) Ab.killed_residue
  refine ⟨f.extend _,?_⟩
  have t : (g.extend (open_border hj)).comp (f.extend _) =
      ((residue etale U ℓ).extend (open_border hj)).id := by
    rw [← Hom.comp_extend,e,id_extend]
  have : Finite ((M.extend (open_border hj)).H 2) :=
    Nat.finite_of_card_ne_zero (count.trans_ne hp.ne_zero)
  exact ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨(split_H t).injective,(residue_count hj hu inv).trans count.symm⟩).surjective

theorem ink_full {a : Ink i (ℓ^(n+1))} (hz : FiniteMap (i ≫ Lyn.π _))
    (inside : Set.range (ptMap i) ⊆ Set.range (ptMap j))
    (b : Mu.Basis (Lyn (spec K)) (ℓ^(n+1))) (gen : a.Full (residue etale (Lyn (spec K)) ℓ))
    {F : Sh etale (Lyn (spec K))} (l : (F.pull j).FinLisse) (k : F.Killed (ℓ^(n+1))) :
    a.Full F := by
  have := hz.representable.scheme
  have := (Lyn.facts (spec K)).proper.finiteType.locallyFiniteType.locNoetherian
  have := (Lyn.facts (spec K)).irreducible inferInstance inferInstance
  have := hj.locNoetherian
  have := hj.pt.irreducibleSpace
  obtain ⟨p,_⟩ := etale.loc_surjective U hu.some
  have exactZ {A B : Sh etale Z} {f : A.Hom B} (h : f.Surjective) : Surjective f.gamma :=
    (A.margin_finiteMap hz).gamma hz.proper.separated h
  have c := Spatial.chart (S := etale) hj
  have step : a.Full ((residue etale U ℓ).extend (open_border hj)) := by
    let R := residue etale (Lyn (spec K)) ℓ
    have r : R.Killed (ℓ^(n+1)) :=
      (killed_residue _ _ _).dvd (dvd_pow_self _ (Nat.succ_ne_zero _))
    refine Ink.Full.iso ?_ ((open_border hj).unique (R.cut_extension c)
      ((R.pull j).extension (open_border hj)))
    refine gen.backward b (R.uncut c) (uncut_line hj hu R).injective
      (exactZ (fun q => ?_)) r (r.cut c)
    change Surjective ((R.uncut c).pt (q.map i))
    obtain ⟨t,e⟩ := (hit_immersion hj.immersion (q.map i)).mpr
      (inside (Pt.hit_loc (q.hit i)))
    rw [← e]
    exact (R.pull_uncut c t).surjective
  have e := open_border hj
  suffices d : Devise ℓ n p (etale.pathBase U) (fun A => a.Full (A.extend e)) from
    ((d.all ⟨l,k.pull _⟩).iso
      (e.unique ((F.pull j).extension e) (F.cut_extension c))).forward
      (F.uncut c) (uncut_line hj hu F).surjective
  constructor
  · intro A z
    have z' : (A.extend e).Blank := .of_one ((Blank.killed z 1).extend _)
    exact fun _ => ⟨0,(z'.H 2).allEq ..⟩
  · intro A B C _ h _ f g s
    have k : B.Killed (ℓ^(n+1)) := h.killed
    exact Ink.Full.extension b (s.extend e)
      (exactZ (fun q => (s.extend e (q.map i)).3)) (k.extend e)
  · intro A B _ _ f g t h
    have s : (g.extend e).comp (f.extend e) = (A.extend e).id := by
      rw [← Hom.comp_extend,t,id_extend]
    exact h.forward (g.extend e) (split_H s).surjective
  · intro I _ C ht k
    obtain ⟨f,hf⟩ := split_residue hj hu inv (etale.pathBase U) C ht k
    exact step.forward f hf

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
