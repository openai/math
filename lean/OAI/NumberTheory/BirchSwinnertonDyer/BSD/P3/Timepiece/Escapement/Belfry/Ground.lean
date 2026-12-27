module
public import Mathlib.CategoryTheory.Idempotents.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Criterion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RawPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Post
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Usher
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TranslationPrice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GraphTools

/-!
# Availability and functoriality

We discharge the hypothesis `Tuned` (restriction on a line is
invertible at the critical width): first for objects in the
measured category by Riemann–Roch, then in the raw matrix category
by reflection.

We also compare tests along exact functors.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Belfry
open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat
open QSlot RefinesPole
open scoped Cut

variable {I : Type} [Fintype I] [LinearOrder I]
variable {P : Type} [AddCommGroup P] [Lattice P]
  [IsOrderedAddMonoid P] [Mass P ℝ] [Apart P] [Controls P]
  [HasOrdinary P] [RefinesPole P] [PoleSite P]
variable {C : Type*} [Category* C] [Abelian C]
  [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]

local notation "T" => Twist I P Seam
variable {X : Sh I (Twist I P Seam) C} {D E : Twist I P Seam}

-- uniform frame and geometry assumptions

variable {vs : List I} {ps : List (Cut (Twist I P Seam))} {i : I}

section

private lemma Hole.finite (h : Hole vs i) : vs.toFinsetᶜ = {i} := by
  ext j
  by_cases ij : i = j
  · subst j; simp [h.free]
  · simp [h.other j ij, Ne.symm ij]

/-- In the measured category, vanishing at zero width on a line is
immediate from the numerical slot theorem. -/
theorem pluck_iso [LengthInf C] {c} (h : Priced X (LocalLen.gauge C) c)
    {r : RayData I ℝ (Twist I P Seam)} (sh : r.IsSheaf X) (R : Rack vs ps)
    (hi : i ∉ vs) {p : Cut P} (eq : D.width i = mass p.val)
    (null : D.seam.NullOn (vs.toFinsetᶜ : Finset I)) :
    IsIso (pluck X D ps i p) := by
  have A : Grid.Deck X := ⟨h.frame, _, sh⟩
  let q : Cut T := unaryCut i p
  let E := D - q.val
  have e : E.width i = 0 := by simp [E, q, eq]
  have g := h.agrees.gates R.gates R.nodup
  have v := g.vanishes_null (by simpa [E, q] using null) (by simpa) e
  have reg : Reg (QSlot X ps) q := (R.add hi p).regular A q ps (.refl _)
  rw [pluck_eq]
  refine reg.iso_sections ?_ ?_
  · exact LocalLen.gauge_faithful (h.ok_slot (R.regular A) E)
      ((h.len_slot (R.regular A) E).trans (v _))
  · exact LocalLen.gauge_faithful (h.ok_cohom_slot (R.regular A) E _)
      ((h.len_cohom_slot (R.regular A) E _).trans (v _))

theorem Tuned.measured [LengthInf C] {c} (h : Priced X (LocalLen.gauge C) c)
    {r : RayData I ℝ (Twist I P Seam)} (sh : r.IsSheaf X) :
    Tuned X := by
  have A : Grid.Deck X := ⟨h.frame, _, sh⟩
  refine ⟨A, ?_⟩
  intro vs ps R i hi D p eq
  refine pluck_iso h sh R hi.free eq ?_
  rw [hi.finite]
  simp

end

section
variable {C' : Type*} [Category* C'] [Abelian C']
  [HasColimitsOfShape (Cut ℝ) C'] [HasExactColimitsOfShape (Cut ℝ) C']
variable (F : C ⥤ C') [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private def pushed : Echo F X ((Sh.push F).obj X) where
  app x := ((Txn.pushSlot F X x.ps).app x.d).hom
  nat := Txn.pushSlot_folio F X

private lemma iso_pushed {C : Type*} [Category* C] [Abelian C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {X : Sh I T C} {D : T} {ps : List (Cut T)} {i : I}
    {C' : Type*} [Category* C'] [Abelian C']
    [HasColimitsOfShape (Cut ℝ) C'] [HasExactColimitsOfShape (Cut ℝ) C']
    (F : C ⥤ C') [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (p : Cut P) :
    IsIso (F.map (pluck X D ps i p)) ↔
    IsIso (pluck ((Sh.push F).obj X) D ps i p) := by
  have iso (x) : IsIso ((pushed F (X := X)).app x) :=
    (Txn.pushSlot F X x.ps).app x.d |>.isIso_hom
  unfold pluck post
  rw [← isIso_comp_right_iff _ ((pushed F).app _), (pushed F).nat, isIso_comp_left_iff]

theorem Tuned.push [PreservesColimitsOfShape (Cut ℝ) F]
    (A : Tuned X) : Tuned ((Sh.push F).obj X) where
  deck := ⟨A.deck.1.push _, _, A.deck.2.choose_spec.push _⟩
  critical R _ hi _ _ eq :=
    have := A.critical R hi eq
    (iso_pushed F _).mp (by infer_instance)

theorem Concert.play_push (c : Concert P) (A : Tuned X)
    (A' : Tuned ((Sh.push F).obj X)) (t : c.Test I) :
    F.map (c.play A t) ≫ (Sh.Γpush F X).hom.app c.base =
      (Sh.Γpush F X).hom.app c.base ≫ c.play A' t := by
  have e : (pushed F (X := X)).base (c.plain I) (c.score I).base =
      (Sh.Γpush F X).hom.app c.base := by
    change ((Txn.pushSlot F X []).app c.base).hom = _
    rw [Txn.pushSlot_nil, Txn.push_app]
    rfl
  have h := (pushed F).play (c.plain I) A A' t
  rw [e] at h
  exact h

end

section Inflate
variable {p q : Cut P}

private lemma imageIso {C : Type*} [Category* C] [Abelian C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {L M N R : C} {f : L ⟶ M} {g : M ⟶ N} {k : M ⟶ R}
    [Mono f] (e : ExactPair f g) (hf : IsIso (prod.lift g k)) : IsIso (f ≫ k) := by
  rw [isIso_iff_yoneda_map_bijective]
  intro S
  constructor
  · intro x y eq
    change x ≫ f ≫ k = y ≫ f ≫ k at eq
    rw [← cancel_mono f, ← cancel_mono (prod.lift g k)]
    simp only [prod.comp_lift, Category.assoc, e.1, comp_zero, eq]
  · intro z
    obtain ⟨x, hx⟩ := ((isIso_iff_yoneda_map_bijective _).mp hf S).2 (prod.lift 0 z)
    change x ≫ _ = _ at hx
    have hxg := congrArg (· ≫ prod.fst) hx
    have hxk := congrArg (· ≫ prod.snd) hx
    simp only [Category.assoc, prod.lift_fst, prod.lift_snd] at hxg hxk
    exact ⟨e.lift x hxg, by simpa only [← Category.assoc, e.lift_f] using hxk⟩

/-- Raise above all allowances when necessary. The bigger
restriction being an iso is enough: sections on the smaller line
are a kernel in it, hence by CRT give precisely the wanted summand. -/
private lemma deflate (A : Grid.Deck X) (R : Rack vs ps)
    (hi : i ∉ vs) (s : Step i q D E) (a : apart q.val p.val)
    (h : IsIso (pluck X E ps i (q + p))) :
    IsIso (pluck X D ps i p) := by
  have := s.invert A a ps
  obtain ⟨e, m⟩ := s.exact_turn A R hi
  rw [← isIso_comp_right_iff _ (turn X (pin i p ps) s.le), ← turn_pluck]
  refine imageIso e ?_
  have := divide A E ps i a
  have hh : IsIso (pluck X E ps i (q + p) ≫
    prod.lift (shed X E ps i (show q ≤ q + p from le_self_add))
      (shed X E ps i (show p ≤ q + p from le_add_self))) := by infer_instance
  unfold pluck post shed at hh
  rw [prod.comp_lift, flow, flow] at hh
  exact hh

private lemma from_concentrated (A : Grid.Deck X)
    (high : ∀ {vs ps}, Rack vs ps → ∀ {i}, Hole vs i →
      ∀ {D : T} {p : Cut P}, D.width i = mass p.val →
        Concentrated (QSlot X ps) D → IsIso (pluck X D ps i p)) :
    Tuned X := by
  refine ⟨A, ?_⟩
  intro vs ps R i hi D p eq
  obtain ⟨a, ha⟩ := D.seam.exists_fits
  let b : Cut ℝ := ⟨max (a i - D.width i) 0, le_max_right _ _⟩
  obtain ⟨v, hv⟩ := (eventually_apart p.val).exists
  let q := pinCut P v b
  let E := D + (unaryCut i q).val
  have s : Step i q D E := rfl
  refine deflate A R hi.free s (apart_comm.mp (hv _)) (high R hi ?_ ?_)
  · simp [s.width, eq, add_comm]
  · have hf : E.seam.Fits Set.univ a := by simpa [E] using ha
    refine A.1.gates_concentrated A.2.choose_spec R.gates R.nodup hf ?_
    intro j hj
    have ij : i = j := of_not_not fun n => hj (hi.other j n)
    subst j
    rw [s.width, mass_pinCut, Pi.zero_apply, add_zero]
    exact sub_le_iff_le_add'.mp (le_max_left _ _)

end Inflate

variable {R : Type*} [Category* R] [Preadditive R]
  [HasFiniteBiproducts R] [IsIdempotentComplete R]
variable {Y : Sh I (Twist I P Seam) (Obj R)} {r : RayData I ℝ (Twist I P Seam)}

theorem Tuned.raw [LengthInf C] {c : ℝ}
    (F : Obj R ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [PreservesColimitsOfShape (Cut ℝ) F]
    (h : Priced Y (LocalLen.weigh F) c) (pm : IsPMat r Y)
    (reflect : ∀ {U V}, (reps R).essImage U → (reps R).essImage V →
      ∀ f : U ⟶ V, IsIso (F.map f) → IsIso f) :
    Tuned Y := by
  have A : Grid.Deck Y := ⟨h.frame, _, pm.toIsSheaf⟩
  have push : Tuned ((Sh.push F).obj Y) :=
    .measured (.of_weigh (h.frame.push _) _ h (fun D _ => ⟨(Sh.Γpush _ _).app D⟩))
      (pm.toIsSheaf.push _)
  refine from_concentrated A ?_
  intro vs ps Rg i hi D p eq conc
  refine reflect ((pm.qslot (Rg.regular A)).repr conc) ?_ _
    ((iso_pushed F p).mpr (push.critical Rg hi eq))
  have rack := Rg.add hi.free p
  refine (pm.qslot (rack.regular A)).repr (A.1.gates_full pm.toIsSheaf rack.gates rack.nodup ?_ _)
  intro j
  by_cases ij : i = j
  · subst j; exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (hi.other j ij)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Belfry
