module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Bosun
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Draught

/-!
# The high spy on a probe column
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits Subobject
open BSD.SharedCat

namespace BSD.P4.Landing

open Local Rec Adic

variable {C : Type*} [Category* C] [Abelian C] [HasLimitsOfShape ℕᵒᵖ C]
    [HasColimitsOfShape ℕ C]
  {D : Type*} [Category* D] [Preadditive D]
  {p : Nat.Primes} {K : Keel C D p}
  {R : Stack D} {q : Reactor R} {a l c : ℝ}

local notation "T" => R.image K.rev

lemma crest_spill (a c : ℝ) (i) :
    K.rev.map (crest R a c i) = spill T a c i := by
  rw [crest_eq, K.rev.map_sub, K.rev.map_id, K.rev.map_comp, R.map_slide, R.map_slide]
  rfl

section
variable {H : CochainComplex C ℤ} {U : ∀ i, Slot p (H.X i)}
  [HasColimitsOfShape ℝ C] [HasExactColimitsOfShape ℝ C] [SubobjectComplete C]
  {w : Wharf H U (q.image K.rev) a l}
  {t : ℝ} {n : ℕ} (h : Afloat w c t n)

namespace Afloat

lemma spy_safe :
    Bounded p bill h.mooring.M h.mooring.M (spill T a c) :=
  (((h.weighs.crest a c).bounded_vec.mono (h.upper h.lc) (h.lower h.lc)).congr (crest_spill a c))

lemma spy_low {s : ℝ} (hs : s ≤ a) (i) :
    h.mooring.boundary s i ≫ spill T a c i = 0 := by
  rw [mooring, w.boundary, Bugle.read, ← w.inc_set hs]
  simp only [assoc]
  rw [← w.stage_assoc le_rfl, (T).enter_survey_assoc]
  simp [spill, ← assoc, (T).slide_ret (w.al.trans h.lc)]

end Afloat
end

open P3.Paired

variable {H : Pair C ℤ} {A : PairedSlot p H}
  {x : K.Tune A.lane (R.slot c).lane} {y : K.Tune A.term (R.slot c).term}

private lemma read_lane
    (e : (y 1).post (K.rev.map (crest R a c 1)) = Keel.duet A _ x 1) :
    (((pane A c).sum 1).inr ≫ (y 1).app c ≫ spill T a c 1) =
      (x 1).app c ≫ K.rev.map (((R.slot c).sum 1).inr) := by
  erw [← crest_spill, ← Ripple.post_app (y 1), e, Keel.duet, Ripple.merge_app]
  exact BinSum.inr_map ((pane A c).sum 1) _ _ _

lemma spy_mark (e : (y 1).post (K.rev.map (crest R a c 1)) = Keel.duet A _ x 1)
    {W : C} {z : W ⟶ K.rev.obj R.J}
    {v : W ⟶ H.R 1} {u : W ⟶ (pane A c).term 1}
    (hu : u ≫ ((A.term 1).U c 0).arrow = v ≫ (std H.R 1).inr)
    {V : D} (f : R.J ⟶ V) (k : V ⟶ (R.slot c).lane 1)
    (s : (pane A c).lane 1 ⟶ K.rev.obj V)
    (up : (x 1).app c = s ≫ K.rev.map k)
    (sings : ∀ w, w ≫ ((A.lane 1).U c 0).arrow = v → w ≫ s = z ≫ K.rev.map f)
    (sun : q.zeta c ≫ crest R a c 1 = f ≫ k ≫ ((R.slot c).sum 1).inr)
    (z' : W ⟶ K.rev.obj R.J) (m : ℕ) (mul : z = -(m • z')) :
    (u ≫ (y 1).app c + m • (z' ≫ (q.image K.rev).zeta c)) ≫ spill T a c 1 = 0 := by
  obtain ⟨w, hw, rfl⟩ := pane_of_inr A hu
  rw [Preadditive.add_comp, add_eq_zero_iff_eq_neg]
  erw [assoc, assoc, read_lane e, up, assoc, ← assoc w, sings w hw, assoc,
    ← K.rev.map_comp k, ← K.rev.map_comp, ← sun, K.rev.map_comp, crest_spill, mul, ← assoc,
    Preadditive.neg_comp, Preadditive.nsmul_comp, Preadditive.neg_comp]
  rfl
end BSD.P4.Landing

end OAI.NumberTheory.BirchSwinnertonDyer
