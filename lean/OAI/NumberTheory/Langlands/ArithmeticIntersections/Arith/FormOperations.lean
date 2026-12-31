module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormBip
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithFormBounds
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormUnit
public import OAI.NumberTheory.Langlands.AbelShear

/-!
# Tensor products, direct sums and joins of forms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

theorem Bundle.shadow_tensor (A B : R.Bundle) {L : Form A.gen} {M : Form B.gen}
    (hl : L ≤ A.form) (hm : M ≤ B.form) :
    (A.tensor B).shadow (L.tensor M) = (A.shadow L).tensor (B.shadow M) := by
  have k := ((A.tensor B).shadow_reframe (L.rep.tensor M.rep) (.refl _)
    (A.fromForm hl ⊗ₐ B.fromForm hm) (by
      rw [Bundle.map_tensor, Bundle.map_fromForm, Bundle.map_fromForm, tMap_aid]
      rfl)).2
  rw [Form.reframe_refl, Mor.range_tensor, Bundle.range_fromForm, Bundle.range_fromForm] at k
  exact k

theorem Bundle.isLUB_iff_shadow (A : R.Bundle) {L M S : Form A.gen}
    (hl : L ≤ A.form) (hm : M ≤ A.form) (hs : S ≤ A.form) :
    IsLUB {L, M} S ↔ A.shadow S = A.shadow L ⊔ A.shadow M := by
  refine ⟨A.shadow_lub hl hm, fun h => ?_⟩
  obtain ⟨T, ht, hT, k⟩ := A.exists_lub_shadow hl hm
  have e := k.trans h.symm
  have : T = S := le_antisymm ((A.shadow_le_shadow ht hs).mp e.le)
    ((A.shadow_le_shadow hs ht).mp e.ge)
  rwa [← this]

namespace Form

variable {P Q : R.G} {L M S : Form P}

theorem lub_tensor (h : IsLUB {L, M} S) (T : Form Q) :
    IsLUB {L.tensor T, M.tensor T} (S.tensor T) := by
  have hs : S ≤ S.rep.form := by simp
  have hl : L ≤ S.rep.form := le_trans (h.1 (by simp)) hs
  have hm : M ≤ S.rep.form := le_trans (h.1 (by simp)) hs
  have ht : T ≤ T.rep.form := by simp
  apply ((S.rep.tensor T.rep).isLUB_iff_shadow _ _ _).mpr
  · rw [Bundle.shadow_tensor _ _ hs ht, Bundle.shadow_tensor _ _ hl ht,
      Bundle.shadow_tensor _ _ hm ht, S.rep.shadow_lub hl hm h, Sb.sup_tensor]
  all_goals rw [← Bundle.tensor_form]; apply tensor_mono <;> assumption

theorem lub_reframe (h : IsLUB {L, M} S) (e : IsoA P Q) :
    IsLUB {L.reframe e, M.reframe e} (S.reframe e) := by
  constructor
  · rintro _ (rfl | rfl)
    · exact reframe_mono (h.1 (by simp)) _
    exact reframe_mono (h.1 (by simp)) _
  · intro T k
    rw [reframe_le_iff]
    exact .of_lub h ((L.reframe_le_iff ..).mp (k (by simp)))
      ((M.reframe_le_iff ..).mp (k (by simp)))

theorem tensor_lub (h : IsLUB {L, M} S) (T : Form Q) :
    IsLUB {T.tensor L, T.tensor M} (T.tensor S) := by
  simpa only [reframe_tBraid] using lub_reframe (lub_tensor h T) (tBraid P Q)


end Form

namespace Form

variable {P Q : R.G}

/-- Final form for an epimorphism. -/
theorem exists_final {X : Form P} {Y : Form Q} {p : Mor P Q}
    (hp : p.Epic) (hi : X.Integral Y p) :
    ∃ T : Form Q, X.Integral T p ∧
      ∀ {Z : R.G} (L : Form Z) (f : Mor Q Z), X.Integral L (p ≫ₐ f) → T.Integral L f := by
  obtain ⟨u, rfl⟩ := hi
  have h : Y.rep.fiber u.range = (aid Q).range := by
    rw [Bundle.fiber_range X.rep, hp.range, Mor.range_aid]
  let T := Y.rep.sub _ _ (Mor.IsIso.aid _).monic h
  have k : X.rep.map T u.factor = X.rep.map Y.rep u := by
    have m := X.rep.map_seq T Y.rep u.factor u.range.incl
    erw [Mor.factor_incl, Bundle.sub_map, Mor.seq_aid] at m
    exact m.symm
  refine ⟨T.form, ?_, ?_⟩
  · rw [← k]
    simpa using! (Bundle.integral_form ..).mpr (X.rep.integral_map T u.factor)
  · intro Z L f g
    have w := X.rep.integral_of_epic T L.rep u.factor u.factor_epic f (by rw [k]; exact g)
    simpa using! (Bundle.integral_form ..).mpr w

theorem bip_interval {X X' : Form P} {Y : Form Q} {Z : Form (Langlands.bip P Q)}
    (h : X.bip Y ≤ Z) (k : Z ≤ X'.bip Y) : ∃ T : Form P, Z = T.bip Y := by
  rw [bip_le_iff] at h
  rw [le_bip_iff] at k
  have ep : (bip.fst : Mor (Langlands.bip P Q) P).Epic := by
    intro x
    exact ⟨(bip.inl : Mor P (Langlands.bip P Q)) x, by rw [← Mor.seq_apply, bip.inl_fst]; simp⟩
  obtain ⟨T, ht, g⟩ := exists_final ep k.1
  refine ⟨T, le_antisymm ((le_bip_iff ..).mpr ⟨ht, k.2⟩)
    ((bip_le_iff ..).mpr ⟨g Z _ ?_, h.2⟩)⟩
  have u := Z.integral_aid.sub (k.2.seq h.2)
  rwa [← bip.total, add_sub_cancel_right] at u

theorem lub_bip {X X' S : Form P} {Y Y' T : Form Q} (h : IsLUB {X, X'} S) (k : IsLUB {Y, Y'} T) :
    IsLUB {X.bip Y, X'.bip Y'} (S.bip T) := by
  constructor
  · rintro _ (rfl | rfl) <;> exact bip_mono (h.1 (by simp)) (k.1 (by simp))
  · intro Z hz
    have l := (bip_le_iff X Y Z).mp (hz (by simp))
    have r := (bip_le_iff X' Y' Z).mp (hz (by simp))
    exact (bip_le_iff ..).mpr ⟨.of_lub h l.1 r.1, .of_lub k l.2 r.2⟩

theorem lub_shear {X Y S : Form P} (h : IsLUB {X, Y} S) :
    IsLUB {(X.bip Y).reframe (bip.shear (aid P)), X.bip Y} (X.bip S) := by
  have eq : ∀ Z : Form (Langlands.bip P P),
      Z ∈ upperBounds {(X.bip Y).reframe (bip.shear (aid P)), X.bip Y} ↔ X.bip S ≤ Z := by
    intro Z
    simp only [upperBounds, Set.mem_ofPred_eq, Set.forall_mem_insert, Set.mem_singleton_iff,
      forall_eq,
      bip_le_iff, reframe_le_iff, integral_from_bip_iff, bip.inl_shear_hom, bip.inr_shear_hom,
      Mor.aid_seq]
    constructor
    · rintro ⟨⟨u, v⟩, w, _⟩
      exact ⟨w, .of_lub h (by simpa using u.sub w) v⟩
    · rintro ⟨w, t⟩
      have u : X.Integral S (aid P) := (X.le_iff S).mp (h.1 (by simp))
      have y : Y.Integral S (aid P) := (Y.le_iff S).mp (h.1 (by simp))
      have v : Y.Integral Z bip.inr := by simpa using y.seq t
      exact ⟨⟨w.add (by simpa using u.seq t), v⟩, w, v⟩
  exact ⟨(eq _).mpr le_rfl, fun Z => (eq Z).mp⟩

end Form
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
