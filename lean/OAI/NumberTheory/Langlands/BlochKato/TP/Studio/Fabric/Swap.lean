module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Cover
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loupe

/-!
# Swapping torsion

Consider monicity defects in the last step of cutting: an element in the
penultimate slot that goes to zero upon increasing by the last cut.
Under regularity of all proper subfamilies this kernel identifies canonically
between any two choices of last cut (at fixed top twist). Here we prove enough
to transfer vanishing of the degree-zero cycles of this kernel.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {K : Set D} {a b d : D}

/-- No degree-zero cycle witnessing a defect at top twist d. -/
def Clear (F : Fabric R D) (K : Set D) (a d : D) : Prop :=
  ∀ (ha : 0 ≤ a) (x : F.slot K (d-a)), x ∈ (F.slot K (d-a)).cycles 0 →
    (F.up K (sub_le_self d ha)).f x = 0 → x = 0

lemma Clear.of_monic (h : F.Monic K a) (d : D) : F.Clear K a d :=
  fun _ _ _ => (map_eq_zero_iff _ (h.inj d)).mp

lemma Clear.of_lower (pos : F.Pos) (h : (F.slot K (d-a)).AtLeast 1) :
    F.Clear K a d := by
  intro ha x hx _
  let := h 0 zero_lt_one
  exact congrArg Subtype.val ((pos.slot _ _).inj (a₁ := ⟨x,hx⟩) (a₂ := 0)
    (Subsingleton.elim _ _))

lemma Loupe.monic_of_clear (see : F.Loupe) (ha : 0 ≤ a) (clear : ∀ d, F.Clear K a d) :
    F.Monic K a := by
  rw [F.monic_iff ha]
  rintro d x ⟨hx,hk⟩
  by_contra hn
  obtain ⟨u,y,hy,yn,k⟩ := see x hx hn
  rw [sub_add_eq_add_sub] at hy yn
  let z := F.Wcycles _ ⟨y,hy⟩
  apply yn
  rw [← show z.val.val = y from rfl, ← F.rf_zero]
  apply clear (d+u) ha
  · exact ((F.rf _ _).cycles 0 z).property
  · rw [up_rf,rf_zero]
    exact k _ _ hk

private lemma swap_zero (ha : 0 ≤ a) (hb : F.Monic K b)
    {x : F.slot K (d-a)} {y : F.slot K (d-b)}
    (he : (F.up K (sub_le_self d ha)).f x = (F.up K (sub_le_self d hb.nonneg)).f y)
    (hz : (F.cut K b (d-a)).f x = 0) :
    (F.cut K a (d-b)).f y = 0 := by
  rw [F.exact_cut K ha]
  obtain ⟨z,hz⟩ := (F.exact_cut K hb.nonneg _ _).mp hz
  -- lift through both directions
  refine ⟨(F.up K (sub_right_comm ..).le).f z, hb.inj d ?_⟩
  rw [← he, ← hz, up_up, up_up, up_up]

lemma Clear.swap (ha : F.Monic K a) (hb : F.Monic K b)
    (h : F.Clear (insert a K) b d) :
    F.Clear (insert b K) a d := by
  intro _ u hu hz
  obtain ⟨x,rfl⟩ := F.cut_surj K b (d-a) u
  rw [← cut_up] at hz
  obtain ⟨y,he⟩ := (F.exact_cut K hb.nonneg d _).mp hz
  apply swap_zero hb.nonneg ha he
  apply h hb.nonneg
  · rw [mem_cycles] at hu ⊢
    constructor
    · rw [← sub_eq_zero, Hom.p_f, ← map_sub]
      apply swap_zero ha.nonneg hb (x := (F.slot K (d-a)).p 0 x - x)
      · rw [map_sub,map_sub,← Hom.p_f,← Hom.p_f, he]
      · rw [map_sub,← Hom.p_f, hu.1, sub_self]
    · rw [Hom.d_f]
      apply swap_zero ha.nonneg hb (x := (F.slot K (d-a)).d x)
      · rw [← Hom.d_f,← Hom.d_f,he]
      · rw [← Hom.d_f,hu.2]
  · rw [← cut_up,he]
    exact (F.exact_cut K ha.nonneg d _).mpr ⟨_,rfl⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
