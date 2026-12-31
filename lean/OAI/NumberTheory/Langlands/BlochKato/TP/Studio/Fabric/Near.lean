module

public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Lace
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.CapCut

/-!
# Raising near a pin

If a slot is regular for raising by r and, after cutting by r, guarded
by a pin, then r is "near" that pin in the sense that its cokernel
is accurately computed in the completion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Function DC Local

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F G H : Fabric R D} {e : ℝ →+o D} {K L : Set D} {a b : ℝ}
  {r s d t : D}

structure NearPin (F : Fabric R D) (e : ℝ →+o D) (K : Set D) (r : D) : Prop where
  monic : F.Monic K r
  guard : ∃ a, 0 ≤ a ∧ F.Guard (insert r K) (e a)

theorem RadReg.nearPin (h : F.RadReg e K) (ha : 0 ≤ a) : F.NearPin e K (e a) :=
  ⟨h.monic ha, a, ha, F.guard_mem (Set.mem_insert ..) (map_nonneg e ha)⟩

namespace NearPin

theorem of_le (h : F.NearPin e K r) (hs : 0 ≤ s) (hl : s ≤ r) : F.NearPin e K s := by
  obtain ⟨a, ha, g⟩ := h.guard
  refine ⟨h.monic.of_le hs hl, a, ha, g.nonneg, fun d ↦ (g.le d).trans ?_⟩
  rw [F.den_insert h.monic.nonneg, F.den_insert hs]
  exact sup_le_sup (F.mono (sub_le_sub_left hl _)) le_rfl

theorem add (h : F.NearPin e K r) (k : F.NearPin e K s) : F.NearPin e K (r + s) := by
  obtain ⟨a, ha, g⟩ := h.guard
  obtain ⟨b, hb, j⟩ := k.guard
  have nn := add_nonneg h.monic.nonneg k.monic.nonneg
  refine ⟨⟨nn, fun d x y E ↦ ?_⟩, a + b, add_nonneg ha hb, map_nonneg e (add_nonneg ha hb), fun d ↦ ?_⟩
  · have v : d - (r + s) ≤ d - r := by rw [← sub_sub]; exact sub_le_self _ k.monic.nonneg
    apply k.monic.inj_of v (by rw [← sub_sub, sub_add_cancel])
    apply h.monic.inj d
    rwa [F.up_up, F.up_up]
  · rw [map_add, ← add_assoc, F.den_insert nn]
    apply (g.le d).trans
    rw [F.den_insert h.monic.nonneg]
    refine sup_le ((j.le _).trans ?_) (le_sup_of_le_right
      (F.den_mono K (le_add_of_nonneg_right j.nonneg)))
    rw [F.den_insert k.monic.nonneg, sub_add_eq_add_sub, ← sub_sub]
    exact sup_le_sup le_rfl (F.den_mono _ (sub_le_self _ h.monic.nonneg))

theorem lace_sub (h : F.NearPin e K r) (d : D) :
    Lace (F.up K (sub_le_self d h.monic.nonneg))
      (F.capUp [e] K (sub_le_self d h.monic.nonneg))
      (F.slotCap [e] K _) (F.slotCap [e] K _) := by
  obtain ⟨a, ha, g⟩ := h.guard
  have guards : ∀ f∈[e], F.Guard (insert r K) (f a) := by simpa
  let q := F.panesTo_of_guards [e] (Set.subset_insert ..) guards d
  let cut' := q.map.comp (F.capEval [e] K d a ha)
  have comp y : cut'.f ((F.slotCap [e] K d).f y) = (F.cut K r d).f y := by
    simp only [cut', Hom.comp_f, LinearMap.comp_apply, capEval_slot, res, To.map_trans]
    rfl
  have ses := F.capShort_via [e] h.monic ha guards q
  let nn := sub_le_self d h.monic.nonneg
  refine ⟨h.monic.inj _, ses.inj,
    fun x ↦ ((F.capUpTo _ _ nn).map_slot (F.to_up _ nn) x).symm, ?_, ?_⟩
  · intro y x E
    apply (h.monic.ses d).ex y |>.mp
    rw [← comp y, E]
    exact (ses.ex _).mpr ⟨x, rfl⟩
  · intro y'
    obtain ⟨y, hy⟩ := F.cut_surj K r d (cut'.f y')
    have z : cut'.f ((F.slotCap [e] K d).f y - y') = 0 := by rw [map_sub, comp, hy, sub_self]
    obtain ⟨x, hx⟩ := (ses.ex _).mp z
    exact ⟨y, x, by rw [hx, sub_sub_cancel]⟩

theorem lace (v : d ≤ t) (h : F.NearPin e K (t - d)) :
    Lace (F.up K v) (F.capUp [e] K v) (F.slotCap [e] K d) (F.slotCap [e] K t) := by
  generalize er : t - d = r at h
  obtain rfl : d = t - r := by rw [← er, sub_sub_cancel]
  exact h.lace_sub _

end NearPin

theorem slotCap_up_step (F : Fabric R D) (S : List (ℝ →+o D)) (v : d ≤ t)
    (x : F.slot K d) :
    (F.slotCap S K t).f ((F.up K v).f x) =
      (F.capUp S K v).f ((F.slotCap S K d).f x) :=
  ((F.capUpTo _ _ v).map_slot (F.to_up _ v) x).symm

theorem RadReg.nearPin_of (h : F.RadReg e K) (v : d ≤ t)
    (ha : 0 ≤ a) (k : t ≤ d + e a) : F.NearPin e K (t - d) :=
  (h.nearPin ha).of_le (sub_nonneg.mpr v) (sub_le_iff_le_add'.mpr k)

theorem RadReg.capUp_injective (h : F.RadReg e K) (d : D) (ha : 0 ≤ a) :
    Injective (F.capUp [e] K (le_add_of_nonneg_right (map_nonneg e ha) : d ≤ d + e a)).f :=
  ((h.nearPin_of (le_add_of_nonneg_right (map_nonneg e ha)) ha le_rfl).lace _).bot

theorem NearPin.trans {u : D} (h : F.NearPin e K (t - d)) (k : F.NearPin e K (u - t)) :
    F.NearPin e K (u - d) := by simpa using k.add h

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
