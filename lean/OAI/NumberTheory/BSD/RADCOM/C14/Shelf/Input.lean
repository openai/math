module

public import OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Arena

/-! Price input and finite witnesses. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Board
open Sheet Atlas Crash OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open Addr

variable {W : Coh} [W.Metric] {R ι κ : Type} [AddCommGroup R] [Fintype R]
  [Fintype ι] [Fintype κ]
variable [W.Strict] [BackAPI]
variable {M : Type 1} [RankLat M] {p : Param} {L : Lodge W R}
  {v : W.Place} {t : Torch W R ι κ} {ρ err : ℝ}
  (b : Board M p L v t ρ err)


def tag (c : Load) (r : R) := meld c (fun j => b.singleTag j r)

theorem tag_local (r : R) : Local b.blk (fun j => b.singleTag j r) :=
  fun j => ((b.loc_left j).block_on (by simp [rail, zone]) (b.torch.tags.test r).host).dil _

theorem singleTag_mean (j r) : len (b.singleTag j r) = 0 := by
  rw [singleTag, len_dil (inv_pos.mpr b.size_pos).le,
    (b.loc_left j).len_send (b.torch.tags.test r).host, b.torch.tags.mean, mul_zero]

theorem singleTag_cap (j r) : InCap (-(p.L^2)) (p.L^2) (b.singleTag j r) := by
  have h := ((b.loc_left j).inCap_send (b.torch.tags.test r).host).mpr (b.torch.tags.cap r)
  have le := mul_le_of_le_one_left (sq_nonneg p.L) (inv_le_one_of_one_le₀ b.size_lb)
  exact (h.dil (inv_pos.mpr b.size_pos).le).mono (by rw [mul_neg]; exact neg_le_neg le) le

variable {c d : Load}

theorem tag_mean (c r) : len (b.tag c r) = 0 :=
  meld_center (fun j => b.singleTag_mean j r) _

theorem tag_on (c r) : b.blk.On (zone c.s) (b.tag c r) :=
  (b.tag_local r).meld_on c

theorem tag_zero (r) : b.tag 0 r = 0 := meld_zero _

theorem tag_single {j} (eq : c.s = {j}) (r) :
    b.tag c r = dil (c.w j) (b.singleTag j r) := meld_single _ eq

theorem tag_add (dj : Disjoint c.s d.s) (r) :
    b.tag (c+d) r = cadd (b.tag c r) (b.tag d r) :=
  (b.tag_local r).meld_add dj

section
omit [BackAPI]

theorem cap_nonneg (c : Load) : 0 ≤ cap p c :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (c.nonneg _) (sq_nonneg _)

theorem cap_add (dj : Disjoint c.s d.s) : cap p (c+d) = cap p c + cap p d := by
  rw [cap, Load.add_s, Finset.sum_union dj]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun _ hj => by rw [(Load.Sub.left dj).eq hj])
    (Finset.sum_congr rfl fun _ hj => by rw [(Load.Sub.right dj).eq hj])

theorem cap_mono (h : d.Sub c) : cap p d ≤ cap p c := by
  obtain ⟨e, dj, rfl⟩ := h.split
  rw [cap_add dj]
  exact le_add_of_nonneg_right (cap_nonneg _)

end

theorem tag_cap (c r) : InCap (-cap p c) (cap p c) (b.tag c r) := by
  induction c using Load.meld_ind with
  | zero => simp [tag_zero, cap, InCap]
  | single c j eq =>
    rw [b.tag_single eq, cap, eq, Finset.sum_singleton, ← mul_neg]
    exact (b.singleTag_cap j r).dil (c.nonneg _)
  | add c d dj ih jh =>
    rw [b.tag_add dj, cap_add dj, neg_add, InCap,
      ← shift_anchor, ← shift_anchor, ← cadd_anchor, ← cadd_anchor]
    exact ⟨cadd_mono ih.1 jh.1, cadd_mono ih.2 jh.2⟩

theorem single_send {j} (eq : c.s = {j}) (r) :
    b.atlas.send (b.left j) ((c.w j * t.gen.size⁻¹) • t.tag r) = b.tag c r := by
  rw [(b.loc_left j).send_smul (b.torch.tags.test r).host,
    b.tag_single eq, singleTag, dil_dil (c.nonneg _) (inv_pos.mpr b.size_pos).le]

variable [W.TensorCompat]

theorem offer_tag (c : Load) :
    ∃ A e f, b.atlas.Loc (c.s.image packet) A e ∧ Offer L.rel A f ∧
      ∀ r, b.atlas.send e (f r) = b.tag c r := by
  induction c using Load.meld_ind with
  | zero =>
    rw [Load.zero_s, Finset.image_empty]
    refine ⟨_, _, _, b.atlas.loc_one, Offer.anchor W.register_one 0, ?_⟩
    intro r
    rw [b.atlas.loc_one.send_anchor, anchor_zero, tag_zero]
  | single c j eq =>
    rw [eq, Finset.image_singleton]
    exact ⟨_, _, _, b.loc_left j, b.torch.tags.toOffer.smul _, b.single_send eq⟩
  | add c d dj ih jh =>
    obtain ⟨_, _, _, a, h, x⟩ := ih
    obtain ⟨_, _, _, a', h', x'⟩ := jh
    have s := (Finset.disjoint_image @packet.inj).mpr dj
    rw [Load.add_s, Finset.image_union]
    refine ⟨_, _, _, a.mul a' s, h.tensor h', fun r => ?_⟩
    rw [a.send_mul a' s (h.test r).host (h'.test r).host, x, x', b.tag_add dj]

theorem bid_tag (sub : d.Sub c) :
    ∃ A e f, b.atlas.Loc (d.s.image packet) A e ∧ Bid L.rel A f (cap p c) ∧
      ∀ r, b.atlas.send e (f r) = b.tag d r := by
  obtain ⟨_, _, _, a, h, x⟩ := b.offer_tag d
  refine ⟨_, _, _, a, ⟨h, ?_, ?_⟩, x⟩
  · intro r; rw [← a.len_send (h.test r).host, x, tag_mean]
  · intro r
    rw [← a.inCap_send (h.test r).host, x]
    exact (b.tag_cap _ _).mono (neg_le_neg (cap_mono sub)) (cap_mono sub)

theorem test_gen (c : Load) :
    ∃ A e f, b.atlas.Loc (c.s.image beam) A e ∧ W.TestF A f ∧
      b.atlas.send e f = b.gen c := by
  unfold gen
  induction c using Load.meld_ind with
  | zero =>
    rw [Load.zero_s, Finset.image_empty]
    refine ⟨_, _, _, b.atlas.loc_one, W.register_one.neutral.test_anchor 0, ?_⟩
    rw [b.atlas.loc_one.send_anchor, anchor_zero, meld_zero]
  | single c j eq =>
    rw [eq, Finset.image_singleton, meld_single _ eq]
    refine ⟨_, _, _, b.loc_right j, b.torch.test.smul (c.w j * t.gen.size⁻¹), ?_⟩
    rw [(b.loc_right j).send_smul b.torch.test.host, singleGen,
      dil_dil (c.nonneg _) (inv_pos.mpr b.size_pos).le]
  | add c d dj ih jh =>
    obtain ⟨_, _, _, a, h, x⟩ := ih
    obtain ⟨_, _, _, a', h', x'⟩ := jh
    have s := (Finset.disjoint_image @beam.inj).mpr dj
    rw [Load.add_s, Finset.image_union]
    refine ⟨_, _, _, a.mul a' s, h.mul h', ?_⟩
    rw [a.send_mul a' s h.host h'.host, x, x', b.gen_local.meld_add dj]

end OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Board
