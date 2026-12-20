module

public import OAI.NumberTheory.BSD.C06.Ice.Sample
public import OAI.NumberTheory.BSD.C06.Pair.Config
public import OAI.NumberTheory.BSD.C07.Rays.East
public import OAI.NumberTheory.BSD.C07.Pair.Plus.HorizontalPacket
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.Many
public import OAI.NumberTheory.BSD.C07.Pair.BoardAPI
import OAI.NumberTheory.BSD.C04.Panel.Stable
import OAI.NumberTheory.BSD.C13.CashRat

/-!
Horizontal rectangle lower bound at low width,
and directness of row packets.
-/

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen OAI.NumberTheory.BSD.CashRat ComplexOrder
namespace OAI.NumberTheory.BSD.C06.Ice.Test
open Pair C07

variable {ι : Type} [Fintype ι] [Horiz.PktPanelAPI] [LocalPanel.TensorAPI]
variable (S : ArithSys)

private lemma rect_len [RFClosed] [BoardAPI]
    {c : ι → ℚ} (hc : ∀ i, 0 < c i) (i j) (hne : i ≠ j)
    (p q : Dyad) (d : ℝ) :
    len (horizPkt S.coord auxCurve c i p d ⊓ horizPkt S.coord auxCurve c j q d) =
      (∏ k, (c k : ℝ)) * min 1 (max d 0 / c i) * min 1 (max d 0 / c j) := by
  have comm := horizPkt_comm S auxCurve (Set.Subset.refl _) (hc j) (hc i) hne.symm
  have h := (comm p d).len_inf_pkt q d
  rw [Panel.len_pkt] at h
  rw [← rank_horizObj S hc]
  have ht : len (⊤ : (horizObj S.coord c).DCut) = (horizObj S.coord c).rank := by
    simp
    rfl
  rw [← ht]
  exact h

variable (T : Test ι) (x : T.Trial)

public abbrev tipped := T.Z x 48 (32 + 4*N)

omit [Fintype ι] [Horiz.PktPanelAPI] [LocalPanel.TensorAPI] in
public lemma tipped_pos (i) : 0 < T.tipped x i :=
  T.Z_pos x (by norm_num) (by positivity) i

public lemma direct {X : S.A.G.Obj} (e : X ≅ₒ (horizObj S.coord (T.tipped x)).fiber)
    {g : Fin (2*N) → Dyad} (hg : Function.Injective g) :
    let row := fun i => e.hom.dmap (horizPkt S.coord auxCurve (T.tipped x)
      T.f.j (g i) (2*T.dz x))
    len (Finset.univ.sup row) = ∑ i, len (row i) := by
  let panel := (horizPkt_localPanel S auxCurve (Set.Subset.refl _) T.f.j
    (T.tipped_pos x T.f.j)).panel
  have budget : (∑ _ : Fin (2*N), max (2 * (T.dz x : ℝ)) 0) ≤ panel.width := by
    change _ ≤ (T.tipped x T.f.j : ℝ)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, tipped, Z, Focus.edit_j,
      nsmul_eq_mul, max_eq_left] <;> cash [T.dz_pos x]
  dsimp only
  rw [Finset.sup_eq_iSup, ← e.hom.dgc.l_iSup₂, e.len_dmap, ← Finset.sup_eq_iSup]
  simp_rw [Iso.len_dmap]
  exact (sub_eq_zero.mp (panel.redundancy_pkt _ _ _ hg.injOn budget)).symm

variable [RFClosed] [BoardAPI]

private lemma base_len (p q : Dyad) :
    len (horizPkt S.coord auxCurve (T.Z x 16 16) T.f.i p (T.dz x)
      ⊓ horizPkt S.coord auxCurve (T.Z x 16 16) T.f.j q (T.dz x)) = T.zUnit x := by
  rw [rect_len S (T.Z_pos x (by norm_num) (by norm_num)) _ _ T.f.ne, T.Z_volume, Z,
    Focus.edit_i, Focus.edit_j, max_eq_left (by exact_mod_cast (T.dz_pos x).le),
    min_eq_right]
  · cash [T.dz_pos x]
  · cash [T.dz_pos x]

public section
variable {S} {E : Geo}
variable (D : Source S E .M ι)

abbrev game := D.coupled T.S x

omit [Horiz.PktPanelAPI] [LocalPanel.TensorAPI] [BoardAPI] in
lemma z_game (c) : (T.game x D).zwidth c = T.S.z.diag c :=
  (T.S.z.diag_eq_diagW c).symm

abbrev east := (T.game x D).liftEast (T.W x) (T.topZ x)
abbrev zCell (p q : Dyad) :=
  (T.east x D).send ((T.game x D).eastRect (T.topZ x) T.f.i T.f.j p q (T.dz x))

lemma zCell_len [HorizontalPacketAPI] [LexLength] (hD : D.Valid) (p q : Dyad) :
    T.zUnit x ≤ len (T.zCell x D p q) := by
  have law := HorizontalPacketAPI.zPacketLaw
    (show (T.game x D).Valid from hD.coupled T.S x)
  have n : (1 : ℝ) < N := by rw [N_real]; norm_num
  have top {i} (hi : i ∈ T.f.pair) : (T.dz x : ℝ) ≤ T.topZ x i := by
    rw [T.topZ_pair x hi]
    cash [T.dz_pos x]
  have base : (T.dz x : ℝ) ≤ ((16 * T.dz x : ℚ) : ℝ) := by cash [T.dz_pos x]
  have upper := law.double (T.topZ_pos x) T.f.ne p q (top T.f.i_mem_pair) (top T.f.j_mem_pair)
  have lower := law.double (T.Z_pos x (u := 16) (v := 16) (by norm_num) (by norm_num))
    T.f.ne p q (d := T.dz x) (d' := T.dz x)
    (by rw [Z, Focus.edit_i]; exact base) (by rw [Z, Focus.edit_j]; exact base)
  rw [zCell, east, Coupled.liftEast, Coupled.eastRect, Burst.post_send, upper.dmap]
  rw [LexMod.Cut.spread_eq _ (T.W_good x) upper.ambient.valid _ rfl]
  · rw [← base_len S T x p q, ← lower.dlen]
    apply LexMod.Cut.dual_mono _ lower.ambient.valid (T.W_good x)
    rw [T.z_game]; exact T.base_le_W x
  · rw [T.z_game]; exact T.W_le_top x

end
end OAI.NumberTheory.BSD.C06.Ice.Test
