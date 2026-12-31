module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Tile.Annex
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# Side moves (changing spectator)

Forward and backward images within a single category.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Tile

open CategoryTheory.Langlands

open scoped Ac

variable {C G : Ac.{0}} [Tensor C] [Tensor G] [Abel G] [Measured G] [TensorMeasured G]
variable (F : TFun C G) {I : C → Type} {H K : G} {A B : C}
variable (g : Mor H K)

/-- Push along an arrow on the spectator. -/
def send (p : Cut F H A) : Cut F K A :=
  (g ▷ₐ F A).push p

/-- Restrict (pull) along an arrow on the spectator. -/
def back (q : Cut F K A) : Cut F H A :=
  (g ▷ₐ F A).pull q

theorem castIn_tensor (H : G) (x : Sb (F A)) :
    castIn F H x = (⊤ : Sb H).tensor x := by
  change (tBraid (F A) H).hom.push ((tRight H).sub x) = _
  rw [← Sb.tensor_top, Sb.braid_push_tensor]

theorem send_castIn (x : Sb (F A)) :
    send F g (castIn F H x) = castIn F K x ⊓ (g ▷ₐ F A).range := by
  rw [castIn_tensor, castIn_tensor, send, Sb.push_tensor,
    Mor.push_top, Mor.aid_push, Sb.tensor_eq_inf, Sb.top_tensor, inf_comm,
    (tRight_exact _).sub_range]
  rfl

theorem send_map (f : Mor A B) (p : Cut F H A) :
    send F g ((plates F H).map f p) = (plates F K).map f (send F g p) := by
  change (g ▷ₐ F B).push ((H ◁ₐ F.map f).push p) = (K ◁ₐ F.map f).push ((g ▷ₐ F A).push p)
  rw [← Mor.seq_push, ← Mor.seq_push, wl_seq_wr, wr_seq_wl]

theorem back_pre (f : Mor A B) (q : Cut F K B) :
    back F g ((plates F K).pre f q) = (plates F H).pre f (back F g q) := by
  change (g ▷ₐ F A).pull ((K ◁ₐ F.map f).pull q) = (H ◁ₐ F.map f).pull ((g ▷ₐ F B).pull q)
  rw [← Mor.seq_pull, ← Mor.seq_pull, wl_seq_wr, wr_seq_wl]

private theorem send_eq (p : Cut F H A) :
    send F g p = (WireSys.ofCategory G).map (g ▷ₐ F A) p := rfl

theorem send_cyl (B : C) (p : Cut F H A) :
    send F g ((ten F H).cyl B p) = (ten F K).cyl B (send F g p) := by
  rw [send_eq, send_eq, cyl_eq, cyl_eq, (WireSys.ofCategory G).ten.cyl_map,
    ← (WireSys.ofCategory G).map_seq, ← (WireSys.ofCategory G).map_seq, F.joiner_first]

theorem send_lcyl (B : C) (p : Cut F H A) :
    send F g ((ten F H).lcyl B p) = (ten F K).lcyl B (send F g p) := by
  rw [TensorPP.lcyl, TensorPP.lcyl, send_map, send_cyl]

private theorem back_eq (q : Cut F K A) :
    back F g q = (WireSys.ofCategory G).pre (g ▷ₐ F A) q := rfl

theorem back_cyl (B : C) (q : Cut F K A) :
    back F g ((ten F K).cyl B q) = (ten F H).cyl B (back F g q) := by
  rw [back_eq, back_eq, cyl_eq, cyl_eq, (WireSys.ofCategory G).ten.cyl_pre]
  rw [(WireSys.ofCategory G).map_hom, (WireSys.ofCategory G).map_hom,
    ← (WireSys.ofCategory G).pre_seq, ← (WireSys.ofCategory G).pre_seq,
    IsoA.inv_natural (F.joiner_first g A B)]

theorem back_lcyl (B : C) (q : Cut F K A) :
    back F g ((ten F K).lcyl B q) = (ten F H).lcyl B (back F g q) := by
  rw [TensorPP.lcyl, TensorPP.lcyl, (plates F K).map_hom, (plates F H).map_hom,
    back_pre, back_cyl]

theorem send_mono : Monotone (send F g (A := A)) := Mor.push_mono _
theorem back_mono : Monotone (back F g (A := A)) := Mor.pull_mono _

theorem send_back (q : Cut F K A) :
    send F g (back F g q) = q ⊓ (g ▷ₐ F A).range :=
  Mor.push_pull ..

theorem back_send (p : Cut F H A) :
    back F g (send F g p) = p ⊔ (g ▷ₐ F A).ker :=
  Mor.pull_push ..

theorem send_inf_back (p : Cut F H A) (q : Cut F K A) :
    send F g (p ⊓ back F g q) = send F g p ⊓ q :=
  Mor.push_inf_pull ..

theorem back_bot :
    back F g (⊥ : Cut F K A) = (g ▷ₐ F A).ker :=
  Mor.pull_bot _

theorem send_rank (p : Cut F H A) :
    rk (send F g p) + rk (p ⊓ back F g ⊥) = rk p := by
  rw [back_bot]
  exact (len _).sb_push_add _ _

theorem send_count (p : Cut F H A) (q : Cut F K A) :
    rk (send F g p ⊓ q) + rk (p ⊓ back F g ⊥) = rk (p ⊓ back F g q) := by
  have h := send_rank F g (p ⊓ back F g q)
  rwa [send_inf_back, inf_assoc, inf_eq_right.mpr (back_mono F g bot_le)] at h

/-- Lift a test against a sent cut. -/
theorem send_rect_count (p : Cut F H A) (q : Cut F K B) :
    rk ((ten F K).rect q (send F g p)) + rk ((ten F H).rect (back F g (A := B) ⊥) p) =
      rk ((ten F H).rect (back F g q) p) := by
  unfold TensorPP.rect
  rw [← send_lcyl, ← back_cyl, ← back_cyl, TensorPP.cyl_bot,
    inf_comm, inf_comm (back F g ⊥), inf_comm (back F g _), send_count]

/-- Lift a test against a pulled cut. -/
theorem send_rect_back (p : Cut F H A) (q : Cut F K B) :
    send F g ((ten F H).rect p (back F g q)) = (ten F K).rect (send F g p) q := by
  rw [TensorPP.rect, TensorPP.rect, ← back_lcyl, send_inf_back, send_cyl]

variable {g}

theorem wr_monic (m : g.Monic) (A : C) : (g ▷ₐ F A).Monic :=
  (tRight_exact (F A)).map_monic m

theorem wr_epic (e : g.Epic) (A : C) : (g ▷ₐ F A).Epic :=
  (tRight_exact (F A)).map_epic e

theorem rk_send (m : g.Monic) (p : Cut F H A) :
    rk (send F g p) = rk p :=
  (len G).sb_push_monic (wr_monic F m A) p

theorem rk_back (e : g.Epic) (q : Cut F K A) :
    rk (back F g q) = rk q + rk (back F g (A := A) ⊥) := by
  rw [back_bot]
  have h := (len G).sb_pull (g ▷ₐ F A) q
  rw [(wr_epic F e A).range, inf_top_eq] at h
  exact h

theorem regular_send (e : g.Epic) : Regular F (send F g) where
  sends f p q le := by rw [← send_map]; exact send_mono _ _ le
  cyl B p := send_cyl ..
  castIn {A} x := by rw [send_castIn, (wr_epic F e A).range, inf_top_eq]

theorem regular_back (m : g.Monic) : Regular F (back F g) where
  sends f p q le := by
    rw [(plates F H).map_le_iff, ← back_pre]
    exact back_mono _ _ ((plates F K).map_le_iff.mp le)
  cyl B p := back_cyl ..
  castIn {A} x := by
    have hinv : Function.LeftInverse (back F g (A := A)) (send F g) :=
      (wr_monic F m A).pull_push
    apply hinv.injective
    rw [send_back, send_castIn]


variable {F} {r : Plan I}

/-- Compatibility needed for sending seeds along an epimorphism. -/
def FitsKernel (s : Sheet F I H) (r : Plan I) (g : Mor H K) : Prop :=
  ∀ A : C, Fits F r s (back F g (A := A) ⊥)

/-- Compatibility needed for pulling seeds back along a monomorphism. -/
def FitsRange (s : Sheet F I K) (r : Plan I) (g : Mor H K) : Prop :=
  ∀ A : C, Fits F r s (send F g (A := A) ⊤)

section

variable {s : Sheet F I H}

theorem fits_send_iff (e : g.Epic) (hk : FitsKernel s r g) (q : Cut F K A) :
    Fits F r (fun i => send F g (s i)) q ↔ Fits F r s (back F g q) := by
  unfold Fits
  refine forall_congr' fun B => forall_congr' fun i => ?_
  rw [← send_rect_count, hk A _ i, rk_back F e q, add_mul, add_left_inj]

theorem advances_send (h : Good F r s) (e : g.Epic) (hk : FitsKernel s r g) :
    Advances F r s (send F g) := by
  have main {A : C} (p : Cut F H A) (hp : Fits F r s p) :
      Fits F r (fun i => send F g (s i)) (send F g p) := by
    rw [fits_send_iff e hk, back_send, ← back_bot]
    exact (h.closed hp (hk _)).2
  refine ⟨regular_send F e, ⟨?_, ?_, fun i => main _ (h.fits i)⟩, main _⟩
  · intro A
    rw [fits_send_iff e hk, back, Mor.pull_top]
    exact h.top
  · intro A B q i
    have le := h.flat (back F g q) i
    rwa [← send_rect_count, hk A _ i, rk_back F e q, add_mul, add_le_add_iff_right] at le

end

section

variable {s : Sheet F I K}

theorem fits_back_iff (m : g.Monic) (p : Cut F H A) :
    Fits F r (fun i => back F g (s i)) p ↔ Fits F r s (send F g p) := by
  unfold Fits
  refine forall_congr' fun B => forall_congr' fun i => ?_
  rw [← send_rect_back, rk_send F m, rk_send F m]

theorem advances_back (h : Good F r s) (m : g.Monic) (hr : FitsRange s r g) :
    Advances F r s (back F g) := by
  have main {A : C} (q : Cut F K A) (hq : Fits F r s q) :
      Fits F r (fun i => back F g (s i)) (back F g q) := by
    rw [fits_back_iff m, send_back]
    have hr' := @hr A
    rw [send, Mor.push_top] at hr'
    exact (h.closed hq hr').1
  refine ⟨regular_back F m, ⟨?_, ?_, fun i => main _ (h.fits i)⟩, main _⟩
  · intro A
    rw [fits_back_iff m]
    exact hr _
  · intro A B p i
    have le := h.flat (send F g p) i
    rwa [← send_rect_back, rk_send F m, rk_send F m] at le

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Tile
