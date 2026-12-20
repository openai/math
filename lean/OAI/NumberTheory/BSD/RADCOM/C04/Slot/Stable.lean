module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Flow
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Interval
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Wt

/-!
# Stable cut functoriality, loss constancy, and tail extension

Image and preimage of stable cuts under a radial morphism are stable.
Linear supermodularity becomes an equation on rates. In particular
morphism loss is constant on widths.

A stable cut on a tail extends uniquely.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table

open Arr OAI.NumberTheory.HeckeWeil.AR Coh

variable {W : Coh} [W.Here]
  {X Y : W.C.Radial} {Q : Set Nat.Primes} {B : Box}
  {u v : ℝ} {p : Nat.Primes} {x y : ℝ → W.G.Cut}


namespace IsHom
variable {m : ℝ → W.C.Arr} (hm : X.IsHom Y m)
  (hx : X.IsFlow Q) (hy : Y.IsFlow Q)
include hm hx hy

theorem stable_map (s : X.Stable Q x) :
    Y.Stable Q (fun w ↦ (W.η.arr (m w)).map (x w)) where
  reg w := (s.reg w).map (hy.bundle w) (hm.on w)
  map_eq hp u v le := by
    rwₒ [← map_comp, ← W.η.arr_compT, ← hm.rad, W.η.arr_compT, map_comp, s.map_eq hp le]

theorem stable_comap (s : Y.Stable Q y) :
    X.Stable Q (fun w ↦ (W.η.arr (m w)).comap (y w)) where
  reg w := (s.reg w).comap (hx.bundle w) (hm.on w)
  map_eq hp u v le := by
    rwₒ [← hy.comap_eq s hp le, ← comap_comp, ← W.η.arr_compT, ← hm.rad, W.η.arr_compT,
      comap_comp, (hx.isogeny hp le).generic.epi.map_comap]

theorem stable_im : Y.Stable Q (fun w ↦ (W.η.arr (m w)).im) := by
  simpa only [map_full (W.η.arr_on (hm.on _)).src] using hm.stable_map hx hy hx.stable_full

theorem stable_ker : X.Stable Q (fun w ↦ (W.η.arr (m w)).ker) := by
  simpa only [comap_bot] using hm.stable_comap hx hy hy.stable_bot

theorem rate_balance (s : X.Stable Q x) (t : Y.Stable Q y) :
    X.rate x + Y.rate y =
      X.rate (fun w ↦ x w ⊓ (W.η.arr (m w)).comap (y w)) +
      Y.rate (fun w ↦ y w ⊔ (W.η.arr (m w)).map (x w)) :=
  ((hx.hasRate_deg s).add (hy.hasRate_deg t)).eq_of_le
    ((hx.hasRate_deg (hx.stable_inf s (hm.stable_comap hx hy t))).add
      (hy.hasRate_deg (hy.stable_sup t (hm.stable_map hx hy s))))
    (fun w ↦ W.map_supermod (hm.on w) (s.reg w) (t.reg w))

theorem rate_ker_im :
    X.rate (fun w ↦ (W.η.arr (m w)).ker) + Y.rate (fun w ↦ (W.η.arr (m w)).im) =
      X.speed := by
  have step (w) : (W.η.arr (m w)).ker ≤ (W.η.ob (X.obj w)).full := by wt
  simpa only [rate_full, hy.rate_bot, add_zero, comap_bot,
    inf_of_le_right (step _), map_full (W.η.arr_on (hm.on _)).src, bot_sup_eq]
    using (hm.rate_balance hx hy hx.stable_full hy.stable_bot).symm

theorem loss_eq (u v : ℝ) : W.loss (m u) = W.loss (m v) := by
  rw [W.loss_eq (hm.on u), W.loss_eq (hm.on v)]
  have h := (((hx.hasRate_deg (hm.stable_ker hx hy)).add
    (hy.hasRate_deg (hm.stable_im hx hy))).sub hx.hasRate) v u
  rwa [hm.rate_ker_im hx hy, sub_self, zero_mul, _root_.sub_eq_zero] at h

end IsHom

namespace IsFlow
open Filter
variable (h : X.IsFlow Q)
include h

/-- Extend tail data to all widths. See also `stable_ext`. -/
theorem extend_stable {b : ℝ}
    (reg : ∀ u ≥ b, W.Reg (X.obj u) (x u))
    (map : ∀ p ∈ Q, ∀ u ≥ b, ∀ v ≥ u, (W.η.arr (X.rad p u v)).map (x u) = x v) :
    ∃ y, X.Stable Q y ∧ ∀ u ≥ b, y u = x u := by
  obtain ⟨p,hp⟩ := h.two.nonempty
  have ex (u : ℝ) :
      ∃ z, W.Reg (X.obj u) z ∧ ∀ v ≥ b, u ≤ v → (W.η.arr (X.rad p u v)).map z = x v := by
    let w := max b u
    have bw : b ≤ w := le_max_left ..
    have uw : u ≤ w := le_max_right ..
    refine ⟨_, (h.isogeny hp uw).reg_comap (reg w bw), ?_⟩
    intro v bv uv
    have wv : w ≤ v := max_le bv uv
    have rx := reg w bw
    rwₒ [← h.rad_comp hp uw wv, W.η.arr_compT, map_comp,
      (h.isogeny hp uw).generic.epi.map_comap, map p hp w bw v wv]
  choose y ry mv using ex
  refine ⟨y, ⟨ry,?_⟩, ?_⟩
  · intro q hq u v uv
    let a := max b u
    let c := a + v - u
    have ba : b ≤ a := le_max_left ..
    have ua : u ≤ a := le_max_right ..
    have diff : v-u = c-a := by unfold c; ring
    have ac : a ≤ c := by linarith
    have vc : v ≤ c := by linarith
    have yu := ry u
    have yv := ry v
    rwₒ [← (h.isogeny hp vc).generic.mono.map_inj, ← map_comp, ← W.η.arr_compT,
      h.rad_comm hq hp uv ua diff, W.η.arr_compT, map_comp, mv u a ba ua,
      mv v c (ba.trans ac) vc, map q hq a ba c ac]
  · intro u bu
    have yu := ry u
    have := mv u u bu le_rfl
    rwa [h.rad_self hp, W.η.arr_idT, Ob.map_id, inf_of_le_left yu.le] at this

end IsFlow
end OAI.NumberTheory.BSD.RADCOM.Sheet.Table
