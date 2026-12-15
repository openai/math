module
public import OAI.NumberTheory.Beal.Width.Prefixes
public import OAI.NumberTheory.Beal.Packet.Sees
public import OAI.NumberTheory.Beal.ScaledModel.ProfileClosure
import OAI.NumberTheory.Beal.ProbeCalculus.TapMatrix

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone NumberField OAI.NumberTheory.Transcendence.Arith WindowPrice

variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable {P : Setup K D} {A : Type} [Fintype A] [DecidableEq A] {r : Run P A}
variable {v : FinPlace K} {L : ScaledModel v 0} {W : World L.series}

namespace Run

variable {x : W.Val (fun _ => r.large.Assign)}

/-- Reserve taps supply prefixes at the flat gradient. -/
theorem prefixes_zero (hx : W.Sees (r.reserve.read L) x) : r.Prefixes W x 0 := by
  intro a i k
  have hp := (r.large.sees_taps.mp hx).2
  have ho : W.HasTapMod P.angle.cut r.H (D ^ 2)
      (fun z w => r.large.out a (P.slot k) (x z w)) :=
    (World.hasTapMod_mulVec_iff (x := fun z w a => r.large.out a (P.slot k) (x z w))
      r.unit).mp (fun a => hp a (P.slot k)) a
  rw [mask, og_zero]
  apply ho.send (fun _ => (P.L.clip i (k.val / P.q)).toAddMonoidHom)
  intro _ _
  rw [map_nsmul, nsmul_eq_mul, P.L.prefix_char, zero_mul]
  rw [Nat.div_lt_iff_lt_mul P.pos, mul_assoc]
  exact k.isLt.trans_le (Nat.sub_le ..)

include P in
private theorem D_ne : (D : 𝓞 K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt P.L.gt)

namespace Loaded
variable {s : ℝ} (h : r.Loaded W x s)
include h

/-- The cross terms are tapped by the input gradients. -/
private theorem out_sub {t : ℝ} (ht : t ≤ r.H) (a : A) (j : Fin P.q) :
    W.HasTapMod P.angle.cut t 0 (fun z w =>
      r.large.out a j (x z w) - (D : 𝓞 K) ^ 2 * r.old.out a j (r.ori (x z w))) := by
  have first := (h.bottom a false (fun y => (r.l a).sig y.1)).combine_exact
    (h.low a true P.L.signal) (h := t) (by linarith) (fun u v => (D : 𝓞 K) * P.stage.gate u v j)
  have second := (h.low a false P.L.signal).combine_exact
    (h.bottom a true (r.large.leaf a).sig) (h := t) (by linarith)
    (fun u v => P.stage.gate u v j)
  refine (first.add second).congr (.of_forall fun z => funext fun w => ?_)
  rw [eq_sub_iff_add_eq, add_comm, Pi.add_apply, Pi.add_apply, ← add_assoc]
  exact (P.gate_mix ((r.l a).sig _) ((r.l a).sig _) _ _ j).symm

private theorem row_iff {t : ℝ} (ht : t ≤ r.H) (u : A → 𝓞 K) (j : Fin P.q) :
    W.HasTapMod P.angle.cut t 0 (fun z w => r.large.row u j (x z w)) ↔
      W.HasTapMod P.angle.cut t 0 (fun z w => r.old.row u j (r.ori (x z w))) := by
  let d := (D : 𝓞 K) ^ 2
  let p := fun z w => r.large.row u j (x z w)
  let q := fun z w => d * r.old.row u j (r.ori (x z w))
  have hs : W.HasTapMod P.angle.cut t 0 (p - q) := by
    refine (World.hasTapMod_pointwise_sum (s := Finset.univ) fun a _ =>
      (h.out_sub ht a j).mul_left (u a)).congr (.of_forall fun z => funext fun w => ?_)
    simp only [Pi.sub_apply, p, q, d, Packet.row, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine Iff.trans (b := W.HasTapMod P.angle.cut t 0 q) ?_
    ⟨fun hq => hq.of_mul (pow_ne_zero _ (D_ne (P := P))), fun hy => hy.mul_left d⟩
  change W.HasTapMod _ _ _ p ↔ _
  exact ⟨fun hp => by simpa using hp.sub hs, fun hq => by simpa using hs.add hq⟩

variable [L.WindowLaws]

private theorem realizesProfile_iff (a : A) (b : Bool) (j : Fin P.q) (σ : K ≃ₐ[ℚ] K)
    (I : Band) :
    L.RealizesProfile W (.full (P.angle.side b)) (I.up 0 r.top)
        (fun z w => σ • r.large.sig a b j (x z w)) ↔
      L.RealizesProfile W (.full (P.angle.side b)) (I.up 0 r.top)
        (fun z w => σ • r.old.sig a b j (r.ori (x z w))) := by
  let new := fun z w => σ • r.large.sig a b j (x z w)
  let old := fun z w => σ • r.old.sig a b j (r.ori (x z w))
  let y := (D : 𝓞 K) • old
  let c := Cut.full (P.angle.side b)
  let f := I.up 0 r.top
  have e : new - y = (fun z w => σ • P.L.signal (x z w a b).2 j) := by
    funext z w
    let o := r.old.sig a b j (r.ori (x z w))
    change σ • ((D : 𝓞 K) * o + _) - (D : 𝓞 K) * σ • o = _
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, smul_add, smul_comm σ D, add_sub_cancel_left]
  have hs : L.RealizesProfile W c f (new - y) := by
    rw [e]
    have hl := h.low a b (fun g => σ • P.L.signal g j)
    refine ScaledModel.RealizesProfile.up_of_exact (World.hasTapMod_of_at hl.typed hl.floor hl.high
      (fun _ _ => ?_)) I
    rw [temp_up]
    exact (r.top_le.trans (by linarith [r.nonneg])).trans
      (le_widen _ (show 0 ≤ 2 * r.H by linarith [r.nonneg]))
  change L.RealizesProfile _ c f new ↔ L.RealizesProfile _ c f old
  refine Iff.trans (b := L.RealizesProfile W c f y)
    ⟨fun hn => by simpa using hn.sub hs, fun hy => by simpa using hs.add hy⟩ ?_
  have nn (u) : 0 ≤ f u := by
    by_cases hu : u ∈ I
    · rw [show f u = _ from I.up_of_mem 0 r.top hu]
      exact le_max_left ..
    · exact (I.up_of_notMem 0 r.top hu).ge
  have hr : Profile.Radial 0 f := (I.window_up ..).toRadial
  unfold y
  rw [ScaledModel.RealizesProfile.smul_iff hr (D_ne (P := P))]
  simp [nn]

/-- Core at increased width is equivalent to the old request,
in presence of the gradient digit taps. -/
theorem core_iff :
    W.Sees (r.core.read L) x ↔ W.Sees (r.base.read L) (fun z w => r.ori (x z w)) := by
  have hx : W.Assigns (fun _ => r.old.env) (fun z w => r.ori (x z w)) :=
    h.ax.map (.of_forall fun _ _ _ _ e a b hr => congrArg Prod.fst (e a b hr))
  rw [base, core, Test.read_add, Test.read_add, World.sees_sup, World.sees_sup]
  refine and_congr ?_ ?_
  · rw [Packet.sees_markers, Packet.sees_markers, and_iff_right h.ax, and_iff_right hx]
    exact forall_congr' fun a => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun b => forall_congr' fun j => h.realizesProfile_iff a b j _ _
  · rw [Packet.sees_taps, Packet.sees_taps, and_iff_right h.ax, and_iff_right hx]
    exact forall_congr' fun a => forall_congr' fun j => h.row_iff (r.depth_le a) _ j

end Loaded

end Run

end OAI.NumberTheory.Beal.Width
