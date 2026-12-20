module

public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Flame.Sort
public import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Size

/-!
# Annealing operator

External addition of a flag, averaging over a symmetry, subtraction
via an antipode. Gives an update decreasing energy, with a penalty
for lack of symmetry. Compatible with padding. Contracts calls.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.NFlag
open OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Length] [C.Complete] {X Y : C.Ob}
  {x y z w : C.NFlag}

namespace Anneal

theorem midpoint (hy : x.host = y.host) (hz : x.host = z.host) :
    (x.mix y halfTime).d₂ z ^ 2 + x.d₂ y ^ 2 / 4 ≤ (x.d₂ z ^ 2 + y.d₂ z ^ 2) / 2 := by
  have hy' := hy.symm; have hz' := hz.symm
  clear hy hz
  rwₒ [d₂_comm (y := z),d₂_comm (y := z), d₂_comm (y := z)]
  flag_at x.host
  have h := cn (x.valAt x.host) (y.valAt x.host) halfTime (z.valAt x.host)
  rw [coe_halfTime] at h
  linarith only [h]

theorem mix_mono (hx : x ≤ z) (hy : y ≤ w) (h : x.host = y.host) :
    x.mix y halfTime ≤ z.mix w halfTime := by
  have hx' := host_eq hx; have hy' := host_eq hy
  flag_at x.host at hx hy ⊢
  exact chord_mono hx hy _

theorem mix_same (x : C.NFlag) :
    x.mix x halfTime = x := by
  flag_at x.host; exact chord_same ..

theorem mix_shift (h : x.host = y.host) (a : ℝ) :
    (x.shift a).mix (y.shift a) halfTime = (x.mix y halfTime).shift a := by
  flag_at x.host; exact (shift_chord ..).symm

theorem shift_add (h : x.host = y.host) (a : ℝ) :
    x.shift a + y = (x+y).shift a := by
  simpa using shift_add_shift h a 0

theorem call_mean (h : x.host = y.host) (a : ℝ) :
    x.call y a = y.mean - (y ⊓ x.shift a).mean := by
  flag_at x.host; rfl

end Anneal

variable [C.Tensor] [C.Rectangle]

/-- Compare `x*q` with its translate; take midpoint and subtract `q` via `p`. -/
def anneal (f : C.Arr) (q p x : C.NFlag) : C.NFlag :=
  (x*q).mix (f.act (x*q)) halfTime + p.ll x.host

structure Anneal (X Y : C.Ob) (f : C.Arr) (q p : C.NFlag) : Prop where
  rx : 0 < X.rk
  ry : 0 < Y.rk
  hq : q.host = Y
  hp : p.host = Y
  on : f :ₒ X*Y ⟶ X*Y
  iso : f.Iso
  opp : q + p = Y.anchor 0
  fix : f.act (q.ll X) = q.ll X

@[wt] theorem host_anneal (f : C.Arr) (q p x : C.NFlag) :
    (anneal f q p x).host = x.host*q.host := rfl

namespace Anneal

variable [C.PureRects] [C.ProductLength]

attribute [wt_fwd] hq hp on iso

variable {f : C.Arr} {q p : C.NFlag}
  (h : Anneal X Y f q p)
include h

omit [C.PureRects] [C.ProductLength] in
theorem rq : 0 < q.host.rk := by rw [h.hq]; exact h.ry

theorem mean (hx : x.host = X) :
    (anneal f q p x).mean = x.mean := by
  have hm : (p.ll x.host).mean = p.mean := by
    rw [hx]; exact (push_ll_one h.rx Y).mean h.hp
  have e : q.mean + p.mean = 0 := by rwₒ [← mean_add, h.opp, mean_zero]
  unfold anneal
  rwₒ [mean_add, hm, mean_mix, h.iso.push.mean, mean_mul (hx.symm ▸ h.rx) h.rq]
  linear_combination e

theorem mono (hx : x.host = X) (le : x ≤ y) :
    anneal f q p x ≤ anneal f q p y := by
  have hy := (host_eq le).symm.trans hx
  unfold anneal
  rw [hx,hy]
  have l := tensor_mono le (le_refl q)
  exact NFlag.add_le_add (mix_mono l (h.iso.push.mono (by wt) l) (by wt)) le_rfl (by wt)

theorem shift (hx : x.host = X) (a : ℝ) :
    anneal f q p (x.shift a) = (anneal f q p x).shift a := by
  have eq : x.shift a * q = (x*q).shift a := by
    simpa using shift_mul_shift x q a 0
  unfold anneal
  rwₒ [eq, host_shift, h.iso.push.shift, mix_shift, shift_add]

theorem call (hx : x.host = X) (hy : y.host = X) (a : ℝ) :
    (anneal f q p x).call (anneal f q p y) a ≤ x.call y a := by
  rwₒ [call_mean, call_mean, h.mean, ← h.shift hx,
    ← h.mean (x := y ⊓ x.shift a)]
  apply sub_le_sub le_rfl
  apply mean_mono
  exact NFlag.le_inf (h.mono (by wt) (NFlag.inf_le_left (by wt)))
    (h.mono (by wt) (NFlag.inf_le_right (by wt)))

theorem cancel (hx : x.host = X) :
    x*q + p.ll X = x.rr Y := by
  rwₒ [ll_eq, mul_add_mul, add_anchor, h.opp, NFlag.shift_zero, rr_eq]

theorem anchor (a : ℝ) :
    anneal f q p (X.anchor a) = (X*Y).anchor a := by
  have eq : f.act (X.anchor a * q) = X.anchor a * q := by
    rwₒ [anchor_mul, h.iso.push.shift, h.fix]
  rwₒ [anneal, eq, mix_same, host_anchor, h.cancel, rr_eq, anchor_mul_anchor, add_zero]

theorem inCap (hx : x.host = X) {a b : ℝ} (cap : x.InCap a b) :
    (anneal f q p x).InCap a b := by
  obtain ⟨l,r⟩ := (inCap_iff hx).mp cap
  rwₒ [inCap_iff (X := X*Y), ← h.anchor, ← h.anchor]
  exact ⟨h.mono rfl l,h.mono hx r⟩

/-- Energy inequality with any external comparator. -/
theorem bound (hx : x.host = X) (hz : z.host = X) :
    (anneal f q p x).d₂ (z.rr Y) ^ 2 + (x*q).d₂ (f.act (x*q)) ^ 2 / 4 ≤
      ((x*q).d₂ (z*q) ^ 2 + (f.act (x*q)).d₂ (z*q) ^ 2) / 2 := by
  refine le_trans ?_ (midpoint (by wt) (by wt))
  refine add_le_add (pow_le_pow_left₀ (d₂_nonneg ..) ?_ _) le_rfl
  rw [anneal, hx, ← h.cancel hz]
  exact (d₂_add (by wt) (by wt) (by wt)).trans (by simp)

theorem compare (hx : x.host = X) (hz : z.host = X)
    {a : ℝ} (l : (x*q).d₂ (z*q) ≤ a)
    (r : (f.act (x*q)).d₂ (z*q) ≤ a) :
    (anneal f q p x).d₂ (z.rr Y) ≤ a := by
  refine le_of_sq_le_sq ?_ ((d₂_nonneg ..).trans l)
  linarith only [h.bound hx hz, sq_nonneg ((x*q).d₂ (f.act (x*q))),
    pow_le_pow_left₀ (d₂_nonneg ..) l 2,
    pow_le_pow_left₀ (d₂_nonneg ..) r 2]

theorem energy (hx : x.host = X) :
    (anneal f q p x).size ^ 2 + (x*q).d₂ (f.act (x*q)) ^ 2 / 4 ≤ x.size ^ 2 := by
  have fix : f.act (X.anchor 0 * q) = X.anchor 0 * q := by rw [← ll_eq, h.fix]
  have e : (f.act (x*q)).d₂ (X.anchor 0 * q) = (x*q).d₂ (X.anchor 0 * q) :=
    (congrArg _ fix.symm).trans (h.iso.push.d₂ (by wt) (by wt))
  have b := h.bound hx (host_anchor X 0)
  rw [rr_eq, anchor_mul_anchor, add_zero,
    d₂_zero (by wt), e, d₂_mul_right (by wt) h.rq, d₂_zero hx] at b
  linarith only [b]

/-- Extension by an arbitrary flag on the left. -/
theorem tensor {Z : C.Ob} (hx : x.host = X) (hz : z.host = Z) :
    z * anneal f q p x = anneal (Z.id * f) q p (z*x) := by
  have eq : p.ll (Z*X) = Z.anchor 0 * p.ll X := by
    rw [ll_eq, ll_eq, ← mul_assoc, anchor_mul_anchor, add_zero]
  unfold anneal
  rwₒ [mul_assoc z, act_mul, Arr.act_id, mix_mul, mix_same,
    host_mul, hx, hz, eq, mul_add_mul, add_anchor, NFlag.shift_zero]

theorem extend {Z : C.Ob} (rz : 0 < Z.rk) :
    Anneal (Z*X) Y (Z.id * f) q p := by
  refine ⟨Ob.rk_mul Z X ▸ mul_pos rz h.rx, h.ry, h.hq, h.hp, by wt, by wt, h.opp, ?_⟩
  have eq : q.ll (Z*X) = Z.anchor 0 * q.ll X := by
    rw [ll_eq, ll_eq, ← mul_assoc, anchor_mul_anchor, add_zero]
  rwₒ [eq, act_mul, h.fix, Arr.act_id]

/-- Equivariance for commuting automorphisms. -/
theorem act (hx : x.host = X) {g : C.Arr} (hg : g :ₒ X ⟶ X) (i : g.Iso)
    (comm : (g * Y.id) ⊚ f = f ⊚ (g * Y.id)) :
    (g * Y.id).act (anneal f q p x) = anneal f q p (g.act x) := by
  have j : (g * Y.id).Iso := by wt
  have eq : (g * Y.id).act (p.ll X) = p.ll X := by
    rwₒ [ll_eq, act_mul, Arr.act_id, i.push.anchor, hg.tgt]
  unfold anneal
  rwₒ [hx, j.push.add, eq, j.push.mix, ← Arr.act_comp, comm, Arr.act_comp,
    act_mul, Arr.act_id, host_act, hg.tgt]

end Anneal
end OAI.NumberTheory.BSD.RADCOM.Sheet.NFlag
