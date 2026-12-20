module

public import OAI.NumberTheory.EllipticRank.Housing.Pin
public import OAI.NumberTheory.EllipticRank.Housing.Mass

@[expose] public section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

open OAI.NumberTheory.EllipticRank.Wind

def ballast {d : ℕ} (p : Momentum d) : Point d := fun i => p (some (.inl i))

@[simp] theorem ballast_add {d : ℕ} (p q : Momentum d) :
    ballast (p+q) = ballast p + ballast q := rfl

@[fun_prop] theorem continuous_ballast {d : ℕ} :
    Continuous (ballast (d:=d)) := by unfold ballast; fun_prop

namespace Frame

def radius (e : Env) (z : ℝ) := (1 + e.s^500) * (Real.sqrt e.d * z)

structure Good (e : Env) (R : Rect e.d) (z : ℝ) : Prop where
  z_lo : e.s^10 * e.zmin ≤ z
  z_hi : z ≤ e.M / e.s^10
  c (i) : |R.c i - z| ≤ 1 / e.s
  lo (i) : e.s^10 / e.M ≤ R.w i
  hi (i) : R.w i ≤ 1 / e.s

structure Envelope (e : Env) (p : Momentum e.d) (R : Rect e.d) (t : Tags) : Prop where
  vert : |p none| ≤ 1 / e.s
  tags (i) : |p (some (.inr i)) - t i| ≤ (1 - e.s^4) * e.eps / 2
  ball (i) : |ballast p i - R.c i| ≤ (1 - e.s^4) * R.w i / 2

/-- Localization for ACT input and output boxes (wide in tags). -/
structure Wide (e : Env) (p : Momentum e.d) (R : Rect e.d) (t : Tags)
    : Prop extends Envelope e p R t where
  height : |p none - 1| ≤ e.eps * e.s^9

/-- Localization for ACT fuel box (thin in tags). -/
structure Thin (e : Env) (p : Momentum e.d) (R : Rect e.d) (t : Tags)
    : Prop extends Envelope e p R t where
  height : |p none - e.delta| ≤ e.eps * e.s^50
  strict (i) : |p (some (.inr i)) - t i| ≤ e.eps * e.s^50

variable {e : Env} {R : Rect e.d} {z : ℝ} {p : Momentum e.d} {t : Tags}
variable (v : e.Valid)
include v

theorem Good.width (h : Good e R z) (i) : 0 < R.w i := by housing v [h.lo i]

theorem Good.center (h : Good e R z) : (R.core e.margin).Mem R.c := by
  intro i; simp only [Rect.core, sub_self, abs_zero]; housing v [h.lo i]

theorem dens (hz : 0 ≤ z) :
    Close (e.s^498) (Wind.dens (Axis e.d) (radius e z))
      (Wind.dens (Axis e.d) (Real.sqrt e.d * z)) := by
  apply dens_close v
  unfold radius
  cash only [hz,v.s_pos]

theorem radius_pos (hz : 0 < z) : 0 < radius e z := by
  unfold radius; housing v [hz]

theorem Envelope.radius_le (hp : Envelope e p R t) (h : Good e R z)
    (ht : ∀ i, |t i| ≤ 1 / e.s^3) :
    Wind.radius p ≤ radius e z := by
  have hr := radius_abs (p:=p) (z:=z) v (by housing v [h.z_lo])
    (fun i => by
      change |ballast p i - _| ≤ _
      housing v [hp.ball i,h.c i,h.hi i])
    (fun i => by housing v [hp.tags i,ht i]) (by housing v [hp.vert])
  unfold radius; cash only [hr]

theorem shift {x c w k : ℝ} (hw : 0 ≤ w)
    (hx : |x-c| ≤ (1-e.s^4)*w/2)
    (hk : |k-1| ≤ e.eps * e.s^9)
    (hc : |(k-1)*c| ≤ e.s^4*w/4) :
    |x-k*c| ≤ k*((1-e.margin)*w/2) := by
  have : 1-e.s^4/2 ≤ k*(1-e.margin) := by
    have hk' : |k-1| ≤ e.s^4/4 := hk.trans (by housing v)
    have hm : e.margin ≤ e.s^4/4 := by housing v
    cash only [hk',hm,v.margin_pos,show e.margin ≤ 1 from by housing v]
  cash only [hx,hc,this,hw]

def normal (p : Momentum e.d) (k : ℝ) : Point e.d := fun i => ballast p i / k

omit v in
theorem normal_mem {k : ℝ} (hk : 0 < k) :
    R.Mem (normal p k) ↔ ∀ i, |ballast p i - k * R.c i| ≤ k * (R.w i / 2) := by
  unfold Rect.Mem normal
  apply forall_congr'; intro i
  rw [← mul_le_mul_iff_right₀ hk, ← abs_of_pos hk, ← abs_mul,
    abs_of_pos hk, mul_sub, mul_div_cancel₀ _ hk.ne']

/-- After ballast normalization to nearby level (or travel), still in nominal core. -/
theorem Envelope.normal_core (hp : Envelope e p R t) (h : Good e R z)
    {k : ℝ} (hk : |k - 1| ≤ e.eps * e.s^9) :
    (R.core e.margin).Mem (normal p k) := by
  rw [normal_mem (by housing v [hk])]
  intro i
  exact shift (c:=R.c i) v (h.width v i).le (hp.ball i) hk (by housing v [hk,h.c i,h.z_hi,h.z_lo,h.lo i])

theorem Envelope.core (hp : Envelope e p R t) (h : Good e R z) :
    (R.core e.margin).Mem (ballast p) := by
  have he : normal p 1 = ballast p := by ext; simp [normal]
  rw [←he]; exact hp.normal_core v h (by housing v)

theorem Wide.cell (hp : Wide e p R t)
    {x : Cell e.d} (hx : GoodCell e x) (ht : x.tag = t)
    (hm : x.box.Mem (normal p (p none))) :
    p ∈ (cellSector e x).cone := by
  subst t
  have pos : 0 < p none := by housing v [hp.height]
  rw [hx.cone v]
  refine ⟨pos.le, fun i => ?_, (normal_mem pos).mp hm⟩
  apply (shift v v.eps_pos.le (hp.tags i) hp.height
    (by housing v [hp.height,hx.tag_bdd i])).trans
  cash only [pos,v.margin_pos,v.eps_pos]

omit v in
theorem Thin.pin (hp : Thin e p R t) (a : Tag) (ha : |t a| = 1) :
    |p (some (.inr a)) * t a - 1| ≤ e.eps * e.s^50 := by
  cash only [hp.strict a,ha]

theorem Thin.brick (hp : Thin e p R t)
    {b : Brick e.d} (hb : GoodBrick e b) (ht : b.shift = t)
    (hm : b.box.Mem (normal p (b.travel p))) :
    p ∈ (brickSector e b).cone := by
  subst t
  have hk : |b.travel p - 1| ≤ e.eps * e.s^50 := hp.pin b.active hb.step
  have pos : 0 < b.travel p := by housing v [hk]
  rw [hb.cone v]
  refine ⟨pos.le, ?_, fun i => ?_, (normal_mem pos).mp hm⟩
  · rw [show p none - b.travel p * e.delta = (p none - e.delta) - (b.travel p - 1)*e.delta by ring]
    housing v [hk,hp.height]
  · rw [show p (some (.inr i)) - b.travel p * b.shift i =
      (p (some (.inr i)) - b.shift i) - (b.travel p - 1)*b.shift i by ring]
    housing v [hk,hp.strict i,hb.shift_bdd i]

end Frame
end OAI.NumberTheory.EllipticRank.Housing
