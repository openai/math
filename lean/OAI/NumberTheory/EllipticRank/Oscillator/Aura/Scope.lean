module
public import OAI.NumberTheory.EllipticRank.Oscillator.Aura.Beam

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}
variable {B C : Obj.{0}}

variable {d : ℕˢ} {k l : Keys E} {X : Packet E ⟶ᵢ B} {Y : Packet E ⟶ᵢ C}

/-- Depends only on X and slip. -/
@[internal] def Scope (X : Packet E ⟶ᵢ B) (s : Draw E C) :=
  ★(Factors s (fun z => (X z.1,z.2)))

variable {D : Obj.{0}} {s : Draw E D} {K : PipeKey E}

theorem Keyed.scope (h : Keyed X K) (f : Pen) : Scope X (pen f K) := by
  standardize with h
  intro a b e
  obtain ⟨r,t⟩ := Prod.mk.inj e
  simp only [Booking.ink,h r,t]

theorem Scope.depends (h : Scope X s) (j) :
    hFactors (primary (coupons s j)) (halo X) := by
  standardize with h
  intro a b e
  obtain ⟨r,_⟩ := Prod.mk.inj e
  obtain ⟨r,t⟩ := Prod.mk.inj r
  apply h
  exact Prod.ext r (by simp only [t])

namespace Console

variable (c : Console E V)

theorem warm_center (X : Packet E ⟶ᵢ B) : c.WarmOn X c.center :=
  c.warm.mono (by standardize; exact fun _ _ e => (Prod.mk.inj e).2)

theorem warm_coupon (x : WideArrow s) (h : Scope X s) {j} (hj : j < 2^spool) :
    c.WarmOn X (c.note (coupons s j)) :=
  (c.warm_pos _ (primary_wide (coupon_wide x hj))).mono (h.depends _)

variable [Oven V]

theorem warm_sample (x : WideArrow s) (h : Scope X s) :
    c.WarmOn X (c.sample s) :=
  Quarry.warm_bake spool_full (by legal)
    (fun _ hj => (c.warm_center X).add (c.warm_coupon x h hj))

theorem warm_leaf (t : Tuneful K) (h : Keyed X K) : c.WarmOn X (c.leaf K) :=
  c.warm_sample ((default_pen t).mono normal_wide) (h.scope _)

theorem warm_word (w : Works d k) (h : Hears d k X) : c.WarmOn X (c.word d k) :=
  Quarry.warm_bake w.full (by legal) (fun j hj => c.warm_leaf (w.ok j hj) (h j hj))
