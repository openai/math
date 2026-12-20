module

public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Aisle
public import OAI.NumberTheory.EllipticRank.Ambient.Supply.Supply

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] snapshot

namespace Advert
variable {z : Playhouse} (f : Advert z)

@[internal] def entry : ℝˢ := ℙᵖ(f.entry)
@[internal] def due (t : ℝˢ) : ℝˢ := ℙᵖ(f.due t)
@[internal] def factor : ℝˢ := ℙᵖ(Sharp.discFactor (f.s.m P.n))

/-- Height budget with width allowance `t`, without rebate. -/
@[internal,trop_unfold] def fare (t : ℝˢ) :=
  t*f.s.nu + z.coeff*f.s.self + f.s.t*f.s.nu*(f.factor*(z.k.rd/2))

lemma mult : 1 ≤ f.factor ∧ f.factor ≤ 4 := by
  pstd; unfold Sharp.discFactor; split <;> norm_num

lemma exact_factor (h : z.high.Dyad f.s) : f.factor = 1 := by
  pstd with h; exact ite_eq_left h

variable {f}

lemma Fit.mild (h : f.Fit) {t} (q : StageSize.R.Mod t) :
    StageSize.R.Mod (f.fare t) := by
  trop only [q,h.regional,f.mult,z.disc,z.coefficient]

variable [z.OffBook]

lemma Fit.entry (h : f.Fit) : f.entry / z.n =ₐ[Ceiling.v] f.earn := by
  have e : f.entry = f.vsum + f.vo - z.tax f.s z.k.dg -
      2 * (z.k.dg * hexp (-z.fader)) := by
    rw [mul_left_comm (2:ℝˢ)]
    pstd; rfl
  rw [e,sub_div,sub_div,add_div]
  have a := z.tax_value f.s h.normal.1 (D := z.k.dg) (by trop)
  trop only [a,f.units,z.glitter_decay,z.nv]

lemma Fit.due (h : f.Fit) {t} (q : Ceiling.Mod t) :
    f.due t / (z.n : ℝˢ)^2 =ₐ[Ceiling.v] f.fare t := by
  let w := z.high.overhead + (z.n*t + 2*z.high.overhead + hlog (hcard z.Pod+1 : ℝˢ)
    + z.fader + 10)
  have e : f.due t = z.due f.s w (f.factor * (z.k.rd / 2)) := by
    unfold w; pstd; rfl
  rw [e]
  refine z.due_value f.s h.normal.1 (by trop only [z.disc,f.mult]) q ?_
  have a : 0 ≤ hlog (hcard z.Pod+1 : ℝˢ) ∧
      hlog (hcard z.Pod+1 : ℝˢ) ≤ hcard z.Pod + 1 := by
    constructor <;> lcash
  unfold w
  simp only [add_div,mul_div_cancel_left₀ _ z.np.ne']
  trop only [a,z.pods,z.nv,z.wax,z.upper.2.2]

end Advert

end OAI.NumberTheory.EllipticRank.Casting
