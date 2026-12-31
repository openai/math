module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Linker.Solve
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Statement
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Assembly


open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.StressInverse.Linker

open Analysis.AsymptoticField MovingDomain Set ProbeBudget Filter Topology
open scoped FastCol FastMatrix Repinning.Fast StressInverse.Fast Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
variable [Scale] [Params] {d : ProbeBudget}

/-!
## Extending commands

A magazine command on the active yard extends to `Slow`; a rough
stress with Late support extends at refund price if the P refinement
is also met.
-/

section

variable [HarmonicTransfer.FarApart]

/-- Extend with deviator projection; projection costs nothing,
and yields the very same receipt by gradient ambiguity. -/
lemma extend_slow [HarmonicTransfer.Return.Baseline] (c : d.Climate) (o : d.Office) {S}
    (hi : MovingDomain.Inside d.yard d.floor S)
    (hs : ∀ p ∈ d.yard, (S p).IsSymm)
    (hf : MovingDomain.LineExtensionBound d.magazine S d.tier.issue)
    (hd : MovingDomain.LineExtensionBound d.magazine
      (MovingDomain.dot S) (d.tier.smooth * d.tier.issue))
    (ha : d.tier = .K → ∀ i,
      MovingDomain.LineExtensionBound d.magazine (d.anchored i S) (d.tier.Z * d.tier.issue)) :
    ∃ T, d.Slow T ∧ d.stress T = d.stress (d.yard.indicator S) ∧
      RegularOn (d.yard.indicator S) d.D := by
  have b := c.extend_lineExtensionBound (hf.restrict c.journal_magazine) hi
  have r := b.reg c.ok.sheet
  have e {p} (hp : p ∈ d.yard) (u : ST) :
      dirDerivWithin univ u (deviator ∘ d.yard.indicator S) p =
        deviator (dirDerivWithin univ u S p) := by
    have h : d.yard.indicator S =ᶠ[𝓝 p] S :=
      (c.open_yard.isOpen.eventually_mem hp).mono fun _ h => indicator_of_mem h _
    rw [← MovingDomain.dirDerivWithin_congr h u]
    exact (((r.regAt (c.op.isOpen.mem_nhds (c.yard_sub hp))).cdat u).clm deviatorCLM).eqn
  refine ⟨_, ⟨Loan.deviator b, ?_, ?_, ?_, ?_, fun _ _ => trace_deviator _, ?_⟩, o.stress_dev r, r⟩
  · rw [← c.magazine_sheet]
    exact Loan.deviator (hf.congr fun _ hp => indicator_of_mem hp _)
  · rw [← c.magazine_sheet]
    exact (Loan.deviator hd).congr fun _ hp => e hp _
  · exact (hi.indicator.mono (subset_univ _)).of_imp fun _ _ z => by
      rw [Function.comp_apply, z, deviator_zero]
  · intro p _
    apply deviator_symm
    by_cases hp : p ∈ d.yard
    · rw [indicator_of_mem hp]; exact hs p hp
    · rw [indicator_of_notMem hp]; exact Matrix.isSymm_zero
  · intro hk i
    rw [← c.magazine_sheet]
    exact (Loan.deviator (ha hk i)).congr fun _ hp => e hp _

lemma extend_rough (c : d.Climate) {E}
    (hi : MovingDomain.Inside d.yard d.floor E)
    (hf : MovingDomain.LineExtensionBound d.journal E (d.tier.H * d.tier.issue / d.tier.Z)) :
    d.Rough (d.yard.indicator E) 0 d.tier.gain⁻¹ := by
  have h := c.extend_lineExtensionBound hf hi
  have hr := c.roof (hi.indicator.mono (subset_univ _))
  refine ⟨⟨?_, fun _ => rfl⟩, h.mono (by ratify d.tier []),
    hr.weaken inter_subset_left, fun _ => hr, ?_, fun hp => h.mono (by ratify hp [])⟩
  · rw [norm_zero]; trop []
  · intro _ p hp ht
    have hn : p ∉ d.yard := fun hx => c.early ht hx.1.2
    rw [indicator_of_notMem hn, zero_smul, add_zero, deviator_zero, norm_zero]
    exact mul_nonneg (div_nonneg (Real.exp_pos _).le (by positivity)) (by trop [])

end

/-!
## Shadows

Virtual extension by zero off the active suffix. Used to move receipt
identities from the active yard to the whole station. Billing extensions,
which also require Late support, are covered above.
-/

/-- A `Shadow` matches station-wide data with its active version. -/
structure Shadow (d : ProbeBudget) {E : Type} [Zero E] (f u : ST → E) : Prop where
  eq : EqOn f u d.yard
  inside : MovingDomain.Inside d.D (d.active ×ˢ univ) f

namespace Shadow

section
variable {E : Type} [Zero E] {f u v : ST → E} {p : ST}

lemma of_inside (hi : MovingDomain.Inside d.D d.floor f) : Shadow d f f :=
  ⟨eqOn_refl _ _, hi.weaken (prod_mono late_active (subset_univ _))⟩

lemma lifted : Shadow d (d.yard.indicator u) u where
  eq := fun _ hp => indicator_of_mem hp _
  inside := MovingDomain.inside_iff.mpr fun _ _ h =>
    indicator_of_notMem (fun hp => h ⟨hp.1.2, mem_univ _⟩) _

lemma congr (hf : Shadow d f u) (he : EqOn v u d.yard) : Shadow d f v :=
  ⟨hf.eq.trans he.symm, hf.inside⟩

lemma local_eq (hf : Shadow d f u) (c : d.Climate) (hp : p ∈ d.yard) :
    f =ᶠ[𝓝 p] u :=
  (c.open_yard.isOpen.eventually_mem hp).mono hf.eq

end

lemma add {E : Type} [AddZeroClass E] {f u g v : ST → E}
    (hf : Shadow d f u) (hg : Shadow d g v) : Shadow d (f + g) (u + v) :=
  ⟨fun _ hp => congrArg₂ _ (hf.eq hp) (hg.eq hp), hf.inside.add hg.inside⟩

lemma diff (c : d.Climate) : IsOpen (d.D \ (d.active ×ˢ univ)) :=
  c.op.isOpen.sdiff (d.closed_active.prod isClosed_univ)

variable {S U : Stress} {f g u v : Vec}

lemma force (h : Shadow d S U) (c : d.Climate) :
    Shadow d (-MovingDomain.sdivY d.Y S) (-MovingDomain.sdivY d.Y U) :=
  ⟨fun _ hp => congrArg Neg.neg (MovingDomain.sdivY_congr .rfl (h.local_eq c hp)),
    (h.inside.sdivY (diff c)).neg⟩

lemma curl (h : Shadow d f u) (c : d.Climate) :
    Shadow d (MovingDomain.curlY d.Y f) (MovingDomain.curlY d.Y u) :=
  ⟨fun _ hp => MovingDomain.curlY_congr .rfl (h.local_eq c hp), h.inside.curlY (diff c)⟩

lemma raw_eq (c : d.Climate) (hf : Shadow d f u) (hg : Shadow d g v)
    (he : EqOn (MovingDomain.curlY d.Y u) (MovingDomain.curlY d.Y v) d.yard) : d.raw f = d.raw g := by
  have a := hf.curl c
  have b := hg.curl c
  refine Prod.ext (indicator_congr fun p hp => ?_) rfl
  by_cases ha : p ∈ d.active ×ˢ (univ : Set AsymptoticVector3)
  · have hy := c.yard_mem hp ha.1
    exact (a.eq hy).trans ((he hy).trans (b.eq hy).symm)
  · exact (a.inside.eq_zero hp ha).trans (b.inside.eq_zero hp ha).symm

lemma credit (hs : Shadow d S U) (c : d.Climate) (hf : Shadow d f u)
    (he : EqOn (-MovingDomain.sdivY d.Y U) u d.yard) : d.stress S = d.raw f :=
  raw_eq c ((hs.force c).congr he.symm) hf (eqOn_refl _ _)

lemma credit_grad (hs : Shadow d S U) (c : d.Climate) (hf : Shadow d f u)
    (hr : RegularOn u d.yard) {π : ST → 𝓡} (hg : RegularOn π d.yard)
    (he : EqOn (-MovingDomain.sdivY d.Y U) (u + MovingDomain.gradY d.Y π) d.yard) :
    d.stress S = d.raw f := by
  refine raw_eq c ((hs.force c).congr he.symm) hf (fun _ hp => ?_)
  have hm := c.yard_move
  have ho := c.open_yard.isOpen.mem_nhds hp
  exact (MovingDomain.curlY_add (hr.regAt ho) ((hm.reg_gradY hg).regAt ho)).trans
    (by rw [hm.curl_gradY hg hp, add_zero])

end Shadow

/-! ## Redeeming a skew voucher -/
variable [HarmonicTransfer.FarApart] [HarmonicTransfer.Return.Baseline]

lemma Voucher.cash {K} (h : Voucher d K) (c : d.Climate) (bonus : d.Bonus) :
    ∃ y R, d.Money y 1 ∧ RegularOn R d.D ∧ d.ρ y = -d.stress R ∧
      Shadow d R (MovingDomain.recoilStress d.Y K) := by
  have hi := c.roof (h.inside.indicator.mono (subset_univ _))
  obtain ⟨y, R, a, b, eq, i, eq'⟩ := bonus.kickback
    ((c.extend_lineExtensionBound h.loan h.inside).mono (by ratify d.tier [])) hi h.skew
  exact ⟨y, R, a, b, eq, eq', i.weaken (fun _ hx => ⟨late_active hx.2.1, mem_univ _⟩)⟩

/-!
## Reducing a body stress

Integrate the skew stress of a patch from the active anchor; by
the recoil bonus this buys a pose modulo the slow surcharge command.
-/

/-- Buy body stress `T` modulo a raw force. -/
public theorem reduction [EpochAPI] [Moments.CompactAPI] [NearlyInternal.ColKernelTheory]
    (h : d.World) (o : d.Office) (bonus : d.Bonus)
    {T} (body : d.Body T 1) :
    ∃ f y S, d.Raw f (d.tier.rate 25) ∧ d.Money y 1 ∧ d.Slow S ∧
      d.stress T + d.stress S = d.raw f + d.ρ y := by
  have c := h.toClimate
  by_cases hn : d.tier ≠ .P
  · refine ⟨0, 0, 0, o.raw.mono o.raw.zero (by ratify d.tier []),
      o.pose.mono o.pose.zero zero_le_one, d.slow_zero, ?_⟩
    rw [o.stress_congr (body.zero hn), o.stress_zero, o.raw_zero, o.ρ_zero]
  have hp := not_ne_iff.mp hn
  obtain ⟨J, f, a⟩ := patch h hp (c.magazine_sheet.symm ▸ body.tall hp)
    (body.inside.mono c.yard_sub)
  -- Bank the skew patch stress and redeem via the bonus.
  let K := d.bank J
  obtain ⟨bill, dot⟩ := c.bank_post c.magazine_epoch a.loan
  have v : Voucher d K := ⟨(bill.loan.restrict c.journal_magazine).mono (by ratify d.tier []),
    c.bank_inside a.inside, bank_skew c a.loan.ni a.skew⟩
  obtain ⟨y, R, money, rR, credit, sR⟩ := v.cash c bonus
  -- Pay slow for the surcharge.
  let Q := d.yard.indicator (surcharge d K)
  have q := post_surcharge c (.magazine hp) bill
  obtain ⟨S, slow, cmd, rQ⟩ := extend_slow c o (surcharge_inside v.inside)
    (fun p h => surcharge_symm (v.skew p h))
    (q.loan.mono (by ratify hp [])) (q.one_dot.mono (by ratify hp []))
    (by rw [hp]; simp)
  refine ⟨_, y, S, c.raw_late
    (c.extend_lineExtensionBound (a.loanF.restrict c.journal_magazine) a.insideF)
    (c.roof (a.insideF.indicator.mono (subset_univ _))), money, slow, ?_⟩
  -- Combined recoil and surcharge recover J on the yard.
  have shadow : Shadow d (R + Q) J := by
    apply (sR.add .lifted).congr
    rw [recoil_eq, sub_add_cancel]
    exact dot.symm
  obtain ⟨π, rπ, e⟩ := a.eq
  have e' := ((Shadow.of_inside body.inside).add shadow).credit_grad c .lifted
    (a.loanF.reg c.magazine_ok.sheet) rπ e
  have r : RegularOn (R + Q) d.D := rR.add rQ
  rw [cmd, credit, ← e', o.stress_add (body.loan.reg c.ok.sheet) r,
    o.stress_add rR rQ]
  rw [add_comm (d.stress R), ← add_assoc, add_neg_cancel_right]

/-!
## Delivering the late stress

Balance the force to get a prize stress, trading the skew stress
used to balance for a pose. The vertical filter now gives the final
command, with an affordable rough refund.
-/

lemma Prize.smooth (c : d.Climate) (o : d.Office) {g U} (p : Prize d g U)
    (rU : RegularOn (d.yard.indicator U) d.D) :
    ∃ S E, d.Slow S ∧ d.Rough E 0 d.tier.gain⁻¹ ∧
      d.stress S - d.stress E = d.stress (d.yard.indicator U) := by
  have e : d.floorplan = d.yard := c.floor_eq
  obtain ⟨T, h⟩ := Climate.filter_stress (D := d.tier.smooth * d.tier.issue) c
    (c.journal_sheet ▸ p.post.loan)
    (c.journal_sheet ▸ p.post.dot.mono (by ratify d.tier []))
    (e.symm ▸ p.inside) (e.symm ▸ p.symm)
    (c.journal_sheet ▸ p.anchor)
  have i : MovingDomain.Inside d.yard d.floor T := e ▸ h.inside
  obtain ⟨S, slow, cmd, rT⟩ := extend_slow c o i (e ▸ h.symm)
    (c.magazine_sheet.symm ▸ h.paid) (c.magazine_sheet.symm ▸ h.dot)
    (fun _ j => c.magazine_sheet.symm ▸ h.anchor j)
  refine ⟨S, _, slow, extend_rough c (E := T - U)
    (i.sub p.inside) (c.journal_sheet.symm ▸ h.error), ?_⟩
  rw [cmd, indicator_sub', o.stress_sub rT rU, sub_sub_cancel]

/-- Buy late raw force using a slow stress, modulo rough refund. -/
public theorem delivery [Moments.CompactAPI] [NearlyInternal.ColKernelTheory]
    (h : d.World) (o : d.Office) (bonus : d.Bonus)
    {core Γ Γ' q w b j} (station : d.Station core Γ Γ' q w b j)
    {f} (stamp : d.Stamp core f)
    {m} (late : ∀ p ∈ d.D, p.1 ∉ d.active → m p = 0)
    (letter : d.Letter core m d.tier.closing)
    (mean : ∀ t ∈ d.days, d.total m t = 0) :
    ∃ y S E, d.Money y 1 ∧ d.Slow S ∧ d.Rough E 0 d.tier.gain⁻¹ ∧
      d.raw m + d.ρ y = d.stress S - d.stress E := by
  have c := h.toClimate
  obtain ⟨K, g, a⟩ := balance h station.core_subset station.closed stamp letter mean
  obtain ⟨U, p⟩ := prize h station a
  obtain ⟨y, R, money, rR, credit, sR⟩ := a.voucher.cash c bonus
  have rU := (c.extend_lineExtensionBound p.post.loan p.inside).reg c.ok.sheet
  obtain ⟨S, E, slow, rough, refund⟩ := p.smooth c o rU
  refine ⟨y, S, E, money, slow, rough, ?_⟩
  rw [refund, credit, ← sub_eq_add_neg, sub_eq_iff_eq_add, ← o.stress_add rU rR]
  -- Force of combined stress agrees with m on the yard by construction.
  have m' : Shadow d m m := ⟨eqOn_refl _ _, MovingDomain.inside_iff.mpr fun _ hp hn =>
    late _ hp fun h => hn ⟨h, mem_univ _⟩⟩
  symm
  apply (Shadow.lifted.add sR).credit c m'
  intro x hx
  have r := (rR.mono c.yard_sub).congr sR.eq.symm
  change -MovingDomain.sdivY _ (fun _ => _ + _) _ = _
  rw [MovingDomain.sdivY_add (p.post.germ hx) (r.regAt (c.open_yard.isOpen.mem_nhds hx)), neg_add]
  change (-MovingDomain.sdivY d.Y U) x + _ = _
  rw [p.eq hx, a.eq hx, Pi.add_apply, add_neg_cancel_right]

end PressureFeedback.StressInverse.Linker

end

end OAI.MathematicalPhysics.NavierStokes
