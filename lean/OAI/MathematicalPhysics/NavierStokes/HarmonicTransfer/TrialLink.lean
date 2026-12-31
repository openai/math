module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CoreActive
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.InnerPressureAndFaces
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DomainExtensionAndAgreement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayoutElasticDrive
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.RelativeGratingBoundsInCoreBank
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PopulationEstimates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.FastRig
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Packets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VertMacro
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert

/-!
# Active bundles at a trial state

Using the Ride solver, we solve the active particles directly
and compare two solutions under certain agreement hypotheses.
This is the construction for `ActiveLaw`.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Density budget for the injection

Here we compare the injected population to a nominal population
at each speed. Using `HarmonicTransfer.RelativeGratingBoundsInCoreBank`, we derive a sufficient condition on the candidate
budget; we will apply this twice with the same particle solution.
-/

namespace HarmonicTransfer.ElasticDrive

open Analysis.AsymptoticField Set Packet Ride
open scoped FastPack

variable [Scale]

section

variable [KPop] [DPop] [BankPopBounds]

theorem n0_nMax (b q) : ‖n0 b q‖ ≤ ‖nMax b q‖ := by
  cases b with
  | core => rw [BankPopBounds.norm_nMax_core]; exact le_max_left _ _
  | spin => exact le_rfl

variable [KPopBounds]

theorem nMax_majorant (b q) : ‖nMax b q‖ ≤ majorant b q := by
  by_cases h : nMax b q = 0
  · rw [h, norm_zero]; exact majorant_nonneg ..
  unfold majorant
  split
  · exact ((BankPopBounds.is_nMax b).norm_le q).trans (by tfast)
  rename_i h1
  have hn : ¬ ‖q - 1‖ ≤ ‖D ^ 2 / K‖ := by
    rwa [norm_div, norm_pow]
  cases b with
  | spin => exact (hn ((KPopBounds.properties .spin).short q h)).elim
  | core =>
    obtain ⟨hq, hc⟩ := ((BankPopBounds.is_nMax .core).short h).resolve_left hn
    rw [ite_eq_left ⟨hq.trans (by tfast), rfl⟩]
    exact hc.trans (by tfast)

theorem n0_majorant (b q) : ‖n0 b q‖ ≤ majorant b q :=
  (n0_nMax b q).trans (nMax_majorant ..)

end

/-!
## Putting the bundle in motion

For the direct Engine (Paper II A8), or a suitable prescribed
geometry and pressure, the active bundle data are admissible for
the particle solver. Also with the stronger density budget for narrow
programmed solutions.
-/

theorem State.Trial.equipped [Elastic] [Vacuum] [ElasticLaw] [BoreLaw]
    {μ w} {s : State} (h : s.Trial μ w) (b : Bank) :
    (s.drive b).Equipped μ w :=
  let f := h.bore.face b
  ⟨h.input.gr, h.input.gr_real, f.dY.good, f.p.good, f.area, f.press⟩

namespace EquippedProof

/-! Background fields: transfer ordinary estimates to startup bounds,
since they have only the zero label. -/

theorem sole {f : Qpkt} (hf : Sole f) {A : Cost} (ha : 0 ≤ A) {R}
    (h : ∀ x ∈ qSlab.dom, x ∈ R → ‖f 0 x‖ ≤ A.lo) :
    WOver f pWeight R A := by
  intro x hx hr
  rw [hf.single]
  exact WAt.single (by rw [Wt.zero_label, one_mul, Cost.eval_zero_label]; exact h x hx hr) ha

/-! ## Preparing a level flight

A drive with three inputs: a rest sheet obtained by taking a vertical
view of a bank's rest sheet; area-pressure deviations; and mass of
a free population.

We can use a single readiness result also in the Release, assembling
passive comparison solutions with the same sharp pressure budgets. -/

section
variable [Challenge] [KPop] [DPop] [Base] [BaseLaw]

private theorem old {b} {u : Ypk → Ypk} (hu : Vert u) (h1 : u 1 = 1) (a p m) :
    OldBounds (plane (u (Base.Yref b)) a p m) := by
  let v := fun f => liftQ (u f)
  have hv : Vert v := vert_liftQ.comp hu
  have lift {f : Ypk} (hf : Packet.Base f) {C : Cost} (hc : 0 ≤ C)
      (h : ‖f‖ ≤ C.lo) : WOver (v f) pWeight univ C :=
    sole (hv.sole hf.sole) hc fun _ _ _ =>
      (norm_at_le ..).trans ((hv.norm f).trans h)
  have hb := BaseLaw.Yref_base b
  refine {
    toFree := plane_free ..
    Y := ?_
    Y_t := by
      change dt (v _) = 0
      rw [← hv.dt, BaseLaw.Yref_dt, hv.map_zero]
    Y_z := ?_
    Y_a := (hv.sole hb.sole).da_eq
    Y_q := dq_liftQ _ }
  · change WOver (2 * v _ - 1) _ _ _
    have eq : v (2 * Base.Yref b - 1) = 2 * v (Base.Yref b) - 1 := by
      have e : v 1 = 1 := (congrArg _ h1).trans liftQ_one
      rw [eq_sub_iff_add_eq, ← e, ← hv.map_add] -- e rewrites outer 1
      rw [sub_add_cancel, two_mul, two_mul, hv.map_add]
    rw [← eq]
    refine lift ((Base.two.mul hb).sub .one)
      ⟨Real.exp_nonneg _, Real.exp_nonneg _, Real.exp_nonneg _⟩
      ((BaseLaw.Yref_close b).trans ?_)
    change _ ≤ Real.exp (-0.3)
    tfast
  · change Tiny (dz (v _))
    rw [← hv.dz]
    exact lift hb.dz (Cost.const_nonneg (Real.exp_nonneg _))
      ((BaseLaw.Yref_dz b).trans (by change _ ≤ tiny; tfast))

theorem preflight {μ w y a p m M}
    (hy : ∃ (b : Bank) (u : Ypk → Ypk), Vert u ∧ u 1 = 1 ∧ y = u (Base.Yref b))
    (ha : Packet.Good w a) (hp : Packet.Good w p)
    (ar : AreaBounds (liftQ a)) (pr : PressBounds μ (liftQ p))
    (cm : CompactSym w m) (rm : IsReal m)
    (hb : Budget M (plane y a p m)) :
    Ready μ w M (plane y a p m) ∧ (plane y a p m).All IsReal := by
  obtain ⟨b, u, hu, h1, rfl⟩ := hy
  have h := hu.base (BaseLaw.Yref_base b)
  have a' := vert_liftQ.good ha
  have p' := vert_liftQ.good hp
  have hz : IsReal 0 := star_zero _
  have hc := hp.macro.compactLift
  refine ⟨?_, hz, hz, rm, (vert_liftQ.base h).real, hz, a'.real,
    p'.gz.neg.real, p'.da.neg.real, hz⟩
  exact {
    sym := ⟨CompactSym.zero, CompactSym.zero, cm,
      (h.macro _).compactLift, CompactSym.zero, ha.macro.compactLift,
      hc.gz.neg, hc.da.neg, CompactSym.zero⟩
    area := ar
    pressure := ⟨_, hc, dq_liftQ _, pr, rfl, rfl⟩
    dY_q := dq_liftQ _
    old := old hu h1 ..
    budget := hb
    dY_silent := a'.silent
    fz_silent := p'.silent.gz.neg
    fa_silent := p'.silent.da.neg }

end

abbrev beyond : Set 𝓡 := {z | ‖emissionTimescale‖ < ‖z‖}

theorem stable_beyond : ZStable beyond := by
  intro z hz u hu
  have h : ‖u‖ < ‖z‖ := hu.trans_lt ((show 1 ≤ ‖emissionTimescale‖ by tfast).trans_lt hz)
  exact lt_of_lt_of_eq hz (um_add_eq_left h).symm

theorem forces {p : Ypk} (hp : Agree (Column beyond) p 0) :
    Short (-gz (liftQ p)) ∧ Short (-da (liftQ p)) :=
  have h := hp.liftQ.trans (.of_eq liftQ.map_zero)
  ⟨(h.gz stable_beyond.column).neg.trans (.of_eq (by rw [ContinuousLinearMap.map_zero, neg_zero])),
    h.da.neg.trans (.of_eq (by rw [ContinuousLinearMap.map_zero, neg_zero]))⟩

/-! ## Active inputs -/

variable [Challenge] [KPop] [DPop] [Base] [GratingSpectrum] [BaseLaw]
variable [GrateGood] {μ : Bool} {w : Width} {d : Drive}

omit [GrateGood] in
private theorem budget (d : Drive)
    (M : Bank → 𝓡 → ℝ)
    (hl : ∀ b q, ‖n0 b q‖ ≤ M b q)
    (hu : ∀ b q, M b q ≤ 1)
    {p} (hp : IsBankPop p) (hm : ∀ q, ‖p q‖ ≤ M .core q)
    (hi : ∀ x ∈ qSlab.dom,
      WAt (GratingSpectrum.feed d.gr) (pWeight x) x (‖p x.2‖ • GratingSpectrum.rel))
    (b : Bank) :
    Budget (M b) (d.kit b) := by
  have hn (q) : 0 ≤ M b q := (norm_nonneg _).trans (hl b q)
  refine ⟨hn, hu b, fun z q => ?_⟩
  let C := M b q • Cost.kr (‖eps‖ * ‖D‖^120) 1
  change WOver (Base.m b + d.injection b) _ _ C
  have ha : 0 ≤ C := Cost.smul_nonneg (hn q)
    ⟨zero_le_one, zero_le_one, mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)⟩
  apply WOver.add_same
  · apply sole (BaseLaw.m_base b).toBase.sole ha
    intro x hx hr
    refine (BaseLaw.m_cost b z q x hx hr 0).trans ?_
    rw [Cost.eval_zero_label]
    exact (hl b q).trans (le_of_eq (mul_one _).symm)
  · cases b
    · intro x hx hr
      have eq : ‖p x.2‖ = ‖p q‖ :=
        hp.norm_eq ((mul_lt_mul_of_pos_right hr.2 (by tfast)).trans_le (by tfast))
      exact (hi x hx).mono (by rw [eq]; cost_le [hm q, norm_nonneg (p q), hn q])
    · exact WOver.zero.mono ha

variable [DPopBounds] [BankPopBounds] [KPopBounds]
variable [Solver] [SolverLaw]

private theorem valid (a : Direct μ w) (h : d.Equipped μ w) (b : Bank) :
    (d.tick μ w b).OK := by
  have inj := (GrateGood.compile h.gr.toGrateShape).inject
  have m := budget d majorant n0_majorant majorant_le_one
    (BankPopBounds.is_nMax .core) (nMax_majorant .core)
    (inj.pedestal_size_max h.gr) b
  have i : CompactSym w (d.injection b) ∧ IsReal (d.injection b) := by
    cases b
    · exact ⟨inj.compact, (GrateGood.feed_star d.gr).symm.trans (congrArg _ h.gr_real)⟩
    · exact ⟨CompactSym.zero, star_zero _⟩
  obtain ⟨r, real⟩ := preflight ⟨b, _, .id, rfl, rfl⟩ h.dY h.p h.area h.press
    ((BaseLaw.m_compact b).add i.1) (IsSelfAdjoint.add (BaseLaw.m_base b).real i.2) m
  exact ⟨a, SolverLaw.good a r, h.gr, i.2, real, SolverLaw.real a r real, BaseLaw.m_free b⟩

variable [Capacity] [KBands] [Vacuum] [Elastic] [ActiveLaw]

/-- Beyond the uniform band budget, a relative population budget
for narrow programmed solutions. -/
theorem relative {s : State} (h : s.Trial μ .narrow)
    (hp : Programmed .narrow s.gr) (b : Bank) :
    Ride.Good μ .narrow (fun q => ‖n0 b q‖) (s.kit b) (s.run μ b) := by
  apply SolverLaw.good h.direct
  refine { (ActiveLaw.good h b).ready with budget := ?_ }
  exact budget (s.drive b) (fun k q => ‖n0 k q‖) (fun _ _ => le_rfl)
    (fun k q => (n0_majorant k q).trans (majorant_le_one ..))
    (BankPopBounds.is_n0 .core) (fun _ => le_rfl)
    ((GrateGood.compile h.input.gr.toGrateShape).inject.pedestal_size_narrow h.input.gr hp) b

end EquippedProof
end HarmonicTransfer.ElasticDrive

/-!
## Comparing active bundles of two trials

A feature of the direct Engine solve (Paper II A8, A10) is agreement
through the front when comparing a masked to an unmasked solution.
Similarly, varying the high grating should not affect the moment fields
in the region upstream of the core (`precore`). Both will be proved by
comparing iterations.

Here we show the particle-level comparison given two trials with
appropriate agreement of their states. It is important in the upstream
comparison that the input driving the motion has no high labels there.
The density input can still have the differing high gratings, so the
output particle density can also differ there at high labels.
-/

namespace HarmonicTransfer

open Analysis.AsymptoticField Packet Ride
open scoped FastPack

section

variable [Scale]

namespace Packet

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
    [NormedSpace 𝓡 X] [Frame X] {a : Tile X} {Z : Set 𝓡}

theorem Macro.no_k_on {f : Packet a} {w} (hf : Macro w f)
    (h : ∀ z ∈ Z, ‖B‖ / ‖K‖ < ‖z‖) :
    Agree (Column Z) (Packet.kp f) 0 := by
  intro i x hx hz
  rw [kp_apply]
  split
  · rename_i hi
    exact hf.core.short hi hx (h _ hz)
  · rfl

theorem Macro.no_k {f : Packet a} {w} (hf : Macro w f) :
    Agree (Column precore) (Packet.kp f) 0 :=
  hf.no_k_on (fun _ hz => hz.1)

end Packet

namespace ElasticDrive

variable [Base] [GratingSpectrum]

namespace Drive

variable {d d' : Drive}

/-- Agreement of input particle data on the front. -/
theorem rel_front (hg : d.gr = d'.gr)
    (hy : Agree (Column front) d.dY d'.dY)
    (hp : Agree (Column front) d.p d'.p) (b : Bank) :
    Kit.Rel AtFront AtFront (d.kit b) (d'.kit b) := by
  have hm : d.injection b = d'.injection b := by rw [injection, injection, hg]
  have hz : AtFront 0 0 := Agree.refl _ _
  exact ⟨hz, hz, (Agree.refl _ _).add (.of_eq hm),
    Agree.refl _ (liftQ (Base.Yref b)), hz,
    hy.liftQ, (hp.liftQ.gz stable_front.column).neg, hp.liftQ.da.neg, hz⟩

variable [GrateGood]

/-- The non-high part of the incoming particle density is already
determined by the plate-part grating datum. -/
theorem rest {w w'} (h : Grating w d.gr) (h' : Grating w' d'.gr)
    (hg : d.gr.part Label.isD = d'.gr.part Label.isD) (b : Bank) :
    PreRest (d.kit b).m₀ (d'.kit b).m₀ := by
  apply Agree.of_eq
  apply Pack.ext
  intro i
  rw [Pack.sub_apply, Pack.sub_apply, kp_apply, kp_apply]
  split
  · rw [sub_self, sub_self]
  rename_i hk
  have he : d.gr i = d'.gr i := by
    by_cases hd : Label.isD i
    · simpa [hd] using DFunLike.congr_fun hg i
    · exact (not_ne_iff.mp fun hi => hd ((h.toGrateShape.k_or_d hi).resolve_left hk)).trans
        (not_ne_iff.mp fun hi => hd ((h'.toGrateShape.k_or_d hi).resolve_left hk)).symm
  have hf := GrateGood.feed_zero (d.gr - d'.gr) i (sub_eq_zero.mpr he)
  rw [ContinuousLinearMap.map_sub, Pack.sub_apply, sub_eq_zero] at hf
  rw [sub_zero, sub_zero]
  cases b with
  | core => exact congrArg (Base.m .core i + ·) hf
  | spin => rfl

theorem rel_pre [Challenge] [KPop] [DPop] [BaseLaw] {μ μ' w w'}
    (h : d.Equipped μ w) (h' : d'.Equipped μ' w')
    (hg : d.gr.part Label.isD = d'.gr.part Label.isD)
    (hy : Agree (Column precore) d.dY d'.dY)
    (hp : Agree (Column precore) d.p d'.p) (b : Bank) :
    Kit.Rel Pre PreRest (d.kit b) (d'.kit b) := by
  have hy₀ := vert_liftQ.isMacro (BaseLaw.Yref_macro (w := w) b)
  have hc := vert_liftQ.isMacro h.p.macro
  have hz := Pre.zero
  exact ⟨hz, hz, rest h.gr h'.gr hg b, ⟨Agree.refl _ (liftQ (Base.Yref b)), hy₀.no_k⟩, hz,
    ⟨hy.liftQ, (vert_liftQ.isMacro h.dY.macro).no_k⟩,
    ⟨(hp.liftQ.gz stable_precore.column).neg, hc.gz.neg.no_k⟩,
    ⟨hp.liftQ.da.neg, hc.da.neg.no_k⟩, PreRest.refl 0⟩

end Drive

variable [Elastic] [Vacuum] [ElasticLaw] [BoreLaw] [ExteriorPotential.Join]
variable [GrateGood] [Challenge] [KPop] [DPop] [BaseLaw]

open EquippedProof

private theorem activeLaw [Solver] [SolverLaw]
    [DPopBounds] [BankPopBounds] [KPopBounds] : ActiveLaw where
  equipped := State.Trial.equipped
  valid := valid
  front {_ _ _ _ s s'} h h' hm hg b :=
    SolverLaw.front h.direct (valid h.direct (h.equipped b) b).good.ready
      h'.direct (valid h'.direct (h'.equipped b) b).good.ready
      (Drive.rel_front (d := s.drive b) (d' := s'.drive b) hg (hm.dY b)
        (hm.p stable_front h.bore.edge.valid h'.bore.edge.valid b) b)
  pre h h' hm hg b :=
    SolverLaw.pre h.direct (valid h.direct (h.equipped b) b).good.ready
      h'.direct (valid h'.direct (h'.equipped b) b).good.ready
      (Drive.rel_pre (h.equipped b) (h'.equipped b) hg (hm.dY b)
        (hm.p stable_precore h.bore.edge.valid h'.bore.edge.valid b) b)

end ElasticDrive
end

open ElasticDrive

theorem buildActiveLaw :
    WStep (ElasticLaw BoreLaw ExteriorPotential.Join GrateGood BaseLaw SolverLaw
      DPopBounds BankPopBounds KPopBounds)
      (: ActiveLaw) := by
  filter_upwards
  intros
  exact activeLaw

end HarmonicTransfer

/-! ## Analytic dependence -/

namespace HarmonicTransfer.ElasticDrive

open Analysis.AsymptoticField Ride
open scoped FastPack
variable [Scale]

theorem State.rig_drive [Vacuum] [ExteriorPotential.API] {S : Set State}
    (h : ∀ s ∈ S, ExteriorPotential.Valid s.iY) (b : Bank) :
    RigOn (fun s => s.drive b) S :=
  (RigOn.id (s := S)).fst.snd.snd.prodMk ((rig_dY b).prodMk (rig_p h b))

theorem Drive.rig_kit [GratingSpectrum] [Base] {s : Set Drive} (b : Bank) :
    RigOn (fun d => d.kit b) s := by
  have hd := RigOn.id (s := s)
  have hp := Asymptotic.RigOn.pmap hd.snd.snd liftQ
  have hz := RigOn.const (s := s) (0 : Qpkt)
  have hi : RigOn (fun d => d.injection b) s := by
    cases b
    · exact Asymptotic.RigOn.pmap hd.fst GratingSpectrum.feed
    · exact hz
  exact (hz.prodMk (hz.prodMk (Asymptotic.RigOn.padd (RigOn.const _) hi))).prodMk
    (((RigOn.const _).prodMk (hz.prodMk (Asymptotic.RigOn.pmap hd.snd.fst _))).prodMk
      ((Asymptotic.RigOn.pneg (Asymptotic.RigOn.pmap hp _)).prodMk
        ((Asymptotic.RigOn.pneg (Asymptotic.RigOn.pmap hp _)).prodMk hz)))

end HarmonicTransfer.ElasticDrive

end

end OAI.MathematicalPhysics.NavierStokes
