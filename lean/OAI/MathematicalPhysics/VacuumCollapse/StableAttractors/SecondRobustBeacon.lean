module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondRobustHarbor
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvLip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondFlightAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SecondPinnedChanges
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.TrainAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCK
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdWedgeCKExt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Wrap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric

/-!
# The packet model from the resolved fields

[V] L3. We make here the analytic checks needed uniformly in each
tube packet. Geometric checks, including cost of the optical chart,
are made separately (Sextant and Flotilla).

* Use the resolved wave directly where possible. We may extend
  slow and phase (to set up a packet crossing the domain boundary),
  requiring jet agreement in the actual region of interest. Thus
  `Echoes`.
* `helm`: adjustment of WP used in the phase-shift parametrix.
  We need our ambient WP to remain within a strong tolerance even
  over extensions.
* `Channel`: geometry criterion at a point. Get estimates, in
  particular for the circle defect. `packet_ready` collects checks
  on a proposed packet, to get the model and compatibility with
  ambient WP.
* `line_light`: extending, for packets near a fixed point. Given
  Channel, set up extended fields and ambient WP meeting the checks.
  (Packets near the cusp stay in the domain.)
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Dominance EvRW Source.Config

open scoped Accelerate
open Filter Topology Set Wave ER Aug

namespace Robust
open Train Focus

def bundle (t : Tube) (s : TenF) (φ : ScalF) (f : Image) : Packet :=
  ⟨t, s, φ, f.V⟩

/-- If extending packets off the domain; this is the agreement condition
at a point of the domain. -/
structure Echoes (s : TenF) (φ : ScalF) (f : Image) (x : X 4) : Prop where
  slow : JEq x 3 s f.slow
  phase : JEq x 3 φ f.Φ

namespace Echoes
variable {s : TenF} {φ : ScalF} {f : Image} {x : X 4} (h : Echoes s φ f x)
include h

theorem grad : grad4 φ x = grad4 f.Φ x :=
  funext fun i => h.phase.jets [i] (by simp)

variable (t : Tube) {k : ℝ} (hv : ∀ θ : ℝ, CAt 3 f.V (x, θ))

theorem eik : (bundle t s φ f).eik x = f.eik x := by
  change (Mat.inv (unpack (s x))).bil (grad4 φ x) (grad4 φ x) = _
  rw [h.grad, h.slow.value, Image.eik, invTen_unpack]

include hv
theorem wave (k δ : ℝ) :
    JEq x 3 ((bundle t s φ f).wave k δ) (f.wave k δ) := by
  have hm := (JEq.refl contDiffAt_id).prodMk
    (h.phase.post (p := fun z => k * z + δ) (by unfold CAt; fun_prop))
  exact (h.slow.prodMk (hm.post (hv _))).post
    (p := fun z => z.1 + k⁻¹ • z.2) (by unfold CAt; fun_prop)

theorem defect (l : Frozen)
    (hd : DifferentiableAt ℝ (f.defect k l) (x, k * f.Φ x)) :
    deriv (fun δ => l.F ((bundle t s φ f).wave k δ) x) 0 =
      pd (Sum.inr ()) (f.defect k l) (x, k * f.Φ x) := by
  let r := l.F (f.wave k 0) x
  have e : (fun δ => l.F ((bundle t s φ f).wave k δ) x) =
      (fun δ => f.defect k l (x, k * f.Φ x + δ) + r) := by
    funext δ
    rw [Image.defect]
    simp only [r, add_sub_cancel_left, sub_add_cancel]
    have hq := h.wave t hv k δ
    exact Frozen.F_eq_of_input (Frozen.input_eq_of_jets
      (fun w hw => hq.jets w (hw.trans (by decide))) rfl)
  rw [e, deriv_add_const, pd_inr _ hd, pd_real,
    deriv_comp_const_add (fun t => f.defect k l (x, t)), add_zero]

end Echoes

/-! ### Adjusting the symbol -/

def square (ξ : X 4) : ℝ := ∑ i : Fin 3, ξ i.succ ^ 2

theorem square_ge (ξ : X 4) (i : Fin 3) : ξ i.succ ^ 2 ≤ square ξ :=
  Finset.single_le_sum (fun j : Fin 3 => fun _ => sq_nonneg (ξ j.succ)) (Finset.mem_univ i)

def helm (p : Ten ℝ × X 4) : WP := adjusted (wp p.1) p.2

theorem helm_reg {g : Ten ℝ} {ξ : X 4}
    (ht : Temporal (unpack g)) (hne : square ξ ≠ 0) :
    CAt ⊤ helm (g, ξ) := by
  have h : CAt ⊤ (fun p => wp p.1) (g, ξ) := (wp_cAt ht).chain contDiffAt_fst
  have hq : CAt ⊤ (fun p => (wp p.1).ell.bil p.2 p.2 / square p.2) (g, ξ) :=
    (((WP.cAt_ell _).chain h).bil contDiffAt_snd contDiffAt_snd).div
      (by unfold square; fun_prop) hne
  exact (CAt.pi_iff.mpr fun i => CAt.pi_iff.mpr fun j =>
    (CAt.pi_iff.mp (CAt.pi_iff.mp h.fst i) j).add (by
      by_cases e : i = j <;> simp only [e, ↓reduceIte]
      · exact hq
      · exact contDiffAt_const)).prodMk h.snd

theorem helm_symm {g : Ten ℝ} (ht : Temporal (unpack g)) (ξ : X 4) :
    ∀ i j, (helm (g, ξ)).c i j = (helm (g, ξ)).c j i := by
  intro i j
  exact congrArg₂ (· + ·) ((wp_good ht).1 _ _) (by simp only [eq_comm])

theorem helm_formula {g : Ten ℝ} (ht : Temporal (unpack g)) (ξ : X 4) :
    helm (g, ξ) - wp g =
      (normalizer g * ((Mat.inv (unpack g)).bil ξ ξ) / square ξ) •
        ((fun i j => if i = j then 1 else 0), 0) := by
  have he : (wp g).ell.bil ξ ξ =
      normalizer g * ((Mat.inv (unpack g)).bil ξ ξ) := by
    rw [wp, ht.ell_wpOf, Mat.smul_bil, normalizer, invTen_unpack]
    rfl
  rw [← he]
  ext <;> simp [helm, adjusted, square, WP.c, WP.d]

/-- The adjusted slow symbol stays within the desired tolerance
of the actual one. Use eikonal accuracy to pay for adjustment. -/
private theorem Fleet.helm_price {K : Scale} {s g : ℋ (Ten ℝ)} {ξ : ℋ (X 4)}
    (hg : Fleet g) (hs : K.Bd (-1.2) (s - g))
    (hq : K.Lo 0 (square ξ)) (he : K.Bd (-2) ((Mat.inv (unpack s)).bil ξ ξ)) :
    K.Bd (-1.2) (helm (s, ξ) - wp g) := by
  obtain ⟨v, hc, ht⟩ := hg
  have hc' : Cv s v := Pw.cv (K := K) (by dominance only [hs]) hc
  have hb := hs.post_cv ((wp_cAt ht).lower le_top) hc' hc
  suffices ha : K.Bd (-1.2) (helm (s, ξ) - wp s) by simpa using ha.add hb
  have hn := Fleet.safe (K := K) ⟨_, hc', ht⟩ (show 0 < 0.1 by norm_num)
  evrw [hn.mono (fun h => helm_formula h.temporal ξ)]
  dominance only [hn.mono Train.Safe.normer, he, hq]

/-! ### Channel test (geometric conditions supplied later) -/

/-- A criterion for using the wave model: optic region in the beam
tube, and not too deep into the cusp. -/
structure Channel {c : Source.Config} (j : Job c) (K : Scale) (β : ℝ)
    (x : ℋ (X 4)) (ψ : ℋ ScalF) : Prop where
  optic : j.Optic x
  depth : K.Lo (-β) (j.ρ x)
  beam : ∃ (i : j.Id) (n : ℋ ℤ),
    Ev (ψ = (j.beam i).phase ∘ j.echo (-n)) ∧
    Ev (j.echo (-n) x ∈ (j.beam i).tube j.G j.w)

/-- Packet conditions on slow, phase and ambient WP; required on
the whole optical box image. -/
structure Calibrated (k H : ℝ) (b s : TenF) (ψ φ : ScalF) (q : LinearEq IdS) (x : X 4) : Prop where
  slow : Jets 5 (s - b) x (size k)
  phase : Jets 5 (φ - ψ) x (size k)
  opt : ‖helm (s x, grad4 φ x) - q.wp x‖ ≤ H / k

/-- Conditions required on that image within the window closure. -/
structure Hits (k H : ℝ) (P : Packet) (g : TenF) (s : Frozen) (x : X 4) : Prop where
  small : ∀ θ, Jets 3 P.V (x, θ) (size k)
  sides : ¬ P.margin x H⁻¹ → ∀ θ, P.V (x, θ) = 0
  eik : |P.eik x| ≤ k⁻¹
  exact : ∀ w : List (Fin 4), w.length ≤ 2 → pds w g x = pds w (P.wave k 0) x
  resid : ‖s.linF g (P.B k) x‖ ≤ size k

end Robust

namespace Focus.Presented

open Robust
variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue}
  {K : Scale} {p : ℋ (Play c)} {f : ℋ Image}
local notation "k" => K.val

variable (h : Presented v K p)
include h

open Robust.Train

variable {τ β : ℝ} (hp : Pace j τ β) (hf : Resolves j K p f)
  {x : ℋ (X 4)} {ψ : ℋ ScalF}

section
variable (hc : Robust.Channel j K β x ψ)
include hf hc

omit [c.Ready] hf h in
theorem chan_at : Ev (x ∈ j.D.wedge) := hc.optic.1.1.mono fun hx => hx.1

omit [c.Ready] hf in
theorem chan_spatial : ∃ i : Fin 3, K.Lo 0 (pd i.succ ψ x) := by
  obtain ⟨_, n, he, hn⟩ := hc.beam
  obtain ⟨i, hi⟩ := h.guard.phase_spatial h.deck hc.optic hn
  refine ⟨i, ?_⟩
  evrw [he]
  obtain ⟨h₀, h₁, _⟩ := h.rho_cost hc.optic.1
  dominance! only [hi, h₀, h₁]

omit [c.Ready] in
theorem chan_source : Ev (CAt 7 f.Φ x) :=
  (h.phase_sym hf hc.optic).uc _ le_top

theorem chan_slow :
    K.g.Sym 7 (f.slow - j.base.pull) x 1 (k ^ (-0.2 : ℝ)) :=
  ((h.slow hf hc.optic.1).lower (by budget c [])).mono
    (by dominance only [drift_mag K j])

theorem chan_echo : Ev (Echoes f.slow f.Φ f x) := by
  evt [h.chan_source hf hc, (h.chan_slow hf hc).uc 3 (by norm_num), chan_at hc] with hg hs hx
  exact ⟨.refl (by simpa using! hs.add ((h.base_pull_reg hx).lower
    (by budget c []))), .refl (hg.lower (by norm_num))⟩

include hp

omit [c.Ready] in
theorem chan_phase : K.g.Sym 7 (f.Φ - ψ) x 1 (k ^ (-0.2 : ℝ)) := by
  obtain ⟨hr, hu, hb⟩ := h.rho_cost hc.optic.1
  obtain ⟨i, n, he, hn⟩ := hc.beam
  evrw [he]
  refine ((hf.phase x hc.optic i n hn).cost hb).decost (n := 7) le_top fun m hm => ?_
  dominance only [hr, hu, hm, hc.depth, hp.minor, drift_mag K j]

omit [c.Ready] in
theorem chan_den : K.Lo 0 (square (grad4 f.Φ x)) := by
  have hg := h.chan_phase hp hf hc
  obtain ⟨i, hi⟩ := h.chan_spatial hc
  have he : K.Bd (-0.2) (pd i.succ f.Φ x - pd i.succ ψ x) := by
    refine (hg.along_bd [i.succ] (by norm_num)).congr ?_
    evt [h.chan_source hf hc, hg.uc 1 (by norm_num)] with hf hg
    have hf := hf.diff (by norm_num)
    exact pd_sub _ hf (by simpa using! hf.sub (hg.diff le_rfl))
  have hb : Ev (pd i.succ f.Φ x ^ 2 ≤ square (grad4 f.Φ x)) := Ev.all (square_ge (grad4 f.Φ x) i)
  dominance only [hb, he, hi]

omit [c.Ready] in
theorem chan_eik : K.Bd (-2) (f.eik x) := by
  obtain ⟨hr, _, _⟩ := h.rho_cost hc.optic.1
  dominance only [hr, (hf.eik _ hc.optic (-3)).val, hc.depth, hp.minor]

omit hp in
theorem chan_defect :
    Ev (DifferentiableAt ℝ (f.defect k p.ice) (x, k * f.Φ x)) ∧
    Ev (‖k • pd (Sum.inr ()) (f.defect k p.ice) (x, k * f.Φ x)‖ ≤ size k) := by
  have hd := hf.residual x hc.optic (k * f.Φ x) (-3)
  refine ⟨(hd.uc 1 le_top).mono (fun h => h.diff le_rfl), ?_⟩
  have hg := (hd.pd (Sum.inr ()) (l := ⊤) le_top).val
  obtain ⟨hr, hu, _⟩ := h.rho_cost hc.optic.1
  simp only [Job.fees, Sum.elim_inr, Pi.one_apply, mul_one] at hg
  unfold size
  dominance! only [hr, hu, hg, h.deep]

omit hp [c.Ready] in
theorem chan_v (θ : ℋ ℝ) :
    K.g.Sym 3 f.V (x, θ) 1 (k ^ (-0.2 : ℝ) * j.ρ x ^ (j.m - 10)) := by
  obtain ⟨hr, hu, hb⟩ := h.rho_cost hc.optic.1
  have hv := (hf.fast x θ hc.optic.1).cost (c' := fun _ => (j.ρ x)⁻¹) (by
    rintro (i | ⟨⟩)
    · exact hb i
    · change K.g.Dom (1 : ℋ ℝ) _
      dominance only [hr, hu])
  refine hv.decost (n := 3) le_top fun m hm => ?_
  unfold a
  dominance only [hm, hr, hu, show 1 ≤ j.order from by have := h.order; omega]

omit hp in
theorem chan_halo : K.Bd (-1.2) (f.slow x - p.pull x) := by
  have hg := (h.chan_v hf hc (k * f.Φ x + 0)).val
  obtain ⟨hr, hu, _⟩ := h.rho_cost hc.optic.1
  evrw [hf.eval.mono (fun he => congrFun he.symm x)]
  simp only [Image.wave, sub_add_eq_sub_sub, sub_self, zero_sub]
  dominance only [hr, hu, hg, h.deep]

theorem chan_helm : K.Bd (-1.2) (helm (f.slow x, grad4 f.Φ x) - wp (p.pull x)) := by
  have he := h.chan_eik hp hf hc
  simp only [Image.eik, invTen_unpack] at he
  exact (h.fleet (chan_at hc)).helm_price (h.chan_halo hf hc) (h.chan_den hp hf hc) he

omit hp in
theorem chan_fast : Ev (∀ θ, Jets 3 f.V (x, θ) (size k)) := by
  obtain ⟨hr, hu, _⟩ := h.rho_cost hc.optic.1
  exact Ev.forall_iff.mpr fun θ =>
    set_jets (h.chan_v hf hc θ) (by dominance only [hr, hu, h.deep])

/-- Extra smallness criterion, for packet launch. -/
theorem chan_thin (hd : K.Bd (-β) (j.ρ x)) :
    Ev (∀ θ, Jets 3 f.V (x, θ) (k⁻¹ ^ 2)) := by
  obtain ⟨hr, _, _⟩ := h.rho_cost hc.optic.1
  refine Ev.forall_iff.mpr fun θ => ?_
  have hv := h.chan_v hf hc θ
  exact turn_jets (hv.uc _ le_rfl) fun w hw => by
    dominance only [hv.along_bound w (by exact_mod_cast hw), hd, hr, h.deep, hp.deep]

/-- Channel estimates together with a margin assumption give
the wave model conditions at this point. -/
theorem chan_model (t : ℋ Tube) {s : ℋ TenF} {φ : ℋ ScalF}
    (he : Ev (Echoes s φ f x))
    (hs : Ev (x ∉ f.dark → t.margin x (k ^ τ)⁻¹)) :
    Ev (Hits k (k ^ τ) (bundle t s φ f) p.pull p.ice x) := by
  have heik : Ev (|f.eik x| ≤ k⁻¹) := by dominance only [h.chan_eik hp hf hc]
  obtain ⟨_, hg, ht⟩ := h.fleet (chan_at hc)
  obtain ⟨hd, hr⟩ := h.chan_defect hf hc
  evt [he, hs, heik, (temp_cv hg ht).1, hd, hr, hf.eval, h.chan_fast hf hc]
    with he hs heik ht hd hr heval hv
  let r := bundle t s φ f
  have hV (θ) : CAt 3 f.V (x, θ) := (hv θ).smooth
  have eq (w : List (Fin 4)) (hw : w.length ≤ 2) :
      pds w p.pull x = pds w (r.wave k 0) x :=
    heval ▸ (he.wave t hV k 0).symm.jets w (by norm_cast; omega)
  refine ⟨hv, ?_, by rwa [he.eik], eq, ?_⟩
  · intro hm
    exact interior_subset (show x ∈ f.dark by by_contra hn; exact hm (hs hn))
  rw [residue _ K.pos p.ice he.slow.left he.phase.left (hV _) ht eq, he.defect t hV p.ice hd]
  exact hr

end

include hp hf

/-- If using the resolved wave directly, and correct ambient,
the calibration is automatic. -/
theorem channel_calibrated (hc : Robust.Channel j K β x ψ)
    {q : ℋ (LinearEq IdS)} (he : Ev (q x = replacePot (Pinned.eqn p) (Pinned.eqn j.base) x)) :
    Ev (Calibrated k (k ^ τ) j.base.pull f.slow ψ f.Φ q x) := by
  have hs : Ev (Jets 5 (f.slow - j.base.pull) x (size k)) :=
    set_jets ((h.chan_slow hf hc).lower (by norm_num)) (by dominance only)
  have hg : Ev (Jets 5 (f.Φ - ψ) x (size k)) :=
    set_jets ((h.chan_phase hp hf hc).lower (by norm_num)) (by dominance only)
  have ho : Ev (‖helm (f.slow x, grad4 f.Φ x) - wp (p.pull x)‖ ≤ k ^ τ / k) :=
    by dominance only [h.chan_helm hp hf hc, hp.pos]
  evt [hs, hg, he, ho]
  exact ⟨hs, hg, by rw [show q.wp _ = _ from congrArg Prod.fst he]; exact ho⟩

/-- Criterion for packet readiness. Situate it correctly,
have optical coordinates, calibration, the margin condition for
wave support, and the Channel criterion. -/
theorem packet_ready {t : ℋ Tube} {s : ℋ TenF} {φ : ℋ ScalF} {q : ℋ (LinearEq IdS)}
    {a b : ℋ ℝ} {W : ℋ (Set (X 4))}
    (ho : Ev (t.Optical (k ^ τ) j.base.pull))
    (hi : Ev (b < t.hi 0)) (hr : Ev (t.image ⊆ Cyl.tube 1))
    (hb : Ev ((bundle t s φ f).begins k a (closure W)))
    (hl : ∀ x : ℋ (X 4), Ev (x ∈ t.image) →
      Ev (Calibrated k (k ^ τ) j.base.pull s (t.lab 0) φ q x))
    (hc : ∀ x : ℋ (X 4), Ev (x ∈ closure W) → Ev (x ∈ t.image) →
      Robust.Channel j K β x (t.lab 0) ∧ Ev (Echoes s φ f x) ∧
        (Ev (x ∉ f.dark) → Ev (t.margin x (k ^ τ)⁻¹))) :
    Ev (ReadyPacket j k (k ^ τ) p q a b W (bundle t s φ f)) := by
  have hl : Ev (∀ x ∈ t.image, Calibrated k (k ^ τ) j.base.pull s (t.lab 0) φ q x) :=
    Ev.forall_imp.mpr hl
  have hm : Ev (∀ x ∈ closure W ∩ t.image, Hits k (k ^ τ) (bundle t s φ f) p.pull p.ice x) := by
    refine Ev.forall_imp.mpr fun x hx => ?_
    obtain ⟨hw, hi⟩ := Ev.and_iff.mp hx
    obtain ⟨hc, he, hd⟩ := hc x hw hi
    exact h.chan_model hp hf hc t he (Ev.imp_iff.mpr hd)
  evt [ho, hi, hr, hb, hl, hm]
  exact ⟨⟨ho, fun x hx => (hl x hx).slow, fun x hx => (hl x hx).phase,
    fun x hx => (hm x hx).small, fun x hx => (hm x hx).sides,
    fun x hx => (hm x hx).eik, fun x hx => (hm x hx).exact, fun x hx => (hm x hx).resid⟩,
    hb, hi, hr, fun x hx => (hl x hx.2).opt⟩

end Focus.Presented

/-!
## Extending through the ordinary boundary

For a line away from a node and away from the singular source, we
may need packets which go a little outside the domain.

* Extend slow perturbation and phase perturbation by CK with
  infinitesimal reach but subpower costs (`wire`).
* The ambient WP must be keying off of this phase adjustment
  even over the extension. Clip the discrepancy with smooth
  cutoff acting on values (`caulk`). New WP still has bounded
  first derivatives.
-/

namespace Robust
open Train Metric

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {z : X 4} {s : Stage} {f : ℋ (X 4 → E)} {K : Scale}

private theorem light_extend [CompleteSpace E] (hs : s.Valid)
    {a : ℋ ℝ}
    (hf : ∀ x : ℋ (X 4), Cv x z → Ev (x ∈ s.D) → K.g.Sym 7 f x 1 a) :
    ∃ g : ℋ (X 4 → E), Ev (EqOn g f s.D) ∧
      ∀ x : ℋ (X 4), Cv x z → K.g.Sym 7 g x 1 a := by
  let r : ℋ ℝ := (Real.log K.val)⁻¹
  have hr : Cv r 0 := tendsto_inv_atTop_zero.comp K.log_tendsto
  have hb : K.g.Dom r⁻¹ 1 := by unfold r; dominance only [K.log_mag]
  have ck : Ev (CKCones s.D univ r r) := by
    obtain ⟨d, hd, hh⟩ := hs.cones
    have hp : Ev (0 < r) := (K.log_tendsto.eventually (eventually_gt_atTop 0)).mono fun _ => inv_pos.mpr
    evt [hp, hr.ev (ge_mem_nhds hd), hr.ev (ge_mem_nhds zero_lt_one)] with hp he h₁
    exact (hh.common.mono he).ckCones hp h₁
  refine ⟨ckExtend s.D univ r r f,
    ck.mono (fun h _ hx => h.ckExtend_eqOn f (subset_closure hx)), fun x hx =>
    Gauge.sym_ckExtend ck hb hb ?_ ?_⟩
  · intro hx' l hl
    rw [hs.closed.closure_eq] at hx'
    exact ((hf x hx hx').uc l hl).mono fun h => h.ckAt _
  · intro y hy
    refine hf y ?_ (hy.mono fun h => interior_subset h.1)
    exact (tendsto_iff_of_dist (squeeze_zero' (Ev.all dist_nonneg)
      (hy.mono fun h => h.2.1) hr)).mpr hx

private theorem wire [CompleteSpace E] (hs : s.Valid)
    {b : X 4 → E} (hb : CAt 7 b z)
    (hf : ∀ x : ℋ (X 4), Cv x z → Ev (x ∈ s.D) →
      K.g.Sym 7 (f - b) x 1 (K.val ^ (-0.2 : ℝ))) :
    ∃ g : ℋ (X 4 → E), ∀ x : ℋ (X 4), Cv x z →
      CvJet 7 g x b z ∧
      Ev (Jets 5 (g - b) x (size K.val)) ∧
      (Ev (x ∈ s.D) → Ev (JEq x 3 g f)) := by
  obtain ⟨u, hu, he⟩ := light_extend hs hf
  refine ⟨u + b, fun x hx => ?_⟩
  have hg := he x hx
  have hj : CvJet 7 u x 0 z := by
    refine ⟨hg.uc, contDiffAt_const, fun w hw => ?_⟩
    simp only [Pi.zero_def, pds_zero]
    have h := hg.along_bound w hw
    exact cv_zero_iff.mpr (by dominance only [h])
  have hb := CvJet.fixed hb hx
  have hp := hj.add hb
  simp only [Pi.zero_apply, zero_add] at hp
  refine ⟨hp, ?_, fun hx' => ?_⟩
  · simp only [add_sub_cancel_right]
    exact set_jets (hg.lower (by norm_num)) (by dominance only)
  · evt [hp.uc 3 (by norm_num), (hf _ hx hx').uc 3 (by norm_num),
      hb.uc 3 (by norm_num), hu, hx'] with hp hf hb hu hx
    refine .of_closure hp (by simpa using! hf.add hb) ?_
    have he : x ∈ closure (interior s.D) := by rw [hs.lip.closure_interior]; exact subset_closure hx
    exact closure_mono (interior_mono (fun y hy =>
      show (u + b) y = f y by rw [Pi.add_apply, hu hy, Pi.sub_apply, sub_add_cancel])) he

/-- Rescaled smooth clip: cost like k after the first derivative
is no concern. -/
private def tap (k : ℝ) (m : E → E) (x : E) := k⁻¹ • m (k • x)

variable {x : ℋ (X 4)} {m : E → E}

private theorem tap_smooth (h : Energy.Wrap.Clamp 2 m) (k : ℝ) : ContDiff ℝ 6 (tap k m) :=
  ((h.smooth.of_le (by decide)).comp (contDiff_id.const_smul k)).const_smul _

private theorem tap_bound (h : Energy.Wrap.Clamp 2 m) (K : Scale) (y : ℋ E) :
    Ev (‖tap K.val m y‖ ≤ K.val⁻¹ * 2) := by
  evt []
  rw [tap, norm_smul, Real.norm_of_nonneg (inv_pos.mpr K.pos).le]
  exact mul_le_mul_of_nonneg_left (h.small _).le (inv_pos.mpr K.pos).le

private theorem tap_sym (h : Energy.Wrap.Clamp 2 m) (hc : HasCompactSupport m) (K : Scale)
    (hf : ordinary.Sym 1 f x 1 1) :
    ordinary.Sym 1 (tap K.val m ∘ f) x 1 1 := by
  refine sym_of_first (Gauge.Dom.pi ?_) (hf.uc 1 (by decide) |>.mono fun hf =>
    ((tap_smooth h _).of_le (by decide)).contDiffAt.comp x hf)
  rintro (_ | i)
  · change ordinary.Dom (tap K.val m (f x)) _
    dominance only [tap_bound h K (f x)]
  simp only [first_some]
  obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (h.smooth.continuous_fderiv (by decide))
  have hd : Ev (‖pd i (tap K.val m ∘ f) x‖ ≤ C * ‖pd i f x‖) := by
    evt [hf.uc 1 le_rfl] with hf
    rw [Function.comp_def, pd_chain i ((tap_smooth h _).differentiable (by decide) _) hf.diff1]
    apply ContinuousLinearMap.le_of_opNorm_le
    rw [show tap K.val m = K.val⁻¹ • (fun x => m (K.val • x)) from rfl,
      fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul,
      inv_smul_smul₀ K.pos.ne']
    apply hC
  have : ordinary.Dom (pd i f x) 1 := hf.along_bound [i] le_rfl
  dominance only [this, hd]

end

/-- To customize the ambient q near z, take desired symbol g,
compatible on the actual domain. Modify q so it stays in tolerance
of g throughout the monad. And globalize. -/
private theorem caulk {q : ℋ (LinearEq IdS)} {a : Coeff IdS} {z : X 4} {D : Set (X 4)} {K : Scale}
    (hq : ∀ x : ℋ (X 4), Cv x z → Calm q x a)
    (hz : z ∈ D)
    {g : ℋ (X 4 → WP)} {b : X 4 → WP}
    (hg : ∀ x : ℋ (X 4), Cv x z → CvJet 6 g x b z ∧ Ev (Mat.Symm (g x).c))
    (he : ∀ x : ℋ (X 4), Cv x z → Ev (x ∈ D) → K.Bd (-1.2) (g x - q.wp x)) :
    ∃ r : ℋ (LinearEq IdS), Moored r ∧ ∀ x : ℋ (X 4), Cv x z →
      Ev (‖g x - (r x).1‖ ≤ K.val⁻¹ * 2 ∧ (x ∈ D → r x = q x)) := by
  have hb₀ : b z = a.p := tendsto_nhds_unique (hg _ cv_const).1.val
    (Pw.cv (K := K) (by dominance only [he _ cv_const (Ev.all hz)])
      (show Cv (q.wp z) _ from (hq _ cv_const).cv.fst_nhds))
  obtain ⟨m, hm, hmc, radial, -⟩ := Energy.Wrap.clamp_zero (E := WP) zero_lt_two
  let d : ℋ (X 4 → WP) := g - q.wp
  let r : ℋ (LinearEq IdS) := fun x => (g x - tap K.val m (d x), (q x).2)
  have hr (x : ℋ (X 4)) (hx : Cv x z) : Calm r x a := by
    have hc := hq x hx
    obtain ⟨hb, hg⟩ := hg x hx
    have hv : Cv (tap K.val m (d x)) 0 := cv_zero_iff.mpr
      (by dominance only [tap_bound hm K (d x)])
    have hc' : Cv (r.wp x) a.p := by
      rw [← hb₀]
      simpa only [sub_zero] using! hb.val.sub hv
    have hs := hb.sym.lower (show 1 ≤ _ by decide)
    refine ⟨?_, hc'.prodMk_nhds hc.cv.snd_nhds, hs.sub (tap_sym hm hmc K (hs.sub hc.wp)), ?_, hc.good⟩
    · evt [hb.uc 6 le_rfl, hc.reg] with hb hq
      exact (hb.sub ((tap_smooth hm _).contDiffAt.comp x (hb.sub hq.fst))).prodMk hq.snd
    · evt [hg, hc.symm] with hg hq
      change Mat.Symm (g x - K.val⁻¹ • m _).c
      obtain ⟨t, ht⟩ := radial (K.val • d x)
      rw [ht]
      exact hg.sub ((((hg.sub hq).smul _).smul _).smul _)
  obtain ⟨v, hv, hw⟩ := moor_local hr
  refine ⟨v, hv, fun x hx => ?_⟩
  evrw [hw x hx]
  refine Ev.and ?_ (Ev.imp_iff.mpr fun hx' => ?_)
  · evt [tap_bound hm K (d x)] with h
    simpa [r] using h
  · have hd : Ev (‖K.val • d x‖ ≤ 1) := by dominance! only [he x hx hx']
    evt [hd]
    refine Prod.ext ?_ rfl
    change g x - K.val⁻¹ • m (K.val • d x) = q.wp x
    rw [hm.eq _ (by simpa using hd), inv_smul_smul₀ K.pos.ne']
    exact sub_sub_cancel ..

end Robust

namespace Focus.Presented

open Robust
variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue}
  {K : Scale} {p : ℋ (Play c)} {f : ℋ Image}
local notation "k" => K.val

variable (h : Presented v K p)
include h

open Robust.Train

variable {τ β : ℝ} (hp : Pace j τ β) (hf : Resolves j K p f)
  {z : X 4} (hz : z ∈ j.D.wedge) (hn : z ∉ j.nodes)
include hp hf hz hn

/-- Customized ambient on a packet line. The reference `ψ` will
also be the first label of the eventual packet. -/
theorem line_light {ψ : ScalF} (hr : CAt 7 ψ z)
    (hc : ∀ x : ℋ (X 4), Cv x z → Ev (x ∈ j.D.wedge) → Robust.Channel j K β x ψ) :
    ∃ (q : ℋ (LinearEq IdS)) (s : ℋ TenF) (φ : ℋ ScalF), Moored q ∧
      ∀ x : ℋ (X 4), Cv x z →
        Ev (Calibrated k (k ^ τ) j.base.pull s ψ φ q x) ∧
        (Ev (x ∈ j.D.wedge) → Ev (q x = replacePot (Pinned.eqn p) (Pinned.eqn j.base) x ∧ Echoes s φ f x)) := by
  have hs := h.pin_seed.valid
  obtain ⟨q, heq, hq⟩ := h.local_shore hz hn
  have hb : CAt 7 j.base.pull z :=
    (h.base_pull_reg hz).lower (by budget c [])
  obtain ⟨s, hs'⟩ := wire hs hb (fun x hx hx' => h.chan_slow hf (hc x hx hx'))
  obtain ⟨φ, hφ⟩ := wire hs hr (fun x hx hx' => h.chan_phase hp hf (hc x hx hx'))
  let g : ℋ (X 4 → WP) := fun x => helm (s x, grad4 φ x)
  let b : X 4 → WP := fun x => helm (j.base.pull x, grad4 ψ x)
  have hd : square (grad4 ψ z) ≠ 0 := by
    obtain ⟨i, hi⟩ := h.chan_spatial (hc _ cv_const (Ev.all hz))
    have hi' : pd i.succ ψ z ≠ 0 := Ev.const_iff.mp (by dominance only [hi])
    exact ((sq_pos_of_ne_zero hi').trans_le (square_ge (grad4 ψ z) i)).ne'
  have ht := h.base_temporal hz
  have hg (x : ℋ (X 4)) (hx : Cv x z) :
      CvJet 6 g x b z ∧ Ev (Mat.Symm (g x).c) := by
    have hv := (hs' x hx).1
    exact ⟨((hv.lower (by decide)).prodMk
      (.pi fun i => (hφ x hx).1.pd i (by decide))).smooth ((helm_reg ht hd).lower le_top),
      (temp_cv hv.val ht).1.mono fun ht => helm_symm ht _⟩
  have he (x : ℋ (X 4)) (hx : Cv x z) (hx' : Ev (x ∈ j.D.wedge)) :
      Ev (Echoes s φ f x) := ((hs' x hx).2.2 hx').and ((hφ x hx).2.2 hx') |>.mono
        fun h => ⟨h.1, h.2⟩
  obtain ⟨u, hu, hw⟩ := caulk hq hz hg (fun x hx hx' =>
    (h.chan_helm hp hf (hc x hx hx')).congr (by
      evt [he _ hx hx', heq, hx'] with he hq hx
      rw [show q.wp x = wp (p.pull x) from (congrArg Prod.fst (hq hx)).trans rfl,
        ← he.grad, ← he.slow.value]))
  refine ⟨u, s, φ, hu, fun x hx => ⟨?_, fun hx' => ?_⟩⟩
  · have ht : Ev (k⁻¹ * 2 ≤ k ^ τ / k) := by dominance only [hp.pos]
    evt [(hs' x hx).2.1, (hφ x hx).2.1, hw x hx, ht] with hs hφ hw ht
    exact ⟨hs, hφ, hw.1.trans ht⟩
  · refine Ev.and ?_ (he x hx hx')
    evt [hw x hx, heq, hx'] with hw hq hx
    exact (hw.2 hx).trans (hq hx)

end Focus.Presented

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
