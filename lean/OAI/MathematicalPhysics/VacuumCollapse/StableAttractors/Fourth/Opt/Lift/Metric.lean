module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Lift.Incident
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Lift.Frame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdWedgeUncutAlbumAPI

/-!
# Metric seen from a straight panel

Compare the tapes to the installed metric, with negligible jet error:
this yields exactly the incident-frame hypothesis. We also read off the
force bound at unshifted points here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Lift

set_option autoImplicit false
set_option synthInstance.maxSize 512

noncomputable section

open scoped Dominance

open Ep (K)
open Warp Sheaf Set Filter Topology
open scoped Accelerate
open Opt.Frame (b)
open Ribbon Ledger
open Kit (Lens)
open ER
open Ep (H shutter)

variable [Epoch]

/-! ## Installation errors -/

section
variable [Cur] (R : Region) (p : Panel)

def hostErr := tensor (R.host - R.bring R.loom.G) ∘ p.host.y

def noise := tensor (R.actual - R.host - R.playback) ∘ p.host.y

end

variable {q : Bill} {R : Region} {p : ℋ Panel} {l : ℋ Lens} {x : ℋ (X 4)}

local notation "A" => (coframe R p l)

lemma SpotAt.no_trace (h : SpotAt q R p l x) {f : ℋ TenF} {s : ℋ (Set (X 4))}
    (hf : (View.of H s).Null f) (hy : Ev (p.host.y x ∈ s)) (e : ℝ) :
    q.book.Ink 34 601 (tensor f ∘ p.host.y) x (note p x) (K.val ^ e) := by
  have hz := View.Null.bare_sym (d := View.of H s) hf _ hy 0 (e/Ep.a)
  simp only [Real.rpow_zero] at hz
  have hs : K.g.Sym ⊤ f (p.host.y x) (fun _ => 1) (K.val ^ e) := by
    refine ⟨hz.uc, fun w hw _ => ?_⟩
    dominance only [hz.bound w hw]
  have hh : q.book.Route 34 600 p.host.y x (note p x) (fun _ => 1) :=
    fun i => ⟨1, h.yn.clm (.proj i), by dominance only⟩
  exact Ink.pi fun i => Ink.pi fun j => ((Ink.of_sym (i := 0) hs).comp hh).apply s(i, j)

lemma SpotAt.noisy (h : SpotAt q R p l x) (e : ℝ) :
    q.book.Ink 34 601 (noise R p) x (note p x) (K.val ^ e) :=
  h.no_trace h.inst.read (h.spot.mono fun h => h.visible) e

lemma SpotAt.play (h : SpotAt q R p l x) :
    Ev (Sheaf.diff p x = noise R p x + tensor R.playback (p.host.y x)) := by
  evt [h.valid, h.host, h.act] with v a b
  unfold Sheaf.diff G
  rw [v.same.2.1, a, b]
  exact (sub_add_cancel _ _).symm

namespace Wet
variable (h : Wet q R p l x)
include h

lemma host_err (e : ℝ) :
    q.book.Ink 34 601 (hostErr R p) x (note p x) (K.val ^ e) :=
  h.no_trace h.inst.host ((h.spot.mono fun a => a.visible).and h.hit) e

lemma gram_form :
    Ev (G p x - Light.form.pull (A x) = hostErr R p x) := by
  evt [h.tape_at.loom, h.host] with e a
  unfold G
  change _ - nullGram.pull (R.frameMap l (p.host.y x)) = _
  rw [a, ← e]
  rfl

lemma reaction :
    Ev (Sheaf.diff p x = noise R p x + (signal R p l x).pull (A x)) := by
  evt [h.play, h.tape_at.playback] with a f
  rw [a, f.eq_of_nhds, Region.render, ← Mat.smul_pull]
  simp only [Region.combined, add_zero]
  rfl

lemma collar_zero : Ev (collar R p l x → taper R p l x = 0) := by
  evt [h.tape_at.sight] with s
  intro c
  exact (Case.tape_border (s.sound.legit.r l s.active) (s.sound.legit.width l s.active)
    c).eq_of_nhds

end Wet

lemma SpotAt.quiet (h : SpotAt q R p l x) :
    Ev ((hit R p x → collar R p l x) → Sheaf.diff p x = noise R p x) := by
  by_cases ht : Ev (hit R p x)
  · have wet : Wet q R p l x := ⟨h, ht⟩
    evt [wet.reaction, ht, wet.collar_zero] with e t a
    intro c
    rw [e, signal, a (c t), zero_smul, Mat.zero_pull, add_zero]
  evt [Ev.not_iff.mpr ht, h.play, h.inst.sound] with m e s
  intro _
  rw [e, R.playback_off s m, add_zero]

lemma SpotAt.miss (h : SpotAt q R p l x) (hf : Ev (¬ focus R p l x)) :
    Ev (Sheaf.diff p =ᶠ[𝓝 x] noise R p) := by
  have hz : Ev (∀ z ∈ p.dom, (hit R p z → collar R p l z) → Sheaf.diff p z = noise R p z) :=
    Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr fun g => SpotAt.quiet ⟨h.toSite, g⟩
  evt [hz, h.germ, h.silent hf] with a d c
  exact (d.and c).mono fun z t => a z t.1 t.2

lemma Aperture.reacts (h : Aperture q R p l x) :
    Ev (Sheaf.diff p =ᶠ[𝓝 x] fun z => noise R p z + (signal R p l z).pull (A z)) :=
  h.gains fun _ v => v.reaction

lemma Aperture.mismatch_note (h : Aperture q R p l x) (e : ℝ) :
    q.book.Ink 34 601 (fun z => G p z - Light.form.pull (A z)) x (note p x) (K.val ^ e) :=
  (h.host_err e).congr (h.gains fun _ v => v.gram_form)

/-! ## Reading as an incident wave -/

lemma SpotAt.price_floors (h : SpotAt q R p l x) (m : Mode) :
    ∃ e : ℝ, K.g.Dom (K.val ^ e) (b p x) ∧
      K.g.Dom (K.val ^ e) (Sheaf.ang p x m ^ 2) ∧
      K.g.Dom (K.val ^ e) (stock p x m * Sheaf.ang p x m ^ 2) := by
  obtain ⟨a, ha⟩ := h.waist
  obtain ⟨c, hc⟩ := h.dpay h.dom
  refine ⟨-4*a - 100*c, ?_⟩
  cases m <;>
    simp only [stock, fund, Sheaf.ang, amp, span] <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    dominance only [ha, hc, h.b_floor x, h.ell, h.ell_small, h.dpos h.dom, (h.gain _ h.dom).1]

def carrier [Cur] (R : Region) (p : Panel) (l : Lens) (z : Y) : Mat 4 :=
  Mat.pull (taper R p l z.1 • unpack ((R.fields l).h (pitch R p l z))) (coframe R p l z.1)

lemma Site.plays (h : Site q R p l) : Plays R p l (carrier R p l) := by
  apply Ev.forall_iff.mpr; intro z
  apply Ev.imp_iff.mpr; intro hz
  apply Ev.imp_iff.mpr; intro ht
  have wet : Wet q R p l z := ⟨⟨h, hz⟩, ht⟩
  evt [wet.collar_zero, wet.tape_at.tape.graph.per] with c t
  specialize t 0
  simp only [carrier, pitch, phi]
  exact ⟨fun θ => by rw [add_right_comm, t], fun a θ => by rw [c a, zero_smul, Mat.zero_pull]⟩

lemma pattern_eq [Cur] (q : Bill) (R : Region) (p : Panel) (l : Lens) (z : Y) :
    clip q p z.1 • carrier R p l z =
      (pattern q R p l .tone z).pull (coframe R p l z.1) := by
  simp [carrier, pattern, Mat.smul_pull, mul_smul]

namespace Aperture
variable (h : Aperture q R p l x)
include h

/-- Envelope wave vs coframe pullback. The difference is zero
in tone; in side there is noise plus the small remnant from
the carrier cutoff. -/
lemma wave_small (m : Mode) (θ : ℋ ℝ) (e : ℝ) :
    q.book.Ink 34 900
      (fun z => duet q R p (Sheaf.diff p) (carrier R p l) m z - (pattern q R p l m z).pull (A z.1))
      (x, θ) (clef p x) (K.val ^ e) := by
  cases m with
  | tone =>
    apply vanishes
    evt [h.duet_tone (Sheaf.diff p) (carrier R p l) θ] with g
    exact g.mono fun z hz => sub_eq_zero.mpr (hz.trans (pattern_eq q R p l z))
  | side =>
    have hz : q.book.Ink 34 900 (fun z => noise R p z + (remnant q R p l z).pull (A z))
        x (note p x) (K.val ^ e) := by
      stain [h.noisy e, h.coframe_note, h.remnant_ink e]
    apply (lift_note θ hz).congr
    evt [h.duet_side (Sheaf.diff p) (carrier R p l) θ, h.reacts] with g r
    filter_upwards [g, continuousAt_fst.eventually r] with z hg hr
    rw [hg, hr, split_signal q, Mat.add_pull, Mat.add_pull, pattern_eq q R p l (z.1, p.Ω*z.1 0)]
    rw [show pattern q R p l .side (z.1, p.Ω*z.1 0) = pattern q R p l .side z from rfl]
    abel

lemma reading (m : Mode) (θ : ℋ ℝ) :
    Light.Reading q.book (x, θ) (clef p x) (fun z => G p z.1)
      (duet q R p (Sheaf.diff p) (carrier R p l) m) (fun z => Sheaf.jac p z.1)
      (stock p x m) (Sheaf.ang p x m) (Sheaf.weight p x m) := by
  by_cases near : m = .tone → Ev (b p x ≤ 3 * reach q p)
  case neg =>
    obtain ⟨rfl, no⟩ := Classical.not_imp.mp near
    left
    apply vanishes
    evt [Ev.not_iff.mpr no, h.clip_outer, h.duet_tone (Sheaf.diff p) (carrier R p l) θ] with gt c g
    filter_upwards [g, ((b_cont p).comp continuous_fst).continuousAt.eventually
      (lt_mem_nhds (not_le.mp gt))] with z e gt
    rw [e, c _ gt, zero_smul]
  obtain ⟨e, eb, ea, ew⟩ := h.price_floors m
  have err := h.mismatch_note e
  have angles := h.angles ((err.mono eb).tick (by decide)) m near
  right
  exact ⟨fun z => A z.1, pattern q R p l m, h.incident m θ,
    (lift_note θ h.coframe_note).tick (by decide),
    (h.wave_small m θ e).mono ew, (lift_note θ (err.mono ea)).tick (by decide),
    fun i hi => lift_note θ (angles 0 i (.inl ⟨rfl, hi⟩)),
    fun i hi => lift_note θ (angles i 1 (.inr ⟨hi, rfl⟩))⟩

end Aperture

public lemma Site.sees (h : Site q R p l) : ∃ H, Seeing q.book p H := by
  refine ⟨duet q R p (Sheaf.diff p) (carrier R p l), ?_⟩
  refine ⟨h.plays.song h _, ?_⟩
  intro z hz m θ
  have a : SpotAt q R p l z := ⟨h, hz⟩
  by_cases f : Ev (focus R p l z)
  · exact Aperture.reading ⟨⟨a, f.mono fun e => e.1⟩, f⟩ m θ
  have miss := Ev.not_iff.mpr f
  have sil := h.plays.silent a miss (Sheaf.diff p)
  left
  cases m with
  | tone =>
    apply vanishes
    evt [sil] with s
    filter_upwards [continuousAt_fst.eventually s] with z e
    exact e.1 _
  | side =>
    obtain ⟨e, _, _, w⟩ := a.price_floors .side
    apply ((lift_note θ ((a.noisy e).mono w)).tick (by decide)).congr
    evt [sil, a.miss miss] with s g
    filter_upwards [continuousAt_fst.eventually (s.and g)] with z e
    exact (e.1.2 _).trans e.2

/-! ## From Flex to force -/

omit [Epoch] in
lemma response {p : Panel} (v : Valid p) :
    Frame.m p p.act 0 0 =
      fun z => slot p z (Sheaf.diff p z) 0 0 + Frame.m p p.host 0 0 z := by
  funext z
  have d := v.same.2.2.2.2
  have j : p.act.J = p.host.J := by unfold Box.J; rw [v.same.2.1]
  simp only [Frame.m, Box.metric, d, j, slot, Mat.pull_apply, Pi.smul_apply, Sheaf.jac,
    Frame.J, show Frame.unit p 0 z = 1 from rfl, mul_one]
  simp [Sheaf.diff, G, mul_sub, Finset.sum_sub_distrib]

variable {c : ℋ ℝ}

omit [Epoch] in
lemma flex_pull {f g : ℋ (X 4 → Mat 4)} {s a : ℋ ℝ}
    (hf : Flex p x c f s) (hg : Flex p x c g a) :
    Flex p x c (fun z => (f z).pull (g z)) (a*a*s) := by
  refine Gauge.Sym.pi fun i => Gauge.Sym.pi fun j => ?_
  simp only [Mat.pull_apply]
  exact .sum _ fun u _ => .sum _ fun v _ =>
    (((hg.apply u).apply i).mul ((hg.apply v).apply j)).mul ((hf.apply u).apply v)

lemma SetUp.mild_force (h : SetUp q.book R p) (tr : Ev (p.T = 1))
    (hx : Ev (x ∈ p.dom)) (i : Fin 2) :
    K.g.Dom (pd (screen i) (Frame.m p p.host 0 0) x) 1 := by
  have mem : [screen i] ∈ tang := by
    change (0 : Fin 4) ∉ [screen i]
    fin_cases i <;> decide
  have eq : Ev (Frame.uc p x (screen i) = 1) := by
    evt [tr] with t
    unfold Frame.uc Frame.unit
    rw [t]
    fin_cases i <;> exact inv_one
  have hbd := ((h.base x hx).mild.metric 0 0).bound [screen i] (by simp) mem
  simp only [List.map_cons, List.map_nil, List.prod_singleton, one_mul] at hbd
  exact hbd.trans (by dominance only [eq])

namespace SpotAt
variable (h : SpotAt q R p l x)
variable (hc : K.g.Dom (1 : ℋ ℝ) c) (ht : Ev (close R p l x) → K.g.Dom shutter⁻¹ c)
include h hc ht

lemma flex_diff :
    Flex p x c (Sheaf.diff p) (p.d x ^ 88 * Real.sqrt p.ℓ) := by
  have n := h.flex_tiny hc h.noisy
  have loosen : K.g.Dom (p.d x ^ 90 * Real.sqrt p.ℓ) (p.d x ^ 88 * Real.sqrt p.ℓ) := by
    dominance only [(h.gain _ h.dom).1]
  by_cases f : Ev (focus R p l x)
  · have a : Aperture q R p l x := ⟨⟨h, f.mono fun e => e.1⟩, f⟩
    exact ((n.mono loosen).add ((flex_pull (a.flex_signal hc ht) (a.flex_coframe hc)).mono
      (by dominance only [a.dp]))).congr a.reacts
  · exact (n.mono loosen).congr (h.miss (Ev.not_iff.mpr f))

lemma flex_slot :
    Flex p x c (fun z => slot p z (Sheaf.diff p z) 0 0) (Real.sqrt p.ℓ) := by
  have g := h.base _ h.dom
  have jj : Flex p x c (Sheaf.jac p) 1 :=
    flex_ink g.jac (.pi fun i => .pi fun j => (g.mild.jac i j).val)
      (fun _ => by dominance only [hc, h.tick_cheap (600+1), h.ell])
  have hp : Ev (p.host.depth x ≠ 0) := by
    dominance only [g.budget, h.dpos h.dom]
  have di : Flex p x c (fun z => (p.host.depth z)⁻¹) (p.host.depth x)⁻¹ :=
    flex_ink (g.depth.inv .refl hp) .refl (fun _ => by
      dominance only [hc, h.tick_cheap (600+1+1), h.ell])
  have res := di.smul (flex_pull (h.flex_diff hc ht) jj)
  exact ((res.apply 0).apply 0).mono (by dominance only [g.budget, (h.gain _ h.dom).1])

lemma force_pd (tr : Ev (p.T = 1)) (i) :
    K.g.Dom (pd (screen i) (Frame.m p p.act 0 0) x) c := by
  have ds := h.flex_slot hc ht
  have r := ds.bound [screen i] (by simp) (by fin_cases i <;> exact Nat.le_refl 0)
  simp only [List.map_cons, List.map_nil, List.prod_singleton] at r
  refine ((r.trans (by dominance only : K.g.Dom _ c)).add
    ((h.mild_force tr h.dom i).trans hc)).congr ?_
  evt [h.valid, ds.uc.diff le_rfl,
    ((h.base _ h.dom).mild.metric 0 0).uc.diff (by decide)] with v s m
  rw [response v]
  exact (pd_add _ s m).symm

end SpotAt

/-- Raw force estimate. Acknowledging a possible strong encounter at a close point,
take the allowed size `c` at least inverse shutter there. -/
public structure Impact (p : ℋ Panel) (near : ℋ (X 4 → Prop)) : Prop where
  thin : Ev (∀ x ∈ p.dom, near x →
    |x 0| ≤ p.w ∧ p.radius x ≤ p.ℓ ^ (0.99 : ℝ))
  force (i) (x : ℋ (X 4)) (hx : Ev (x ∈ p.dom)) (c : ℋ ℝ)
    (one : K.g.Dom (1 : ℋ ℝ) c)
    (fee : Ev (near x) → K.g.Dom shutter⁻¹ c) :
    K.g.Dom (pd (screen i) (Frame.m p p.act 0 0) x) c

public lemma Site.impact (h : Site q R p l) (tr : Ev (p.T = 1)) :
    Impact p (Lift.close R p l) := by
  constructor
  · apply Ev.forall_iff.mpr; intro z
    apply Ev.imp_iff.mpr; intro hz
    apply Ev.imp_iff.mpr; intro e
    have a : Aperture q R p l z := ⟨⟨⟨h, hz⟩, e.mono fun t => t.1.1⟩, e.mono fun t => t.1⟩
    exact a.label.and (a.close_radius e)
  · exact fun i _ hx _ one fee => SpotAt.force_pd ⟨h, hx⟩ one fee tr i

public lemma SetUp.dummy_sees (eq : Ev (p.act = p.host)) : ∃ H, Seeing q.book p H := by
  refine ⟨fun _ _ => 0, ?_, fun x hx l θ => Or.inl ?_⟩
  · evt [eq] with e
    refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, ?_⟩
    intro x hx; simp [diff, G, e]
  · stain

public lemma SetUp.dummy_impact (h : SetUp q.book R p) (tr : Ev (p.T = 1))
    (eq : Ev (p.act = p.host)) :
    Impact p (fun _ => False) :=
  ⟨.all (by simp), fun i _ hx _ one _ =>
    ((h.mild_force tr hx i).trans one).congr (by evt [eq] with e; rw [e])⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Lift
