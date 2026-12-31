module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Edge
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.ProtocolLaw
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Eval
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Sample
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.EstimatesAndLaws
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic

/-!
# Output of the charging momentum solver

Results on the bright strands (Paper II A4, A6), incorporating also the
transitions through clear corridors.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.LayerCharging
open Analysis.AsymptoticField
open scoped FastPack

variable [Scale] [Params] [FarApart] [MovingLoop] [Choir]

/-- Correction to angle-free momentum. -/
def Note.err (n : Note) : Echo := n.u - call n.ub

/-- Width error beyond the baseline and excess-density terms. -/
def Note.rem (n : Note) (c : 𝓡) (M : Echo) : Echo :=
  n.D - (call n.low + (c^2) • (call n.k * M))

abbrev avgCo (b : Block) (s : Strip) (h : Coeff) : Co Plain :=
  h.map (dial b s).avg

variable [Layout] [Skyline]

/-- Scale of phase shear. -/
def shear (b : Block) (s : Strip) (x : PlainPt) : ℝ :=
  max 1 (‖lab b s x.2‖ * ‖1 - Frame.t x‖)

/-- Properties used for the angular primitive. -/
structure Steep (b : Block) (s : Strip) (h : Plain) : Prop where
  clear : Clear false (dial b s).qRate h
  norm : ‖h‖ ≤ scalePowerNorm 3
  bound {x} : x ∈ plain.dom → Skyline.gate b s x.2 ≠ 0 →
    ‖h x‖ ≤ shear b s x
  dq {x} : x ∈ plain.dom → Skyline.gate b s x.2 ≠ 0 →
    max 1 ‖dqP h x‖ = shear b s x

/-- The phase uses the base flow and its continuity factor as derivatives
on the programming region. -/
structure Sync (b : Block) (s : Strip) (h vb k : Plain) : Prop extends Steep b s h where
  dt {x} : x ∈ plain.dom → Skyline.gate b s x.2 ≠ 0 →
    TrigonometricField.dt h x = -(vb x * k x)
  slope {x} : x ∈ plain.dom → Skyline.gate b s x.2 ≠ 0 →
    stride h x + (dial b s).period • (invG : Plain) x = k x
  mark {y q} : y ∈ yBand.dom → Skyline.gate b s q ≠ 0 →
    (dial b s).phase h (((1 - Slot.t0, 0), y), q) = lab b s q * Slot.t0
  quiet {x} : x ∈ plain.dom → Skyline.gate b s x.2 ≠ 0 → 2/3 ≤ Frame.t x →
    JetBound {v | ‖v‖ ≤ (dial b s).qRate⁻¹}
      (fun q => (dial b s).phase h (x.1, q) -
        (MovingLoop.arc (point x) + lab b s q * (1 - Frame.t x))) x.2
          (scalePowerNorm (-0.8) * shear b s x)

/-- Plain identification off-angle. -/
def Aside (d : Dial) (f : Echo) (u : Plain) : Prop :=
  ∀ ⦃x⦄, x ∈ plain.dom → x.2 ∉ d.ang → ∀ α, Packet.ev (x, α) f = Pack.embed (u x)

section

variable [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray]

/-- Output properties after through solving. -/
structure Report (slow : Bool) (b : Block) (s : Strip) (M : Echo) (c : 𝓡)
    (h : Coeff) (n : Note) : Prop where
  blank : Blank.Result slow (dial b s).qRate b s c (avgCo b s h) n.toBlank
  audit : Blank.Audit b s (avgCo b s h) n.toBlank
  sync : Sync b s n.phase ((avgCo b s h).vel n.ub) n.k
  err {x} : x ∈ plain.dom → (dial b s).At n.err x (scalePowerNorm (-90000))
  vel_err {x} : x ∈ plain.dom →
    (dial b s).At (h.vel n.u - call ((avgCo b s h).vel n.ub)) x (scalePowerNorm (-89000))
  rem {x} : x ∈ plain.dom → (dial b s).At (n.rem c M) x (scalePowerNorm (-65000))
  D_quiet {x A} : 2/3 ≤ Frame.t x → (dial b s).At M x A →
    (dial b s).At (n.D - M) x (max (scalePowerNorm (-0.82) * A) (scalePowerNorm (-19990)))
  vel_quiet {x} : x ∈ plain.dom → 2/3 ≤ Frame.t x →
    (dial b s).At (h.vel n.u - lab b s x.2 • 1) x
      (scalePowerNorm (-0.82) * max 1 ‖lab b s x.2‖)
  u_off : Aside (dial b s) n.u n.ub
  D_off : Aside (dial b s) n.D n.low
  positive : Firm (dial b s) M → Positive (dial b s) n.D
  momentum :
    let hear := (dial b s).sample n.phase
    Packet.dt (hear n.u) + audible strain * hear n.u + strideS (hear (h.flux n.u)) +
      audible (n.wind (avgCo b s h)) * dqS (hear n.u) = 0
  continuity :
    let hear := (dial b s).sample n.phase
    Packet.dt (hear n.D) + audible strain * hear n.D + strideS (hear (h.vel n.u) * hear n.D) +
      dqS (audible (n.wind (avgCo b s h)) * hear n.D) = 0

theorem Report.verified {slow b s M c h n} (hr : Report slow b s M c h n) :
    Blank.Verified slow (dial b s).qRate b s (avgCo b s h) n.toBlank :=
  hr.blank.verify hr.audit

end

variable [Protocol] [Engine] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray]

/-- The bright solver guarantees after the through solve. -/
class Finale : Prop where
  report {slow red l t d} : Lit slow red l t d → ∀ b s,
    Report slow b s (l.2 b s) d.cal (d.reel b s).co (d.reel b s).note

namespace Lit
export Finale (report)
end Lit

end HarmonicTransfer.LayerCharging

/-!
## Export from lifted packets

Evaluation, positivity and seams after sampling.
-/

namespace HarmonicTransfer
open Analysis.AsymptoticField Set Filter Topology LayerCharging
open scoped FastPack

namespace Packet

section
variable [Scale] {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {b : Tile X}

lemma eval_at_zero (f : Packet b) (x : X) :
    eval x 0 f = (ev x f).total := by
  rw [← (hasSum_eval ..).tsum_eq]
  simp [Pack.total]

lemma ev_pd_germ {f g : Packet b} {x} (hx : x ∈ b.dom)
    (h : ∀ᶠ y in 𝓝 x, ev y f = ev y g) (v) :
    ev x (pd v f) = ev x (pd v g) := by
  refine Pack.ext (fun i => ?_)
  have e : (f i : X → 𝓒) =ᶠ[𝓝 x] (g i : X → 𝓒) :=
    h.mono fun _ h => congrArg (fun z => z i) h
  rw [ev_apply, pd_apply, ev_apply, pd_apply, TrigonometricField.pd_congr hx hx e]

private lemma hasSum_lt {ι : Type} [Nonempty ι] {f : ι → 𝓒} {x : 𝓒} {A : ℝ}
    (hs : HasSum f x) (hf : ∀ i, ‖f i‖ < A) : ‖x‖ < A := by
  suffices x ∈ Metric.ball 0 A by simpa using this
  apply (IsUltrametricDist.isClosed_ball ..).mem_of_tendsto hs
  filter_upwards with s
  rw [Metric.mem_ball, dist_zero_right]
  obtain ⟨i, _, h⟩ := IsUltrametricDist.exists_norm_finsetSum_le s f
  exact h.trans_lt (hf i)

/-- If all nonzero modes evaluate at cost strictly smaller than `A`,
total readout differs from mode zero by such a cost too. -/
lemma eval_other {f : Packet b} {x : X} {A : ℝ}
    (hA : 0 < A) (hf : ∀ i, i ≠ 0 → ‖f i x‖ < A) (a : 𝓡) :
    ‖eval x a f - f 0 x‖ < A := by
  classical
  have hs : HasSum (fun i : Label => if i = 0 then f 0 x else 0) (f 0 x) :=
    hasSum_ite_eq _ _
  apply hasSum_lt ((hasSum_eval ..).sub hs)
  intro i
  by_cases hi : i = 0
  · simpa [hi] using hA
  · simpa [hi] using hf i hi

lemma eval_real_norm {f : Packet b} (hf : star f = f) (x) (a : 𝓡) :
    ‖cre (eval x a f)‖ = ‖eval x a f‖ := by
  have h : star (eval x a f) = eval x a f := by rw [← eval_star, hf]
  rw [norm_eq_max, star_eq_iff.mp h, norm_zero, max_eq_left (norm_nonneg _)]

end
end Packet

namespace LayerCharging

variable [Scale] [Params] [FarApart]

section
variable [MovingLoop]

namespace Positive

variable {d : Dial} {g : Echo} (h : Positive d g) {x : EchoPt}
include h

lemma close (hx : x ∈ drum.dom) (a : 𝓡) :
    ‖Packet.eval x a g - g 0 x‖ < ‖g 0 x‖ :=
  Packet.eval_other ((Real.exp_pos _).trans_le (h.lower hx)) (fun _ => h.lt hx) a

lemma eval_norm (hx : x ∈ drum.dom) (a : 𝓡) :
    ‖Packet.eval x a g‖ = ‖g 0 x‖ := by
  trop [h.close hx a]

lemma eval_pos (hr : star g = g) (hx : x ∈ drum.dom) (a : 𝓡) :
    0 < cre (Packet.eval x a g) := by
  have e := (norm_cre_le _).trans_lt (h.close hx a)
  rw [map_sub, ← h.eval_norm hx a, ← Packet.eval_real_norm hr] at e
  exact (sub_lt_self_iff _).mp (col_lt (h.pos hx).le (by rw [norm_sub_rev]; trop [e]))

end Positive

end

/-! ### Off-angle transfer -/

theorem Dial.eventually_off (d : Dial) {x} (hx : x ∈ plain.dom) (hn : x.2 ∉ d.ang) :
    ∀ᶠ y in 𝓝 x, y ∈ plain.dom ∧ y.2 ∉ d.ang :=
  (plain.isOpen.eventually_mem hx).and
    (continuous_snd.continuousAt (d.ang_closed.isOpen_compl.mem_nhds hn))

namespace Aside
variable {d : Dial} {f g : Echo} {u v h : Plain}

theorem sample (hf : Aside d f u) (hh : ‖h‖ ≤ scalePowerNorm 3)
    {x} (hx : x ∈ plain.dom) (hn : x.2 ∉ d.ang) :
    Packet.ev x (d.sample h f) = Pack.embed (u x) :=
  (d.sample_apply hh _ hx).trans (hf hx hn _)

theorem dq (hf : Aside d f u) (hh : ‖h‖ ≤ scalePowerNorm 3)
    {x} (hx : x ∈ plain.dom) (hn : x.2 ∉ d.ang) :
    Packet.ev x (dqS (d.sample h f)) = Pack.embed (dqP u x) := by
  rw [← audible_apply _ hx, ← dqS_audible]
  refine Packet.ev_pd_germ (to_mike hx) ?_ _
  exact (d.eventually_off hx hn).mono fun _ ⟨hy, ho⟩ =>
    (hf.sample hh hy ho).trans (audible_apply _ hy).symm

theorem avg (hf : Aside d f u)
    {x} (hx : x ∈ plain.dom) (hn : x.2 ∉ d.ang) : d.avg f x = u x := by
  have h : ‖d.avg (f - call u) x‖ ≤ 0 := d.norm_avg_at _ hx fun α => by
    rw [← Packet.ev_apply, RingHom.map_sub, call_apply _ (echo_mem hx α), hf hx hn, sub_self,
      Pack.zero_apply, norm_zero]
  rw [norm_le_zero_iff, map_sub, Dial.avg_call, TrigonometricField.sub_apply, sub_eq_zero] at h
  exact h

theorem pd_avg (hf : Aside d f u)
    {x} (hx : x ∈ plain.dom) (hn : x.2 ∉ d.ang) (v) :
    TrigonometricField.pd v (d.avg f) x = TrigonometricField.pd v u x :=
  TrigonometricField.pd_congr hx hx ((d.eventually_off hx hn).mono fun _ ⟨hy, ho⟩ => hf.avg hy ho) v

private lemma add (hf : Aside d f u) (hg : Aside d g v) : Aside d (f + g) (u + v) :=
  fun _ hx hn α => by rw [RingHom.map_add, hf hx hn α,
    hg hx hn α, TrigonometricField.add_apply, RingHom.map_add]

private lemma mul (hf : Aside d f u) (hg : Aside d g v) : Aside d (f * g) (u * v) :=
  fun _ hx hn α => by rw [RingHom.map_mul, hf hx hn α,
    hg hx hn α, TrigonometricField.mul_apply, RingHom.map_mul]

private lemma one : Aside d 1 1 :=
  fun _ _ _ _ => by rw [RingHom.map_one, TrigonometricField.one_apply, RingHom.map_one]

private lemma smul (a : 𝓡) (hf : Aside d f u) : Aside d (a • f) (a • u) :=
  fun _ hx hn α => by
    rw [TrigonometricField.smul_apply, Pack.embed_eq, Pack.single_smul, ← Pack.embed_eq, ← hf hx hn α]
    exact Pack.ext (fun _ => rfl)

end Aside

variable [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] {d : Dial} {slow : Bool}

theorem ClearEcho.aside {f} (hf : ClearEcho slow d f) : Aside d f (d.avg f) :=
  fun _ hx hn => hf.off hx hn

section
variable {f : Echo} {u : Plain} {c : Coeff}

theorem Aside.vel (hf : Aside d f u) (hc : Co.All (Voice slow d) c) :
    Aside d (c.vel f) ((c.map d.avg).vel u) :=
  ((Aside.one.add hc.1.aside).mul hf).add hc.2.1.aside

theorem Aside.flux (hf : Aside d f u) (hc : Co.All (Voice slow d) c) :
    Aside d (c.flux f) ((c.map d.avg).flux u) := by
  rw [Co.flux, Co.flux, sq, sq]
  exact ((((Aside.one.add hc.1.aside).mul (hf.mul hf)).smul _).add (hc.2.1.aside.mul hf)).add
    hc.2.2.aside

/-- Export the Hamiltonian through identity to angle-free variables
at a point off-angle. Assumes the sampled identity in its stress-free
form at this point. -/
theorem Aside.transfer_flux
    {h : Plain} (hf : Aside d f u) (hh : ‖h‖ ≤ scalePowerNorm 3)
    (hc : Co.All (Voice slow d) c)
    {x} (hx : x ∈ plain.dom) (hn : x.2 ∉ d.ang)
    (eqn : Packet.ev x (dqS (d.sample h (c.flux f))) =
      Packet.ev x (d.sample h (c.vel f) * dqS (d.sample h f))) :
    dqP ((c.map d.avg).flux u) x = (c.map d.avg).vel u x * dqP u x := by
  rw [(hf.flux hc).dq hh hx hn, RingHom.map_mul, hf.dq hh hx hn,
    (hf.vel hc).sample hh hx hn, ← RingHom.map_mul] at eqn
  simpa only [Pack.embed_eq, Pack.single_self] using congrArg (fun p => p 0) eqn

end

section Seams
variable [Choir] [Protocol] [Play] [Riff] [PlayPrice]
variable {F G : Face} {h k : Plain} {f g : Echo} {p : SkinPt} {e : 𝓡}

theorem ClearEcho.ev_sample_face
    (hf : ClearEcho slow F.dial f) (hh : ‖h‖ ≤ scalePowerNorm 3)
    (hy : F.y ∈ yBand.dom) (hp : p ∈ skin.dom) (he : ‖e‖ ≤ qBand.margin) :
    Packet.ev (F.pt p e) (F.dial.sample h f) = Pack.embed (F.dial.avg f (F.pt p e)) :=
  hf.aside.sample hh (Face.pad hy hp he) (PlayPrice.face_off _ he)

theorem Seam.ev_sample (hs : Seam F G f g) (hk : Kiss F G)
    (hf : ClearEcho slow F.dial f) (hh : ‖h‖ ≤ scalePowerNorm 3)
    (hg : ClearEcho slow G.dial g) (hh' : ‖k‖ ≤ scalePowerNorm 3)
    (hp : p ∈ skin.dom) (he : ‖e‖ ≤ qBand.margin) :
    Packet.ev (F.pt p e) (F.dial.sample h f) = Packet.ev (G.pt p e) (G.dial.sample k g) := by
  rw [hf.ev_sample_face hh hk.y_left hp he, hg.ev_sample_face hh' hk.y_right hp he, hs p hp e he]

theorem Face.At.ev_sample {u} (ha : F.At f u)
    (hf : ClearEcho slow F.dial f) (hh : ‖h‖ ≤ scalePowerNorm 3)
    (hy : F.y ∈ yBand.dom) (hp : p ∈ skin.dom) :
    Packet.ev (F.pt p 0) (F.dial.sample h f) = Pack.embed (u p) := by
  rw [hf.ev_sample_face hh hy hp Face.center_mem, ha p hp]

end Seams

variable [Layout] [Skyline] [Choir] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Mallet]

section
omit [MovingLoop.Wind] [MovingLoop.Room]
variable {b : Block} {i : Strip} {m : Echo} {c : 𝓡} {g : Coeff} {n : Note}

lemma Report.dq_u (r : Report slow b i m c g n)
    {x} (hx : x ∈ plain.dom) (hn : x.2 ∉ (dial b i).ang) :
    Packet.ev x (dqS (n.hear b i n.u)) = Pack.embed (dqP n.ub x) :=
  r.u_off.dq r.sync.norm hx hn

lemma Report.dq_vacuum (r : Report slow b i m c g n)
    {x} (hx : x ∈ plain.dom) (hn : x.2 ∉ (dial b i).ang) (hv : Skyline.thread b i x.2 = 0) :
    Packet.ev x (dqS (n.hear b i n.u)) = 0 := by
  rw [r.dq_u hx hn, r.verified.vacuum hx hv, RingHom.map_zero]

end

/-- On the night part of a shore strip, at materials starting from a zero
momentum, the sampled momentum has zero derivative through the layer,
in the absence of stress. -/
lemma Reel.Through.dq_night
    [Meter] [Protocol]
    {l : Load} {t : Trace} {b : Block} {i : Strip} {d : Reel} {m : Echo} {c : 𝓡}
    (s : Reel.Through l t b i d)
    (r : Report slow b i m c d.co d.note)
    (h : Co.All (Voice slow (dial b i)) d.co)
    (h0 : l.1 = 0)
    {x} (hx : x ∈ plain.dom) (hn : x.2 ∉ (dial b i).ang)
    (hy : Skyline.night b i x.2 ≠ 0) (hz : Skyline.gamma b i x.2 = 0) :
    Packet.ev x (dqS (d.hear b i d.note.u)) = 0 := by
  have eqn := s.dq_flux
  rw [h0, zero_smul, add_zero] at eqn
  have e : dqP d.note.ub x = 0 := by
    refine r.blank.ub_flat hx.1.2 hx.2 hy hz (fun p hp => ?_) x.1.1 hx.1.1
    exact r.u_off.transfer_flux r.sync.norm h ⟨⟨hp, hx.1.2⟩, hx.2⟩ hn (congrArg _ eqn)
  rw [Reel.hear, r.dq_u hx hn, e, RingHom.map_zero]

end LayerCharging
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
