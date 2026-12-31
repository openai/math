module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Statement
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.Analysis.AsymptoticField.Hyperfinite.Timeline
import OAI.Analysis.AsymptoticField.AnalyticDisc.DCoeffDisc


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Tip.PrescribedStep

open Function Set Analysis.AsymptoticField Metric
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale]

section
variable [Params]

/-- Caps of a piece on the absolute timeline; no normalization or tails. -/
structure Shot (r Q : ℝ) (f : PrescribedStep) : Prop where
  ni_p : NearlyInternal (uncurry f.p)
  ni_cmd : NearlyInternal f.cmd
  pose t : Pose r (f.p t)
  wave t x : ‖f.p t x‖ ≤ cabin →
    HasDerivAt (fun s => f.p s x) (VJet.ceval (f.cmd t) (f.p t x)) t
  span_p x : Span Q⁻¹ (fun t => f.p t x)
  span_cmd : Span Q⁻¹ f.cmd
  cost t : ‖f.cmd t‖ ≤ Q
  one : 1 ≤ Q

structure Clip (r Q : ℝ) (f : PrescribedStep) : Prop extends Shot r Q f where
  before {t} : t ≤ 0 → f.p t = f.p 0 ∧ f.cmd t = 0
  after {t} : 1 ≤ t → f.p t = f.p 1 ∧ f.cmd t = 0

end

def rotate (g : O2) (f : PrescribedStep) : PrescribedStep where
  p t := conjugate g (f.p t)
  cmd t := VJet.crotate g.mat (f.cmd t)

/-- Substitution of an affine time change of slope a. -/
def retime (c : 𝓡 → 𝓡) (a : 𝓡) (f : PrescribedStep) : PrescribedStep where
  p t := f.p (c t)
  cmd t := a • f.cmd (c t)

def reverse (f : PrescribedStep) : PrescribedStep :=
  retime (fun t => 1 - t) (-1) f

def place (T : Timeline) (i : Hyper ℕ) (f : PrescribedStep) : PrescribedStep :=
  retime (T.phase i) (T.dur i)⁻¹ f

def cat (T : Timeline) (F : Hyper ℕ → PrescribedStep) : PrescribedStep where
  p := T.glue (fun i => (place T i (F i)).p)
  cmd := T.glue (fun i => (place T i (F i)).cmd)

theorem rotate_p (f : PrescribedStep) g t : (rotate g f).p t = conjugate g (f.p t) := rfl

/-! ## Operations in families -/

namespace NITracks
variable {J : Type} {J₀ : ℕ → Type} [Model J J₀] {S : Set J} {F : J → PrescribedStep}

theorem const [Params] {r Q} {f : PrescribedStep} (h : Shot r Q f) :
    NITracks S (fun _ => f) :=
  ⟨h.ni_p.liftRight, h.ni_cmd.liftRight⟩

theorem cmd_ni [HarmColAlgebra] {g : J → O2} {z : J → Col (VJet 2)}
    (ng : NearlyInternalOn g S) (nz : NearlyInternalOn z S) :
    NearlyInternalOn (fun j => VJet.crotate ((g j).mat) (z j)) S := by
  have h := (VJet.regular_crotate 2).ni
  -- Abstract to reduce definitional equality work.
  generalize VJet.crotate = f at *
  exact h.after ((O2.ni_mat.after ng).prod nz)

theorem rotate [HarmColAlgebra] (h : NITracks S F)
    {g : J → O2} (ng : NearlyInternalOn g S) :
    NITracks S (fun j => PrescribedStep.rotate (g j) (F j)) where
  ni_p :=
    have n := ng.liftLeft (t := (univ : Set (𝓡 × AsymptoticVector3)))
    (NearlyInternalOn.actO2 n) (h.app NearlyInternalOn.id.fst NearlyInternalOn.id.snd.fst
      (NearlyInternalOn.actO2 (NearlyInternalOn.inv_o2 n) NearlyInternalOn.id.snd.snd)
      (fun _ hz => hz.1))
  ni_cmd := cmd_ni ng.liftLeft h.ni_cmd

theorem reverse (h : NITracks S F) : NITracks S (fun j => (F j).reverse) where
  ni_p := h.app NearlyInternalOn.id.fst
    ((NearlyInternalOn.const _).sub NearlyInternalOn.id.snd.fst) NearlyInternalOn.id.snd.snd
    (fun _ hz => hz.1)
  ni_cmd := (NearlyInternalOn.const _).smul
    (h.cmd NearlyInternalOn.id.fst ((NearlyInternalOn.const _).sub NearlyInternalOn.id.snd)
    (fun _ hz => hz.1))

theorem bit {F : Bool → J → PrescribedStep} (h : ∀ k, NITracks S (F k))
    {b : J → Bool} (nb : NearlyInternalOn b S) :
    NITracks S (fun j => F (b j) j) where
  ni_p := by
    refine NearlyInternalOn.bool_cases nb.liftLeft .mv fun k =>
      ((h k).ni_p.mono (fun _ hz => hz.1)).congr (fun z hz => ?_)
    rw [hz.2]
  ni_cmd := by
    refine NearlyInternalOn.bool_cases nb.liftLeft .mv fun k =>
      ((h k).ni_cmd.mono (fun _ hz => hz.1)).congr (fun z hz => ?_)
    rw [hz.2]

end NITracks

namespace Variation
variable {F : 𝓡 → PrescribedStep}

theorem rotate (h : Variation F) (g : O2) : Variation (fun z => PrescribedStep.rotate g (F z)) where
  disc t x := (h.disc t _).map g.act
  cmd t := (h.cmd t).map _
  plot t := by
    refine ⟨fun x _ => (h.disc t _).map g.act, fun x y hx hy z hz => ?_⟩
    rw [rotate_p, rotate_p, gap_rotate, gap_rotate]
    exact (h.plot t).pair _ _ (by rwa [O2.norm_act]) (by rwa [O2.norm_act]) z hz

theorem reverse (h : Variation F) : Variation (fun z => (F z).reverse) :=
  ⟨fun _ => h.plot _, fun _ => h.disc _, fun _ => (Disc.const _).smul (h.cmd _)⟩

theorem cat {T : Timeline} {F : Hyper ℕ → 𝓡 → PrescribedStep}
    (h : ∀ i, i < T.n → Variation (F i)) :
    Variation (fun z => PrescribedStep.cat T (fun i => F i z)) where
  plot t := (h _ (T.idx_lt t)).plot _
  disc t := (h _ (T.idx_lt t)).disc _
  cmd t := (Disc.const _).smul ((h _ (T.idx_lt t)).cmd _)

end Variation

/-! ## Clip bounds -/

section
variable [Params] {r Q Q' : ℝ} {f : PrescribedStep}

theorem Clip.rotate [HarmColAlgebra] (d : Clip r Q f) (g : O2) :
    Clip r Q (PrescribedStep.rotate g f) where
  ni_p := NearlyInternalOn.actO2 (NearlyInternalOn.const g)
    (d.ni_p.after (NearlyInternalOn.id.fst.prod
      (NearlyInternalOn.actO2 (NearlyInternalOn.const g⁻¹) NearlyInternalOn.id.snd)))
  ni_cmd := NITracks.cmd_ni (NearlyInternalOn.const g) d.ni_cmd
  pose t := (d.pose t).rotate g
  wave t x hx := by
    simp only [PrescribedStep.rotate, conjugate, O2.norm_act] at hx ⊢
    rw [VJet.ceval_crotate g.transpose_mat_mul, O2.transpose_mat,
      O2.mulVec_mat, O2.mulVec_mat, O2.inv_act_cancel]
    exact g.act.hasFDerivAt.comp_hasDerivAt t (d.wave _ _ hx)
  span_p _ := (d.span_p _).map g.act
  span_cmd := d.span_cmd.map (VJet.crotate g.mat)
  cost t :=
    ((VJet.crotate g.mat).le_of_opNorm_le (VJet.norm_crotate 2 g.transpose_mat_mul)
      (f.cmd t)).trans ((one_mul _).trans_le (d.cost t))
  one := d.one
  before ht :=
    ⟨congrArg (conjugate g) (d.before ht).1, by simp [PrescribedStep.rotate, (d.before ht).2]⟩
  after ht :=
    ⟨congrArg (conjugate g) (d.after ht).1, by simp [PrescribedStep.rotate, (d.after ht).2]⟩

section
variable [HarmCol]

theorem Shot.retime (d : Shot r Q f) (c : 𝓡 → 𝓡) (a : 𝓡)
    (e : ∀ x y, c x - c y = (x - y) * a)
    (ha : 1 ≤ ‖a‖) (b : ‖a‖ * Q = Q') :
    Shot r Q' (PrescribedStep.retime c a f) := by
  have ec : c = fun x => x * a + c 0 :=
    funext fun x => sub_eq_iff_eq_add.mp ((e x 0).trans (by rw [sub_zero]))
  have nc : NearlyInternal c := by
    rw [ec]
    exact (NearlyInternalOn.id.mul (NearlyInternalOn.const _)).add (NearlyInternalOn.const _)
  have rc : Span Q'⁻¹ c := by
    rw [ec]
    exact fun _ => (RigOn.id.mul (RigOn.const _)).add (RigOn.const _)
  have gap x y (hx : ‖x - y‖ < Q'⁻¹) : ‖c x - c y‖ < Q⁻¹ := by
    rw [e, norm_mul, ← lt_div_iff₀ (zero_lt_one.trans_le ha), div_eq_mul_inv,
      ← mul_inv_rev, b]
    exact hx
  exact {
    ni_p := d.ni_p.after ((nc.after NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd)
    ni_cmd := (NearlyInternalOn.const a).smul (d.ni_cmd.after nc)
    pose t := d.pose (c t)
    span_p x := (d.span_p x).comp rc gap
    span_cmd := (d.span_cmd.comp rc gap).map (a • ContinuousLinearMap.id ..)
    cost t := (norm_smul a (f.cmd (c t))).trans_le
      ((mul_le_mul_of_nonneg_left (d.cost _) (norm_nonneg a)).trans_eq b)
    one := (one_le_mul_of_one_le_of_one_le ha d.one).trans_eq b
    wave t x hx := by
      simp only [PrescribedStep.retime, VJet.ceval_smul]
      have dc : HasDerivAt c a t := by
        rw [ec]
        simpa only [one_mul] using (((hasDerivAt_id' t).mul_const a).add_const (c 0))
      exact (d.wave (c t) x hx).scomp t dc }

theorem Clip.reverse (d : Clip r Q f) : Clip r Q f.reverse where
  toShot := d.toShot.retime _ _ (by intros; simp) (by simp) (by simp)
  before {t} ht := by
    obtain ⟨hp, hc⟩ := d.after (t := 1 - t) (le_sub_iff_add_le.mpr (add_le_of_nonpos_right ht))
    simp [PrescribedStep.reverse, retime, hp, hc]
  after {t} ht := by
    obtain ⟨hp, hc⟩ := d.before (sub_nonpos.mpr ht)
    simp [PrescribedStep.reverse, retime, hp, hc]

end

theorem Clip.cab [FarApart] (d : Clip r Q f) (hq : Q ≤ te 1)
    (h : f.p 0 = id) : Cab f := by
  have w := width_eq.trans_le (inv_anti₀ (zero_lt_one.trans_le d.one) hq)
  have ps : Span (te (-1)) (fun z : 𝓡 × AsymptoticVector3 => f.p z.1 z.2 - z.2) :=
    Span.joint (H := fun t x => f.p t x - x)
      (fun x => ((d.span_p x).mono w).sub (.const x))
      (fun t => (d.pose t).span.sub .id)
      (fun t x => (d.pose t).fee x)
  have np := d.ni_p.sub NearlyInternalOn.id.snd
  have qs := d.span_cmd.mono w
  have pos : 0 < te (-1) := Real.exp_pos _
  have reg := (ps.reg pos np).add RegularOn.id.snd
  exact {
    reg := reg.congr (fun _ _ => (sub_add_cancel ..).symm)
    regular_cmd := qs.reg pos d.ni_cmd
    joint := ps.jet pos np (fun z => (d.pose z.1).fee z.2)
    rate_cmd := qs.jet pos d.ni_cmd (fun t => (d.cost t).trans hq)
    start ht := (d.before ht).1.trans h
    stop ht := (d.after ht).1
    quiet {t} ht :=
      (le_or_gt t 0).elim (fun hu => (d.before hu).2)
        (fun hu => (d.after (le_of_not_gt fun hv => ht ⟨hu, hv⟩)).2)
    wave := d.wave }

end

/-! ## Concatenation

`Splice` gives matching seams under uniform cost and slot growth,
hence (given NI family) clip bounds for `cat`:

* retime each clip to a global piece on the absolute timeline;
* pointwise (including at seams), the result agrees locally, to the whole
  new rigidity width, with such a piece;
* indeed germs at seams are stationary, since constant on one side (the
  tail) gives constant on the ball that close.

Also works in families (`NITracks`, `Variation`).
-/

structure Ticks (T : Timeline) (L : ℝ) : Prop where
  start : T.t 0 = 0
  stop : T.t T.n = 1
  one : 1 ≤ L
  dur {i} : i < T.n → ‖T.dur i‖ = L⁻¹

structure Splice [Params] (r Q L : ℝ) (T : Timeline) (F : Hyper ℕ → PrescribedStep) : Prop where
  ticks : Ticks T L
  clips {i} : i < T.n → Clip r Q (F i)
  seam {i} : i + 1 < T.n → (F i).p 1 = (F (i + 1)).p 0

variable {T : Timeline} {L : ℝ} {i : Hyper ℕ}
variable [Params] {r Q : ℝ} {F : Hyper ℕ → PrescribedStep}

namespace Splice

theorem one (s : Splice r Q L T F) : 1 ≤ L * Q :=
  one_le_mul_of_one_le_of_one_le s.ticks.one (s.clips T.pos).one

theorem left (s : Splice r Q L T F) (hi : i < T.n) (t : 𝓡) (ht : t ≤ T.t i) :
    (place T i (F i)).p t = (F i).p 0 ∧ (place T i (F i)).cmd t = 0 := by
  have b := (s.clips hi).before (t := T.phase i t)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (T.dur_pos hi).le)
  exact ⟨b.1, by simp [place, retime, b.2]⟩

theorem right (s : Splice r Q L T F) (hi : i < T.n) (t : 𝓡) (ht : T.t (i + 1) ≤ t) :
    (place T i (F i)).p t = (F i).p 1 ∧ (place T i (F i)).cmd t = 0 := by
  have b := (s.clips hi).after (t := T.phase i t)
    ((one_le_div (T.dur_pos hi)).mpr (sub_le_sub ht le_rfl))
  exact ⟨b.1, by simp [place, retime, b.2]⟩

private abbrev frame (f : PrescribedStep) (t : 𝓡) := (f.p t, f.cmd t)

private theorem edge (s : Splice r Q L T F) (hi : i + 1 < T.n) :
    frame (place T i (F i)) (T.t (i + 1)) =
      frame (place T (i + 1) (F (i + 1))) (T.t (i + 1)) :=
  let l := s.right ((Hyper.lt_hsucc i).trans hi) _ le_rfl
  let d := s.left hi _ le_rfl
  Prod.ext (l.1.trans ((s.seam hi).trans d.1.symm)) (l.2.trans d.2.symm)

private theorem row (s : Splice r Q L T F) (hi : i < T.n) {t} (ht : t ∈ T.row i) :
    frame (cat T F) t = frame (place T i (F i)) t :=
  T.glue_eq_row (f := fun j => frame (place T j (F j))) (fun _ => s.edge) hi ht

theorem stamp (s : Splice r Q L T F) (hi : i < T.n) {t} (ht : t ∈ Icc (0 : 𝓡) 1) :
    (cat T F).p (T.stamp i t) = (F i).p t := by
  have h := s.row hi (T.seg_row (T.stamp_mem hi ht))
  exact (congrArg Prod.fst h).trans (congrArg (F i).p (T.phase_stamp hi _))

theorem start (s : Splice r Q L T F) : (cat T F).p 0 = (F 0).p 0 := by
  simpa only [Timeline.stamp_zero, s.ticks.start] using
    s.stamp T.pos (left_mem_Icc.mpr zero_le_one)

theorem stop (s : Splice r Q L T F) :
    (cat T F).p 1 = (F T.last).p 1 := by
  simpa only [Timeline.stamp_one, T.last_add, s.ticks.stop] using
    s.stamp T.last_lt (right_mem_Icc.mpr zero_le_one)

variable [HarmCol]

private theorem shot (s : Splice r Q L T F) (hi : i < T.n) :
    Shot r (L * Q) (place T i (F i)) := by
  have b : ‖(T.dur i)⁻¹‖ = L := by rw [norm_inv, s.ticks.dur hi, inv_inv]
  apply (s.clips hi).toShot.retime _ _ _ (s.ticks.one.trans_eq b.symm) (by rw [b])
  intro x y
  rw [T.phase_sub_phase, div_eq_mul_inv]

private theorem across (s : Splice r Q L T F) (hi : i + 1 < T.n)
    {t} (ht : ‖t - T.t (i + 1)‖ < (L * Q)⁻¹) :
    frame (place T i (F i)) t = frame (place T (i + 1) (F (i + 1))) t := by
  have hj := (Hyper.lt_hsucc i).trans hi
  have u := s.shot hj
  have v := s.shot hi
  apply Prod.ext
  · funext x
    have l := (u.span_p x _).flat (.inr (fun _ h => congrFun (s.right hj _ h).1 x)) ht
    have r := (v.span_p x _).flat (.inl (fun _ h => congrFun (s.left hi _ h).1 x)) ht
    exact l.trans ((congrFun (s.seam hi) x).trans r.symm)
  · exact ((u.span_cmd _).flat (.inr (fun _ h => (s.right hj _ h).2)) ht).trans
      ((v.span_cmd _).flat (.inl (fun _ h => (s.left hi _ h).2)) ht).symm

private theorem local_eq (s : Splice r Q L T F) {t u} (hu : u ∈ ball t (L * Q)⁻¹) :
    frame (cat T F) u = frame (place T (T.idx t) (F (T.idx t))) u := by
  have lp := zero_lt_one.trans_le s.ticks.one
  have k : T.Fits (L * Q)⁻¹ :=
    ⟨inv_pos.mpr (zero_lt_one.trans_le s.one), fun i hi =>
      (inv_anti₀ lp (le_mul_of_one_le_right lp.le (s.clips hi).one)).trans_eq
        (s.ticks.dur hi).symm⟩
  exact k.glue_ball (f := fun j => frame (place T j (F j)))
    (fun _ hj _ => s.across hj) (T.idx_lt _) (T.row_idx _) hu

end Splice

theorem NITracks.cat {J : Type} {J₀ : ℕ → Type} [Model J J₀] {D : Set J}
    {F : J → Hyper ℕ → PrescribedStep} (s : ∀ j ∈ D, Splice r Q L T (F j))
    (n : NITracks (D ×ˢ Iio T.n) (fun z => F z.1 z.2)) :
    NITracks D (fun j => PrescribedStep.cat T (F j)) where
  ni_p := by
    apply T.niOn_idx_row (f := fun i z => (place T i (F z.1 i)).p z.2.1 z.2.2)
      NearlyInternalOn.id.snd.fst
    · exact n.app (NearlyInternalOn.id.snd.fst.prod NearlyInternalOn.id.fst)
        (T.niOn_phase NearlyInternalOn.id.fst NearlyInternalOn.id.snd.snd.fst (fun _ h => h.1))
        NearlyInternalOn.id.snd.snd.snd (fun _ h => ⟨h.2.1.1, h.1⟩)
    · intro i hi z hz e
      rw [e]
      exact congrFun (congrArg Prod.fst ((s z.1 hz.1).edge hi)) _
  ni_cmd := by
    apply T.niOn_idx_row (f := fun i z => (place T i (F z.1 i)).cmd z.2) NearlyInternalOn.id.snd
    · exact ((T.niOn_dur.inv (fun _ h => (T.dur_pos h).ne')).comp NearlyInternalOn.id.fst
        (fun _ h => h.1)).smul
        (n.cmd (NearlyInternalOn.id.snd.fst.prod NearlyInternalOn.id.fst)
          (T.niOn_phase NearlyInternalOn.id.fst NearlyInternalOn.id.snd.snd (fun _ h => h.1))
          (fun _ h => ⟨h.2.1.1, h.1⟩))
    · intro i hi z hz e
      rw [e]
      exact congrArg Prod.snd ((s z.1 hz.1).edge hi)

namespace Splice

open Filter

theorem clip [HarmCol] (s : Splice r Q L T F)
    (n : NITracks (Iio T.n) F) : Clip r (L * Q) (cat T F) := by
  have nc : NITracks (univ : Set 𝓡) (fun _ => cat T F) :=
    NITracks.cat (fun _ _ => s) (n.comp NearlyInternalOn.id.snd (fun _ h => h.2))
  refine {
    ni_p := nc.ni_p.holdLeft (mem_univ 0)
    ni_cmd := nc.ni_cmd.holdLeft (mem_univ 0)
    pose t := (s.shot (T.idx_lt t)).pose t
    span_p x := fun t => ((s.shot (T.idx_lt t)).span_p x t).congr
      (fun _ h => congrFun (congrArg Prod.fst (s.local_eq h).symm) x)
    span_cmd := fun t => ((s.shot (T.idx_lt t)).span_cmd t).congr
      (fun _ h => congrArg Prod.snd (s.local_eq h).symm)
    cost t := (s.shot (T.idx_lt t)).cost t
    one := s.one
    wave := ?_
    before := ?_
    after := ?_ }
  · intro t x hx
    apply ((s.shot (T.idx_lt t)).wave t x hx).congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds t (inv_pos.mpr (zero_lt_one.trans_le s.one))] with u hu
    exact congrFun (congrArg Prod.fst (s.local_eq hu)) x
  · intro t ht
    have h := ht.trans_eq s.ticks.start.symm
    have e := s.row T.pos (T.row_left_of_le h)
    obtain ⟨l, q⟩ := s.left T.pos t h
    exact ⟨(congrArg Prod.fst e).trans (l.trans s.start.symm), (congrArg Prod.snd e).trans q⟩
  · intro t ht
    have h := s.ticks.stop.trans_le ht
    have e := s.row T.last_lt (T.row_right_of_ge h)
    obtain ⟨l, q⟩ := s.right T.last_lt t (by rw [T.last_add]; exact h)
    exact ⟨(congrArg Prod.fst e).trans (l.trans s.stop.symm),
      (congrArg Prod.snd e).trans q⟩

end Splice

end HarmonicTransfer.Tip.PrescribedStep

/-!
## Prepending a compact map (fixed in time)

We can run a clip not starting from the identity but after

* a compact rotor (axial twist), at corresponding spatial cost;
* a tiny compact perturbation, with **no increase** of spatial cost.

The latter rule also works for a plotted family of perturbations:
despite the possible distortion already in the clip, the pair sizes
are unchanged. We prove this by the Lipschitz bound on the *change*.
-/

namespace HarmonicTransfer.Tip.PrescribedStep

open Function Set Analysis.AsymptoticField Metric
open scoped FastCol

variable [Scale] {p q : Map3}

namespace AxialTwist

open O2 hiding conjugate

theorem comp (hp : AxialTwist p) (hq : AxialTwist q) : AxialTwist (p ∘ q) where
  commutes _ _ := by rw [comp_apply, comp_apply, hq.commutes, hp.commutes]
  rotates x := by
    obtain ⟨a, h⟩ := hp.rotates (q x)
    obtain ⟨b, g⟩ := hq.rotates x
    exact ⟨a + b, by rw [comp_apply, h, g]; unfold O2.rotate; rw [proper_add, mul_act]⟩

theorem prop (hp : AxialTwist p) (θ) : conjugate (O2.proper θ) p = p := by
  funext x
  rw [conjugate, ← hp.commutes, act_inv_cancel]

theorem rotate (hp : AxialTwist p) (g : O2) : AxialTwist (conjugate g p) where
  commutes _ _ := by
    unfold conjugate
    apply g⁻¹.injective_act
    rw [inv_act_cancel, O2.act_rotate g⁻¹, hp.commutes,
      O2.act_rotate g⁻¹, inv_act_cancel]
  rotates x := by
    obtain ⟨a, h⟩ := hp.rotates (g⁻¹.act x)
    exact ⟨g.sign * a, by rw [conjugate, h, O2.act_rotate, act_inv_cancel]⟩

theorem fixed (hp : AxialTwist p) {g} (wg : Wander g) (z : 𝓡) :
    conjugate (g z) p = conjugate (g 0) p := by
  obtain ⟨h, θ, -, -, rfl⟩ := wg
  rw [rotate_mul, (hp.rotate h).prop, rotate_mul, (hp.rotate h).prop]

theorem orbit (hp : AxialTwist p) (x y) :
    ∃ θ, ‖x - O2.rotate θ y‖ ≤ ‖p x - p y‖ := by
  obtain ⟨a, r⟩ := hp.rotates x
  obtain ⟨b, s⟩ := hp.rotates y
  refine ⟨-a + b, ?_⟩
  unfold O2.rotate
  rw [proper_add, proper_neg, mul_act, r, s, ← O2.norm_sub_act (proper a), act_inv_cancel]

end AxialTwist

structure Pocket (r : ℝ) (p : Map3) : Prop extends Clean p where
  span : Span r⁻¹ p
  outside {x} : 1 < ‖x‖ → p x = x

structure Rotor (r : ℝ) (p : Map3) : Prop extends Pocket r p, AxialTwist p where
  back x y : ‖x - y‖ ≤ r * ‖p x - p y‖

/-- Tiny perturbation with plotted dependence on rotation. -/
structure Ghost (r A : ℝ) (p : Map3) : Prop extends Pocket r p where
  turn {g} : Wander g → ∀ x, Disc (fun z => conjugate (g z) p x)
  bound x : ‖p x - x‖ ≤ A

variable {r A : ℝ}

theorem Pocket.stays (h : Pocket r p) (x) : ‖p x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · refine ⟨fun _ => hx, fun _ => le_of_not_gt fun gt => ?_⟩
    rw [h.bijective.1 (h.outside gt)] at gt
    exact gt.not_ge hx
  · rw [h.outside hx]

theorem Pocket.rotate (h : Pocket r p) (g : O2) : Pocket r (conjugate g p) where
  toClean := h.toClean.rotate g
  span _ := rig_rotate _ (h.span _)
  outside hx := by rw [conjugate, h.outside (by rwa [O2.norm_act]), O2.act_inv_cancel]

theorem Pocket.lip (h : Pocket r p) (hr : 1 ≤ r) (x y) :
    ‖p x - p y‖ ≤ r * ‖x - y‖ := by
  have b z : ‖p z - z‖ ≤ 1 := by
    rcases le_or_gt ‖z‖ 1 with hz | hz
    · exact um_sub ((h.stays z).mpr hz) hz
    · simp [h.outside hz]
  have d := (h.span.sub Span.id).lip (zero_lt_one.trans_le hr) b x y
  rw [sub_sub_sub_comm, one_mul] at d
  exact um_pass d (le_mul_of_one_le_left (norm_nonneg _) hr)

theorem Ghost.rotate (h : Ghost r A p) (g : O2) : Ghost r A (conjugate g p) where
  toPocket := h.toPocket.rotate g
  turn wg x := by simpa only [rotate_mul] using h.turn (wg.right g) x
  bound x := (rotate_drift ..).trans_le (h.bound _)

theorem Rotor.weaken (h : Rotor r p) (hr : 0 < r) {s} (le : r ≤ s) : Rotor s p where
  __ := h
  span := h.span.mono (inv_anti₀ hr le)
  back x y := (h.back x y).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))

theorem Rotor.rotate (h : Rotor r p) (g : O2) : Rotor r (conjugate g p) where
  toPocket := h.toPocket.rotate g
  toAxialTwist := h.toAxialTwist.rotate g
  back x y := by rw [gap_rotate, ← O2.norm_sub_act g⁻¹]; exact h.back ..

theorem Pocket.fixed {p : 𝓡 → Map3} (k : Pocket r q) (d : PosePlot p) :
    PosePlot (fun z => p z ∘ q) :=
  ⟨fun x hx => d.disc _ ((k.stays x).mpr hx),
    fun x y hx hy => d.pair _ _ ((k.stays x).mpr hx) ((k.stays y).mpr hy)⟩

def after (f : PrescribedStep) (p : Map3) : PrescribedStep := ⟨fun t => f.p t ∘ p, f.cmd⟩

theorem after_p (f p t) : (after f p).p t = f.p t ∘ p := rfl

theorem after_id (f) : after f id = f := rfl

theorem NITracks.after {J : Type} {J₀ : ℕ → Type} [Model J J₀] {D : Set J}
    {f : J → PrescribedStep} {q : J → Map3} (h : NITracks D f)
    (n : NearlyInternalOn (uncurry q) (D ×ˢ univ)) :
    NITracks D (fun j => (f j).after (q j)) :=
  ⟨h.app NearlyInternalOn.id.fst NearlyInternalOn.id.snd.fst
    (n.comp (NearlyInternalOn.id.fst.prod NearlyInternalOn.id.snd.snd) fun _ h => ⟨h.1, trivial⟩)
    (fun _ h => h.1), h.ni_cmd⟩

theorem Variation.fixed {f : 𝓡 → PrescribedStep} (h : Variation f) (k : Pocket r q) :
    Variation (fun z => (f z).after q) where
  disc _ _ := h.disc _ _
  plot t := k.fixed (h.plot t)
  cmd := h.cmd

variable [Params] {f : PrescribedStep} {Q : ℝ}

theorem Clip.pref {s} (h : Clip s Q f) (n : NearlyInternal q)
    (u : ∀ t, Pose r (f.p t ∘ q)) : Clip r Q (f.after q) where
  ni_p := h.ni_p.after (NearlyInternalOn.id.fst.prod (n.after NearlyInternalOn.id.snd))
  ni_cmd := h.ni_cmd
  pose := u
  wave _ _ := h.wave _ _
  span_p _ := h.span_p _
  span_cmd := h.span_cmd
  cost := h.cost
  one := h.one
  before ht := ⟨congrArg (fun z => z ∘ q) (h.before ht).1, (h.before ht).2⟩
  after ht := ⟨congrArg (fun z => z ∘ q) (h.after ht).1, (h.after ht).2⟩

variable [FarApart]

theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Pose.rotor
    (h : Pose 1 p) (k : Rotor r q)
    (one : 1 ≤ r) (upper : r ≤ te 1) :
    Pose r (p ∘ q) where
  toClean := h.toClean.comp k.toClean
  toShell := h.toShell.congr (fun _ hx => congrArg p (k.outside hx))
  one := one
  upper := upper
  stays _ := (h.stays _).trans (k.toPocket.stays _)
  rig {x} hx := by
    refine (h.rig ((k.toPocket.stays x).mpr hx)).comp (k.span x) (fun y hy => ?_)
    rw [mem_ball_iff_norm] at hy ⊢
    exact (k.toPocket.lip one y x).trans_lt
      ((mul_lt_mul_of_pos_left hy (zero_lt_one.trans_le one)).trans_eq
        (by rw [inv_one, mul_inv_cancel₀ (zero_lt_one.trans_le one).ne']))
  back hx hy := by
    rw [comp_apply, comp_apply, h.iso ((k.toPocket.stays _).mpr hx)
      ((k.toPocket.stays _).mpr hy)]
    exact k.back ..
  orbit hx hy := by
    rw [comp_apply, comp_apply, h.iso ((k.toPocket.stays _).mpr hx)
      ((k.toPocket.stays _).mpr hy)]
    exact k.toAxialTwist.orbit ..
  turn {g} wg := by
    have e z : conjugate (g z) (p ∘ q) =
        conjugate (g z) p ∘ conjugate (g 0) q := by
      rw [rotate_comp, k.toAxialTwist.fixed wg z]
    simp only [e]
    exact (k.toPocket.rotate (g 0)).fixed (h.turn wg)

theorem Clip.rotor (h : Clip 1 Q f) (k : Rotor r q) (one : 1 ≤ r) (upper : r ≤ te 1) :
    Clip r Q (f.after q) :=
  h.pref k.reg.ni fun t => (h.pose t).rotor k one upper

namespace Ghost

variable (k : Ghost r A q) (lt : A ≤ te (-4)) (h : Pose r p)

include k lt h

theorem near (x) : q x ∈ ball x r⁻¹ := by
  rw [mem_ball_iff_norm]
  refine ((k.bound x).trans lt).trans_lt (lt_of_lt_of_le ?_ (inv_anti₀ h.pos h.upper))
  rw [← width_eq]
  exact Real.exp_lt_exp.mpr (by separate)

theorem rig {x} (hx : ‖x‖ ≤ 1) : RigOn (p ∘ q) (ball x r⁻¹) :=
  (h.rig hx).comp (k.span x) fun y hy =>
    (IsUltrametricDist.dist_triangle_max (q y) y x).trans_lt
      (max_lt (k.near lt h y) hy)

theorem diff {x} (hx : ‖x‖ ≤ 1) : ‖p (q x) - p x‖ ≤ te (-3) := by
  refine (h.lips ((k.toPocket.stays x).mpr hx) hx).trans
    ((mul_le_mul h.upper ((k.bound x).trans lt) (norm_nonneg _) (Real.exp_pos _).le).trans ?_)
  unfold te
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by separate)

/-- Distances unchanged despite distortion: Lipschitz-small change on unit ball. -/
theorem pair {x y} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖p (q x) - p (q y)‖ = ‖p x - p y‖ := by
  have nn : 0 ≤ te (-3) := (Real.exp_pos _).le
  have small : te (-3) * r * r < 1 := by
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul h.upper h.upper h.pos.le (Real.exp_pos _).le) nn).trans_lt ?_
    unfold te
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_lt_one_iff.mpr (by separate)
  apply um_eq_rel small
  rw [sub_sub_sub_comm, mul_assoc (te (-3) * r)]
  exact (lip_of_rig h.pos ((k.rig lt h hy).sub (h.rig hy))
    (fun z hz => k.diff lt h (uball hy (inv_le_one_of_one_le₀ h.one) hz))
    (k.diff lt h hx)).trans
    (mul_le_mul_of_nonneg_left (h.back hx hy) (mul_nonneg nn h.pos.le))

end Ghost

theorem ghost_plot {p q : 𝓡 → Map3} (h : ∀ z, ‖z‖ < 1 → Pose r (p z))
    (k : ∀ z, ‖z‖ < 1 → Ghost r A (q z)) (lt : A ≤ te (-4)) (plot : PosePlot p)
    (d : ∀ x, Disc (fun z => q z x)) : PosePlot (fun z => p z ∘ q z) where
  disc x hx :=
    have b : ∀ y ∈ ball x r⁻¹, ‖y‖ ≤ 1 :=
      fun _ => uball hx (inv_le_one_of_one_le₀ (h 0 (by simp)).one)
    disc_diag_of_rigOn (f := p) (fun z hz => (h z hz).rig hx)
      (fun y hy => plot.disc y (b y hy))
      (fun z hz y hy => ((h z hz).stays _).mpr (b y hy))
      (d x) fun z hz => (k z hz).near lt (h z hz) x
  pair x y hx hy z hz :=
    ((k z hz).pair lt (h z hz) hx hy).trans ((plot.pair x y hx hy z hz).trans
      ((k 0 (by simp)).pair lt (h 0 (by simp)) hx hy).symm)

theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Pose.ghost
    (h : Pose r p) (k : Ghost r A q) (lt : A ≤ te (-4)) :
    Pose r (p ∘ q) where
  toClean := h.toClean.comp k.toClean
  toShell := h.toShell.congr (fun _ hx => congrArg p (k.outside hx))
  one := h.one
  upper := h.upper
  stays _ := (h.stays _).trans (k.toPocket.stays _)
  rig hx := k.rig lt h hx
  back hx hy := by
    rw [comp_apply, comp_apply, k.pair lt h hx hy]
    exact h.back hx hy
  orbit hx hy := by
    rw [comp_apply, comp_apply, k.pair lt h hx hy]
    exact h.orbit hx hy
  turn {g} wg := by
    simp only [rotate_comp]
    exact ghost_plot (fun _ _ => h.rotate _) (fun _ _ => k.rotate _) lt
      (h.turn wg) (k.turn wg)

theorem Clip.ghost (h : Clip r Q f) (k : Ghost r A q) (lt : A ≤ te (-4)) :
    Clip r Q (f.after q) :=
  h.pref k.reg.ni fun t => (h.pose t).ghost k lt

theorem Variation.ghost {f : 𝓡 → PrescribedStep} {q : 𝓡 → Map3} (v : Variation f)
    (h : ∀ z, ‖z‖ < 1 → Clip r Q (f z)) (k : ∀ z, ‖z‖ < 1 → Ghost r A (q z))
    (lt : A ≤ te (-4)) (d : ∀ x, Disc (fun z => q z x)) :
    Variation (fun z => (f z).after (q z)) := by
  have plot t : PosePlot (fun z => (f z).p t ∘ q z) :=
    ghost_plot (fun z hz => (h z hz).pose t) k lt (v.plot _) d
  refine ⟨plot, fun t x => ?_, v.cmd⟩
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · exact (plot t).disc x hx
  · exact (v.disc t x).congr fun z hz =>
      congrArg ((f z).p t) ((k z hz).outside hx).symm

end HarmonicTransfer.Tip.PrescribedStep

end

end OAI.MathematicalPhysics.NavierStokes
