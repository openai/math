module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Relay.RelayTicket
import OAI.NumberTheory.Langlands.BlochKato.SR.Lower
import OAI.NumberTheory.Langlands.BlochKato.SR.MintPay
import OAI.Analysis.Langlands.Age.Score.Kernel

/-!
# Pulsing a ticket

A thermal edit at age g earns its intercept less an explicit
deduction using the squared thermal norm. This time the earnings
are *not* shifted for offset degrees: we take a midpoint and halve
the age.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR.Relay

open Analysis.Langlands

open Filter _root_.MeasureTheory
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Spectrum ι} {D : Deck} {L : Layer R D}
variable {A : Relay R D} {w : D.X → R.M.Space}
variable (W : A.Walk w) (H : A.Light L)
variable {s : Slot L}

private def loss {R : Spectrum ι} (g : Age R.G) (N : R.Time → ℝ) : ℝ :=
  ∫ z, g z * R.M.r g z * (N z / 2) ∂TimeGroup.kappa R.G

private theorem cost (s : Slot L) {c : ℝ} (hc : 0 < c) {N} (hN : Continuous N)
    {n : A.Edit}
    (h : ∀ i : s.Place, (H.b i).m.Read
      ((H.b i).band.size (A.age (c • s.f)) n) (N i.z)) :
    Lower A.U (fun i => -(A.B i).deduction (c • s.f) (A.stage n i)) (-loss (c • s.f) N) := by
  let f := c • s.f
  let size (r) := dist (n r) 0 ^ 2 / (A.age f r)^2
  let err (r) := R.M.r f (A.label r) * (N (A.label r) / 2 - size r / 2)
  have hr := R.M.continuous_r f
  have e : Lower A.U (A.collect f err) 0 := H.detect s hc fun i =>
    ⟨_, ((H.b i).loc hr).scale
      ((((H.b i).loc hN).read.div_const _).sub ((h i).div_const _)), by simp⟩
  change Lower A.U (fun i => -(A.B i).deduction f (A.stage n i)) (-loss f N)
  rw [← zero_add (-loss f N), ← sub_eq_add_neg]
  refine (e.sub tendsto_const_nhds).congr (.of_forall fun i => ?_)
  dsimp only
  have hp :
      (A.B i).pay f (fun ω => R.M.r f (A.lab i ω) * (N (A.lab i ω)/2)) =
        loss f N := by
    simpa only [loss, mul_assoc, f, Pi.mul_apply] using (A.law i).toKeeps.pay_integral
      ((paper s hc).integrable_mul (hr.mul (hN.div_const 2)))
  rw [← hp]
  unfold collect Mint.deduction
  gather_meter
  congr 1
  funext ω
  simp only [err, size, age, label, stage, halfDist]
  ring

private def pulseToll (g : Age R.G) (m n : A.Edit) (X : A.Sample → ℝ)
    (r : A.Sample) :=
  X r - 2 * A.save g m n r

private theorem pulse_claim {m n X r t} {g f} (hg : Paper R.M g) (hf : g = (2:ℝ) • f)
    (hx : Claim W g m X r) {a} (hy : A.Earn g n a) (ha : Lower A.U a t) :
    Claim W f (A.mid m n) (pulseToll g m n X) ((r+t)/2) := by
  obtain ⟨u,hx,hx'⟩ := hx
  have h := hx.mid hy hg
  have he : A.Earn f (A.mid m n) (fun i => (u i+a i)/2 + A.collect g (A.save g m n) i) := by
    refine h.mono fun i hi => ?_
    have e : (1/2:ℝ) • g = f := by rw [hf, smul_smul]; norm_num
    simpa only [e] using (A.law i).rate hg hi (1/2) (by norm_num)
  refine ⟨_, he, (hx'.add ha).half.congr (.of_forall fun i => ?_)⟩
  have ht :
      A.collect f (pulseToll g m n X) i =
        A.collect f X i - 2 * A.collect f (A.save g m n) i := by
    unfold collect pulseToll
    gather_meter
  dsimp only
  rw [ht, hf]
  simp only [collect, Mint.pay_smul, map_smul, Pi.smul_apply, smul_eq_mul]
  ring

private theorem back {α : Type} {l : Filter α} {B : Band l D} {g : α → ℝ}
    {u v₀ v : B.Lift} {y₀ y : D.X}
    {n : B.Edit} {p : BillMeter l} (hp : p.Normal) (hg : ∀ᶠ i in l, 0 < g i)
    (hv₀ : B.Here v₀ y₀) (hv : B.Here v y)
    {N b} (hn : p.Read (B.size g n) N) (hb : p.Read (B.gain g n u v₀) b) :
    ∃ b', b - Real.sqrt N * dist y₀ y ≤ b' ∧ p.Read (B.gain g n u v) b' := by
  let F := fun i => dist (n i) 0 / g i
  let G := fun i => dist (v₀ i) (v i)
  have q : p.Read (fun i => F i ^ 2) N :=
    hn.congr (.of_forall fun i => by rw [Band.size]; exact (div_pow ..).symm)
  have g₂ := hp.read_of_tendsto ((B.sep hv₀ hv).pow 2)
  have fg := p.read (q.guard.of_sq.mul g₂.guard.of_sq)
  have bound : p.e (fun i => F i * G i) ≤ Real.sqrt N * dist y₀ y := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (q.nonneg (.of_forall fun _ => sq_nonneg _))]
    exact q.cauchy g₂ fg
  have diff : ∀ᶠ i in l, |B.gain g n u v₀ i - B.gain g n u v i| ≤ F i * G i := by
    filter_upwards [hg] with i hi
    have m := (B.law i).mixed (n i) 0
    simp only [(B.law i).zero_left, sub_zero] at m
    rw [Band.gain, Band.gain, ← sub_div, sub_sub_sub_cancel_right,
      abs_div, abs_of_pos hi]
    unfold F G
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hi.le
    rw [abs_sub_le_iff]
    constructor
    · exact m _ _
    · rw [dist_comm (v₀ i)]
      exact m _ _
  have gb : Guarded l (B.gain g n u v) :=
    (hb.guard.sub (fg.guard.mono' diff)).congr (.of_forall fun i => sub_sub_cancel ..)
  refine ⟨_, sub_le_comm.mpr ?_, p.read gb⟩
  exact ((hb.sub (p.read gb)).le fg (diff.mono fun _ hi => (le_abs_self _).trans hi)).trans bound

theorem pulse {c} {t : Ticket s} {N reserve test}
    (hc : 0 < c) (ht : valid W H (2*c) t) (hN : Continuous N)
    (h : s.pane.Hot ((2*c) • s.f) N reserve test) :
    let g := (2*c) • s.f
    let sub := ∫ z, g z * R.M.r g z * (N z / 2) ∂TimeGroup.kappa R.G
    ∃ v : Ticket s, valid W H c v ∧ v.prize = (t.prize + (reserve - sub))/2 ∧
      ∀ i, ∃ d : ℝ, 0 ≤ d ∧
        v.toll i = t.toll i - R.M.r (c • s.f) i.z * d ∧
        ∀ x y₀ a₀, test i.z x y₀ a₀ → ∀ y a,
          a ≤ a₀ - Real.sqrt (N i.z) * dist y₀ y →
          (v.st i).γ y + d ≤ (t.st i).γ y + (t.st i).γ x + N i.z - a ∧
          ∀ z, (v.st i).η y ≤ (t.st i).η z +
            Real.sqrt (2 * (halfDist y z + halfDist x z + N i.z - a)) := by
  intro g sub
  let f := c • s.f
  have hf : g = (2:ℝ) • f := mul_smul ..
  have hc' : 0 < 2*c := by positivity
  obtain ⟨m,X,ht⟩ := ht
  obtain ⟨n,a,hy,ha,hp⟩ := H.warm hc' hN h
  have ha' :
      Lower A.U (fun i => a i - (A.B i).deduction g (A.stage n i)) (reserve - sub) := by
    simp only [sub_eq_add_neg]
    exact ha.add (cost H s hc' hN (fun i => (hp i).size))
  have C := pulse_claim W (paper s hc') hf ht.claim hy ha'
  have age_half : A.age f = fun i => A.age g i / 2 := by
    rw [hf]
    funext i
    change _ = 2 * A.age f i / 2
    ring
  let d (i : s.Place) := (H.b i).m.e (A.defect g m n)
  have d_guard (i : s.Place) : Guarded (H.b i).l (A.defect g m n) :=
    ((ht.inks i).pulse (hp i).size.guard).2
  have ink (i : s.Place) : (H.b i).band.Inks (A.age f) (A.mid m n) := by
    rw [age_half]
    exact ((ht.inks i).pulse (hp i).size.guard).1
  have read (i : s.Place) :
      (H.b i).m.Read (pulseToll g m n X)
        (t.toll i - R.M.r f i.z * (4*d i)) := by
    have e : R.M.r g i.z = 2 * R.M.r f i.z := by
      rw [hf, (paper s hc).test.r_smul R.valid.toSound]
      rfl
    have e' : R.M.r f i.z * (4*d i) = 2 * (R.M.r g i.z * d i) := by rw [e]; ring
    rw [e']
    exact (ht.read i).sub ((((H.b i).loc (R.M.continuous_r g)).scale
      ((H.b i).m.read (d_guard i))).const_mul 2)
  obtain ⟨v,hv,hpr⟩ := witness W H C ink (fun i => (read i).guard)
  refine ⟨v, ⟨_, _, hv⟩, hpr, fun i => ⟨4*d i, ?_, (hv.read i).unique (read i), ?_⟩⟩
  · exact mul_nonneg (by norm_num) ((H.b i).m.nonneg (d_guard i)
      (.of_forall fun r => ((A.B r.1).P r.2).defect_nonneg ..))
  · intro x y₀ q ht' y a ha
    obtain ⟨b₀, hb₀, hb₀'⟩ := (hp i).gain ht'
    obtain ⟨b, hle, hb'⟩ := back (H.b i).normal (ht.inks i).pos
      ((H.b i).here (A.here y₀)) ((H.b i).here (A.here y)) (hp i).size hb₀'
    have hb : a ≤ b := ha.trans ((sub_le_sub hb₀ le_rfl).trans hle)
    have hv' : (H.b i).band.Stamped (fun r => A.age g r / 2) (A.mid m n) (H.b i).m (v.st i) := by
      rw [← age_half]
      exact hv.stamp i
    exact Band.pulse (ht.inks i) (H.b i).normal (ht.stamp i) hv'
      ((H.b i).here (A.here x)) ((H.b i).here (A.here y)) (hp i).size hb' hb

end OAI.NumberTheory.Langlands.BlochKato.SR.Relay
