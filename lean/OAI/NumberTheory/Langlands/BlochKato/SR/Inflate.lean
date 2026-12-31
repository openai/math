module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Patch
public import OAI.Probability.Langlands.Cov.Order

/-!
# SR §29–30: matrix activation via an isotropic Busemann bound

Briar.Draft expands a scalar chart to full covariances. The loss
(hot Busemann increment relative to log-volume) is assumed
nonincreasing on Loewner intervals; later we derive this isotropic
bound from one calibration. It lets us use the exponential scalar
chill for uniform chill (when the smallest eigenvalue diverges).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Probability.Langlands

open _root_.Filter
open scoped Topology

open Cal

variable {κ : Type} {E : κ → Type} {G : Grove E}
variable {a b c : Rack E}

lemma scale_ballQ {ι : Type} [Fintype ι] [DecidableEq ι] (t s) :
    Cov.scale t (ballQ s : Cov.Point ι) = ballQ (t+s) := by
  rw [ballQ,ballQ,← Cov.scale_one s,←Cov.scale_add,Cov.scale_one]

lemma dist_sq_scales {ι : Type} [Fintype ι] [DecidableEq ι] (P : Cov.Point ι) (s t) :
    dist (Cov.scale s P) (Cov.scale t P)^2 = (s-t)^2*Fintype.card ι := by
  rw [Cov.dist_scale_sq,Cov.Point.dist_comm,Cov.dist_scale_sq]
  simp; ring

namespace Briar

def mist (G : Grove E) (a : Rack E) (x) (Q) (t) :=
  G.ins (.start a) x (Cov.scale t Q)

def beam (p : Briar G a) (x) (Q) :=
  rewind p.tip (mist G a x Q)

def inflate (p : Briar G a) (x) (Q) := p.beam x Q 0


def loss (p : Briar G a) (x) (Q) :=
  p.tip.busemann (p.L x 0) (G.ins (.start _) x Q) - Cov.logVol Q/G.n

structure Draft (p : Briar G a) : Prop extends p.Lines where
  anti (x) : Antitone (p.loss x)

namespace Draft
variable {p : Briar G a}

lemma scalar (h : p.Draft) (x s) :
    |p.loss x (ballQ s)| ≤
      dist p.tip 0 * dist (p.L x s) (G.split (.start _) x s) := by
  have e : p.loss x (ballQ s) = p.tip.busemann (p.L x s) (G.split (.start _) x s) := by
    rw [loss, ← Tits.busemann_add _ _ (p.L x s), (h.faces x).b, h.speed]
    rw [Grove.split, Grove.mass, ballQ, ←Cov.scale_one, Cov.logVol_scale, Cov.logVol_one]
    ring
  rw [e]; exact b_lip ..

lemma nonneg (h : p.Draft) (x Q) : 0 ≤ p.loss x Q := by
  have u : Tendsto (fun t => -(dist p.tip 0 * dist (p.L x t) (G.split (.start _) x t)))
      atTop (𝓝 0) := by
    simpa only [mul_zero,neg_zero] using (Tendsto.const_mul (dist p.tip 0) (h.cold x)).neg
  apply le_of_tendsto u
  filter_upwards [eventually_ge_atTop (dist (1 : Cov.Point a.ι) Q)] with t ht
  refine (abs_le.mp (h.scalar x t)).1.trans (h.anti _ ?_)
  rw [ballQ,←Cov.scale_one]
  exact (Cov.le_scale_dist 1 Q).trans (Cov.scale_mono_left ht)

lemma start (h : p.Draft) {x} (hx : x ∈ (G.d (.nil E)).dom) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b Q, ballQ (-b) ≤ Q →
      Windy p.tip (mist G a x Q) ∧ ∀ t, b ≤ t →
        dist (p.beam x Q t) (mist G a x Q t) ≤ C * Real.exp (-(3/4/2)*(t-b)) := by
  obtain ⟨A,hA,eA⟩ := h.lag x hx
  let c := dist p.tip 0 * A
  have hc : 0 ≤ c := mul_nonneg dist_nonneg hA
  refine ⟨4*(c+1), by positivity, fun b Q hQ => ?_⟩
  have ruler : Ruler (mist G a x Q) (dist p.tip 0 ^ 2) := by
    intro s t; rw [mist,mist,h.base.chart,dist_sq_scales,h.speed,Grove.mass,dist_self]; ring
  have cap (t) (ht : b ≤ t) : p.loss x (Cov.scale t Q) ≤ c * Real.exp (-(3/4)*(t-b)) := by
    have le : ballQ (t-b) ≤ Cov.scale t Q := by
      rw [sub_eq_add_neg,←scale_ballQ]; exact Cov.scale_mono hQ
    refine (h.anti _ le).trans ((abs_le.mp (h.scalar x _)).2.trans ?_)
    unfold c; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (eA _ (sub_nonneg.mpr ht)) dist_nonneg
  simpa only [mul_assoc, beam] using wind_of_deficit ruler hc le_rfl (b := b) (by
    intro t ht u _ _
    apply le_trans _ (cap t ht)
    suffices (u-t)*dist p.tip 0 ^ 2 +
        p.tip.busemann (mist G a x Q u) (mist G a x Q t) =
          p.loss x (Cov.scale t Q) - p.loss x (Cov.scale u Q) by
      rw [this]; exact sub_le_self _ (h.nonneg ..)
    rw [mist,mist,loss,loss,←Tits.busemann_add p.tip (p.L x 0)
      (G.ins (.start _) x (Cov.scale u Q)), h.speed,Grove.mass,Cov.logVol_scale,Cov.logVol_scale]
    ring)

lemma windy (h : p.Draft) (x Q) : Windy p.tip (mist G a x Q) := by
  apply windy_of_approx
  intro ε he
  obtain ⟨y,hy,d⟩ := Metric.mem_closure_iff.1 (h.base.dense _ x) ε he
  obtain ⟨_,_,e⟩ := h.start hy
  have l := Cov.le_scale_dist Q 1
  have l' : ballQ (-dist Q 1) ≤ Q := by
    rw [ballQ,←Cov.scale_one]
    exact (Cov.scale_mono l).trans_eq (Cov.scale_neg_scale ..)
  exact ⟨_, (e _ _ l').1, fun t => (h.base.ins_dist ..).trans_le d.le⟩

lemma faces_beam (h : p.Draft) (x Q) :
    Faces (p.beam x Q) p.tip :=
  (h.windy x Q).faces

lemma chills (h : p.Draft) (x Q) : Chills (p.beam x Q) (mist G a x Q) :=
  (h.windy x Q).chills

lemma eq (h : p.Draft) (x Q) {l} (e : Faces l p.tip) (c : Chills l (mist G a x Q)) :
    p.inflate x Q = l 0 :=
  congrFun ((h.faces_beam x Q).unique e ((h.chills x Q).trans c.symm)) 0

lemma ball (h : p.Draft) (x s) : p.inflate x (ballQ s) = p.L x s := by
  simpa only [zero_add] using h.eq x (ballQ s) ((h.faces x).shift s)
    (by simpa only [Chills,mist,scale_ballQ,Grove.split] using (h.cold x).shift s)

lemma scale (h : p.Draft) (x Q t) : p.inflate x (Cov.scale t Q) = p.beam x Q t := by
  simpa only [zero_add] using h.eq x (Cov.scale t Q) ((h.faces_beam x Q).shift t)
    (by simpa only [Chills,mist,Cov.scale_add] using (h.chills x Q).shift t)

lemma dist_sq (h : p.Draft) (x y P Q) :
    dist (p.inflate x P) (p.inflate y Q) ^ 2 = dist x y ^ 2 + dist P Q ^ 2 / G.n := by
  refine (h.faces_beam x P).separation (h.faces_beam y Q) (h.chills x P) (h.chills y Q) ?_ 0
  intro t; rw [mist,mist,h.base.chart,Cov.dist_scale]

lemma distance (h : p.Draft) (x y Q) :
    dist (p.inflate x Q) (p.inflate y Q) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [h.dist_sq]; simp

/-- Cold along any matrix trajectory tending to the top. -/
lemma chills_of (h : p.Draft) (x) (q : ℝ → Cov.Point a.ι)
    (hq : ∀ P, ∀ᶠ t in atTop, P ≤ q t) :
    Chills (fun t => p.inflate x (q t)) (fun t => G.ins (.start _) x (q t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨y,hy,d⟩ := Metric.mem_closure_iff.1 (h.base.dense _ x) (ε/3) (by positivity)
  obtain ⟨C,_,hC⟩ := h.start hy
  have t : Tendsto (fun s => C * Real.exp (-(3/4/2)*s)) atTop (𝓝 0) := by
    have a : Tendsto (fun s : ℝ => -(3/4/2)*s) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by norm_num)
    simpa using (Real.tendsto_exp_atBot.comp a).const_mul C
  obtain ⟨s,hs,e⟩ := ((eventually_ge_atTop 0).and
    (t.eventually_le_const (show 0 < ε/3 by positivity))).exists
  filter_upwards [hq (ballQ (- -s))] with r hr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  apply lt_of_le_of_lt (dist_triangle4 _ (p.inflate y (q r)) (G.ins (.start _) y (q r)) _)
  rw [h.distance,h.base.ins_dist,dist_comm y x, inflate]
  have := (hC _ _ hr).2 0 (by linarith)
  rw [mist,Cov.scale_zero, zero_sub, neg_neg] at this
  linarith

end Draft
end Briar

lemma scale_block (j : Join a b c) (t P Q) :
    Cov.scale t (j.block P Q) = j.block (Cov.scale t P) (Cov.scale t Q) := by
  rw [Join.block,Join.block,←Cov.scale_prod]; rfl

namespace Briar.Draft
variable {p : Briar G a}

/-- Inflating commutes with passive insertion. -/
lemma block (h : p.Draft) (j : Join a b c) (k : (p.tack j).Draft)
    (x P Q) :
    (p.tack j).inflate x (j.block P Q) = G.ins j (p.inflate x P) Q := by
  let l t := G.ins j (p.inflate x (Cov.scale t P)) (Cov.scale t Q)
  rw [←show l 0 = G.ins j (p.inflate x P) Q by simp [l]]
  apply k.eq
  · refine (k.faces x).parallel ?_ (R := Real.sqrt ((dist P 1 ^ 2 + dist Q 1 ^ 2)/G.n)) ?_
    · intro s t
      unfold l
      rw [h.base.chart,h.dist_sq,dist_self,k.speed,G.mass_join j,
        dist_sq_scales,dist_sq_scales,Grove.mass,Grove.mass]
      ring
    · intro t
      apply Real.le_sqrt_of_sq_le
      unfold l
      simp only [Briar.tack,Grove.split, ←h.ball,ballQ,←Cov.scale_one]
      rw [h.base.chart,h.dist_sq,dist_self,Cov.dist_scale,Cov.dist_scale]
      exact le_of_eq (by ring)
  · unfold Chills l
    simp only [mist,scale_block,h.base.start_ins,h.base.ins_dist,h.scale]
    exact h.chills x P

end Briar.Draft

variable {T : Torch G a} {U : Torch G b}

/-- Inflating recovers scalar duets. -/
lemma Torch.Pair.inflate (h : T.Pair U) (j : Join a b c) (k : (duo T U j).Draft)
    (x s t) :
    (duo T U j).inflate x (j.block (ballQ s) (ballQ t)) = duet T U j x s t := by
  simpa only [zero_add] using k.eq x (j.block (ballQ s) (ballQ t)) (h.duet_faces j x s t) (by
    simpa only [Chills,Briar.mist,scale_block,scale_ballQ] using h.duet_cold j x s t)

end OAI.NumberTheory.Langlands.BlochKato.SR
