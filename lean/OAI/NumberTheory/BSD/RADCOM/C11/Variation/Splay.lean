module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Moment2
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Slope
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Cylinder
import OAI.NumberTheory.BSD.RADCOM.HMat.LDL
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.BoundOps
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Calls
import OAI.NumberTheory.BSD.RADCOM.Pressure.Objective

/-!
# Splaying a variational inequality across many spectators

We have a sequence of extensions. Each includes a spectator, a cylinder
and a second isometric embedding of probe space into spectator coordinates.
This lets us lift vertical probes to probes with small spectator component,
and horizontal probes to probes with a large constant shift in spectator.
Asymptotics controlled by continuous envelopes with simple limit identities.

Here we prove stability of vertical and horizontal pressures. In particular
vertical energies are estimated using EI at the available (uncorrected)
Euler form, to compare optimization with and without the small component.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Variation
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness C10 C10.DualVar Filter
open scoped RealInnerProductSpace Topology

universe u
variable {L : Type u} [RankLat L] {D : Type} [Fintype D]


structure Deck (c : Cell L D) (β : Beta) where
  M : Type u
  W : Type u
  E : Type
  J : Type
  [latM : RankLat M]
  [latW : RankLat W]
  [fin : Finite J]
  r : Cell M E
  v : Cell W J
  A : QMat D J
  B : QMat E J
  f : L → W
  cyl : c.Cylinder r v A B f
  square (y) : (r.h y).slope.Square
  unit (y) : (r.h y).slope.mass = 1
  g : QEuler J
  strong : v.Strong β g
  dual : v.Dual β g
  S : QMat J D
  AA : A * A.adj = 1
  AS : A * S = 0
  SS : S.adj * S = 1
  δ : ℝ
  pos : 0 < δ
  small : δ ≤ 1

structure Envelope (e : QEuler D) where
  ms : ℝ → QCol D → ℝ
  low : ℝ → QCol D → QCol D → QCol D → ℝ
  ct_ms : Continuous fun p : ℝ × QCol D => ms p.1 p.2
  ct_low : Continuous fun p : ℝ × QCol D × QCol D × QCol D =>
    low p.1 p.2.1 p.2.2.1 p.2.2.2
  ms_zero (z) : ms 0 z = 0
  low_zero (w y) : low 0 w (-w) y = e w.cov y.cov

variable {c : Cell L D} {β : Beta} {e : QEuler D}

namespace Deck
attribute [instance] latM latW fin
variable (d : Deck c β)

def tilt (t : ℝ) := d.A.adj + t • d.S
abbrev T := d.tilt d.δ
def mix (w z : QCol D) := d.A.adj * w + d.δ⁻¹ • (d.S * z)

structure Fits (η : Envelope e) : Prop where
  ms (w z) : (d.r.h (d.B * d.mix w z)).slope.ms ≤ η.ms d.δ z
  low (w z y) : η.low d.δ w z y ≤ d.g (d.mix w z).cov (d.T * y).cov

end Deck

structure Splay (c : Cell L D) (β : Beta) (e : QEuler D) where
  e₀ : QEuler D
  strong : c.Strong β e₀
  η : Envelope e
  d : ℕ → Deck c β
  fits (n) : (d n).Fits η
  lim : Tendsto (fun n => (d n).δ) atTop (𝓝 0)

namespace Deck
variable (d : Deck c β)

lemma mix_S (x) : d.mix 0 (d.δ • x) = d.S * x := by
  rw [mix, QMat.mul_zero, zero_add, QMat.mul_smul, inv_smul_smul₀ d.pos.ne']

lemma A_mix (w z) : d.A * d.mix w z = w := by
  simp [mix, QMat.mul_add, QMat.mul_smul, ← QMat.mul_assoc, d.AA, d.AS]

lemma A_tilt (t) : d.A * d.tilt t = 1 := by
  simp [tilt, QMat.mul_add, QMat.mul_smul, d.AA, d.AS]

lemma proj (Y : HMat D) : (Y.push d.T).push d.A = Y := by
  rw [← HMat.push_mul, A_tilt, HMat.push_one]

lemma trace (t) (Y : HMat D) : (Y.push (d.tilt t)).tr = (1+t^2)*Y.tr := by
  rw [← HMat.inner_one, real_inner_comm, ← HMat.inner_pull]
  have sa : d.S.adj * d.A.adj = 0 := by rw [← QMat.adj_mul, d.AS, QMat.adj_zero]
  have m : (1 : HMat d.J).pull (d.tilt t) = (1+t^2) • 1 := by
    apply HMat.mat_injective
    simp [tilt, QMat.mul_add, QMat.add_mul, QMat.mul_smul, QMat.smul_mul,
      d.AA, d.AS, d.SS, sa, sq, mul_smul, add_smul]
  rw [m, real_inner_smul_left, real_inner_comm, HMat.inner_one]

lemma split (Y : HMat D) :
    Y.push d.T =
      (1-d.δ) • Y.pull d.A + d.δ • Y.push (d.tilt 1) -
      (d.δ * (1-d.δ)) • Y.push d.S := by
  apply HMat.mat_injective
  simp only [HMat.mat_sub, HMat.mat_add, HMat.mat_smul, HMat.mat_push, HMat.mat_pull,
    T, tilt, one_smul, QMat.adj_add, QMat.adj_smul, QMat.adj_adj,
    QMat.mul_add, QMat.add_mul, QMat.smul_mul, QMat.mul_smul]
  module

end Deck

variable {Y : HMat D}

lemma factor_exists (hy : 0 ≤ Y) : ∃ x : D → QCol D, ∑ i, (x i).cov = Y :=
  HMat.exists_sum_cov_fintype hy

def factor (hy : 0 ≤ Y) := (factor_exists hy).choose

lemma factor_spec (hy : 0 ≤ Y) : ∑ i, (factor hy i).cov = Y :=
  (factor_exists hy).choose_spec

namespace Envelope
variable (η : Envelope e)

def toll (hy : 0 ≤ Y) (t w z) := ∑ i, η.low t w z (factor hy i)

lemma toll_zero (hy : 0 ≤ Y) (w) : η.toll hy 0 w (-w) = e w.cov Y := by
  simp only [toll, low_zero, ← map_sum, factor_spec]

lemma ct_toll (hy : 0 ≤ Y) :
    Continuous fun p : ℝ × QCol D × QCol D => η.toll hy p.1 p.2.1 p.2.2 :=
  continuous_finsetSum _ fun i _ => η.ct_low.comp
    (continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_snd.snd.prodMk
      (continuous_const (y := factor hy i)))))

def aux (hy : 0 ≤ Y) (t : ℝ) := ∑ i, η.toll hy t 0 (t • factor hy i)

lemma ct_aux (hy : 0 ≤ Y) : Continuous (η.aux hy) :=
  continuous_finsetSum _ fun i _ => (η.ct_toll hy).comp
    (continuous_id.prodMk ((continuous_const (y := 0)).prodMk
      (continuous_id.smul (continuous_const (y := factor hy i)))))

end Envelope

namespace Deck.Fits
variable {η : Envelope e} {d : Deck c β} (h : d.Fits η)
include h

lemma toll (hy : 0 ≤ Y) (w z) :
    η.toll hy d.δ w z ≤ d.g (d.mix w z).cov (Y.push d.T) := by
  conv_rhs => rw [← factor_spec hy, HMat.sum_push, map_sum]
  simp_rw [← QMat.cov_mul]
  exact Finset.sum_le_sum fun _ _ => h.low w z _

lemma aux (hy : 0 ≤ Y) :
    η.aux hy d.δ ≤ d.g (Y.push d.T) (Y.push d.S) := by
  have eq := congrArg (fun X => d.g (Y.push d.T) (X.push d.S)) (factor_spec hy)
  beta_reduce at eq
  rw [← eq, HMat.sum_push, map_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [d.strong.symm, ← QMat.cov_mul, ← d.mix_S]
  exact h.toll hy _ _

variable {ι : Type} [Fintype ι] {p : Pens ι L}

lemma lower (hy : 0 ≤ Y) (hp : c.Safe p) :
    η.aux hy d.δ ≤ ⟪d.v.d.fd (d.v.peak (p.map d.f) (Y.push d.T)), Y.push d.S⟫ := by
  refine le_trans ?_ (d.strong.lower (d.cyl.safe hp) (HMat.push_nonneg hy d.T)
    (HMat.push_nonneg hy d.S))
  rw [Finset.sum_eq_zero, add_zero]
  · exact h.aux hy
  · intro i _
    change p.w i * ⟪d.v.d.deg (d.f (p.tgt i)), Y.push d.S⟫ = _
    rw [d.cyl.degree_eq (hp.reg i), HMat.inner_pull, ← HMat.push_mul, d.AS, HMat.push_zero,
      inner_zero_right, mul_zero]

variable {g : QEuler D} (hc : c.Strong β g)
include hc

lemma energy (hy : 0 ≤ Y) (hp : c.Safe p) :
    (d.v.tilt (p.map d.f) (Y.push d.T)).s - (c.tilt p Y).s ≤
      d.δ * (Cell.tiltBound β p ((1+1^2)*Y.tr) ^ 2 / 2 - (c.tilt p Y).s -
        (1-d.δ) * η.aux hy d.δ) := by
  let q := p.map d.f
  have hq : d.v.Safe q := d.cyl.safe hp
  let T := d.v.peak q (Y.push d.T)
  have ht : d.v.d.Adm T := d.strong.adm hq (HMat.push_nonneg hy _)
  have h₀ : (d.v.tilt q (Y.pull d.A)).obj T ≤ (c.tilt p Y).s := by
    rw [← d.cyl.energy hc d.strong hp hy]
    exact (d.strong.fin hq (HMat.pull_nonneg hy _)).obj_le (Cell.adm_tilt ht _ _)
  have h₁ : (d.v.tilt q (Y.push (d.tilt 1))).obj T ≤
      Cell.tiltBound β p ((1+1^2)*Y.tr) ^ 2 / 2 := by
    refine ((d.strong.fin hq (HMat.push_nonneg hy _)).obj_le (Cell.adm_tilt ht _ _)).trans
      ((d.strong.bound hq (HMat.push_nonneg hy _)).s_le.trans ?_)
    rw [d.trace]
    simp [Cell.tiltBound, d.cyl.total_eq, size_indic, q, Pens.map, d.cyl.len_eq]
  have opt : (d.v.tilt q (Y.push d.T)).obj T = (d.v.tilt (p.map d.f) (Y.push d.T)).s :=
    (d.strong.opt hq (HMat.push_nonneg hy _)).obj_eq
  rw [← opt]
  rw [Cell.obj_tilt ht] at h₀ h₁ ⊢
  rw [d.split, inner_sub_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right]
  have h₂ : η.aux hy d.δ ≤ ⟪d.v.d.fd T, Y.push d.S⟫ := h.lower hy hp
  have hδ := d.pos.le
  have hδ' := sub_nonneg.mpr d.small
  linear_combination (1-d.δ) * h₀ + d.δ * h₁ + d.δ * (1-d.δ) * h₂

lemma vertical (hy : 0 ≤ Y) (hp : c.Safe p) (t : ℝ) :
    dist ((d.v.test (Y.push d.T)).P (p.map d.f) t) ((c.test Y).P p t) ≤
      √(total L) * √(2 * (d.δ * (Cell.tiltBound β p ((1+1^2)*Y.tr) ^ 2 / 2 -
        (c.tilt p Y).s - (1-d.δ) * η.aux hy d.δ))) := by
  have eq {Z} (hz : 0 ≤ Z) : (d.v.test Z).P (p.map d.f) t =
      (flagLaw (d.v.peak (p.map d.f) Z)).call ((p.map d.f).mass - t) := by
    rw [Cell.peak, (d.strong.fin (d.cyl.safe hp) hz).flag_call, Cell.tilt_call,
      sub_sub_cancel]
  rw [← d.cyl.vertical hp.nonneg hp.reg hy,
    eq (HMat.push_nonneg hy _), eq (HMat.pull_nonneg hy _), Real.dist_eq]
  refine (flagLaw.call_dist _ _ _).trans ((d1_le _ _).trans ?_)
  rw [rate_F, ← d.cyl.total_eq]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg (total d.W))
  rw [d.cyl.peak_lift hc d.strong d.AA hp hy]
  rw [mul_comm 2]
  exact Real.le_sqrt_of_sq_le ((div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp <|
    (d.cyl.gap hc d.strong hp hy (HMat.push_nonneg hy _) (d.proj Y)).trans (h.energy hc hy hp))

omit h hc in
lemma conv (a b : SLaw) (hm : b.mass = 1) (hb : b.Square) {v} (hv : b.ms ≤ v) (t) :
    dist (a.call t) ((a*b).call t) ≤ a.mass * √v := by
  have d : b.dev 0 ≤ √v := Real.le_sqrt_of_sq_le
    ((SLaw.dev_sq_le hb).trans (by rw [hm, one_mul]; exact hv))
  rw [Real.dist_eq, abs_sub_le_iff]
  have lo := a.call_mul_ge b t 0
  have hi := a.call_mul_le b t 0
  rw [hm, mul_one, add_zero] at lo hi
  exact ⟨(sub_le_comm.mp lo).trans (mul_le_mul_of_nonneg_left
      ((b.put_le_dev _).trans d) a.mass_nonneg),
    (sub_le_iff_le_add'.mpr hi).trans (mul_le_mul_of_nonneg_left
      ((b.call_le_dev _).trans d) a.mass_nonneg)⟩

lemma horizontal (hp : c.Safe p) (w z t) :
    dist ((c.h w).P p t) ((d.v.h (d.mix w z)).P (p.map d.f) t) ≤
      total L * √(η.ms d.δ z) := by
  have hf := (hc.base.full w).penalize hp.nonneg
  rw [Deg.P, Deg.P, ← hf.call,
    ← ((d.strong.base.full _).penalize (d.cyl.safe hp).nonneg).call,
    d.cyl.horizontal hp.nonneg hp.reg, d.A_mix, total, ← hf.mass]
  exact conv _ _ (d.unit _) (d.square _) (h.ms w z) _

end Deck.Fits

namespace Splay
variable (s : Splay c β e)
variable {ι : Type} [Fintype ι] {p : Pens ι L}

lemma vertical (hy : 0 ≤ Y) (hp : c.Safe p) (t) :
    Tendsto (fun n => ((s.d n).v.test (Y.push (s.d n).T)).P (p.map (s.d n).f) t)
      atTop (𝓝 ((c.test Y).P p t)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => (s.fits n).vertical s.strong hy hp t) ?_
  let u := Cell.tiltBound β p ((1+1^2)*Y.tr) ^ 2 / 2 - (c.tilt p Y).s
  have ct : Continuous fun x =>
      √(total L) * √(2 * (x * (u - (1-x) * s.η.aux hy x))) := by
    have := s.η.ct_aux hy
    fun_prop
  exact (ct.tendsto' 0 0 (by simp)).comp s.lim

lemma horizontal (hp : c.Safe p) {α : Type*} {l : Filter α} {n : α → ℕ}
    {w z : α → QCol D} {t : α → ℝ} {w₀ z₀ t₀}
    (hn : Tendsto n l atTop) (hw : Tendsto w l (𝓝 w₀)) (hz : Tendsto z l (𝓝 z₀))
    (ht : Tendsto t l (𝓝 t₀)) :
    Tendsto (fun i =>
      let d := s.d (n i)
      (d.v.h (d.mix (w i) (z i))).P (p.map d.f) (t i))
      l (𝓝 ((c.h w₀).P p t₀)) := by
  refine (((s.strong.base.pressure hp.nonneg hp.reg continuous_fst continuous_snd).tendsto
    (w₀,t₀)).comp (hw.prodMk_nhds ht)).congr_dist ?_
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun i => (s.fits (n i)).horizontal s.strong hp (w i) (z i) (t i)) ?_
  have h := ((s.η.ct_ms.tendsto (0,z₀)).comp ((s.lim.comp hn).prodMk_nhds hz)).sqrt
  simpa only [s.η.ms_zero, Real.sqrt_zero, mul_zero] using! h.const_mul (total L)

end Splay
end OAI.NumberTheory.BSD.RADCOM.Variation
