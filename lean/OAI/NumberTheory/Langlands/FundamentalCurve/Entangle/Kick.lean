module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Balance
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.GradedHull

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise BigOperators
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle


namespace Live
variable {κ : Fin 2 → ℝ} {δ L : ℝ} {B : Bank} {w : Thread} {n : ℕ}
variable (h : Live κ δ L B w)
variable {z r : ℝ} (hz : 0 < z) (hr : 0 < r) (h1 : z ≤ 1) (h2 : r ≤ 1/2)
variable (d : Side n) {t : SS (Fin n)} (p : Pivot κ (w n) (d.pert z r) t)
include h hz hr h1 h2 d p

lemma cost (j : Lane) {c} (hc : 0 ≤ c)
    (hm : d.pert z r - c • (route j).total _ ∈ tests _) :
    c^2 * t.w ((route j).total _) ≤ 44*n -
      2*c * (w n).e ((route j).total _) (d.pert z r - c • (route j).total _) := by
  set J := (route j).total (Fin n)
  set X := d.pert z r
  have hj : J ∈ tests _ := (route j).total_mem
  have step := p.legal_t.euler_w ((tests_cone _).smul hc hj) hm
  have wx : t.w X = (w n).w X := (sub_eq_zero.mp p.exact).trans p.touch
  rw [add_sub_cancel, wx,p.legal_t.w_smul hj hc,Form.smul1,←p.e_eq] at step
  linear_combination step + p.legal_t.g_pos (X-c • J) + h.w_pert d hz.le hr.le h1 (by linarith)


variable [Nonempty (Fin n)]

lemma cost_other (j : Lane) (hne : j ≠ d.g) :
    z^2 * t.w ((route j).total _) ≤ 48 * n := by
  set J := (route j).total (Fin n)
  have hn : (0:ℝ) ≤ n := by positivity
  have hm : d.pert z r - z • J ∈ tests _ := by
    rw [d.pert_eq,add_sub_assoc,← smul_sub]
    have c := tests_cone (Signed (Fin n))
    exact c.add (c.add (c.smul (by linarith) d.a.total_mem)
      (c.smul (by positivity) (d.a.part_mem _))) (c.smul hz.le (lane_compl_mem _))
  have he : -2*n ≤ (w n).e J (d.pert z r - z • J) := by
    rw [show d.pert z r - z • J = d.full + z • (1-J) + r • d.shift by
          unfold Side.pert Side.base; module,
        Form.add2,Form.smul2,h.e_shift d j,mul_zero,add_zero,Form.add2,Form.smul2,
        (h.seed n).e_eq,templateE_compl]
    linear_combination templateE_cross_lb (n:=n) κ hne + (n:ℝ)*h1
  linear_combination h.cost hz hr h1 h2 d p j hz.le hm + (2*z)*he + 4*(n:ℝ)*h1

lemma cost_own :
    t.w d.full ≤ 192 * n + 16*r*κ d.g.1*n^2 := by
  have kp := h.params.pos d.g.1
  have hn : 1 ≤ (n:ℝ) := by
    exact_mod_cast (show 1 ≤ n by obtain ⟨i⟩ := ‹Nonempty (Fin n)›; have := i.isLt; omega)
  have hn0 : (0:ℝ) ≤ n := by positivity
  set c := 1+z-r
  have cl : (1:ℝ)/2 ≤ c := by linarith
  have cu : c ≤ 2 := by linarith
  have cp : 0 < c := by linarith
  have hm : d.pert z r - c • d.full ∈ tests _ := by
    rw [show d.pert z r - c • d.full = z • (1 - d.full) + (2*r) • d.head by
      rw [d.pert_eq]; unfold c; module]
    exact (tests_cone _).add ((tests_cone _).smul hz.le (lane_compl_mem _))
      ((tests_cone _).smul (by positivity) (d.a.part_mem _))
  have he : - (n + r*κ d.g.1*n^2) ≤ (w n).e d.full (d.pert z r - c • d.full) := by
    rw [show d.pert z r - c • d.full = z • (1-d.full) + r • d.full + r • d.shift by
          unfold Side.pert Side.base c; module,
        Form.add2,Form.smul2,h.e_shift d d.g,mul_zero,add_zero,Form.add2,
        Form.smul2,Form.smul2,(h.seed n).e_eq,templateE_compl]
    linear_combination (n:ℝ)*h1 + r * templateE_lane_lb _ kp hn
  have hw := p.legal_t.w_pos d.full
  linear_combination
    4 * h.cost hz hr h1 h2 d p d.g cp.le hm +
    8*c*he + 8*((n:ℝ)+r*κ d.g.1*n^2)*cu + ((4*c+2)*t.w d.full)*cl

lemma gain :
    κ d.g.1*((1 - amp w d.g)*r^2 - 33*z) ≤
      16*r^2 * (t.h - (w n).h) (d.a.avg _) (d.a.avg _) := by
  have kp := h.params.pos d.g.1
  have hn : (0:ℝ) < n := by simpa using card_pos_real (Fin n)
  set X := d.pert z r
  set D := t.g - (w n).g
  set H := t.h - (w n).h
  set T := d.a.avg (Fin n)
  have hb : ((1 - amp w d.g)*r^2 - 33*z)*n ≤ 2*r * D X d.shift := by
    have eq := p.toJet.D_touch
    change D X X = _ at eq
    conv_lhs at eq => arg 3; rw [show X = d.base z + r • d.shift from rfl]
    rw [D.add2,D.smul2] at eq
    linear_combination h.r_gain d hz hr.le h1 (by linarith) +
      p.toJet.tangent p.legal_s (tests_cone _) p.inside (d.base_mem hz.le) - 2*eq
  have spin := p.spin_all d.a (P:=d.P) (r:=2*r) (by positivity)
    ((d.a.central_total.smul (1-r)).add (central_one.smul z)) (by
      unfold X; rw [d.pert_eq, add_right_comm])
  rw [d.half] at spin
  change κ d.g.1 * (D X d.head - n/2 * D X T) ≤ 2*(2*r)*H d.head T at spin
  have eq : (n:ℝ) • T = d.full := by
    unfold T; rw [Route.avg,Fintype.card_fin,smul_inv_smul₀ hn.ne']
  have hh : H d.head T ≤ n * H T T := by
    have hh : 0 ≤ H (d.a.part d.Pᶜ) T :=
      sub_nonneg.mpr (p.h_le (d.a.part_mem _) d.a.avg_mem)
    rw [← H.smul1,eq, show d.full = d.head + d.a.part d.Pᶜ from (d.a.part_compl _).symm,
      H.add1]
    exact le_add_of_nonneg_right hh
  rw [Side.shift, ← eq,D.sub2,D.smul2,D.smul2] at hb
  apply le_of_mul_le_mul_right _ hn
  linear_combination κ d.g.1 * hb + 4*r*spin + 16*r^2*hh

end Live

theorem TopThread.amp_eq {κ : Fin 2 → ℝ} {δ L : ℝ} {B : Bank} {w : Thread}
    (h : TopThread κ δ L B w) (g : Lane) : amp w g = 1 := by
  by_contra ne
  have gap : 0 < 1 - amp w g := sub_pos.mpr ((h.amp_le g).lt_of_ne ne)
  have kp := h.params.pos g.1
  obtain ⟨η,hη,m,hm⟩ := h.stable g (show 0 < (1-amp w g)*κ g.1 / 32 by positivity)
  obtain ⟨r,hr,hrt⟩ := exists_between
    (show 0 < min (η/(32*κ g.1)) (1/2) by positivity)
  obtain ⟨z,hz,hzt⟩ := exists_between
    (show 0 < min ((1-amp w g)*r^2 / 66) 1 by positivity)
  have h1 := (lt_min_iff.mp hzt).2.le
  have h2 := (lt_min_iff.mp hrt).2.le
  have get : ∃ k n : ℕ, n = k+k ∧ m ≤ n ∧ 0 < (n:ℝ) ∧
      384 ≤ (n:ℝ)*η ∧ 48 ≤ (n:ℝ)*(η*z^2) := by
    obtain ⟨k,hk⟩ := exists_nat_gt (max (m:ℝ) (max (384/η) (48/(η*z^2))))
    obtain ⟨hk,hk'⟩ := max_lt_iff.mp hk
    refine ⟨k,k+k,rfl,?_,?_⟩
    · have : m ≤ k := by exact_mod_cast hk.le
      omega
    · rw [max_lt_iff, div_lt_iff₀ hη,div_lt_iff₀ (show 0 < η*z^2 by positivity)] at hk'
      rw [Nat.cast_add]
      constructor
      · linarith [(Nat.cast_nonneg (α:=ℝ) m)]
      · constructor <;> linarith
  obtain ⟨k,n,e,hmn,hn,n1,n2⟩ := get
  have : Nonempty (Fin n) := ⟨⟨0,by exact_mod_cast hn⟩⟩
  let d : Side n :=
    ⟨g, Finset.univ.map (Fin.castLEEmb (by omega : k ≤ n)), by
      rw [Finset.card_map, Finset.card_univ, Fintype.card_fin,e,Nat.cast_add]; ring⟩
  obtain ⟨t,ht,p⟩ := h.good.pivot h.params (h.mem n) (h.round n) _
    (d.pert_interior hz hr.le (by linarith))
  have hw (j : Lane) : t.w ((route j).avg (Fin n)) ≤ η := by
    rw [Route.avg,Fintype.card_fin,p.legal_t.w_smul ((route j).total_mem) (by positivity),
      inv_pow, inv_mul_le_iff₀ (by positivity)]
    by_cases e : j = d.g
    · subst j
      have hrη := (lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp hrt).1
      have hc := h.cost_own hz hr h1 h2 d p
      change t.w d.full ≤ _
      change r*(32*κ d.g.1) < η at hrη
      linear_combination hc + ((n:ℝ)^2/2)*hrη.le + ((n:ℝ)/2)*n1
    · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hz)
      linear_combination h.cost_other hz hr h1 h2 d p j e + (n:ℝ)*n2
  have gain := h.gain hz hr h1 h2 d p
  have lo := hm n hmn t ht p.toRefines hw
  have hh : κ g.1 * ((1-amp w g)*r^2 - 33*z) <
      16*r^2 * ((1-amp w g)*κ g.1 / 32) :=
    gain.trans_lt (mul_lt_mul_of_pos_left lo (by positivity))
  linarith [mul_lt_mul_of_pos_left (lt_min_iff.mp hzt).1 kp]

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
