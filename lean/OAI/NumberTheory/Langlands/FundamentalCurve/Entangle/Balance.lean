module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Live

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise BigOperators
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle


variable {n : ℕ}

/-- Balanced perturbation. -/
structure Side (n : ℕ) where
  g : Lane
  P : Finset (Fin n)
  half : (P.card : ℝ) = n / 2

namespace Side

variable (d : Side n)

abbrev a := route d.g
abbrev full := d.a.total (Fin n)
abbrev head := d.a.part d.P
def shift : ST (Fin n) := (2:ℝ) • d.head - d.full
def base (z : ℝ) : ST (Fin n) := d.full + z • 1
def pert (z r : ℝ) : ST (Fin n) := d.base z + r • d.shift

lemma pert_eq (z r) :
    d.pert z r = (1-r) • d.full + (2*r) • d.head + z • 1 := by
  unfold pert base shift; module

lemma pert_interior {z r} (hz : 0 < z) (hr : 0 ≤ r) (h1 : r ≤ 1) :
    d.pert z r ∈ interior (tests _) := by
  let c := tests_cone (Signed (Fin n))
  rw [pert_eq]
  exact c.add_int (c.add (c.smul (by linarith) d.a.total_mem)
    (c.smul (by positivity) (d.a.part_mem _))) (c.smul_int hz one_interior)

lemma base_mem {z} (hz : 0 ≤ z) : d.base z ∈ tests _ :=
  (tests_cone _).add d.a.total_mem
    ((tests_cone _).smul hz (interior_subset one_interior))

lemma central_base z : Central (d.base z) :=
  d.a.central_total.add (central_one.smul _)


variable [Nonempty (Fin n)]

lemma ortho (f : Form (ST (Fin n))) (Y)
    (hf : ∀ Q, Frame Q → ∀ X, f (turn Q X) Y = f X Y) : f d.shift Y = 0 := by
  unfold shift full head
  rw [f.sub1,f.smul1, Route.total]
  simp_rw [form_route_part _ _ hf]
  rw [d.half,Finset.card_univ,Fintype.card_fin]
  ring

omit [Nonempty (Fin n)] in
lemma shift_var (f : Form (ST (Fin n))) (p : ℝ)
    (hf : Kernel f d.a d.a p 0) : f d.shift d.shift = n * p := by
  unfold shift full head Route.total
  simp [hf.part]
  ring

lemma pert_var (f : Form (ST (Fin n))) (p : ℝ) (z r)
    (hf : Kernel f d.a d.a p 0)
    (hf' : ∀ Q, Frame Q → ∀ X Y, f (turn Q X) (turn Q Y) = f X Y) :
    f (d.pert z r) (d.pert z r) = f (d.base z) (d.base z) + r^2*(n*p) := by
  have ho := d.ortho f (d.base z) fun Q hQ X => by
    simpa only [d.central_base z Q hQ] using hf' Q hQ X (d.base z)
  simp only [pert,Form.add1,Form.add2,Form.smul1,Form.smul2,f.sym (d.base z) d.shift, ho,
    d.shift_var _ _ hf]
  ring


lemma pert_template (z r) :
    template _ (d.pert z r) (d.pert z r) = n + r^2*n := by
  have hk : Kernel (template (Fin n)) d.a d.a 1 0 := by
    simpa using (kernel_template d.g d.g (ι:=Fin n))
  rw [d.pert_var _ _ z r hk (fun Q hQ => hQ.template_turn)]
  unfold base full
  rw [Form.add1,Form.smul1,template_one,Form.add2,Form.smul2,
    (template _).sym (d.a.total _) 1,template_one,hk.total]
  simp

end Side

lemma lane_compl_eq (g : Lane) :
    1 - (route g).total (Fin n) =
      ∑ j ∈ Finset.univ.erase g, (route j).total (Fin n) := by
  rw [← sum_lane_total, Finset.sum_erase_eq_sub (h:=Finset.mem_univ g)]

lemma lane_compl_mem (g : Lane) :
    1 - (route g).total (Fin n) ∈ tests _ := by
  rw [lane_compl_eq]
  exact tests_sum fun _ _ => Route.total_mem _

lemma templateE_cross (κ) {g j : Lane} (hne : g ≠ j) :
    templateE κ (Fin n) ((route g).total _) ((route j).total _) =
    template (Fin n) ((route g).total _) ((route j).total _) := by
  simp [(kernel_templateE _ _ _).total, (kernel_template _ _).total,hne]

lemma templateE_cross_lb (κ) {g j : Lane} (hne : g ≠ j) :
    -(n:ℝ) ≤ templateE κ (Fin n) ((route g).total _) ((route j).total _) := by
  rw [templateE_cross _ hne,(kernel_template _ _).total,Fintype.card_fin]
  split <;> linarith [Nat.cast_nonneg (α:=ℝ) n]

lemma templateE_compl (κ) (g : Lane) :
    templateE κ (Fin n) ((route g).total _) (1 - (route g).total _) = -(n:ℝ) := by
  let X := (route g).total (Fin n)
  have : template (Fin n) X (1-X) = -(n:ℝ) := by
    rw [Form.sub2,Form.sym _ _ 1, template_one]
    simp [X,(kernel_template _ _).total]
  rw [←this]
  unfold X
  rw [lane_compl_eq,Form.sum2,Form.sum2]
  exact Finset.sum_congr rfl fun _ hj => templateE_cross _ (Finset.mem_erase.mp hj).1.symm

lemma templateE_lane_lb {κ : Fin 2 → ℝ} (g : Lane) (hp : 0 < κ g.1)
    (hn : 1 ≤ (n:ℝ)) :
    -(κ g.1 * n^2) ≤ templateE κ (Fin n) ((route g).total _) ((route g).total _) := by
  rw [(kernel_templateE _ _ _).total, Fintype.card_fin,ite_eq_left rfl,ite_eq_left rfl,ite_eq_left rfl]
  have h0 : (0:ℝ) ≤ n := by positivity
  linear_combination (κ g.1 * (n:ℝ) / 2) * hn + h0

namespace Live

variable [Nonempty (Fin n)] {κ : Fin 2 → ℝ} {δ L : ℝ} {B : Bank} {w : Thread}
variable (h : Live κ δ L B w)
include h

lemma e_shift (d : Side n) (j : Lane) :
    (w n).e ((route j).total _) d.shift = 0 := by
  rw [Form.sym]
  exact d.ortho _ _ fun Q hQ X => by
    simpa only [(route j).central_total Q hQ] using
      (h.round n).e_turn hQ X ((route j).total _)

omit [Nonempty (Fin n)] in
lemma w_base (d : Side n) {z} (hz : 0 ≤ z) (h1 : z ≤ 1) :
    (w n).w (d.base z) ≤ n + 33*z*n := by
  calc
    _ ≤ _ := (h.legal n).w_combo (tests_cone _) d.a.total_mem (interior_subset one_interior) hz
    _ ≤ (1+z) * (n + z * (16*n)) := by
      gcongr
      · exact (h.lane n d.g).le
      · exact h.w_one_bd n
    _ ≤ _ := by linear_combination 16 * z * (n:ℝ) * h1

omit [Nonempty (Fin n)] in
lemma w_pert (d : Side n) {z r} (hz : 0 ≤ z) (hr : 0 ≤ r)
    (h1 : z ≤ 1) (h2 : r ≤ 1) :
    (w n).w (d.pert z r) ≤ 44*n := by
  rw [Side.pert_eq]
  have c := tests_cone (Signed (Fin n))
  have hd : 0 ≤ 1-r := by linarith
  have hr' : 0 ≤ 2*r := by positivity
  have ha := c.smul hd d.a.total_mem
  have hb := c.smul hr' (d.a.part_mem d.P)
  have hc := c.smul hz (interior_subset one_interior)
  calc
    _ ≤ _ := (h.legal n).w_add c (c.add ha hb) hc
    _ ≤ 2*(2*((1-r)^2*n + (2*r)^2*(n/2)) + z^2*(16*n)) := by
      have hw := (h.legal n).w_add c ha hb
      rw [(h.legal n).w_smul d.a.total_mem hd,(h.legal n).w_smul (d.a.part_mem _) hr',
          h.lane,h.w_part,d.half] at hw
      rw [(h.legal n).w_smul (interior_subset one_interior) hz]
      gcongr
      exact h.w_one_bd n
    _ ≤ 2*(2*(1^2*n + (2*1)^2*(n/2)) + 1^2*(16*n)) := by gcongr; linarith
    _ = _ := by ring

lemma r_gain (d : Side n) {z r} (hz : 0 < z) (hr : 0 ≤ r)
    (h1 : z ≤ 1) (h2 : r ≤ 1) :
    ((1 - amp w d.g)*r^2 - 33*z)*n ≤ (w n).r (d.pert z r) - (w n).r (d.base z) := by
  have hc := (h.seed n).calibration (interior_subset (d.pert_interior hz hr h2))
  rw [zero_mul,sub_zero,d.pert_template] at hc
  have hk := h.toTight.kernel Channel.G d.a d.a (n:=n)
  rw [h.apart_nil] at hk
  have hg := d.pert_var (w n).g (amp w d.g) z r hk (fun _ hQ => (h.round n).g_turn hQ)
  unfold State.r
  linear_combination hc + h.w_base d hz.le h1 + hg

end Live
end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
