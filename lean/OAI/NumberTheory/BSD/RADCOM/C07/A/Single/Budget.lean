module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.CellFan
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.DB
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.Prism

/-!
# Three anchors on a narrow cell

Frequencies and auxiliary width within a factor 1+ε in physical widths;
age cell thickness ≤ ε² times vertical width. Then the diagonal bound
gives the prism budget.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Single
open Set

def unitDepth {Λ L : Type*} (a : ℝ) (P : Λ → ℝ → L) (g : Λ) (u : ℝ) :=
  P g (a*u)

structure Narrow (D : Cell) (a ε : ℝ) : Prop where
  freq : D.nuHi ≤ D.nuLo * (1 + ε)
  thickness : D.h - D.u ≤ a * ε^2

/-! ### Elementary numerical estimates -/

open DiagBound

variable {Λ : Type*}

private lemma area_le (D : Cell) {t : ℝ} (ht : 0 ≤ t) :
    area D.box D.u t ≤ (D.h - D.u) * t := by
  unfold area
  rw [div_le_iff₀ (mul_pos (by norm_num) D.nuLo_pos)]
  let v := max (t - D.nuLo * (D.h - D.u)) 0
  have le : t - D.nuLo * (D.h - D.u) ≤ v := le_max_left ..
  change _ - v^2 ≤ _
  linarith only [mul_le_mul_of_nonneg_left le ht, sq_nonneg (t-v)]

private def price (D : Cell) (a c t : ℝ) (s : Finset Λ) (d : Λ → ℝ) :=
  ((∑ i ∈ s, (t + d i) * d i) + t * (D.nuHi * a + c - ∑ i ∈ s, d i)) /
    (D.nuLo * a * c)

private lemma mass_frac_le {D : Cell} {a c t : ℝ} {s : Finset Λ} {d : Λ → ℝ}
    (ha : 0 < a) (hc : 0 < c)
    (v : Valid D.box a c D.u t s d) :
    D.box.mass * frac D.box a c D.u t s d ≤
      D.floor.mass + D.area * price D a c t s d := by
  rw [Box.mass, frac, mul_comm D.h, mul_assoc, mul_div_cancel₀ _ v.h_pos.ne']
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (area_le D v.t_nonneg) (sub_nonneg.mpr v.sum_le)))
      (mul_pos (mul_pos D.nuLo_pos ha) hc).le)) D.ell_pos.le).trans ?_
  change _ ≤ D.u * D.ell + (D.ell * _) * _
  unfold price
  exact le_of_eq (by ring)

private def tau (ε : ℝ) := ε + 4 * ε^2

private def weight (ε A u : ℝ) := A * max (u - tau ε) 0

structure PrismRange (ε A A' c : ℝ) : Prop where
  small : Prism.Small ε
  pos : 0 < A
  le : A ≤ c
  le' : c ≤ A'
  close : A' ≤ A * (1 + ε)

namespace PrismRange
variable {ε A A' c u : ℝ} (w : PrismRange ε A A' c)
include w

private lemma cpos : 0 < c := w.pos.trans_le w.le

private lemma tpos : 0 < tau ε := add_pos_of_pos_of_nonneg w.small.pos (by positivity)

private lemma tiny1 :
    A * ε^2 + A * ε + c * ε^2 ≤ A * tau ε := by
  have le : c ≤ 2 * A := (w.le'.trans w.close).trans (by
    linarith only [mul_le_mul_of_nonneg_left (show ε ≤ 1 by linarith only [w.small.le])
      w.pos.le])
  unfold tau
  linarith only [mul_le_mul_of_nonneg_right le (sq_nonneg ε),
    mul_nonneg w.pos.le (sq_nonneg ε)]

private lemma tiny2 :
    A * ε^2 + A * ε^2 + c * ε ≤ A * tau ε := by
  unfold tau
  linarith only [mul_le_mul_of_nonneg_right (w.le'.trans w.close) w.small.pos.le,
    mul_nonneg w.pos.le (sq_nonneg ε)]

private lemma nonneg (u) : 0 ≤ weight ε A u :=
  mul_nonneg w.pos.le (le_max_right ..)

private lemma charge (u) : A * u ≤ A * tau ε + weight ε A u := by
  rw [← sub_le_iff_le_add', ← mul_sub]
  exact mul_le_mul_of_nonneg_left (le_max_left ..) w.pos.le

private lemma upper (hu : 0 ≤ u) : weight ε A u ≤ c * u :=
  mul_le_mul w.le (max_le (sub_le_self _ w.tpos.le) hu) (le_max_right ..) w.cpos.le

private lemma depth (hu : 0 ≤ u) : weight ε A u / c ∈ Icc 0 u :=
  ⟨div_nonneg (w.nonneg _) w.cpos.le, (div_le_iff₀' w.cpos).mpr (w.upper hu)⟩

private lemma half (hu : u ∈ Icc 0 (1/2)) : weight ε A u ≤ c * (1/2) :=
  (w.upper hu.1).trans (mul_le_mul_of_nonneg_left hu.2 w.cpos.le)

private lemma charge_eq (u) :
    ((A * tau ε + weight ε A u) * weight ε A u) / (A * c) =
      u * (weight ε A u / c) := by
  unfold weight
  rcases le_total (u - tau ε) 0 with h | h
  · simp [max_eq_right h]
  rw [max_eq_left h]
  have := w.pos
  have := w.cpos
  field_simp
  ring

private lemma err (hu : u ∈ Icc 0 (1/2)) :
    A * tau ε *
        (A' + c - (weight ε A (Prism.stub ε) + (weight ε A (Prism.stub ε) + weight ε A u))) /
        (A * c) ≤ ε * (1-u) + 32 * ε^2 := by
  have t : tau ε ≤ 2 * ε := by
    unfold tau
    linarith only [w.small.pos, mul_le_mul_of_nonneg_right w.small.le w.small.pos.le]
  have main : tau ε * (1 - u + 9 * ε) ≤ ε * (1-u) + 32 * ε^2 := by
    have e := mul_le_mul_of_nonneg_right t w.small.pos.le
    unfold tau at *
    linarith only [e,sq_nonneg ε,mul_nonneg (sq_nonneg ε) hu.1]
  rw [mul_assoc, mul_div_mul_left _ _ w.pos.ne']
  refine le_trans ?_ main
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ w.tpos.le
  rw [div_le_iff₀' w.cpos]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right w.le (by linarith only [hu.2,w.small.pos]))
  have g := w.charge (Prism.stub ε)
  unfold Prism.stub at *
  linarith only [g,w.charge u,w.close,w.le',mul_le_mul_of_nonneg_left t w.pos.le]

end PrismRange

namespace Frame.Regular
variable {L : Type*} [Lattice L] [IsModularLattice L] [SupSet L] [InfSet L]
  [Infinite Λ] {F : Frame Λ L} {r : L → ℝ} {m a c ε : ℝ} {B : Box} {D : Cell}
  (f : F.Regular B r m a c) (db : F.DB B r m a c) (hD : D.box ≤ B)

include f db hD

private lemma cell_witness {t} {s : Finset Λ} {d}
    (v : Valid D.box a c D.u t s d) :
    ∃ x, F.box D.box ≤ x ∧
      (∀ i y z, 0 ≤ y → 0 ≤ z →
        (D.nuLo * (D.h - D.u + y) + z ≤ t ∨
          (i ∈ s ∧ D.nuLo * y ≤ t + d i ∧ z ≤ d i)) →
        x ≤ F.pulse D .vert i y ⊔ F.pulse D .horiz i z) ∧
      r (F.box D.floor) - r x ≤ m * D.area * price D a c t s d := by
  obtain ⟨x,xl,xu,xr,b⟩ := db hD v
  refine ⟨x,xl,?_,?_⟩
  · intro i y z hy hz test
    rw [← f.cell_rect hD]
    have fl : D.band.box D.u = D.floor :=
      Box.ext rfl (max_eq_left D.u_nonneg)
    rw [fl] at xu
    have le := xr ⟨D.h,i,y,z⟩ ⟨D.h_nonneg, le_rfl,hy,hz,trivial,test⟩
    exact le_inf xu (by simpa only [Box.box_h] using le)
  · rw [mul_assoc] at b
    have ub := b.trans (mul_le_mul_of_nonneg_left (mass_frac_le f.a_pos f.c_pos v) f.mass.nonneg)
    linarith only [ub,f.mass.mass (D.floor_le.trans hD)]

theorem budget (small : Prism.Small ε) (n : Narrow D a ε) (h : 0 < D.h)
    (band : c ∈ Icc (D.nuLo * a) (D.nuHi * a)) :
    Prism.Budget (F.box D.box) (F.box D.floor) r
      (unitDepth a (F.pulse D .vert))
      (unitDepth c (F.pulse D .horiz)) ε := by
  classical
  let A := D.nuLo * a
  have w : PrismRange ε A (D.nuHi * a) c :=
    ⟨small,mul_pos D.nuLo_pos f.a_pos,band.1,band.2,
      (mul_le_mul_of_nonneg_right n.freq f.a_pos.le).trans (mul_right_comm ..).le⟩
  intro p q i hpq hp hq u hu
  let e := weight ε A (Prism.stub ε)
  let v := weight ε A u
  let d (g) := if g = i then v else e
  have pq : p ∉ ({q,i} : Finset Λ) := by simp [hpq,hp]
  have qi : q ∉ ({i} : Finset Λ) := by simp [hq]
  have dp : d p = e := ite_eq_right hp
  have dq : d q = e := ite_eq_right hq
  have di : d i = v := ite_eq_left rfl
  have good : Valid D.box a c D.u (A * tau ε) {p,q,i} d := by
    refine ⟨h, D.u_nonneg, D.u_le, (mul_pos w.pos w.tpos).le, ?_, ?_⟩
    · intro g _; unfold d; split <;> exact w.nonneg _
    · rw [Finset.sum_insert pq,Finset.sum_insert qi,Finset.sum_singleton, dp,dq,di]
      unfold e v
      linarith only [w.half hu,w.half small.stub_mem,band.2,w.cpos]
  obtain ⟨x,xl,test,b⟩ := f.cell_witness db hD good
  refine ⟨e/c,w.depth small.stub_mem.1,v/c,w.depth hu.1,x,xl,?_,?_,?_⟩
  · have ha := f.a_pos
    have hc := f.c_pos
    have he := small.pos
    have cost : D.nuLo * (D.h - D.u) ≤ A * ε^2 := by
      unfold A
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left n.thickness D.nuLo_pos.le
    rintro _ (⟨g,rfl⟩|⟨g,rfl⟩) <;>
      unfold unitDepth <;>
      refine test _ _ _ (by positivity) (by positivity) (Or.inl ?_) <;>
      rw [mul_add, ← mul_assoc] <;>
      refine le_trans (add_le_add (add_le_add cost le_rfl) le_rfl) ?_
    · exact w.tiny1
    · exact w.tiny2
  · have anchor (g) (mg : g ∈ ({p,q,i} : Finset Λ)) {b} (hb : 0 ≤ b)
        (eq : d g = weight ε A b) :
        x ≤ F.pulse D .vert g (a * b) ⊔
          F.pulse D .horiz g (c * (weight ε A b / c)) := by
      rw [mul_div_cancel₀ _ w.cpos.ne']
      refine test _ _ _ (mul_nonneg f.a_pos.le hb) (w.nonneg _)
        (Or.inr ⟨mg, ?_, eq.ge⟩)
      rw [eq, ← mul_assoc]
      exact w.charge _
    exact le_inf (le_inf (anchor p (by simp) small.stub_mem.1 dp)
      (anchor q (by simp) small.stub_mem.1 dq)) (anchor i (by simp) hu.1 di)
  · rw [f.cell_mass hD]
    refine b.trans (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg f.mass.nonneg D.area_nonneg))
    rw [price, Finset.sum_insert pq, Finset.sum_insert qi, Finset.sum_singleton,
      Finset.sum_insert pq, Finset.sum_insert qi, Finset.sum_singleton, dp,dq,di,
      add_div,add_div,add_div]
    unfold e v
    rw [w.charge_eq, w.charge_eq]
    linarith only [w.err hu]

end Frame.Regular
end OAI.NumberTheory.BSD.RADCOM.Cones.Single
