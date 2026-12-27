module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.Columns

/-! Integral solution, rounding solution differences. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Polynomial Real

namespace BSD.P2.Collision

def Shape {R : Type*} [Field R] (n k l : ℕ) (x y : R) (f g : R[X]) :=
  g.natDegree ≤ n ∧ Vanish (f-g) x k ∧ Vanish g y l

namespace Columns

variable {F : Level} (c : Columns F)

def lin (r m : F) := C r - C m * X
abbrev lx := lin c.r c.m
abbrev ly := lin c.s c.t

lemma basis_id : C c.t * c.lx - C c.m * c.ly = 1 := by
  have h := congrArg C c.det
  simp only [_root_.map_mul,_root_.map_sub,_root_.map_one] at h
  unfold lx ly lin
  linear_combination h

lemma basis_x : C c.s * c.lx - C c.r * c.ly = X := by
  have h := congrArg C c.det
  simp only [_root_.map_mul,_root_.map_sub,_root_.map_one] at h
  unfold lx ly lin
  linear_combination X * h

variable {n k l : ℕ} {r m : F} {f g : F[X]}

lemma lin_eq (hm : m ≠ 0) : lin r m = C (-m) * (X - C (r/m)) := by
  have h : C m * C (r / m) = C r := by rw [← map_mul, mul_div_cancel₀ _ hm]
  rw [lin, map_neg, ← h]
  ring


lemma lin_degree (hm : m ≠ 0) : (lin r m).natDegree = 1 := by
  rw [lin_eq hm,natDegree_C_mul_of_isUnit (neg_ne_zero.mpr hm).isUnit,natDegree_X_sub_C]

lemma dx : c.lx.natDegree = 1 := lin_degree c.m_ne
lemma dy : c.ly.natDegree = 1 := lin_degree c.t_ne

lemma lin_dvd (hm : m ≠ 0) : Vanish f (r/m) k ↔ (lin r m)^k ∣ f := by
  rw [lin_eq hm,mul_pow,vanish_iff]
  have h := (isUnit_C.mpr (neg_ne_zero.mpr hm).isUnit).pow k
  refine ⟨fun h₁ => dvd_trans ?_ h₁, dvd_trans (dvd_mul_left ..)⟩
  exact (mul_dvd_mul_right h.dvd _).trans (by rw [one_mul])

lemma shape : Shape n k l c.x c.y f g ↔
    g.natDegree ≤ n ∧ c.lx ^ k ∣ f-g ∧ c.ly ^ l ∣ g := by
  rw [Shape,x,y,lin_dvd c.m_ne,lin_dvd c.t_ne]

def both (k l) := c.lx^k * c.ly^l

lemma both_degree (k l) : (c.both k l).natDegree = k+l := by
  rw [both,natDegree_mul,natDegree_pow,natDegree_pow,dx,dy,mul_one,mul_one]
  · exact pow_ne_zero _ (ne_zero_of_natDegree_gt (n := 0) (by rw [dx];decide))
  · exact pow_ne_zero _ (ne_zero_of_natDegree_gt (n := 0) (by rw [dy];decide))

lemma diff_dvd {g' : F[X]} (hg : Shape n k l c.x c.y f g)
    (hg' : Shape n k l c.x c.y f g') : c.both k l ∣ g-g' := by
  rw [c.shape] at hg hg'
  have cop : IsCoprime c.lx c.ly := ⟨C c.t, -C c.m, by linear_combination c.basis_id⟩
  refine cop.pow.mul_dvd ?_ (dvd_sub hg.2.2 hg'.2.2)
  simpa using dvd_sub hg'.2.1 hg.2.1

lemma patch (h : Shape n k l c.x c.y f g) {z}
    (hz : (c.both k l * z).natDegree ≤ n) :
    Shape n k l c.x c.y f (g + c.both k l * z) := by
  rw [c.shape] at h ⊢
  rw [← sub_sub]
  exact ⟨(natDegree_add_le ..).trans (max_le h.1 hz),
    dvd_sub h.2.1 (dvd_mul_of_dvd_left (dvd_mul_right ..) _),
    dvd_add h.2.2 (dvd_mul_of_dvd_left (dvd_mul_left ..) _)⟩

lemma quotient {g' : F[X]} (hg : Shape n k l c.x c.y f g)
    (hg' : Shape n k l c.x c.y f g') :
    ∃ z, g-g' = c.both k l * z ∧ z.natDegree ≤ n-(k+l) := by
  by_cases h : g-g' = 0
  · exact ⟨0,by simp [h],by simp⟩
  obtain ⟨z,hz⟩ := c.diff_dvd hg hg'
  refine ⟨z,hz,?_⟩
  have hd := (natDegree_sub_le g g').trans (max_le hg.1 hg'.1)
  rw [hz,← Ne.eq_def,mul_ne_zero_iff] at h
  rw [hz,natDegree_mul h.1 h.2,c.both_degree] at hd
  omega

def Safe (f : F[X]) := ∀ u, (gauge F (.finite u)).Fits f 0

lemma Safe.sub (hf : Safe f) (hg : Safe g) : Safe (f-g) := by
  intro u
  simpa using (hf u).sub (hg u)

lemma Safe.add (hf : Safe f) (hg : Safe g) : Safe (f+g) := by
  intro u
  simpa using (hf u).add (hg u)

lemma Safe.mul (hf : Safe f) (hg : Safe g) : Safe (f*g) := by
  intro u
  simpa using (hf u).mul (hg u)

lemma safe_C (h : ∀ u, (gauge F (.finite u)).av r ≤ 1) : Safe (C r) :=
  fun u => Gauge.C_fit _ ((h u).trans (exp_zero.ge))

lemma safe_x : Safe c.lx :=
  (safe_C fun u => (c.unit u).1).sub ((safe_C fun u => (c.unit u).2.1).mul (fun _ => Gauge.X_fit _))

lemma safe_y : Safe c.ly :=
  (safe_C fun u => (c.unit u).2.2.1).sub ((safe_C fun u => (c.unit u).2.2.2).mul (fun _ => Gauge.X_fit _))

lemma safe_both (k l) : Safe (c.both k l) := by
  intro u
  simpa [both] using ((c.safe_x u).pow k).mul ((c.safe_y u).pow l)

lemma peel (hd : f.natDegree ≤ n+1) (hf : Safe f) :
    ∃ a b, f = c.lx*a - c.ly*b ∧ a.natDegree ≤ n ∧ b.natDegree ≤ n ∧ Safe a ∧ Safe b := by
  let u := C (f.coeff 0)
  let w := f.divX
  have hu : Safe u := fun i => Gauge.C_fit _ ((hf i).coeff _)
  have hw : Safe w := fun i => Gauge.of_ultra _ (gauge_finite i) (fun j => by
    rw [coeff_divX]; exact (hf i).coeff _)
  have hd' : w.natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    rw [coeff_divX]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hd'' (r m : F) : (C r * u + C m * w).natDegree ≤ n :=
    (natDegree_add_le ..).trans (max_le (natDegree_mul_le.trans (by simp [u]))
      (natDegree_mul_le.trans (by simpa)))
  refine ⟨C c.t * u + C c.s * w, C c.m * u + C c.r * w, ?_, hd'' .., hd'' ..,
    ((safe_C fun i => (c.unit i).2.2.2).mul hu).add ((safe_C fun i => (c.unit i).2.2.1).mul hw),
    ((safe_C fun i => (c.unit i).2.1).mul hu).add ((safe_C fun i => (c.unit i).1).mul hw)⟩
  have hu' : w*X + u = f := divX_mul_X_add _
  linear_combination -hu' - w*c.basis_x - u*c.basis_id

lemma homogeneous (h : k+l = n+1) (hd : f.natDegree ≤ n) (hf : Safe f) :
    ∃ g, Shape n k l c.x c.y f g ∧ Safe g := by
  simp only [c.shape]
  induction n using Nat.strong_induction_on generalizing k l f with
  | h n ih =>
    cases k with
    | zero =>
      exact ⟨0,by simp,fun _ => Gauge.zero_fit _ _⟩
    | succ k =>
      cases l with
      | zero =>
        exact ⟨f,by simp [hd],hf⟩
      | succ l =>
        obtain _|n := n
        · omega
        obtain ⟨a,b,rfl,da,db,ha,hb⟩ := c.peel hd hf
        obtain ⟨g,⟨dg,gg,gg'⟩,hg⟩ := ih n (by omega) (show k+(l+1) = n+1 by omega) da ha
        obtain ⟨z,⟨dz,zz,zz'⟩,hz⟩ := ih n (by omega) (show k+1+l = n+1 by omega) db hb
        refine ⟨c.lx*g - c.ly*z, ⟨(natDegree_sub_le ..).trans (max_le
          (natDegree_mul_le.trans (by rw [c.dx]; omega))
          (natDegree_mul_le.trans (by rw [c.dy]; omega))), ?_,?_⟩,
          (c.safe_x.mul hg).sub (c.safe_y.mul hz)⟩
        · rw [sub_sub_sub_comm, ← mul_sub, ← mul_sub]
          exact dvd_sub (by rw [pow_succ']; exact mul_dvd_mul_left _ gg)
            (dvd_mul_of_dvd_right zz _)
        · exact dvd_sub (dvd_mul_of_dvd_right gg' _)
            (by rw [pow_succ']; exact mul_dvd_mul_left _ zz')

lemma safe_solution (h : k+l ≤ n) (hd : f.natDegree ≤ n) (hf : Safe f) :
    ∃ g, Shape n k l c.x c.y f g ∧ Safe g := by
  obtain ⟨g,⟨h₁,h₂,h₃⟩,hg⟩ := c.homogeneous (show k+(n+1-k) = n+1 by omega) hd hf
  exact ⟨g, ⟨h₁,h₂,h₃.weaken (by omega)⟩, hg⟩

private lemma budget_coeff (G : Gauge F) (hG : G.H = 1) {f g : F[X]} {r s : ℝ}
    (hf : G.Fits f r) (hg : ∀ i, G.av (g.coeff i) ≤ exp s) (i : ℕ) :
    G.av ((f*g).coeff i) ≤ exp (r+s) := by
  rw [coeff_mul,exp_add]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (G.av.sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (hf.total hG (Finset.range i.succ)) (exp_pos _).le))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [map_mul]; exact mul_le_mul_of_nonneg_left (hg _) (G.av.nonneg _)

open Filter

lemma global {p : Pole} (hp : p.Valid F) (hw : 0 < p.width)
    (fin : ∀ v : FPlace F, p.down F (.finite v) = 0)
    (w : ℝ) :
    ∀ᶠ K : ℕ in atTop, ∀ n k l, k+l ≤ n →
      (∀ v, (ag F v).Fits (c.both k l) (K * (w - p.down F (.infinite v)))) →
      ∀ f, f.natDegree ≤ n → Safe f →
        (∀ v, ∃ g, Shape n k l c.x c.y f g ∧
          ∀ i, (ag F v).av (g.coeff i) ≤ exp (K*w + 2)) →
        ∃ g, Shape n k l c.x c.y f g ∧ Price F K n (w • Pole.H) 3 g := by
  filter_upwards [round_poly hp hw] with K hround n k l hkl cost f hd hf h
  obtain ⟨g,hg,safe⟩ := c.safe_solution hkl hd hf
  choose a ha ha' using h
  choose z hz dz using fun v => c.quotient (ha v) hg
  let x : Place F → _
    | .infinite v => z v
    | .finite _ => 0
  obtain ⟨y,dy,-,hy⟩ := hround (n-(k+l)) 0 0 x (by simp)
    (by rintro (_|v) <;> simp [x,dz]) (fun _ => rfl)
    (fun _ _ h => (Nat.not_lt_zero _ h).elim)
  have hs := c.patch hg (natDegree_mul_le.trans (by rw [c.both_degree]; omega) :
    (c.both k l * y).natDegree ≤ n)
  refine ⟨_,hs,hs.1, fun v i => ?_⟩
  rw [Pole.down_smul,down_H]
  cases v with
  | finite v =>
    have hsafe : Safe y := fun u => Gauge.of_ultra _ (gauge_finite u)
      (fun j => by simpa [x,fin] using hy (.finite u) j)
    simpa using ((safe.add ((c.safe_both k l).mul hsafe)) v).coeff i
  | infinite v =>
    let G := ag F v
    have hh := budget_coeff G (gauge_infinite v) (cost v) (hy (.infinite v)) i
    rw [mul_sub _ w,sub_add_cancel] at hh
    change G.av ((c.both k l * (y - z v)).coeff i) ≤ _ at hh
    have eq : g + c.both k l * y = a v + c.both k l * (y - z v) := by
      rw [mul_sub,← hz]; abel
    rw [eq,coeff_add,gauge_infinite,mul_one,mul_one]
    refine (G.av.add_le ..).trans ((add_le_add (ha' v i) (hh.trans (show _ ≤ exp (K*w+2) from ?_))).trans ?_)
    · exact exp_le_exp.mpr (show K*w ≤ K*w+2 by linarith)
    · rw [← two_mul,show K*w + 3 = 1 + (K*w+2) by ring, exp_add 1]
      gcongr
      exact Gauge.two_exp

end Columns
end BSD.P2.Collision

end OAI.NumberTheory.BirchSwinnertonDyer
