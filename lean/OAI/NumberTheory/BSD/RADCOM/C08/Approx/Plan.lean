module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Condition
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Nice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Optimize game cost and select interpolation parameters
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Set
open scoped BigOperators

/-- Find near-minimal cost/mass ratio and rational lower bound. -/
private lemma grid_min {Y : Type*} (P : Y → Prop) (m f : Y → ℝ)
    (hm : ∀ y, 0 ≤ m y) {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (low : ∀ y, P y → (2*r)*m y ≤ f y)
    {y₀} (p : P y₀) (pos : 0 < m y₀) (high : f y₀ ≤ m y₀) :
    ∃ a : ℝ, r ≤ a ∧
      (∃ n k : ℕ, 0 < k ∧ k ≤ n ∧ 1 ≤ κ^2 * n ∧ k/(n:ℝ) = a) ∧
      (∀ y, P y → a * m y ≤ f y) ∧
      ∃ y, P y ∧ 0 < m y ∧ f y ≤ (a + κ) * m y := by
  classical
  let b := min r (min κ (κ^2))
  have hb : 0 < b := lt_min hr (lt_min hκ (by positivity))
  obtain ⟨n,hn⟩ := exists_nat_gt (1/b)
  have hn' : (0:ℝ) < n := lt_trans (by positivity) hn
  have step : (1:ℝ)/n ≤ b := (div_le_iff₀ hn').mpr ((div_lt_iff₀' hb).mp hn).le
  obtain ⟨sr,hs⟩ := le_min_iff.mp step
  obtain ⟨sk,sk'⟩ := le_min_iff.mp hs
  let q (k : ℕ) := ∃ y, P y ∧ f y < (k/(n:ℝ) + 1/n) * m y
  have qn : q n := by
    refine ⟨y₀,p,lt_of_le_of_lt high ?_⟩
    rw [div_self hn'.ne', add_mul, one_mul]
    exact lt_add_of_pos_right _ (by positivity)
  have ex : ∃ k, q k := ⟨n,qn⟩
  let k := Nat.find ex
  let a := k/(n:ℝ)
  obtain ⟨y,py,fy⟩ := (Nat.find_spec ex : q k)
  have lt := (low y py).trans_lt fy
  have pos' : 0 < m y := (hm y).lt_of_ne (fun he ↦ by
    rw [← he,mul_zero,mul_zero] at lt
    exact lt_irrefl _ lt)
  have ra : r ≤ a := by
    have : 2*r < a + 1/n := (mul_lt_mul_iff_left₀ pos').mp lt
    linarith only [this,sr]
  have kp : 0 < k := by
    by_contra! h
    have : a = 0 := by simp [a, Nat.eq_zero_of_le_zero h]
    exact (hr.trans_le ra).ne' this
  refine ⟨a, ra, ⟨n,k,kp,Nat.find_min' ex qn,(div_le_iff₀ hn').mp sk',rfl⟩,
    fun z pz ↦ ?_, y,py,pos',
    fy.le.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl sk) pos'.le)⟩
  by_contra! bad
  apply Nat.find_min ex (show k-1 < k by omega)
  refine ⟨z,pz,?_⟩
  rw [Nat.cast_sub kp,Nat.cast_one,← add_div,sub_add_cancel]
  exact bad

variable {K L I : Type} [MetricSpace K] [Group K] [Fintype L]
variable {g : Grid K} {t : Tune g L}
variable {R : Type*} [Ring R] [Lab R]
variable {E : Input t R} {G : Web I t.d}

variable [LinearOrder I] [Fintype I]

structure Plan (W : Arena E G) (η : ℝ) where
  hits : G.Hits t.τ
  A : Corner R
  s : I → ℕ
  good : I → Prop
  x : ℕ
  z : ℕ
  away : Away A.zone x z
  nice : Nice W good A s
  most : 𝔼 i, mark (¬good i) ≤ t.ξ
  κ : ℝ
  rate : ℝ
  hκ : 0 < κ
  code : ∃ n k : ℕ, 0 < k ∧ k ≤ n ∧ 1 ≤ κ^2 * n ∧ k/(n:ℝ) = rate
  low (U : Cut R) : U.Local ({x,z}ᶜ) → rate * mass U ≤ W.mean s x z U
  high : W.mean s x z A.cut ≤ (rate + κ) * mass A.cut
  diag : 1 ≤ size I * t.ξ
  sparse : (t.d:ℝ)^2 ≤ size I * κ
  sat : κ + 6*κ ≤ η * rate^2
  ok : 5*g.ρ / size (Sel L t.d) + 3*κ ≤ 20*g.ρ * rate

variable [Nonempty I]

omit [LinearOrder I] in
private lemma enclose (s : I → ℕ) {x z} (h : Away (range s) x z)
    {U : Cut R} (hl : U.Local ({x,z}ᶜ)) (hp : 0 < mass U) :
    ∃ A : Corner R, Away A.zone x z ∧ (∀ i, s i ∈ A.zone) ∧ U = A.cut := by
  have sub : range s ⊆ ({x,z} : Set ℕ)ᶜ :=
    subset_compl_iff_disjoint_right.mpr h.disj.symm
  obtain ⟨p,loc,proj⟩ := hl.proj ((range_nonempty s).mono sub)
  obtain ⟨r,rsub,fin,lr⟩ := Lab.shrink loc
  rw [← proj.im_eq,mass_im] at hp
  have union := union_subset sub rsub
  refine ⟨⟨range s ∪ r, p, (finite_range _).union fin, lr.mono subset_union_right,
    proj.idem, hp⟩,
    ⟨fun hx ↦ union hx (.inl rfl),fun hz ↦ union hz (.inr rfl),h.ne⟩,
    fun i ↦ Or.inl (mem_range_self _), proj.im_eq.symm⟩

private lemma Arena.nice (W : Arena E G)
    {A : Corner R} {s : I → ℕ} (inj : Function.Injective s) (hs : ∀ i, s i ∈ A.zone)
    {x z} (h : Away A.zone x z)
    (small : size (Sel L t.d) * W.mean s x z A.cut ≤ (1 + t.z * t.ξ) * mass A.cut) :
    ∃ good, Nice W good A s ∧ 𝔼 i, mark (¬good i) ≤ t.ξ := by
  let f i := W.cost s x z A.cut i - mass A.cut
  refine ⟨fun i ↦ f i ≤ t.z * mass A.cut,
    ⟨inj,hs,?_⟩, ?_⟩
  · intro u v i hi ha
    rw [W.cost_same hs ha h]
    exact hi
  refine markov (f := f) (mul_pos t.hz A.mass_pos) (fun i ↦ sub_nonneg.mpr (W.lower ..))
    (fun _ hn ↦ (not_le.mp hn).le) ?_
  unfold f
  rw [Finset.expect_sub_distrib, Fintype.expect_const, ← W.cost_mean]
  linarith only [small]

variable [Nonempty L]

private lemma make_plan (E : Input t R) (hits : G.Hits t.τ)
    {η r κ : ℝ} (hη : 0 < η) (hr : 0 < r) (hr' : size (Sel L t.d)*r = 1/2)
    (hκ : 0 < κ)
    (gap : size (Sel L t.d) * κ ≤ t.z * t.ξ / 2)
    (tiny : size (Sel L t.d) * κ ≤ g.ρ)
    (sat : 7*κ ≤ η*r^2)
    (diag : 1 ≤ size I * t.ξ) (sparse : (t.d:ℝ)^2 ≤ size I * κ) :
    ∃ W : Arena E G, Nonempty (Plan W η) := by
  have hs := size.pos (Sel L t.d)
  obtain ⟨s,inj,_⟩ := Colors.fresh finite_empty I
  obtain ⟨x,z,h⟩ := Away.fresh (finite_range s)
  obtain ⟨W,U,loc,pos,feas⟩ := E.feasible G inj h
  have lower V : 2*r * mass V ≤ W.mean s x z V := by
    refine le_of_mul_le_mul_left (le_trans ?_ (W.low ..)) hs
    rw [← mul_assoc, mul_left_comm _ 2, hr']
    exact le_of_eq (by ring)
  obtain ⟨a,ha,code,low,V,lv,pv,high⟩ :=
    grid_min (fun V ↦ Cut.Local V ({x,z}ᶜ)) mass (W.mean s x z) mass_nn hr hκ
      (fun V _ ↦ lower V) loc pos (W.high ..)
  have base : size (Sel L t.d) * a ≤ 1 + t.z * t.ξ / 2 := by
    refine le_of_mul_le_mul_right (le_trans ?_ feas) pos
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (low U loc) hs.le
  obtain ⟨A,away,inside,rfl⟩ := enclose s h lv pv
  obtain ⟨good,nice,most⟩ := W.nice inj inside away (by
    refine (mul_le_mul_of_nonneg_left high hs.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [base,gap]) pv.le)
  refine ⟨W, ⟨⟨hits,A,s,good,x,z,away,nice,most,κ,a,hκ,code,low,high,diag,sparse,?_,?_⟩⟩⟩
  · rw [show κ + 6*κ = 7*κ by ring]
    exact sat.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le ha _) hη.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (by have := g.hρ; positivity))
  refine le_of_mul_le_mul_left ?_ hs
  rw [mul_add, mul_div_cancel₀ _ hs.ne', mul_left_comm _ (20*g.ρ), hr']
  linarith only [tiny,g.hρ]

theorem Input.plan (E : Input t R) {η : ℝ} (hη : 0 < η) :
    ∃ (J : Type) (_ : LinearOrder J) (_ : Fintype J) (_ : Nonempty J)
      (G : Web J t.d) (W : Arena E G), Nonempty (Plan W η) := by
  let S := size (Sel L t.d)
  have hs : 0 < S := size.pos _
  let r := (1/2) / S
  have hr : 0 < r := by unfold r; positivity
  have hr' : S*r = 1/2 := mul_div_cancel₀ _ hs.ne'
  have hp : 0 < t.z * t.ξ / 2 := half_pos (mul_pos t.hz t.hξ)
  have hq : 0 < η*r^2 := by positivity
  obtain ⟨κ,hκ,gap,tiny,sat⟩ :=
    ((Tiny.mul S hp).and ((Tiny.mul S g.hρ).and (Tiny.mul 7 hq))).pick
  obtain ⟨n,hn⟩ := exists_nat_gt (max (1/t.ξ) ((t.d:ℝ)^2 / κ))
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn.le
  have : 0 < (n:ℝ) := lt_of_lt_of_le (div_pos zero_lt_one t.hξ) h₁
  let : Nonempty (Fin n) := ⟨⟨0, Nat.cast_pos.mp this⟩⟩
  obtain ⟨G,hits⟩ := t.web (Fin n)
  refine ⟨Fin n, inferInstance, inferInstance, inferInstance, G,
    make_plan E hits hη hr hr' hκ gap tiny sat ?_ ?_⟩
  · simpa [size] using (div_le_iff₀ t.hξ).mp h₁
  · simpa [size] using (div_le_iff₀ hκ).mp h₂

end OAI.NumberTheory.BSD.RADCOM.C08.Approx
