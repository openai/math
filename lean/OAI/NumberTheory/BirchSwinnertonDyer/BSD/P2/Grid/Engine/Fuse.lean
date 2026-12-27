module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Engine.Expansion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Site.Twill

/-!
# Fusing the local operators

The same power-and-basis expansion underlies

* the generation step for the local splitting (apply to the
  high-width pencil monomial, pack U/E powers at almost no loss);
* the local score estimate (charge scalar valuation plus U shift).

`Forge` primes for both usages. Its predicate represents a
single term, at some achieved gain. We pack into a sum of such
terms at any slightly discounted gain, up to a scalar clearing
factor (unit locally).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid

open _root_.CategoryTheory CategoryTheory Subobject SharedCat

universe v u

namespace Engine
open Chassis

variable {K : Type} [Fintype K] {pens : K → Pencil}
  {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C] {X Y : C}
  (G : Engine pens X)

variable {F : Level}

section
variable (L : Site F pens) (k : K) {d d' : ℚ}

def U (d : ℚ) := G.T (L.u k) (d / L.span k)

@[simp] lemma U_zero : G.U L k 0 = 1 := by simp [U]

lemma U_add (hd : 0 ≤ d) (hd' : 0 ≤ d') :
    G.Near (G.U L k (d+d')) (G.U L k d * G.U L k d') := by
  have := L.span_pos k
  simp only [U,add_div]
  exact G.T_add (by positivity) (by positivity)

lemma T_u (r) : G.T (L.u k) r = G.U L k (r * L.span k) := by
  rw [U,mul_div_cancel_right₀ _ (L.span_pos k).ne']

def E (d : ℚ) := G.T (L.e k) (d / L.span k)

@[simp] lemma E_zero : G.E L k 0 = 1 := by simp [E]

lemma E_add (hd : 0 ≤ d) (hd' : 0 ≤ d') :
    G.Near (G.E L k (d+d')) (G.E L k d * G.E L k d') := by
  have := L.span_pos k
  simp only [E,add_div]
  exact G.T_add (by positivity) (by positivity)

lemma T_e (r) : G.T (L.e k) r = G.E L k (r * L.span k) := by
  rw [E,mul_div_cancel_right₀ _ (L.span_pos k).ne']


end

lemma exists_small_at {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ d : ℚ, 0 ≤ d → d ≤ ε → d*y < x := by
  obtain ⟨ε,h,h'⟩ := exists_rat_btwn (show 0 < x / (|y|+1) by positivity)
  refine ⟨ε,by exact_mod_cast h,fun d hd hd' ↦ lt_of_le_of_lt ?_
    ((lt_div_iff₀ (by positivity : 0 < |y|+1)).mp h')⟩
  exact (mul_le_mul_of_nonneg_left (show y ≤ |y|+1 by linarith [le_abs_self y]) (by positivity)).trans (by gcongr)


/-- Additive monoid span, at fixed width/gain. -/
inductive Sums {A : Type*} [AddMonoid A] (P : A → Prop) : A → Prop
  | zero : Sums P 0
  | term {x} : P x → Sums P x
  | add {x y} : Sums P x → Sums P y → Sums P (x+y)

variable [DecidableEq K]

structure Forge (L : Site F pens) (β α : Tilt K) (μ : ℝ) where
  good : G.Op → (K → ℚ) → ℝ → Prop
  small : β.Small
  μnn : 0 ≤ μ
  mono {f a x y} : good f a x → y ≤ x → good f a y
  zero {a x} : good 0 a x
  mul {f g a b x y} : good f a x → good g b y → good (f*g) (a+b) (x+y)
  basic {f a} {c : ℝ} : G.Cost f a (c • Pole.H) → 0 ≤ a → good f a 0
  cash {c r} : IntAt F c → c ≠ 0 → 0 ≤ r →
    good (G.cash c r) 0 (r * (μ * L.S.depth c))
  U (k) {d} : 0 ≤ d → good (G.U L k d) (mark k d) ((α k + μ*β k)*d)
  E (k) {d} : 0 ≤ d → good (G.E L k d) (mark k d) (α k*d)

namespace Forge

variable {G} {L : Site F pens} {β α : Tilt K} {μ : ℝ}
  (H : G.Forge L β α μ)
  {a b : K → ℚ} {s t : Sec pens} {x y : ℝ} {f g : G.Op} {r : ℚ}

lemma cheap (h : G.Cost f 0 0) : H.good f 0 0 :=
  H.basic (c := 0) (by simpa) le_rfl

lemma mv (h : G.Near f g) (hg : H.good g a x) : H.good f a x := by
  obtain ⟨_,hu,rfl⟩ := h.fwd
  simpa using H.mul hg (H.cheap hu)

def Lot (a : K → ℚ) (x : ℝ) := Sums (fun f ↦ H.good f a x)

lemma move (h : G.Near f g) (hg : H.Lot a x g) : H.Lot a x f := by
  obtain ⟨_,hu,rfl⟩ := h.fwd
  clear h
  induction hg with
  | zero => rw [zero_mul]; exact Sums.zero
  | term hi => exact Sums.term (by simpa using H.mul hi (H.cheap hu))
  | add _ _ i j => rw [add_mul]; exact Sums.add i j

structure Ready (s : Sec pens) (a : K → ℚ) (x : ℝ) : Prop where
  valid : Valid a s
  good {r : ℚ} : 0 ≤ r → H.good (G.T s r) (r • a) (r*x)

namespace Ready

variable {H}

lemma mono (h : H.Ready s a x) (hle : y ≤ x) : H.Ready s a y :=
  ⟨h.valid,fun hr ↦ H.mono (h.good hr) (by gcongr)⟩

lemma mul (hs : H.Ready s a x) (ht : H.Ready t b y) : H.Ready (s*t) (a+b) (x+y) :=
  ⟨hs.valid.mul ht.valid, fun hr ↦ H.mv (G.T_mul hs.valid ht.valid hr) (by
    rw [smul_add,mul_add]
    exact H.mul (hs.good hr) (ht.good hr))⟩

lemma basic (hs : Valid a s) : H.Ready s a 0 := by
  obtain ⟨_,h⟩ := G.cost_uniform hs
  exact ⟨hs,fun hr ↦ by rw [mul_zero]; exact H.basic (h _ hr) (smul_nonneg hr hs.nonneg)⟩

lemma pow (h : H.Ready s a x) (n : ℕ) :
    H.Ready (s^n) ((n:ℚ) • a) (n*x) := by
  induction n with
  | zero => simpa using basic (H := H) .one
  | succ n ih =>
    simpa [pow_succ,add_smul,add_mul] using ih.mul h

lemma prod {ι : Type*} {S : Finset ι} {s : ι → Sec pens} {a : ι → K → ℚ} {x : ι → ℝ}
    (h : ∀ i ∈ S, H.Ready (s i) (a i) (x i)) :
    H.Ready (∏ i ∈ S, s i) (∑ i ∈ S, a i) (∑ i ∈ S, x i) := by
  classical induction S using Finset.induction_on with
  | empty => simpa using basic (H := H) .one
  | @insert i S hi ih => simpa [hi] using (h i (by simp)).mul (ih (fun j hj ↦ h j (by simp [hj])))

end Ready

section
variable {k : K}

lemma qual_u : H.Ready (L.u k) (mark k (L.span k)) ((α k+μ*β k)*L.span k) := by
  refine ⟨L.valid_u k,fun hr ↦ ?_⟩
  rw [T_u,← mark_smul]
  convert H.U k (mul_nonneg hr (L.span_pos k).le) using 1
  push_cast; ring

lemma qual_e : H.Ready (L.e k) (mark k (L.span k)) (α k*L.span k) := by
  refine ⟨L.valid_e k,fun hr ↦ ?_⟩
  rw [T_e,← mark_smul]
  convert H.E k (mul_nonneg hr (L.span_pos k).le) using 1
  push_cast; ring

variable {s' : (pens k).USec} {n : ℕ} {v : ℝ}

lemma powered {j : ℕ} (h : Powered F (L.A k).d (L.A k).u (L.A k).e (L.A k).basket n s' j) :
    H.Ready (Sec.incl pens k s') (mark k (n * (pens k).deg))
      (α k*(n * (pens k).deg) + μ*(β k*j) - (α k+μ*β k)*(2*L.span k)) := by
  obtain ⟨q,r,c,rfl,hc,hj,t,-,ht,rfl⟩ := h
  have e := (((H.qual_u (k := k)).pow q).mul ((H.qual_e (k := k)).pow r)).mul (.basic ht.valid)
  rw [← mark_smul,← mark_smul,← mark_add,← mark_add] at e
  rw [map_mul,map_mul,map_pow,map_pow, show (((q*(L.A k).d + r*(L.A k).d + c : ℕ) : ℚ)
    * (pens k).deg) = q * L.span k + r * L.span k + c * (pens k).deg from by
      simp only [Site.span]; push_cast; ring]
  apply e.mono
  have h₁ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hj)
    (mul_nonneg H.μnn (β.nonneg k))
  have h₂ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hc)
      (Nat.cast_nonneg (pens k).deg))
    (add_nonneg (α.nonneg k) (mul_nonneg H.μnn (β.nonneg k)))
  simp only [Site.span]
  push_cast at h₁ h₂ ⊢
  linear_combination h₁ + h₂

end

def loss (_ : G.Forge L β α μ) :=
  ∑ k, (α k + μ*β k)*(2*L.span k)

open Canvas Finset Matrix

variable {n : K → ℕ}

lemma blade (hn : L.Gears n) (i) :
    H.Ready (Site.blade hn i) (breadth pens n)
      (α.cap (breadth pens n) + μ * β.dot (L.num i) - H.loss) := by
  unfold Site.blade Tilt.cap Tilt.dot loss
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  conv in H.Ready _ _ _ => arg 3; rw [← sum_mark (breadth pens n)]
  refine Ready.prod fun k _ ↦ ?_
  simpa only [Site.num,Site.tag_eq hn,breadth,Rat.cast_mul,Rat.cast_natCast] using
    H.powered (((L.A k).basis (hn k)).powered (i k))

lemma weighted (hs : H.Ready s a y) {c} (hc : IntAt F c)
    (hv : L.S.abs c ≤ Real.exp x) :
    H.Ready (c • s) a (y - μ*x) := by
  obtain rfl|hne := eq_or_ne c 0
  · rw [zero_smul]
    refine ⟨.zero hs.valid.nonneg, fun hr ↦ ?_⟩
    obtain rfl|hr := hr.eq_or_lt
    · simpa using H.cheap Cost.one
    rw [G.T_zero_left hr]
    exact H.zero
  rw [L.S.abs_eq hne, Real.exp_le_exp] at hv
  have h : H.Ready (algebraMap Qbar _ c) 0 (μ * L.S.depth c) :=
    ⟨.scalar pens hc.2, fun hr ↦ by rw [smul_zero]; exact H.cash hc hne hr⟩
  rw [Algebra.smul_def]
  simpa using (h.mul hs).mono (y := y - μ*x) (by nlinarith [H.μnn])

lemma sum {ι : Type*} {S : Finset ι} {s : ι → Sec pens}
    (ha : 0 ≤ a) (hs : ∀ i ∈ S, H.Ready (s i) a x)
    (hr : 0 ≤ r) (hy : y < r*x) :
    H.Lot (r • a) y (G.T (∑ i ∈ S, s i) r) := by
  obtain ⟨ε,hε,e⟩ := exists_small_at (sub_pos.mpr hy) x
  refine G.expand (fun q f ↦ H.good f (q • a) (q*x)) (by simpa using H.cheap Cost.one)
    ?_ ha (fun i hi ↦ (hs i hi).valid) (Nat.le_pow_clog (by decide) S.card)
    (fun i hi _ h ↦ (hs i hi).good h.le) hr hε (H.Lot _ _)
    Sums.zero (fun _ _ ↦ Sums.add) ?_
  · intro _ _ _ _ _ _ h h'; rw [add_smul,Rat.cast_add,add_mul]; exact H.mul h h'
  intro q d f g hq hd hde eq hf hg
  have small := e d hd hde
  subst r
  rw [Rat.cast_add] at small
  rw [add_smul]
  exact Sums.term (H.mono (H.mul hf (H.basic hg (smul_nonneg hd ha))) (by linarith))

lemma pack (p : s.Pure n) (entire : s.Entire) (level : s.AtLevel F)
    (v : L.Value β s x) (hn : L.Gears n)
    (hr : 0 ≤ r) (hy : y < r * (α.cap (breadth pens n) + μ*x - H.loss)) :
    ∃ c, IntAt F c ∧ L.S.abs c = 1 ∧
      H.Lot (r • breadth pens n) y (G.cash c r * G.T s r) := by
  have ok : ∀ i, L.S.OK (restrict pens n s i) :=
    fun _ ↦ L.S.int_ok ⟨level _, entire _⟩
  obtain ⟨c,hc,u,h⟩ := L.S.digits.clear_family (Site.encode_vec_ok hn ok)
  refine ⟨c,hc,u,H.move (G.T_scale hc.2 (.of p entire) hr).symm ?_⟩
  rw [← inflate_restrict pens n p] at v ⊢
  rw [Site.adapted hn H.small] at v
  rw [Site.expansion hn,Finset.smul_sum]
  refine H.sum (breadth_nonneg _ _) (fun i _ ↦ ?_) hr hy
  rw [smul_smul]
  exact (H.weighted (H.blade hn i) (h i)
    (by rw [map_mul,u,one_mul]; exact v i)).mono (by linarith)

end Forge

omit [Fintype K] [DecidableEq K] in
lemma breadth_scale (pens : K → Pencil) (m : ℕ) (n : K → ℕ) :
    breadth pens (m • n) = (m:ℚ) • breadth pens n := by
  ext; simp [breadth,mul_assoc]

omit [DecidableEq K] in
lemma gear_up (L : Site F pens) (v : ℝ) :
    ∃ m : ℕ, 0 < m ∧ v < m ∧
      (∀ k, (L.A k).d * (pens k).deg ∣ m) ∧ ∀ n, L.Gears (m • n) := by
  obtain ⟨k,h⟩ := exists_nat_gt v
  let l := ∏ i, (L.A i).d * (pens i).deg
  have pl : 0 < l := Finset.prod_pos (fun i _ ↦ mul_pos (L.A i).pos (pens i).deg_pos)
  have dv (i) : (L.A i).d * (pens i).deg ∣ (k+1)*l :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  refine ⟨(k+1)*l, by positivity, h.trans_le (Nat.cast_le.mpr ?_), dv, ?_⟩
  · exact (Nat.le_succ k).trans (Nat.le_mul_of_pos_right _ pl)
  intro n i
  rw [Pi.smul_apply,smul_eq_mul]
  exact (dvd_mul_right _ _).trans ((dv i).trans (dvd_mul_right ..))

/-- Upgrade a Taylor value to an operator expansion. -/
theorem Forge.upgrade {G : Engine pens X} {L : Site F pens} {β α : Tilt K} {μ : ℝ}
    (H : G.Forge L β α μ)
    {s : Sec pens} {a : K → ℚ} {x y : ℝ} {r : ℚ}
    (hs : Valid a s) (level : s.AtLevel F) (v : L.Value β s x)
    (hr : 0 < r) (hy : y < r * (α.cap a + μ*x)) :
    ∃ (c : Qbar) (q : ℚ), IntAt F c ∧ L.S.abs c = 1 ∧ 0 ≤ q ∧
      H.Lot (r • a) y (G.cash c q * G.T s r) := by
  obtain rfl|ne := eq_or_ne s 0
  · refine ⟨1,0,⟨one_mem _, isIntegral_one⟩, map_one _, le_rfl,?_⟩
    rw [G.T_zero_left hr,mul_zero]; exact Sums.zero
  obtain ⟨m,hm,h,-,gear⟩ := gear_up L
    ((r:ℝ) * H.loss / (r * (α.cap a + μ*x) - y))
  rw [div_lt_iff₀ (sub_pos.mpr hy)] at h
  obtain ⟨s,rfl,rfl⟩ := hs.lift ne
  have hq : 0 ≤ r / m := by positivity
  obtain ⟨c,hc,u,g⟩ := H.pack (s.pure.pow m) (s.entire.pow m)
    (level.pow (fun k ↦ (L.A k).level) m) (v.pow m) (gear _) hq (y := y) (by
      rw [breadth_scale,Tilt.cap_smul]
      push_cast
      rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
      linarith)
  have e := (G.T_pow hs m hq).symm
  rw [mul_div_cancel₀ _ (by positivity)] at e
  rw [breadth_scale,smul_smul,div_mul_cancel₀ _ (by positivity)] at g
  exact ⟨_,_,hc,u,hq,H.move ((Near.refl _).mul e) g⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Engine
