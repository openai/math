module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Tip

/-!
# Bounded elimination and the finite grid obstruction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Turn

open Filter MPoly Twist
open scoped Topology

open MvPolynomial

variable {μ : Type} {y : μ} {q f g r : Poly μ}

lemma no_dvd (h : f ≠ 0) (low : width f y < width q y) : ¬ q ∣ f :=
  fun d => low.not_ge (width_dvd h d y)

/-- Nonzero first pseudo-remainder when reducing modulo the prime q. -/
lemma Remainder.ne_first (h : Remainder y f q r)
    (hq : Prime q) (pos : 0 < width q y) (nd : ¬ q ∣ f) : r ≠ 0 := by
  obtain ⟨a,b,e,an,wa⟩ := h
  rintro rfl
  have : q ∣ a*f := by rw [sub_eq_zero.mp e.symm]; exact dvd_mul_left ..
  exact no_dvd an (wa.trans_lt pos) ((hq.dvd_or_dvd this).resolve_right nd)

/-- Nonzero subsequent pseudo-remainder. We always reduce q against
the previous remainder, which has strictly lower tip degree than q. -/
lemma Remainder.ne_next (h : Remainder y q g r)
    (hq : Prime q) (pos : 0 < width g y) (low : width g y < width q y) : r ≠ 0 := by
  obtain ⟨a,b,e,an,wa⟩ := h
  rintro rfl
  have eq := (sub_eq_zero.mp e.symm).symm
  have : q ∣ b*g := by rw [eq]; exact dvd_mul_left ..
  obtain ⟨c,hc⟩ := (hq.dvd_or_dvd this).resolve_right (no_dvd (ne_of_width_pos pos) low)
  have ca : c*g = a := mul_left_cancel₀ hq.ne_zero (by rw [← mul_assoc,← hc,eq,mul_comm])
  exact no_dvd an (wa.trans_lt pos) (ca ▸ dvd_mul_left ..)

/-- Uniform box bound. -/
def Small (f : Poly μ) (d : ℝ) := ∀ i, width f i ≤ d

lemma Small.mono {a b : ℝ} (hf : Small f a) (h : a ≤ b) : Small f b :=
  fun i => (hf i).trans h

lemma Small.mul {a b : ℝ} (hf : Small f a) (hg : Small g b) : Small (f*g) (a+b) :=
  fun i => (width_mul_le _ _ i).trans (add_le_add (hf i) (hg i))

lemma Small.pow {a : ℝ} (hf : Small f a) (k : ℕ) : Small (f^k) (k*a) :=
  fun i => (width_pow ..).le.trans (mul_le_mul_of_nonneg_left (hf i) (Nat.cast_nonneg _))

def Cuts (y : μ) (q f : Poly μ) (d : ℝ) :=
  ∃ r : Poly μ, r ≠ 0 ∧ width r y = 0 ∧ Small r d ∧ ∃ a b : Poly μ, r = a*f + q*b

lemma Cuts.back {d : ℝ} (cut : Cuts y q g d) (a b : Poly μ) (e : g = a*f + q*b) :
    Cuts y q f d := by
  obtain ⟨r,n,w,s,c,t,rfl⟩ := cut
  exact ⟨_,n,w,s,c*a,c*b+t,by rw [e]; ring⟩

variable [Fintype μ] {B : ℝ}

lemma cuts_aux (hq : Prime q) (bq : Small q B) (k : ℕ)
    (low : width g y < width q y) (gn : g ≠ 0) (fuel : g.degreeOf y ≤ k)
    {D : ℝ} (hD : B ≤ D) (bg : Small g D) :
    Cuts y q g (D * (1+B)^k) := by
  have b0 := (width_nonneg q y).trans (bq y)
  have one : 1 ≤ 1+B := le_add_of_nonneg_right b0
  induction k generalizing g D with
  | zero =>
    have wy : width g y = 0 := by simp [width,Nat.eq_zero_of_le_zero fuel]
    rw [pow_zero,mul_one]
    exact ⟨g,gn,wy,bg,1,0,by simp⟩
  | succ k ih =>
    rcases (show 0 ≤ width g y from width_nonneg _ _).eq_or_lt with wy | pos
    · exact ⟨g,gn,wy.symm,bg.mono (le_mul_of_one_le_right (b0.trans hD)
        (one_le_pow₀ one)),1,0,by simp⟩
    obtain ⟨r,h,lt,box⟩ := pseudo q pos
    have br : Small r (D * (1+B)) := fun i => (box i).trans (by
      rw [mul_add,mul_one,mul_comm D]
      exact add_le_add ((bq i).trans hD)
        (mul_le_mul (bq y) (bg i) (width_nonneg _ _) b0))
    have fuel' : r.degreeOf y ≤ k := by
      have : r.degreeOf y < g.degreeOf y := by unfold width at lt; exact_mod_cast lt
      omega
    have cut := ih (lt.trans low) (h.ne_next hq pos low) fuel'
      (hD.trans (le_mul_of_one_le_right (b0.trans hD) one)) br
    obtain ⟨a,b,e,_⟩ := h
    rw [pow_succ',← mul_assoc]
    exact cut.back (-b) a (by rw [e]; ring)

def cutFactor (y : μ) (q : Poly μ) (B : ℝ) :=
  B * (1+B) * (1+B)^q.degreeOf y

lemma cuts (hq : Prime q) (pos : 0 < width q y) (bq : Small q B)
    (nd : ¬ q ∣ f) {N : ℝ} (hN : 1 ≤ N) (bf : Small f (N*B)) :
    Cuts y q f (N * cutFactor y q B) := by
  obtain ⟨r,h,lt,box⟩ := pseudo f pos
  have b0 := (width_nonneg q y).trans (bq y)
  have bd : B ≤ N*B := le_mul_of_one_le_left b0 hN
  have br : Small r (N*B * (1+B)) := fun i => (box i).trans (by
    rw [mul_add,mul_one]
    exact add_le_add (bf i) (mul_le_mul (bf y) (bq i) (width_nonneg _ _) (b0.trans bd)))
  have fuel : r.degreeOf y ≤ q.degreeOf y := by unfold width at lt; exact_mod_cast lt.le
  have cut := cuts_aux hq bq _ lt (h.ne_first hq pos nd) fuel
    (bd.trans (le_mul_of_one_le_right (b0.trans bd) (le_add_of_nonneg_right b0))) br
  obtain ⟨a,b,e,_⟩ := h
  rw [cutFactor,← mul_assoc,← mul_assoc]
  exact cut.back a (-b) (by rw [e]; ring)

variable {c η : ℝ}

lemma high_dead (L : Poly μ) (nz : L ≠ 0) (y : μ) (hc : 1 ≤ c) (x : μ → K)
    (hx : eval x L = 0) (a : ℝ) : High x (pointy y c) a (L ^ ⌈a⌉₊) := by
  have h : 1 ≤ deep x (pointy y c) L :=
    (high_iff nz).mp (high_eval (pointy_nonneg _ (zero_le_one.trans hc))
      (by intro i _; unfold pointy; split <;> first | exact hc | exact le_rfl) hx)
  rw [high_iff (pow_ne_zero _ nz),deep_pow _ _ nz]
  exact (Nat.le_ceil _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h)

def Target (q : Poly μ) (y : μ) (x : μ → K) : Prop :=
  Puncture x y q ∧ ∀ i, i ≠ y → Low (x i)

/-- A fixed finite set of spear points forces divisibility by q on any
scale: order lower bound η per scale and box bound B per scale. -/
lemma targets (hq : Prime q) (pos : 0 < width q y) (bq : Small q B)
    (hc : width q y < c) (highc : 1 ≤ c) (hη : 0 < η) :
    ∃ t : Finset (μ → K), (∀ x ∈ t, Target q y x) ∧
      ∀ ⦃N : ℝ⦄, 1 ≤ N → ∀ ⦃f : Poly μ⦄, Small f (N*B) →
        (∀ x ∈ t, High x (pointy y c) (N*η) f) → q ∣ f := by
  classical
  obtain ⟨L,hL⟩ := crown pos
  let D := cutFactor y q B + (η+1)*B
  obtain ⟨s,hs,cost,low⟩ := low_grid (∑ i, D * pointy y c i) hη
  let X := {x : μ → s // eval (fun i => (x i : K)) L ≠ 0}
  choose z eq hz using fun x : X => hL.puncture x.2
  refine ⟨Finset.univ.image z, ?_, ?_⟩
  · intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    refine ⟨hz j, fun i hi => ?_⟩
    rw [eq j i hi]
    exact low _ (j.1 i).2
  intro N hN f bf hf
  by_contra nd
  obtain ⟨r,rn,ry,br,a,b,e⟩ := cuts hq pos bq nd hN bf
  have b0 : 0 ≤ B := pos.le.trans (bq y)
  have n0 : 0 < N := zero_lt_one.trans_le hN
  let k := ⌈N*η⌉₊
  have bk : (k:ℝ) ≤ N*(η+1) := by
    dsimp [k]
    linarith [Nat.ceil_lt_add_one (mul_nonneg n0.le hη.le)]
  have bl : Small L B := fun i => (hL.box i).trans (bq i)
  have box : Small (r * L^k) (N*D) :=
    (br.mul (bl.pow k)).mono (by dsimp [D]; linarith [mul_le_mul_of_nonneg_right bk b0])
  have w := pointy_nonneg y (pos.trans hc).le
  apply mul_ne_zero rn (pow_ne_zero k hL.ne)
  apply net_block hs w n0 box cost
  intro x hx
  by_cases dead : eval x L = 0
  · exact (high_dead L hL.ne y highc x dead _).of_dvd w (dvd_mul_left ..)
  let j : X := ⟨fun i => ⟨x i,hx i⟩,dead⟩
  have ok := hf (z j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hr := (hz j).descend hc (ok.of_dvd w (dvd_mul_left f a)) ry e
  have moved : High x (pointy y c) (N*η) r :=
    hr.of_free ry (fun i hi => (eq j i hi).symm)
  exact moved.of_dvd w (dvd_mul_right ..)

omit [Fintype μ] in
lemma Small.of_dvd (bf : Small f B) (fn : f ≠ 0) (d : g ∣ f) :
    Small g B :=
  fun i => (width_dvd fn d i).trans (bf i)

/-- Same points, force higher powers by raising the order requirement. -/
theorem power_targets (hq : Prime q) (pos : 0 < width q y) (bq : Small q B)
    (hc : width q y < c) (highc : 1 ≤ c) (hη : 0 < η) :
    ∃ t : Finset (μ → K), (∀ x ∈ t, Target q y x) ∧
      ∀ ⦃N : ℝ⦄, 1 ≤ N → ∀ (m : ℕ) ⦃f : Poly μ⦄, Small f (N*B) →
        (∀ x ∈ t, High x (pointy y c) (N*η + m*deep x (pointy y c) q) f) → q^m ∣ f := by
  obtain ⟨t,ht,h⟩ := targets hq pos bq hc highc hη
  refine ⟨t,ht,?_⟩
  intro N hN m
  induction m with
  | zero => simp
  | succ m ih =>
    intro f bf hf
    by_cases fn : f = 0
    · simp [fn]
    obtain ⟨g,hg⟩ := h hN bf (fun x hx => (hf x hx).mono (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) (deep_nonneg (pointy_nonneg _ (pos.trans hc).le)))))
    subst f
    rw [pow_succ']
    apply mul_dvd_mul (dvd_refl _) (ih (bf.of_dvd fn (dvd_mul_left ..)) _)
    intro x hx
    exact peel hq.ne_zero (hf x hx) (by push_cast; linarith)

end Turn
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
