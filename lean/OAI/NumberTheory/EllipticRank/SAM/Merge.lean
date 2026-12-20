module
public import OAI.NumberTheory.EllipticRank.SAM.SeedRay
public import OAI.NumberTheory.EllipticRank.SAM.Deck

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
open scoped Clock
variable {c : Clock G} {I : NSA.Obj.{0}} {P B : ℝˢ}

abbrev Rays (c : Clock G) (I : NSA.Obj.{0}) := Deck c.q (Ray I)
abbrev Coeff (c : Clock G) (n : ℕˢ) := Deck c.q (HFin n)

@[internal]
def overlay (W : Rays c I) (b : Deck c.q (fixed ℕ)) : Ray I :=
  ★[S:=c.S]((
    fun x => ∑ i, S * b i * (W i).1 x,
    fun x => ∑ i, S * b i * (W i).2 x))

@[internal, trop_unfold]
def bigger (c : Clock G) (n : ℕˢ) (B : ℝˢ) :=
  (c.q : ℝˢ) * (c.S * ((n:ℝˢ)+1) * B)

theorem Room.bigger (r : Room c B) {n : ℕˢ} (m : (n:ℝˢ) ≼ₐ[(c.S:ℝˢ)] 1) :
    Room c (bigger c n B) := by constructor <;> xrtrop +cash only [r.low,r.mod,m]

private theorem sum_uniform {n : ℕ} {f : Fin n → ℝ} {b : ℝ} (h : ∀ i, f i ≤ b) :
    ∑ i, f i ≤ n * b := by simpa using Finset.sum_le_card_nsmul Finset.univ f b (fun i _ => h i)

private theorem raw {W : Rays c I} (pose : ∀ i, Pose c P B (W i))
    (n : ℕˢ) (b : Deck c.q (fixed ℕ)) (cap : ∀ i, b i ≤ n+1) :
    Pose c P (bigger c n B) (overlay W b) := by
  constructor

  · intro x hx
    have h := fun i => (pose i).left hx
    standardize with cap h
    push_cast
    rw [mul_assoc,mul_assoc _ B]

    apply sum_uniform; intro i
    refine mul_le_mul ?_ (h i) (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast cap i) (by positivity)

  · intro x hx
    have h := fun i => (pose i).right hx
    standardize with cap h
    push_cast
    rw [mul_assoc,mul_assoc _ B]
    apply sum_uniform; intro i
    refine mul_le_mul ?_ (h i) (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast cap i) (by positivity)
  · intro x y z hx hy hz e
    have h := fun i => (pose i).law hx hy hz e
    standardize with cap h
    push_cast
    rw [←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply sum_uniform; intro i
    rw [←mul_add,←mul_sub,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ _ * (b i:ℝ))]
    refine mul_le_mul ?_ (h i) (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast cap i) (by positivity)

variable {n : ℕˢ}

@[internal] def charge (b : Coeff c n) : Deck c.q (fixed ℕ) := ★(fun i => (b i).val+1)

/-- Sum ray readings with positive integer coefficients times S. -/
@[internal] def merge (W : Rays c I) (b : Coeff c n) := overlay W (charge b)
@[internal] def testRay (W : Rays c I) (b : Coeff c n) (j : HFin c.q) (t : ℕˢ) :=
  overlay W (Deck.write (charge b) (hval j) t)

theorem merge_pose {W : Rays c I} (pose : ∀ i, Pose c P B (W i)) (b : Coeff c n) :
    Pose c P (bigger c n B) (merge W b) :=
  raw pose _ _ (by standardize; intro i; dsimp; omega)

theorem test_pose {W : Rays c I} (pose : ∀ i, Pose c P B (W i))
    (b : Coeff c n) (j : HFin c.q) {t : ℕˢ} (ht : t ≤ n+1) :
    Pose c P (bigger c n B) (testRay W b j t) :=
  raw pose _ _ (by standardize with ht; intro i; dsimp; split <;> omega)

theorem merge_write (W : Rays c I) (b : Coeff c n) (j : HFin c.q) (t : HFin n) :
    merge W (Deck.write b (hval j) t) = testRay W b j (hval t+1) := by
  unfold merge testRay; congr 1
  standardize; funext; dsimp; split <;> rfl

private theorem delta_sum {k : ℕ} (j : Fin k) {f g : Fin k → ℕ} {d : ℕ}
    (h : ∀ i, f i = g i + if i = j then d else 0) :
    ∑ i, f i = (∑ i, g i) + d := by simp [h, Finset.sum_add_distrib]

theorem test_succ (W : Rays c I) (b : Coeff c n) (j : HFin c.q) (t : ℕˢ) (x : Page I) :
    ifst (testRay W b j (t+1)) x =
    ifst (testRay W b j t) x + c.S * ifst (W j) x := by
  standardize
  apply delta_sum j; intro i; dsimp
  by_cases e : i = j
  · subst i; simp; ring
  · simp [e,Fin.val_inj]

end OAI.NumberTheory.EllipticRank.SAM
