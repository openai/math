module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.SpineDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Port.Flow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Weight.WeightCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.ArchCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Unary spine estimates

A graded calculus of estimates, where playing a slot product costs
the sum of the shifts needed for its factors. Errors controlled as
`Dark` families yield bead errors by truncating evaluations.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie

open P4.Hol Filter _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Real

variable {p : Nat.Primes} {O : Ops p} {I J : Type*} {n : I → ℕ} {u v : I → ℝ}

namespace Ops

section
variable {a b : I → Type} [∀ i, Finite (a i)] [∀ i, Finite (b i)]
  {X Y : ∀ i, Matrix (a i) (b i) O.R}

lemma Cheap.eqn (h : O.Cheap n X) (e : ∀ i, X i = Y i) : O.Cheap n Y :=
  funext e ▸ h

lemma Tiny.eqn (h : O.Tiny n X) (e : ∀ i, X i = Y i) : O.Tiny n Y :=
  funext e ▸ h

lemma Ultra.eqn (h : O.Ultra n X) (e : ∀ i, X i = Y i) : O.Ultra n Y :=
  funext e ▸ h

end

lemma poly_pc_N (n : I → ℕ) :
    Poly (fun i => pc (n i)) (fun i => pc (N (n i))) := by
  have hl : Poly (fun i => pc (n i)) (fun i => log (n i)) := by
    refine Poly.of_le' (Poly.refl _) ?_
    intro i
    change |log _| ≤ ell _
    rcases Nat.eq_zero_or_pos (n i) with e|e
    · simp [e,ell]
    · have h1 : (1:ℝ) ≤ n i := by exact_mod_cast e
      rw [abs_of_nonneg (log_nonneg h1)]
      unfold ell
      gcongr
      simp
  unfold N D pc
  unfold pc at hl
  apply Moderate.ell
  refine Moderate.of_le' (((hl.pow 4).exp).add (.const _ 1)) ?_
  intro i; rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact (Nat.ceil_lt_add_one (by positivity)).le

lemma eventually_le_N (n : I → ℕ) (k : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in comap n atTop, (n i : ℝ)^k ≤ δ * N (n i) := by
  have t : Tendsto (fun i => (n i : ℝ)) (comap n atTop) atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_comap
  filter_upwards [t.eventually (eventually_ge_atTop (δ⁻¹)),
    (tendsto_log_atTop.comp t).eventually (eventually_ge_atTop (k+1 : ℝ))]
    with i hi hj
  change (k:ℝ)+1 ≤ log (n i) at hj
  rw [← inv_mul_le_iff₀ hd]
  have hn := lt_of_lt_of_le (inv_pos.mpr hd) hi
  apply (mul_le_mul_of_nonneg_right hi (by positivity)).trans
  apply le_trans _ (Nat.le_ceil (D (n i)))
  rw [← pow_succ', D, ← exp_log (show 0 < (n i : ℝ) ^ (k+1) from pow_pos hn _),
    log_pow, exp_le_exp, Nat.cast_add, Nat.cast_one]
  have hp : 1 ≤ log (n i) := (le_add_of_nonneg_left (Nat.cast_nonneg k)).trans hj
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (hj.trans (le_self_pow₀ hp (by decide))) (by linarith)

lemma Decay.ultra_N [O.Laws]
    {a b : I × ℕ → Type} [∀ i, Finite (a i)] [∀ i, Finite (b i)]
    {x : ∀ i, Matrix (a i) (b i) O.R}
    (h : O.Decay (paced (fun i => n i)) Prod.snd x) :
    O.Ultra n (fun i => x (i, N (n i))) := by
  obtain ⟨δ,hd,h⟩ := h.reindex (fun i => (i, N (n i)))
  exact h.ultra n (.add (.abs (.refl _))
    ((Moderate.refl _).ell.trans <| poly_pc_N _)) fun k =>
      (eventually_le_N n k hd).mono fun _ hi => neg_le_neg hi

lemma Weight.cheap_N [O.Laws]
    {a b : ℕ → Type} [∀ i, Finite (a i)] [∀ i, Finite (b i)]
    {x : ∀ i, Matrix (a i) (b i) O.R}
    (h : O.Tame pc x) (n : I → ℕ) :
    O.Cheap n (fun i => x (N (n i))) :=
  (h.reindex _).cheap n (poly_pc_N n)

end Ops

namespace Spine

variable {M : Type*} [Ring M] {s : Log.Shape} {S : Spine O M s}
  {k l d e : ℕ}

section

variable {f g : Sec M}

lemma toll.zero (h : k ≤ l) : S.toll k l 0 := ⟨h,zero_mem _⟩

lemma toll.add (h : S.toll k l f) (h' : S.toll k l g) :
    S.toll k l (f+g) := ⟨h.1, add_mem h.2 h'.2⟩

lemma toll.neg (h : S.toll k l f) : S.toll k l (-f) := ⟨h.1,neg_mem h.2⟩

variable [S.Laws]

lemma toll.at (h : k+d ≤ l) (hf : f ∈ S.allowed d) : S.toll k l f :=
  ⟨by omega, Laws.allow_mono (show d ≤ l-k by omega) hf⟩

lemma over_add (h : S.toll k l f) (h' : S.toll k l g) (j) :
    S.over k l j (f+g) = S.over k l j f + S.over k l j g := by
  rw [over, Laws.slot_add _ h h', map_add]

lemma over_mul {r} (h : S.toll k l f) (h' : S.toll r k g) (j) :
    S.over r l j (f*g) = S.over k l j f * S.over r k j g := by
  rw [over, Laws.slot_mul _ h h', O.Rm_mul]

lemma over_zero (S : Spine O M s) [S.Laws] (h : k ≤ l) (j) :
    S.over k l j 0 = 0 := by
  simpa using over_add (S := S) (toll.zero h) (toll.zero h) j

lemma over_neg (h : S.toll k l f) (j) :
    S.over k l j (-f) = -S.over k l j f := by
  apply eq_neg_of_add_eq_zero_left
  rw [← over_add h.neg h, neg_add_cancel, S.over_zero h.1]

end

variable {f g : I → Sec M}
namespace Pace

lemma eqn (h : S.Pace u d f) (e : ∀ i, f i = g i) :
    S.Pace u d g := funext e ▸ h

lemma reindex (h : S.Pace u d f) (r : J → I) :
    S.Pace (fun j => u (r j)) d (fun j => f (r j)) :=
  ⟨fun j => h.mem (r j), fun k l hl => (h.tame k l hl).reindex (fun x : J × ℕ => (r x.1,x.2))⟩

lemma mono [O.Laws] [O.Complete] (h : S.Pace u d f) (hu : Poly v u) :
    S.Pace v d f := by
  have hv : Poly (paced v) (fun x => v x.1) := by unfold paced; growth_bound
  have ht : Poly (paced v) (fun x => pc x.2) := by unfold paced; growth_bound
  exact ⟨h.mem, fun k l hl =>
    (h.tame k l hl).mono (.add (hv.trans (hu.comp Prod.fst)).abs ht)⟩

variable [S.Laws]

lemma toll (h : S.Pace u d f) (hl : k+d ≤ l) (i) :
    S.toll k l (f i) := .at hl (h.mem i)

lemma up (h : S.Pace u d f) (le : d ≤ e) :
    S.Pace u e f :=
  ⟨fun i => Laws.allow_mono le (h.mem i), fun k l _ => h.tame k l (by omega)⟩

variable [O.Laws] [O.Complete]

lemma zero : S.Pace u d (fun _ => 0) := by
  refine ⟨fun _ => zero_mem _, fun k l hl => ?_⟩
  simp_rw [S.over_zero (show k ≤ l by omega)]
  exact .zero

lemma neg (h : S.Pace u d f) : S.Pace u d (fun i => -f i) :=
  ⟨fun i => neg_mem (h.mem i), fun k l hl =>
    (h.tame k l hl).neg.congr fun _ => (over_neg (h.toll hl _) _).symm⟩

lemma add (h : S.Pace u d f) (h' : S.Pace u d g) : S.Pace u d (fun i => f i + g i) :=
  ⟨fun i => add_mem (h.mem i) (h'.mem i), fun k l hl =>
    ((h.tame k l hl).add (h'.tame k l hl)).congr fun _ =>
      (over_add (h.toll hl _) (h'.toll hl _) _).symm⟩

lemma mul (h : S.Pace u d f) (h' : S.Pace u e g) :
    S.Pace u (d+e) (fun i => f i * g i) := by
  refine ⟨fun i => Laws.allow_mul (h.mem i) (h'.mem i), fun k l hl => ?_⟩
  have hd : k+e+d ≤ l := by omega
  exact ((h.tame (k+e) l hd).tmul (h'.tame k (k+e) le_rfl)).congr fun _ =>
    (over_mul (h.toll hd _) (h'.toll le_rfl _) _).symm

lemma sub (h : S.Pace u d f) (h' : S.Pace u d g) :
    S.Pace u d (fun i => f i - g i) :=
  (h.add h'.neg).eqn fun _ => (sub_eq_add_neg ..).symm

lemma sum (t : Finset J) {f : J → I → Sec M}
    (h : ∀ j ∈ t, S.Pace u d (f j)) :
    S.Pace u d (fun i => ∑ j ∈ t, f j i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]; rw [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

lemma one : S.Pace u d (fun _ => 1) :=
  ((Laws.one.reindex (fun _ : I => ())).mono (.const u _)).up (Nat.zero_le d)

end Pace

lemma Pace.heavy [O.Laws] (h : S.Base n d f) (k l : ℕ) (hl : k+d ≤ l) :
    O.Heavy n (fun i => S.final k l (n i) (f i)) :=
  ((h.tame k l hl).reindex (fun i => (i,N (n i)))).heavy n
    (.add (.abs (.refl _)) ((Moderate.refl _).ell.trans (Ops.poly_pc_N n)))

namespace Dark

lemma eqn (h : S.Dark n d f) (e : ∀ i, f i = g i) :
    S.Dark n d g := funext e ▸ h

lemma reindex (h : S.Dark n d f) (r : J → I) :
    S.Dark (fun j => n (r j)) d (fun j => f (r j)) :=
  ⟨h.toPace.reindex r, fun k l hl => (h.ultra k l hl).reindex r⟩

variable [S.Laws]

lemma up (h : S.Dark n d f) (le : d ≤ e) : S.Dark n e f :=
  ⟨h.toPace.up le, fun k l _ => h.ultra k l (by omega)⟩

variable [O.Laws] [O.Complete]

lemma zero : S.Dark n d (fun _ => 0) := by
  refine ⟨.zero, fun k l hl => ?_⟩
  simp_rw [final, S.over_zero (show k ≤ l by omega)]
  exact .zero

lemma neg (h : S.Dark n d f) : S.Dark n d (fun i => -f i) :=
  ⟨h.toPace.neg, fun k l hl =>
    (h.ultra k l hl).neg.eqn fun _ => (over_neg (h.toPace.toll hl _) _).symm⟩

lemma add (h : S.Dark n d f) (h' : S.Dark n d g) :
    S.Dark n d (fun i => f i + g i) :=
  ⟨h.toPace.add h'.toPace, fun k l hl =>
    ((h.ultra k l hl).add (h'.ultra k l hl)).eqn fun _ =>
      (over_add (h.toPace.toll hl _) (h'.toPace.toll hl _) _).symm⟩

lemma sub (h : S.Dark n d f) (h' : S.Dark n d g) :
    S.Dark n d (fun i => f i - g i) :=
  (h.add h'.neg).eqn fun _ => (sub_eq_add_neg ..).symm

lemma sum (t : Finset J) {f : J → I → Sec M}
    (h : ∀ j ∈ t, S.Dark n d (f j)) :
    S.Dark n d (fun i => ∑ j ∈ t, f j i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]; rw [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

end Dark

variable [S.Laws] [O.Laws] [O.Complete]

lemma Dark.mul_base (h : S.Dark n d f) (h' : S.Base n e g) :
    S.Dark n (d+e) (fun i => f i * g i) := by
  refine ⟨h.toPace.mul h', fun k l hl => ?_⟩
  have hd : k+e+d ≤ l := by omega
  exact ((h.ultra (k+e) l hd).mul_heavy (h'.heavy k (k+e) le_rfl)).eqn fun _ =>
    (over_mul (h.toPace.toll hd _) (h'.toll le_rfl _) _).symm

lemma Pace.mul_dark (h : S.Base n d f) (h' : S.Dark n e g) :
    S.Dark n (d+e) (fun i => f i * g i) := by
  refine ⟨h.mul h'.toPace, fun k l hl => ?_⟩
  have hd : k+e+d ≤ l := by omega
  exact ((h.heavy (k+e) l hd).mul_ultra (h'.ultra k (k+e) le_rfl)).eqn fun _ =>
    (over_mul (h.toll hd _) (h'.toPace.toll le_rfl _) _).symm

/-! ## Evaluating -/

lemma Pace.bounds {a : Type} [Finite a] {X : I → Matrix s a O.R}
    {x : I → ∀ j, Matrix ((S.port k).slot j) a O.R}
    (h : S.Pace u d f) (hl : k+d ≤ l)
    (ht : O.Tame (paced u) (fun z => x z.1 z.2))
    (hx : ∀ i, (S.port k).Shows (x i) (X i)) :
    O.Decay (paced u) Prod.snd (fun z =>
      S.mix (f z.1) * X z.1 -
        (S.port l).E z.2 * (S.over k l z.2 (f z.1) * x z.1 z.2)) ∧
      O.Tame u (fun i => S.mix (f i) * X i) :=
  (Laws.regular l).bounds (x := fun i j => S.over k l j (f i) * x i j)
    ((h.tame _ _ hl).tmul ht) (fun i => Laws.rel (h.toll hl i) (hx i))

lemma Pace.eval_final {a : Type} [Finite a] {X : Matrix s a O.R}
    {x : ∀ j, Matrix ((S.port k).slot j) a O.R}
    (h : S.Base n d f) (hl : k+d ≤ l) (hx : (S.port k).Shows x X) :
    O.Ultra n (fun i =>
      S.mix (f i) * X -
        (S.port l).E (N (n i)) * (S.final k l (n i) (f i) * x (N (n i)))) :=
  (h.bounds (x := fun _ => x) hl
    ((hx.tame.reindex Prod.snd).mono (by unfold paced; growth_bound)) (fun _ => hx)).1.ultra_N

lemma Pace.mix (h : S.Pace u d f) :
    O.Tame u (fun i => S.mix (f i)) := by
  obtain ⟨x,hx⟩ := Laws.split (S := S) 0
  exact (h.bounds (x := fun _ => x) le_rfl
    ((hx.tame.reindex Prod.snd).mono (by unfold paced; growth_bound)) (fun _ => hx)).2.congr
    fun _ => by rw [← map_mul,mul_one]

lemma Dark.mix (h : S.Dark n d f) :
    O.Ultra n (fun i => S.mix (f i)) := by
  obtain ⟨x,hx⟩ := Laws.split (S := S) 0
  exact ((h.toPace.eval_final le_rfl hx).add
    (((Laws.regular (S := S) _).tame.cheap_N n).heavy.mul_ultra
      ((h.ultra _ _ le_rfl).mul_heavy (hx.tame.cheap_N n).heavy))).eqn
    fun _ => by rw [sub_add_cancel, ← map_mul,mul_one]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Spine
