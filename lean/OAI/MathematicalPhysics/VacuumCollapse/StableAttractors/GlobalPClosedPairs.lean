module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.RDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Pair bounds and smooth correction in raw spaces

Abstract setup for simultaneous preparation:
* calculus in the topology `near` corresponding to a `RawSpace` (and
  in a scale of spaces indexed by regularity j);
* smooth solvability and stability from an approximate linearization
  with right inverse and a lower-order small-Lipschitz nonlinear
  remainder (`correct`, `patches`);
* to ultimately get that smallness and many other estimates conveniently,
  pair estimates (`Bound`) with an additional weight for the difference.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open Filter Topology
open scoped Accelerate FastAdditive

/-! ## Raw-space topology -/

section
namespace ClosedPrep

variable {E F G : Type}
  [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]
  {S : RawSpace E} {T : RawSpace F} {U : RawSpace G}

section topology

/-- Neighborhoods measured in the raw seminorm; require the *difference*
to belong to the raw space. -/
def near (S : RawSpace E) (x : E) : Filter E where
  sets := { A | ∃ r > 0, ∀ y, S.Bd r (y - x) → y ∈ A }
  univ_sets := ⟨1, one_pos, fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨r, hr, h⟩ hsub
    exact ⟨r, hr, fun y hy => hsub (h y hy)⟩
  inter_sets := by
    rintro _ _ ⟨r, hr, h⟩ ⟨s, hs, hs'⟩
    exact ⟨min r s, lt_min hr hs, fun y hy =>
      ⟨h y (hy.mono (min_le_left ..)), hs' y (hy.mono (min_le_right ..))⟩⟩

/-- Lipschitz map on a subset of a raw space. -/
structure Lip (S : RawSpace E) (T : RawSpace F) (K : ℝ) (f : E → F) (A : Set E) : Prop where
  nonneg : 0 ≤ K
  dom : ∀ ⦃x⦄, x ∈ A → S.Has x
  mem : ∀ ⦃x⦄, x ∈ A → T.Has (f x)
  est : ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A →
    T.size (f x - f y) ≤ K * S.size (x - y)

def LocalLip (S : RawSpace E) (T : RawSpace F) (f : E → F) (x : E) : Prop :=
  ∃ A ∈ near S x, ∃ K, Lip S T K f A

variable {x : E} {r : ℝ}

theorem eventually_near {P : E → Prop} :
    (∀ᶠ y in near S x, P y) ↔ ∃ r > 0, ∀ y, S.Bd r (y - x) → P y := Iff.rfl

theorem eventually_bd (S : RawSpace E) (x : E) (hr : 0 < r) :
    ∀ᶠ y in near S x, S.Bd r (y - x) :=
  eventually_near.mpr ⟨r, hr, fun _ h => h⟩

theorem has_of_sub {y} (hx : S.Has x) (hy : S.Has (y - x)) : S.Has y :=
  sub_add_cancel y x ▸ S.add hy hx

theorem eventually_has (S : RawSpace E) (hx : S.Has x) : ∀ᶠ y in near S x, S.Has y :=
  (eventually_bd S x one_pos).mono fun _ h => has_of_sub hx h.has

theorem self_of_near {P : E → Prop} (h : ∀ᶠ y in near S x, P y) : P x := by
  obtain ⟨_, hr, h⟩ := eventually_near.mp h
  exact h x (by rw [sub_self]; exact S.bd_zero.mono hr.le)

theorem tendsto_near {ι : Type*} {l : Filter ι} {z : ι → E} :
    Tendsto z l (near S x) ↔ ∀ r, 0 < r → ∀ᶠ i in l, S.Bd r (z i - x) := by
  refine ⟨fun h _ hr => h.eventually (eventually_bd S x hr), ?_⟩
  rintro h _ ⟨r, hr, h'⟩
  exact (h r hr).mono fun _ => h' _

variable {f g : E → F} {K L : ℝ} {A : Set E}

namespace Lip

theorem sub (h : Lip S T K f A) (hx : x ∈ A) {y} (hy : y ∈ A) :
    T.Bd (K * S.size (x - y)) (f x - f y) :=
  ⟨T.sub (h.mem hx) (h.mem hy), h.est hx hy⟩

theorem mono (h : Lip S T K f A) {A'} (ha : A' ⊆ A) :
    Lip S T K f A' where
  nonneg := h.nonneg
  dom _ hx := h.dom (ha hx)
  mem _ hx := h.mem (ha hx)
  est _ hx _ hy := h.est (ha hx) (ha hy)

theorem weaken (h : Lip S T K f A) (hle : K ≤ L) : Lip S T L f A :=
  { h with
    nonneg := h.nonneg.trans hle
    est := fun _ hx _ hy => (h.est hx hy).trans (mul_le_mul_of_nonneg_right hle
      (S.nonneg (S.sub (h.dom hx) (h.dom hy)))) }

theorem add (hf : Lip S T K f A) (hg : Lip S T L g A) :
    Lip S T (K + L) (fun x => f x + g x) A where
  nonneg := add_nonneg hf.nonneg hg.nonneg
  dom := hf.dom
  mem _ hx := T.add (hf.mem hx) (hg.mem hx)
  est _ hx _ hy := by
    rw [add_sub_add_comm, add_mul]
    exact ((hf.sub hx hy).add (hg.sub hx hy)).le

theorem smul (h : Lip S T K f A) (c : ℝ) :
    Lip S T (|c| * K) (fun x => c • f x) A where
  nonneg := mul_nonneg (abs_nonneg _) h.nonneg
  dom := h.dom
  mem _ hx := T.smul c (h.mem hx)
  est _ hx _ hy := by
    rw [← smul_sub, mul_assoc]
    exact ((h.sub hx hy).smul c).le

theorem comp {B} {g : F → G} (hg : Lip T U L g B) (hf : Lip S T K f A)
    (hm : Set.MapsTo f A B) :
    Lip S U (L * K) (fun x => g (f x)) A where
  nonneg := mul_nonneg hg.nonneg hf.nonneg
  dom := hf.dom
  mem _ hx := hg.mem (hm hx)
  est _ hx _ hy := by
    rw [mul_assoc]
    exact (hg.est (hm hx) (hm hy)).trans (mul_le_mul_of_nonneg_left (hf.est hx hy) hg.nonneg)

end Lip

namespace LocalLip

theorem mem (h : LocalLip S T f x) : T.Has (f x) := by
  obtain ⟨_, hA, _, hl⟩ := h
  exact hl.mem (self_of_near hA)

theorem tendsto (h : LocalLip S T f x) : Tendsto f (near S x) (near T (f x)) := by
  obtain ⟨A, hA, K, hk⟩ := h
  replace hk := hk.weaken (le_max_right 1 K)
  have hp := one_pos.trans_le (le_max_left 1 K)
  refine tendsto_near.mpr fun r hr => ?_
  filter_upwards [hA, eventually_bd S x (div_pos hr hp)] with y hy hy'
  exact (hk.sub hy (self_of_near hA)).mono ((le_div_iff₀' hp).mp hy'.le)

theorem comp {g : F → G} (hg : LocalLip T U g (f x)) (hf : LocalLip S T f x) :
    LocalLip S U (fun y => g (f y)) x := by
  obtain ⟨B, hB, L, hl⟩ := hg
  have hpre := hf.tendsto hB
  obtain ⟨A, hA, K, hk⟩ := hf
  exact ⟨A ∩ f ⁻¹' B, inter_mem hA hpre, _, hl.comp (hk.mono Set.inter_subset_left)
    fun _ hy => hy.2⟩

end LocalLip

end topology

section convergence

variable {ι : Type*} {l : Filter ι} {f g : ι → E} {x y : E}

lemma near_const : Tendsto (fun _ => x) l (near S x) :=
  tendsto_near.mpr fun _ hr => .of_forall fun _ => by rw [sub_self]; exact S.bd_zero.mono hr.le

lemma Extensions.Filter.Tendsto.near_bd (hf : Tendsto f l (near S x)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in l, S.Bd r (f i - x) :=
  tendsto_near.mp hf _ hr

open Extensions

lemma Extensions.Filter.Tendsto.near_add (hf : Tendsto f l (near S x))
    (hg : Tendsto g l (near S y)) :
    Tendsto (fun i => f i + g i) l (near S (x+y)) := by
  refine tendsto_near.mpr fun r hr => ?_
  filter_upwards [hf.near_bd (half_pos hr), hg.near_bd (half_pos hr)] with i hi hi'
  rw [add_sub_add_comm]
  exact (hi.add hi').mono (add_halves r).le

lemma Extensions.Filter.Tendsto.near_neg (hf : Tendsto f l (near S x)) :
    Tendsto (fun i => -f i) l (near S (-x)) :=
  tendsto_near.mpr fun _ hr => (hf.near_bd hr).mono fun _ h => by
    rw [neg_sub_neg, ← neg_sub]; exact h.neg

lemma Extensions.Filter.Tendsto.near_sub (hf : Tendsto f l (near S x))
    (hg : Tendsto g l (near S y)) :
    Tendsto (fun i => f i - g i) l (near S (x-y)) := by
  simpa only [sub_eq_add_neg] using hf.near_add hg.near_neg

end convergence

end ClosedPrep
end

/-!
## Implicit correction

A Lipschitz variant of the contraction argument with a bootstrap of
regularity. The map has the form D + N; a fixed right inverse of D
works at all sufficiently high regularities, while N improves regularity.
Thus smooth approximate solutions correct to smooth solutions.

Applied below to constraints on the product of the pieces in simultaneous
preparation. Also treats the final small cosmological perturbation.
-/

section
namespace ClosedPrep

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

variable (S : ℕ → RawSpace E) (T : ℕ → RawSpace F) (J : ℕ)

def All (x : E) : Prop := ∀ j, J ≤ j → (S j).Has x

/-- Right inverse suitable for correction at level J with higher
regularity bootstrapped. No linearity required; `right` is the
specific affine identity we use. -/
structure RightInv (K : ℝ) (D : E → F) (R : F → E) : Prop where
  pos : 0 < K
  zero : R 0 = 0
  lip : Lip (T J) (S J) K R {w | (T J).Has w}
  right : ∀ x, (S J).Has x → ∀ w, (T J).Has w → D (x + R w) = D x + w
  reg : ∀ j, J ≤ j → ∀ w, (T j).Has w → (S j).Has (R w)

def Gains (N : E → F) (A : Set E) : Prop :=
  ∀ x ∈ A, ∀ j, J ≤ j → (S j).Has x → (T (j + 1)).Has (N x)

structure Perturb (K : ℝ) (N : E → F) (A : Set E) : Prop where
  lip : Lip (S J) (T J) ((1 / 2) / K) N A
  gains : Gains S T J N A

variable {S T J} {x y : E} {K : ℝ} {N D : E → F} {R : F → E} {A : Set E}

theorem All.base (h : All S J x) : (S J).Has x := h _ le_rfl

theorem All.zero (S : ℕ → RawSpace E) (J) : All S J 0 := fun j _ => (S j).zero

theorem All.add (hx : All S J x) (hy : All S J y) : All S J (x + y) :=
  fun j hj => (S j).add (hx j hj) (hy j hj)

theorem All.smul (hx : All S J x) (c : ℝ) : All S J (c • x) :=
  fun j hj => (S j).smul _ (hx j hj)

theorem All.neg (hx : All S J x) : All S J (-x) :=
  fun j hj => (S j).neg (hx j hj)

theorem Gains.all (h : Gains S T J N A) (hx : x ∈ A) (hu : All S J x)
    (hJ : (T J).Has (N x)) : All T J (N x) := by
  intro j hj
  induction hj with
  | refl => exact hJ
  | step hj _ => exact h x hx _ hj (hu _ hj)

theorem RightInv.bound (h : RightInv S T J K D R) {r : ℝ} {w}
    (hw : (T J).Bd r w) : (S J).Bd (K * r) (R w) := by
  have he := h.lip.sub hw.has (T J).zero
  rw [h.zero, sub_zero, sub_zero] at he
  exact he.mono (mul_le_mul_of_nonneg_left hw.le h.pos.le)

/-- Move the output of D+N by a small smooth amount b, staying smooth.
No such move for rough solutions is needed here. -/
theorem correct [(T J).Complete] [(T J).Sep]
    (ri : RightInv S T J K D R) (hp : Perturb S T J K N A)
    (hx : All S J x) {r : ℝ}
    (ha : ∀ y, (S J).Bd (K * r) (y - x) → y ∈ A)
    {b : F} (hb : All T J b) (hbr : (T J).size b ≤ r / 2) :
    ∃ y, All S J y ∧ (S J).Bd (K * r) (y - x) ∧
      D y + N y = D x + N x + b := by
  let f (w) := N x + b - N (x + R w)
  have hr : 0 ≤ r := by linarith only [(T J).nonneg hb.base, hbr]
  have hxa : x ∈ A := ha x (by rw [sub_self]; exact (S J).bd_zero.mono (mul_nonneg ri.pos.le hr))
  have hmap {w} (hw : (T J).Bd r w) : x + R w ∈ A :=
    ha _ (by rw [add_sub_cancel_left]; exact ri.bound hw)
  have h0 : (T J).Bd (r/2) (f 0) := by
    unfold f
    rw [ri.zero, add_zero, add_sub_cancel_left]
    exact ⟨hb.base, hbr⟩
  obtain ⟨w, hw, he⟩ := (T J).contract f h0 (by
    intro w hw w' hw'
    have e := (hp.lip.sub (hmap hw) (hmap hw')).neg
    rw [add_sub_add_left_eq_sub, neg_sub] at e
    unfold f
    rw [sub_sub_sub_cancel_left]
    apply e.mono
    apply (mul_le_mul_of_nonneg_left (ri.lip.est hw.has hw'.has) hp.lip.nonneg).trans_eq
    rw [← mul_assoc, div_mul_cancel₀ _ ri.pos.ne', one_div_mul_eq_div])
  -- The fixed point identity keeps improving regularity since N does.
  have hwreg : All T J w := by
    intro j hj
    induction hj with
    | refl => exact hw.has
    | @step j hj ih =>
      rw [← he]
      exact (T _).sub ((T _).add (hp.gains _ hxa _ hj (hx _ hj)) (hb _ (Nat.le_succ_of_le hj)))
        (hp.gains _ (hmap hw) _ hj ((S j).add (hx _ hj) (ri.reg _ hj _ ih)))
  refine ⟨x + R w, hx.add (fun j hj => ri.reg _ hj _ (hwreg _ hj)),
    by rw [add_sub_cancel_left]; exact ri.bound hw, ?_⟩
  rw [ri.right _ hx.base _ hw.has, add_assoc, ← sub_eq_iff_eq_add.mp he, add_assoc]

theorem eventually_near_near {V : RawSpace E} (ha : A ∈ near V x) :
    ∀ᶠ y in near V x, A ∈ near V y := by
  obtain ⟨r, hr, ha⟩ := ha
  refine (eventually_bd V x (half_pos hr)).mono fun y hy =>
    ⟨_, half_pos hr, fun z hz => ha z ?_⟩
  have h := hz.add hy
  rwa [add_halves, sub_add_sub_cancel] at h

section

variable [(T J).Complete] [(T J).Sep]

theorem eventually_correct (ri : RightInv S T J K D R) {ι : Type*} {l : Filter ι}
    {A} (ha : A ∈ near (S J) x) {N : ι → E → F}
    (hp : ∀ᶠ i in l, Perturb S T J K (N i) A)
    {u : ι → E} (hu : Tendsto u l (near (S J) x))
    {b : ι → F} (hb : Tendsto b l (near (T J) 0))
    {P : E → Prop} (hP : ∀ᶠ y in near (S J) x, P y) :
    ∀ᶠ i in l, All S J (u i) → All T J (b i) →
      ∃ y, All S J y ∧ P y ∧ D y + N i y = D (u i) + N i (u i) + b i := by
  obtain ⟨r, hr, h⟩ := inter_mem ha hP
  let s := (r / 2) / K
  have hs : 0 < s := div_pos (half_pos hr) ri.pos
  filter_upwards [hp, tendsto_near.mp hu _ (half_pos hr),
    tendsto_near.mp hb _ (half_pos hs)] with i hi hu' hb' hu0 hb0
  rw [sub_zero] at hb'
  have near' (y) (hy : (S J).Bd (K * s) (y - u i)) : y ∈ A ∧ P y := by
    apply h
    have h' := hy.add hu'
    rw [show K * s = r / 2 from mul_div_cancel₀ _ ri.pos.ne',
        add_halves, sub_add_sub_cancel] at h'
    exact h'
  obtain ⟨y, hy, hbd, he⟩ := correct ri hi hu0 (fun y hy => (near' y hy).1) hb0 hb'.le
  exact ⟨y, hy, (near' _ hbd).2, he⟩

private lemma small_slope (L : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ lam : ℝ in 𝓝 0, |lam| * L ≤ r := by
  have h := (tendsto_id (α := ℝ) (x := 𝓝 0)).abs.mul_const L
  rw [abs_zero, zero_mul] at h
  exact h.eventually (ge_mem_nhds hr)

/-- Start with an approximate zero and provide patches of smooth
correctibility also after a small lower order perturbation. -/
theorem patches (ri : RightInv S T J K D R) (hd : D 0 = 0)
    (hn : Lip (S J) (T J) ((1 / 4) / K) N {x | (S J).Bd 1 x})
    (hs : (T J).size (N 0) ≤ (1 / 4) / K)
    (hg : Gains S T J N {x | (S J).Bd 1 x})
    {Z : E → F} (hz : ∀ x, (S J).Bd 1 x → LocalLip (S J) (T J) Z x)
    (hz' : Gains S T J Z {x | (S J).Bd 1 x}) :
    ∀ᶠ lam : ℝ in 𝓝 0,
      ∃ A ⊆ {x | (S J).Bd 1 x},
        Perturb S T J K (fun x => N x + lam • Z x) A ∧
        ∃ x, All S J x ∧ A ∈ near (S J) x ∧ D x + (N x + lam • Z x) = 0 := by
  let ball := {x | (S J).Bd 1 x}
  have hk := ri.pos
  -- First solve at zero parameter, comfortably inside the ball.
  have hp : Perturb S T J K N ball :=
    ⟨hn.weaken (div_le_div_of_nonneg_right (by norm_num) hk.le), hg⟩
  let rad := (1 / 2) / K
  have kr : K * rad = 1 / 2 := mul_div_cancel₀ _ hk.ne'
  have zero : (0 : E) ∈ ball := (S J).bd_zero.mono zero_le_one
  obtain ⟨x, hx, hx', he⟩ := correct ri hp (All.zero _ _) (r := rad)
    (fun y hy => by
      rw [kr, sub_zero] at hy
      exact hy.mono (by norm_num))
    (hg.all zero (All.zero _ _) (hn.mem zero)).neg
    (by
      rw [(T J).size_neg (hn.mem zero)]
      exact hs.trans_eq (by dsimp [rad]; ring))
  rw [kr, sub_zero] at hx'
  rw [hd, zero_add, add_neg_cancel] at he
  have hball : ball ∈ near (S J) x := by
    refine ⟨1 / 2, by norm_num, fun y hy => ?_⟩
    have h := hy.add hx'
    rw [sub_add_cancel, add_halves] at h
    exact h
  -- Keep contraction on a smaller neighborhood for small parameters.
  have hxball := self_of_near hball
  obtain ⟨B, hB, L, hl⟩ := hz _ hxball
  let A := ball ∩ B
  have hA : A ∈ near (S J) x := inter_mem hball hB
  let N' (lam : ℝ) (x : E) := N x + lam • Z x
  have hp' : ∀ᶠ lam in 𝓝 0, Perturb S T J K (N' lam) A := by
    filter_upwards [small_slope L (show 0 < 1/4/K by positivity)] with lam hlt
    constructor
    · refine ((hn.mono Set.inter_subset_left).add
        ((hl.mono Set.inter_subset_right).smul lam)).weaken ?_
      refine (add_le_add le_rfl hlt).trans_eq ?_
      rw [← add_div]
      norm_num
    · exact fun y hy _ hj hy' => (T _).add (hg _ hy.1 _ hj hy')
        ((T _).smul lam (hz' _ hy.1 _ hj hy'))
  -- Correct again.
  have hzx := hz'.all hxball hx (hl.mem (self_of_near hB))
  have hb : Tendsto (fun lam : ℝ => -(lam • Z x)) (𝓝 0) (near (T J) 0) := by
    refine tendsto_near.mpr fun r hr => ?_
    filter_upwards [small_slope ((T J).size (Z x)) hr] with lam hlt
    rw [sub_zero]
    exact (((T J).bd_size hzx.base).smul lam).neg.mono hlt
  filter_upwards [hp', eventually_correct ri hA hp' near_const hb (eventually_near_near hA)]
    with lam hpLam hc
  obtain ⟨y, hy, hy', he'⟩ := hc hx (hzx.smul lam).neg
  refine ⟨A, Set.inter_subset_left, hpLam, y, hy, hy', he'.trans ?_⟩
  change D x + (N x + lam • Z x) + _ = _
  rw [← add_assoc, he, zero_add, add_neg_cancel]

end

/-! ## Finite products with arbitrary weights -/

namespace RightInv

theorem weaken (h : RightInv S T J K D R) {L} (hle : K ≤ L) :
    RightInv S T J L D R :=
  { h with pos := h.pos.trans_le hle, lip := h.lip.weaken hle }

theorem rescale (h : RightInv S T J K D R) {r : ℝ} (hr : 0 < r) :
    RightInv (fun j => (S j).rescale hr) (fun j => (T j).rescale hr) J K D R := by
  refine ⟨h.pos, h.zero, ⟨h.pos.le, fun _ hw => hw, h.lip.mem, ?_⟩, h.right, h.reg⟩
  intro w hw w' hw'
  rw [RawSpace.rescale_size, RawSpace.rescale_size, mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (h.lip.est hw hw') hr.le

theorem prod {E' F' : Type} [AddCommGroup E'] [Module ℝ E'] [AddCommGroup F'] [Module ℝ F']
    {S' : ℕ → RawSpace E'} {T' : ℕ → RawSpace F'} {D' R'}
    (h : RightInv S T J K D R) (h' : RightInv S' T' J K D' R') :
    RightInv (fun j => (S j).prod (S' j)) (fun j => (T j).prod (T' j)) J K
      (fun x => (D x.1, D' x.2)) (fun w => (R w.1, R' w.2)) := by
  refine ⟨h.pos, Prod.ext h.zero h'.zero,
    ⟨h.pos.le, fun _ hw => hw,
      fun _ hw => ⟨h.lip.mem hw.1, h'.lip.mem hw.2⟩, ?_⟩,
    ?_, ?_⟩
  · intro w hw w' hw'
    rw [RawSpace.prod_size, RawSpace.prod_size, mul_add]
    exact add_le_add (h.lip.est hw.1 hw'.1) (h'.lip.est hw.2 hw'.2)
  · exact fun _ hx _ hw => Prod.ext (h.right _ hx.1 _ hw.1) (h'.right _ hx.2 _ hw.2)
  · exact fun _ hj _ hw => ⟨h.reg _ hj _ hw.1, h'.reg _ hj _ hw.2⟩

theorem pi {α : Type} [Fintype α] {d : α → E → F} {r : α → F → E}
    (hk : 0 < K) (h : ∀ a, RightInv S T J K (d a) (r a)) :
    RightInv (fun j => (S j).pi α) (fun j => (T j).pi α) J K
      (fun x a => d a (x a)) (fun w a => r a (w a)) := by
  refine ⟨hk, funext (fun a => (h a).zero),
    ⟨hk.le, fun _ hw => hw, fun _ hw a => (h a).lip.mem (hw a), ?_⟩,
    fun _ hx _ hw => funext (fun a => (h a).right _ (hx a) _ (hw a)),
    fun _ hj _ hw a => (h a).reg _ hj _ (hw a)⟩
  intro w hw w' hw'
  rw [RawSpace.pi_size, RawSpace.pi_size, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => (h a).lip.est (hw a) (hw' a)

end RightInv
end ClosedPrep
end

/-!
## Two-point estimates for families

Ahead of fixing gluing parameters, we use elementary big-O estimates
on families of *pairs* of fields evaluated at common parameters; along
with bounding both fields we bound their difference with an additional
weight. This convenient norm convention lets estimates carry Lipschitz
versions at no extra cost. Raw spaces are used because the same maps are
viewed in many different norms.
-/

namespace ClosedPrep
open Extensions

variable {E F : Type}
  [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

/-- A pair bound. Fields of size O(`a`) that differ by O(`a * τ`).
Vary `τ` to estimate the Lipschitz constant. -/
structure Bound (τ : ℋ ℝ) (S : ℋ (RawSpace E)) (a : ℋ ℝ) (f : ℋ (Bool → E)) : Prop where
  bd (b : Bool) : RDom S (f b) a
  diff : RDom S (f true - f false) (a * τ)

variable {τ a b : ℋ ℝ}

namespace Bound

variable {S : ℋ (RawSpace E)} {T : ℋ (RawSpace F)}
  {f f' : ℋ (Bool → E)} {g : ℋ (Bool → F)}

lemma trans (hf : Bound τ S a f) (h : ordinary.Dom a b) : Bound τ S b f :=
  ⟨fun c => (hf.bd c).trans h, hf.diff.trans (h.mul_right _)⟩

lemma rate (hf : Bound τ S a f) (h : Ev (a = b)) : Bound τ S b f :=
  hf.trans (.congr_right .refl h)

-- Drop a unit factor on the right (resp. left).

lemma right (hf : Bound τ S (a*1) f) : Bound τ S a f :=
  hf.rate (.all (mul_one _))

lemma left (hf : Bound τ S (1*a) f) : Bound τ S a f :=
  hf.rate (.all (one_mul _))

lemma congr (hf : Bound τ S a f) (he : ∀ c, Ev (f c = f' c)) : Bound τ S a f' :=
  ⟨fun c => (hf.bd c).congr (he c),
    hf.diff.congr (((he true).and (he false)).mono fun h => congrArg₂ _ h.1 h.2)⟩

lemma add (hf : Bound τ S a f) (hg : Bound τ S a f') :
    Bound τ S a (fun c => f c + f' c) :=
  ⟨fun c => (hf.bd c).add (hg.bd c),
    (hf.diff.add hg.diff).congr (.all (add_sub_add_comm ..).symm)⟩

lemma sub (hf : Bound τ S a f) (hg : Bound τ S a f') :
    Bound τ S a (fun c => f c - f' c) :=
  ⟨fun c => (hf.bd c).sub (hg.bd c),
    (hf.diff.sub hg.diff).congr (.all (sub_sub_sub_comm ..))⟩

lemma smul (hf : Bound τ S a f) (r : ℋ ℝ) :
    Bound τ S (r*a) (fun c => r • f c) :=
  ⟨fun c => (hf.bd c).smul .refl,
    ((hf.diff.smul (c := r) .refl).congr (.all (smul_sub ..))).congr_right
      (.all (mul_assoc ..).symm)⟩

lemma const {x : ℋ E} (hx : RDom S x a) : Bound τ S a (fun _ => x) :=
  ⟨fun _ => hx, .congr .zero (.all (sub_self _).symm)⟩

lemma std (τ : ℋ ℝ) (S : RawSpace E) {x : E} (hx : S.Has x) : Bound τ S 1 (fun _ => x) :=
  const (.const hx)

lemma sum {α : Type} [Fintype α] {f : ℋ (Bool → α → E)}
    (hf : ∀ i, Bound τ S a (fun c => f c i)) :
    Bound τ S a (fun c => ∑ i, f c i) :=
  ⟨fun c => .sum _ (fun i _ => (hf i).bd c),
    (RDom.sum Finset.univ (fun i _ => (hf i).diff)).congr (.all (Finset.sum_sub_distrib ..))⟩

lemma prod (hf : Bound τ S a f) (hg : Bound τ T a g) :
    Bound τ (S.prod T) a (fun c => (f c, g c)) :=
  ⟨fun c => (hf.bd c).prod (hg.bd c), hf.diff.prod hg.diff⟩

lemma fst {p : ℋ (Bool → E × F)} (hp : Bound τ (S.prod T) a p) : Bound τ S a (fun c => (p c).1) :=
  ⟨fun c => (hp.bd c).fst, hp.diff.fst⟩

lemma snd {p : ℋ (Bool → E × F)} (hp : Bound τ (S.prod T) a p) : Bound τ T a (fun c => (p c).2) :=
  ⟨fun c => (hp.bd c).snd, hp.diff.snd⟩

variable {α : Type} [Fintype α]

lemma pi {p : ℋ (Bool → α → E)} (hp : ∀ i, Bound τ S a (fun c => p c i)) :
    Bound τ (S.pi α) a p :=
  ⟨fun c => .pi fun i => (hp i).bd c, .pi fun i => (hp i).diff⟩

lemma proj {p : ℋ (Bool → α → E)} (hp : Bound τ (S.pi α) a p) (i : α) :
    Bound τ S a (fun c => p c i) :=
  ⟨fun c => (hp.bd c).app i, hp.diff.app i⟩

end Bound

lemma Bound.hbilinear {P E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : RawSpace (P → E)} {T : RawSpace (P → F)} {U : RawSpace (P → G)}
    {f : ℋ (Bool → P → E)} {g : ℋ (Bool → P → F)}
    (hf : Bound τ S a f) (hg : Bound τ T b g) (L : E →L[ℝ] F →L[ℝ] G)
    (h : ∀ {a b : ℋ ℝ} {f : ℋ (P → E)} {g : ℋ (P → F)},
      RDom S f a → RDom T g b → RDom U (fun x => L (f x) (g x)) (a*b)) :
    Bound τ U (a*b) (fun c x => L (f c x) (g c x)) := by
  refine ⟨fun c => h (hf.bd c) (hg.bd c), ?_⟩
  have h1 := (h hf.diff (hg.bd true)).congr_right (.all (mul_right_comm ..))
  have h2 := (h (hf.bd false) hg.diff).congr_right (.all (mul_assoc ..).symm)
  refine (h1.add h2).congr (.all (funext fun x => ?_))
  simp

variable {S : ℋ (RawSpace E)} {T : ℋ (RawSpace F)}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.RDom.price {y : ℋ F} {q d : ℋ ℝ} {x : ℋ E}
    (hx : RDom S x a) (hd : ordinary.Dom d q)
    (he : Ev (S.Has x → T.Bd (d * S.size x) y)) :
    RDom T y (q*a) :=
  (RDom.of_bd (hx.has.mp he)).trans (hd.mul_real hx.dom)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.RDom.inUnits {x : ℋ E} {r : ℋ ℝ} (hr : ∀ [Cur], 0 < r) :
    RDom (S.rescale (inv_pos.mpr hr)) x a ↔ RDom S x (r*a) := by
  constructor
  · intro h
    exact ⟨h.has, (h.dom.mul_left r).congr (.all (mul_inv_cancel_left₀ hr.ne' _))⟩
  · intro h
    exact ⟨h.has, (h.dom.mul_left (r⁻¹)).congr_right (.all (inv_mul_cancel_left₀ hr.ne' _))⟩

lemma Bound.inUnits {f : ℋ (Bool → E)} {r : ℋ ℝ} (hr : ∀ [Cur], 0 < r) :
    Bound τ (S.rescale (inv_pos.mpr hr)) a f ↔ Bound τ S (r*a) f :=
  ⟨fun h => ⟨fun c => (RDom.inUnits hr).mp (h.bd c),
    ((RDom.inUnits hr).mp h.diff).congr_right (.all (mul_assoc ..).symm)⟩,
   fun h => ⟨fun c => (RDom.inUnits hr).mpr (h.bd c),
    (RDom.inUnits hr).mpr (h.diff.congr_right (.all (mul_assoc ..)))⟩⟩

/-! ### Recovering ordinary estimates -/

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.RDom.near_zero {S : RawSpace E} {x : ℋ E}
    (hx : RDom S x a) (ha : Cv a 0) :
    Follows x (near S 0) := by
  refine tendsto_near.mpr fun _ hr => ?_
  change Ev _
  evt [hx.has, (hx.dom.cv_zero ha).eventually (ge_mem_nhds hr)]
  rw [sub_zero]; exact ⟨‹_›, ‹_›⟩

variable {A : ℋ (Set E)} {f : ℋ (E → F)}

/-- Test an operator at every pair, with their actual distance as pair weight. -/
lemma lip_ev (hA : ∀ x : ℋ E, Ev (x ∈ A) → RDom S x 1)
    (hf : ∀ (τ : ℋ ℝ) (p : ℋ (Bool → E)), Bound τ S 1 p → (∀ c, Ev (p c ∈ A)) →
      Bound τ T a (fun c => f (p c))) :
    ∃ C : ℝ, 0 < C ∧ Ev (Lip S T (C * |a|) f A) := by
  obtain ⟨C, hC, h⟩ := RDom.uniform (fun _ => T)
    (fun z : E × E => f z.1 - f z.2)
    (fun z => a * S.size (z.1 - z.2))
    (fun z => z ∈ A ×ˢ A)
    (fun z hz => by
      let p : ℋ (Bool → E) := fun c => cond c z.1 z.2
      have hp (c : Bool) : Ev (p c ∈ A) := by
        cases c
        · exact hz.mono fun h => h.2
        · exact hz.mono fun h => h.1
      have hx := (hA _ (hp true)).sub (hA _ (hp false))
      exact (hf _ p ⟨fun c => hA _ (hp c),
        (RDom.self hx.has).congr_right (.all (one_mul _).symm)⟩ hp).diff)
  have hm : Ev (∀ x ∈ A, S.Has x ∧ T.Has (f x)) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    exact (hA x hx).has.and
      ((hf 0 _ (.const (hA x hx)) (fun _ => hx)).bd true).has
  refine ⟨C, hC, ?_⟩
  evt [h, hm]
  refine ⟨mul_nonneg hC.le (abs_nonneg _), fun _ hx => (hm _ hx).1, fun _ hx => (hm _ hx).2, ?_⟩
  intro x hx y hy
  refine (h (x, y) ⟨hx, hy⟩).le.trans_eq ?_
  have h0 := S.nonneg (S.sub (hm _ hx).1 (hm _ hy).1)
  rw [abs_mul, abs_of_nonneg h0, mul_assoc]

lemma localLip_of_bound {S : RawSpace E} {T : RawSpace F} {x : E} (hx : S.Has x) {f : E → F}
    (hf : ∀ (τ : ℋ ℝ) (p : ℋ (Bool → E)), Bound τ S 1 p →
      (∀ c, Follows (p c) (near S x)) → Bound τ T 1 (fun c => f (p c))) :
    LocalLip S T f x := by
  let r : ℋ ℝ := 1 / (Cur.n+1 : ℝ)
  have h0 : Cv r 0 := tendsto_one_div_add_atTop_nhds_zero_nat.comp follows_n
  let A : ℋ (Set E) := {y | S.Bd r (y-x)}
  have hr {y : ℋ E} (hy : Ev (y ∈ A)) : RDom S (y - x) r := .of_bd hy
  obtain ⟨_, _, hl⟩ := lip_ev (A := A)
    (fun y hy => (((hr hy).trans h0.dom).add (.const hx)).congr (.all (sub_add_cancel ..)))
    (fun τ p hp ha => hf τ p hp fun c => by
      have ht := (hr (ha c)).near_zero h0
      simpa only [zero_add, sub_add_cancel] using! ht.near_add (near_const (x := x)))
  apply Ev.const_iff.mp
  exact hl.mono fun h => ⟨A, ⟨r, by positivity, fun _ => id⟩, _, h⟩

/-- Get actual small Lipschitz and residual bounds by showing the
nonlinear operator takes all unit pairs to pairs at a common
infinitesimal rate a (with parameters permitted to vary). -/
lemma extract {ε : ℝ} (hε : 0 < ε) (ha : Cv a 0)
    (hf : ∀ (τ : ℋ ℝ) (p : ℋ (Bool → E)), Bound τ S 1 p →
      Bound τ T a (fun c => f (p c))) :
    Ev (Lip S T ε f {x | S.Bd 1 x} ∧ T.size (f 0) ≤ ε) := by
  obtain ⟨C, _, hl⟩ := lip_ev (A := {x | S.Bd 1 x}) (fun _ => RDom.of_bd)
    (fun τ p hp _ => hf τ p hp)
  have h0 := ((hf 0 _ (.const .zero)).bd true).dom.cv_zero ha
  have hc := ha.abs.const_mul C
  rw [abs_zero, mul_zero] at hc
  exact ((hl.and (hc.eventually (ge_mem_nhds hε))).mono fun h => h.1.weaken h.2).and
    (h0.eventually (ge_mem_nhds hε))

end ClosedPrep

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
