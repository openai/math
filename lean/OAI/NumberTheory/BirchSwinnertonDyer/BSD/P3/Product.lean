module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Melt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Sync
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Drama.Manual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank


@[expose] public noncomputable section

/-! ## Taking common roots -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Timepiece.Escapement.Atom

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Common.Hodge MeasureTheory Filter
open scoped Cut

variable {p : Nat.Primes} (b : Atom p) (k : ℕ)

def root := { b with a := b.a-k }

lemma mass_root : (b.root k).mass = ((p : ℝ)^k)⁻¹ * b.mass := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast p.2.ne_zero
  simp only [mass, root, sub_eq_add_neg, zpow_add₀ hp, zpow_neg, zpow_natCast]
  ring

lemma y_root : (b.root k).y ^ ((p:ℕ)^k) = b.y := by
  have h (k : ℕ) (z : TiltInt p) : z^(p.val^k) = (TiltInt.phi ^ (k:ℤ)) z := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul, ih, ← TiltInt.phi_apply, ← RingAut.mul_apply]
      rw [zpow_natCast, zpow_natCast, pow_succ']
  simp only [y, root]
  rw [h, ← RingAut.mul_apply, ← zpow_add, add_sub_cancel]

lemma x_root : (b.root k).x ^ ((p:ℕ)^k) = b.x := by
  rw [x, x, ← smul_pow', y_root]
  rfl

variable {b} {m : ℕ → Prof p}

lemma Melting.root (h : b.Melting m) :
    (b.root k).Melting (((p : ℝ)^k)⁻¹ • m) := by
  intro O o s
  filter_upwards [h _ o s] with n hn
  obtain ⟨U,sub,u⟩ := hn
  refine ⟨U,sub,u.clopen,u.ne,u.stable,fun w => ?_⟩
  rw [Pi.smul_apply, outProf_smul, u.shape, mass_root]
  by_cases hw : w ∈ U <;> simp [hw, mul_div_assoc]

lemma Melting.eventually_nonneg (h : b.Melting m) : ∀ᶠ n in atTop, 0 ≤ m n := by
  filter_upwards [h _ isOpen_univ (by simp)] with n hn
  obtain ⟨_,_,u⟩ := hn
  intro σ
  change 0 ≤ m n σ
  rw [← outProf_val (m n), u.shape]
  exact Set.indicator_nonneg (fun _ _ => div_nonneg b.mass_pos.le measureReal_nonneg) _

end BSD.P3.Timepiece.Escapement.Atom

namespace BSD.P3.Refinement

open Timepiece.Escapement _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Common.Hodge MeasureTheory Filter

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
variable (M : Refinement R z p p)
  {I : Type} [Fintype I] [LinearOrder I] (B : Block z I)
  {i j : I} (r q : WeilGroup p)

variable {s : State p I} (hx : s.Live i) (hy : s.Live j)
local notation "F" => M.flake B r q hx hy

lemma flake_root (b : Atom p) (k : ℕ) : F (b.root k) ^ ((p:ℕ)^k) = F b := by
  nontriviality End ((M.drama 1).obj B s)
  have := CharP.of_ringHom_of_ne_zero (M.ψ B q hy) p p.2.ne_zero
  rw [flake, flake, sub_pow_char_pow_of_commute p _ (M.ψ_commute ..),
    ← map_pow, ← map_pow, Atom.y_root, Atom.x_root]

lemma flake_commute (b b' : Atom p) : Commute (F b) (F b') :=
  .sub_left (.sub_right (M.ψ_commute ..) (M.ψ_commute ..))
    (.sub_right (M.ψ_commute ..) (M.ψ_commute ..))

lemma prod_flake_root {ι : Type*} (l : List ι) (b : ι → Atom p) (k : ℕ) :
    (l.map fun a => F ((b a).root k)).prod ^ ((p:ℕ)^k) = (l.map fun a => F (b a)).prod := by
  induction l with
  | nil => exact one_pow _
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, Commute.mul_pow, flake_root, ih, List.map_cons, List.prod_cons]
    apply Commute.list_prod_right
    intro _ hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    exact M.flake_commute ..

end BSD.P3.Refinement

/-! ## Compare with nearby powers -/

namespace BSD.P3.Refinement

open Timepiece.Escapement _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Common.Hodge MeasureTheory Filter

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
variable (M : Refinement R z p p)
  {I : Type} [Fintype I] [LinearOrder I] (B : Block z I)
  {i j : I} (r q : WeilGroup p)

open scoped Cut

variable (ne : i ≠ j) {ι : Type*} (l : List ι) (b : ι → Atom p) (m : ι → ℕ → Prof p)
  (h : ∀ a ∈ l, (b a).Melting (m a)) (D : Cut (Duration p))
local notation "S" => Drama.sync (M.drama 1) B i j (Fob.mk 0 r) (Fob.mk 0 q)

include h ne

lemma list_upper {d : ℝ} (pos : 0 < d) (lt : d < 1) :
    ∀ᶠ (n : ℕ) in atTop, ∀ {s : State p I} (hl : s.AllLive), (s.rim i).depth ≤ D.val →
        imageSubobject (l.map fun a => M.flake B r q (hl i) (hl j) (b a)).prod ≤
          S (l.map fun a => d • m a n).sum s := by
  obtain ⟨c,dc,hc⟩ := exists_between lt
  have slack : 1 < c / d := (one_lt_div pos).mpr dc
  filter_upwards [(eventually_all_finite l.finite_toSet).mpr fun a ha =>
    ((h a ha).eventually_nonneg).and
      (M.flake_upper B ne r q _ (h a ha) D (pos.trans dc).le hc)] with n hn
  intro s hl dep
  refine (M.drama 1).image_le_sync_list B _ _ ne hl l
    (fun a t g => M.flake B r q (g i) (g j) (b a)) _
    (fun _ _ {_ _} f _ => M.flake_naturality _ _ _ f ..)
    (fun a ha => smul_nonneg pos.le (hn a ha).1) slack ?_
  intro a ha t g x _ U V μ ν u v E cp eq
  refine (hn a ha).2 (g i) (g j) (x.trans dep) U V μ ν u v E cp ?_
    (t.bend_le i j E) rfl ?_
  · simpa only [outProf_smul, ← mul_assoc, div_mul_cancel₀ _ pos.ne'] using eq
  · rw [← t.tw_bend (g i) (g j), sub_sub_cancel]

lemma list_lower {d : ℝ} (pos : 0 < d) (lt : 1 < d) :
    ∀ᶠ n in atTop, ∀ {s : State p I} (hl : s.AllLive), (s.rim i).depth ≤ D.val →
        imageSubobject (l.map fun a => M.flake B r q (hl i) (hl j) (b a)).prod ≥
          S (l.map fun a => d • m a n).sum s := by
  obtain ⟨c,hc,dc⟩ := exists_between lt
  have slack : c / d < 1 := (div_lt_one pos).mpr dc
  filter_upwards [(eventually_all_finite l.finite_toSet).mpr fun a ha =>
    ((h a ha).eventually_nonneg).and
      (M.flake_lower B ne r q _ (h a ha) D hc)] with n hn
  intro s hl dep
  refine (M.drama 1).sync_list_le_image B _ _ ne hl l
    (fun a t g => M.flake B r q (g i) (g j) (b a)) _
    (fun _ _ {_ _} f _ => M.flake_naturality _ _ _ f ..)
    (fun a ha => smul_nonneg pos.le (hn a ha).1) slack ?_
  intro a ha t g x _ U V μ ν u v E cp eq
  refine (hn a ha).2 (g i) (g j) (x.trans dep) U V μ ν u v E cp ?_
    (t.bend_le i j E) rfl ?_
  · simpa only [outProf_smul, ← mul_assoc, div_mul_cancel₀ _ pos.ne'] using eq
  · rw [← t.tw_bend (g i) (g j), sub_sub_cancel]

omit h ne

variable (k w : ℕ)
local notation "N" => ((p : ℕ)^k : ℕ)
local notation "b'" => (fun a => Atom.root (b a) k)
local notation "m'" => (fun a => ((p:ℝ)^k)⁻¹ • m a)
local notation "ll" => List.flatten (List.replicate w l)
local notation "d" => ((N:ℝ)/w)

include h in
private lemma melt_pow : ∀ a ∈ ll, (b' a).Melting (m' a) := by
  intro a h0
  obtain ⟨_,hl,ha⟩ := List.mem_flatten.mp h0
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hl
  exact (h a ha).root k

private lemma sum_pow (hw : 0 < w) (n : ℕ) :
    ((ll).map fun a => d • m' a n).sum = (l.map fun a => m a n).sum := by
  rw [List.map_flatten, List.map_replicate, List.sum_flatten, List.map_replicate, List.sum_replicate]
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, smul_add, ih, List.map_cons, List.sum_cons]
    have hp : 0 < (p:ℝ) := by exact_mod_cast p.2.pos
    beta_reduce
    rw [Pi.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul,
      mul_div_cancel₀ _ (by positivity), Nat.cast_pow, smul_inv_smul₀ (by positivity)]

include h ne

lemma trap_upper (lt : N < w) :
    ∀ᶠ n in atTop, ∀ {s : State p I} (hl : s.AllLive), (s.rim i).depth ≤ D.val →
      imageSubobject ((l.map fun a => M.flake B r q (hl i) (hl j) (b' a)).prod ^ w : End _) ≤
        S (l.map fun a => m a n).sum s := by
  have hp : 0 < N := pow_pos p.2.pos _
  have hw : 0 < w := hp.trans lt
  have hc : d < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast lt)
  filter_upwards [M.list_upper B r q ne ll b' m' (melt_pow l b m h k w) D (by positivity) hc] with n hn
  intro s hl x
  specialize hn hl x
  rwa [sum_pow l m k w hw, List.map_flatten, List.map_replicate, List.prod_flatten,
    List.map_replicate, List.prod_replicate] at hn

lemma trap_lower (hw : 0 < w) (lt : w < N) :
    ∀ᶠ n in atTop, ∀ {s : State p I} (hl : s.AllLive), (s.rim i).depth ≤ D.val →
      imageSubobject ((l.map fun a => M.flake B r q (hl i) (hl j) (b' a)).prod ^ w : End _) ≥
        S (l.map fun a => m a n).sum s := by
  have hp : 0 < N := pow_pos p.2.pos _
  have hc : 1 < d := (one_lt_div (by positivity)).mpr (by exact_mod_cast lt)
  filter_upwards [M.list_lower B r q ne ll b' m' (melt_pow l b m h k w) D (by positivity) hc] with n hn
  intro s hl x
  specialize hn hl x
  rwa [sum_pow l m k w hw, List.map_flatten, List.map_replicate, List.prod_flatten,
    List.map_replicate, List.prod_replicate] at hn

end BSD.P3.Refinement

/-! ## Power gap in rank -/

namespace BSD.P3.Timepiece.Escapement
open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {C : Type*} [Category* C] [Abelian C] [Length C]
variable {X : C} (t : End X)

local notation "I" n:max => imageSubobject (t ^ n : End X)

omit [Length C] in
private lemma down (k : ℕ) : I (k+1) ≤ I k := by
  rw [pow_succ]
  apply imageSubobject_comp_le

omit [Length C] in
private lemma up (k : ℕ) : I (k+1) = (I k).push t := by
  rw [pow_succ', ← Subobject.image_comp]
  rfl

private lemma loss (k : ℕ) : ((k:ℝ)+1) * dist (I k) (I (k+1)) ≤ len X - size (I (k+1)) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_add, one_mul, dist_eq_size_sub (down t 0)]
    exact sub_le_sub_right (size_le_len _) _
  | succ k ih =>
    have h : dist (I (k+1)) (I (k+1+1)) ≤ dist (I k) (I (k+1)) := by
      convert dist_push_le t (I k) (I (k+1)) using 2
      · exact up t k
      · exact up t (k+1)
    rw [Nat.cast_succ, add_mul, one_mul]
    refine (add_le_add ((mul_le_mul_of_nonneg_left h (by positivity)).trans ih) le_rfl).trans ?_
    rw [dist_eq_size_sub (down t (k+1))]
    linarith

/-- Power gap estimate used in the atom product lemma. -/
lemma dist_image_pow {n : ℕ} (hn : 0 < n) {S : Subobject X}
    (h₁ : I (n+1) ≤ S) (h₂ : S ≤ I (n-1)) :
    dist S (I n) ≤ (2 / n) * len X := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change S ≤ I k at h₂
  have a := dist_triangle S (I k) (I (k+1))
  rw [dist_comm S (I k), dist_eq_size_sub h₂, dist_eq_size_sub (down t k)] at a
  have b := dist_triangle S (I (k+1+1)) (I (k+1))
  rw [dist_eq_size_sub h₁, dist_comm (I (k+1+1)), dist_eq_size_sub (down t (k+1))] at b
  have e : dist S (I (k+1)) ≤ dist (I k) (I (k+1)) + dist (I (k+1)) (I (k+1+1)) := by
    rw [dist_eq_size_sub (down t k), dist_eq_size_sub (down t (k+1))]
    linarith
  rw [Nat.cast_succ, div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
  refine (mul_le_mul_of_nonneg_left e (by positivity)).trans ?_
  rw [mul_add, two_mul]
  refine add_le_add ((loss t k).trans (sub_le_self _ (size_nonneg _))) ?_
  refine le_trans ?_ ((loss t (k+1)).trans (sub_le_self _ (size_nonneg _)))
  rw [Nat.cast_add, Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg

end BSD.P3.Timepiece.Escapement

/-! ## Conclusion -/

namespace BSD.P3.Refinement

open Timepiece.Escapement _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Common.Hodge MeasureTheory Filter

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
variable (M : Refinement R z p p)
  {I : Type} [Fintype I] [LinearOrder I] (B : Block z I)
  {i j : I} (r q : WeilGroup p)

open scoped Cut

variable (ne : i ≠ j) {ι : Type*} (l : List ι) (b : ι → Atom p) (m : ι → ℕ → Prof p)
  (h : ∀ a ∈ l, (b a).Melting (m a)) (D : Cut (Duration p))
local notation "S" => Drama.sync (M.drama 1) B i j (Fob.mk 0 r) (Fob.mk 0 q)

open Topology
include h ne

/-- Atom product formula, uniformly in states with bounded X-window. -/
theorem atom_price {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {s : State p I} (hl : s.AllLive), (s.rim i).depth ≤ D.val →
      dist (S (l.map fun a => m a n).sum s)
        (imageSubobject (l.map fun a => M.flake B r q (hl i) (hl j) (b a)).prod) ≤
        ε * len ((M.drama 1).obj B s) := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (max 1 (2/ε))
    (show 1 < (p : ℝ) by exact_mod_cast p.2.one_lt)
  rw [← Nat.cast_pow] at hk
  have hp : 1 < (p:ℕ)^k := by exact_mod_cast (max_lt_iff.mp hk).1
  filter_upwards [M.trap_upper B r q ne l b m h D k _ (Nat.lt_succ_self _),
    M.trap_lower B r q ne l b m h D k ((p:ℕ)^k - 1) (by omega) (by omega)]
    with n hu hv
  intro s hl x
  rw [← M.prod_flake_root _ _ _ _ _ _ _ k]
  refine (dist_image_pow _ (zero_lt_one.trans hp) (hu hl x) (hv hl x)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (len_nonneg _)
  exact ((div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀' pos).mp (max_lt_iff.mp hk).2)).le

theorem atom_product {s : State p I} (hl : s.AllLive) :
    Tendsto (fun n => S (l.map fun a => m a n).sum s) atTop
      (𝓝 (imageSubobject (l.map fun a => M.flake B r q (hl i) (hl j) (b a)).prod)) := by
  refine Metric.tendsto_nhds.mpr fun ε pos => ?_
  have pL : 0 < len ((M.drama 1).obj B s) + 1 := add_pos_of_nonneg_of_pos (len_nonneg _) zero_lt_one
  filter_upwards [M.atom_price B r q ne l b m h ⟨(s.rim i).depth, (s.rim i).nonneg⟩ (div_pos pos pL)] with n hn
  refine (hn hl le_rfl).trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ pL]
  exact mul_lt_mul_of_pos_left (lt_add_one _) pos

end BSD.P3.Refinement

end OAI.NumberTheory.BirchSwinnertonDyer
