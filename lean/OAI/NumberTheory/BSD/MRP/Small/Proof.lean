module

public import OAI.NumberTheory.BSD.MRP.Small.Defs
public import OAI.NumberTheory.BSD.MRP.Shear.Gauge
public import OAI.NumberTheory.BSD.MRP.Shear.Inversion
import OAI.NumberTheory.BSD.Cat.Arrow.Proj
import OAI.NumberTheory.BSD.C08.Slot.Action
import OAI.NumberTheory.BSD.C08.Slot.CoreProof
import OAI.NumberTheory.BSD.MRP.BankLaws
import OAI.NumberTheory.BSD.MRP.Catalyst.Slot
import OAI.NumberTheory.RankCircuits.Cash
import Mathlib.Order.Interval.Finset.Basic

namespace OAI.NumberTheory.BSD.MRP.Small
noncomputable section

local instance localIio (Ω : Type) [LinearOrder Ω] [Fintype Ω] : LocallyFiniteOrderBot Ω :=
  LocallyFiniteOrderBot.ofIic Ω (fun i => Finset.univ.filter (· ≤ i)) (by simp)

section Rec
variable {Ω : Type} [LinearOrder Ω] [Fintype Ω]

open Finset in
theorem recSum {A : Type*} [AddCommMonoid A] (f : Ω → A → A) :
    ∃ p : Ω → A, ∀ i, p i = f i (∑ j ∈ Iio i, p j) := by
  let F (i) (p : ∀ j, j < i → A) : A :=
    f i (∑ j ∈ Iio i, if h : j < i then p j h else 0)
  refine ⟨wellFounded_lt.fix F, fun i => ?_⟩
  rw [wellFounded_lt.fix_eq F i]
  refine congrArg (f i) (sum_congr rfl (fun j hj => ?_))
  exact dite_eq_left (mem_Iio.mp hj)

namespace Orth
open Finset

variable {R : Type*} [Ring R] (q p : Ω → R)

def Nested : Prop := ∀ ⦃i j⦄, i ≤ j → q j * q i = q i

def Recursion : Prop :=
  ∀ i, p i = (1 - ∑ k ∈ Iio i, p k) * q i

theorem exists_p : ∃ p : Ω → R, Recursion q p :=
  recSum (fun i a => (1 - a) * q i)

variable {q p} (h : Nested q) (r : Recursion q p)
include h r

theorem keeps {i j : Ω} (hij : i ≤ j) : q j * p i = p i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have aux : q j * (∑ k ∈ Iio i, p k) = ∑ k ∈ Iio i, p k := by
      rw [mul_sum]
      refine sum_congr rfl (fun k hk => ?_)
      have hki := mem_Iio.mp hk
      exact ih k hki (hki.le.trans hij)
    rw [r i, ← mul_assoc, mul_sub, mul_one, aux, sub_mul, h hij, sub_mul, one_mul]

theorem through (i : Ω) : (∑ k ∈ Iic i, p k) * q i = q i := by
  rw [← Iio_insert, sum_insert (by simp), add_mul, r i,
      mul_assoc, h le_rfl, sub_mul, one_mul, sub_add_cancel]

theorem orthAux (j : Ω) :
    p j * p j = p j ∧ ∀ i < j, p i * p j = 0 ∧ p j * p i = 0 := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    suffices pairwise : ∀ i < j, p i * p j = 0 ∧ p j * p i = 0 by
      refine ⟨?_, pairwise⟩
      conv_lhs => lhs; rw [r j]
      rw [mul_assoc, keeps h r le_rfl, sub_mul, one_mul, sum_mul,
        sum_eq_zero (fun i hi => (pairwise i (mem_Iio.mp hi)).1), sub_zero]
    intro i hij
    have other (k) (hk : k ∈ Iio j) (ne : k ≠ i) :
        p k * p i = 0 ∧ p i * p k = 0 :=
      (lt_or_gt_of_ne ne).elim ((ih i hij).2 k)
        (fun g => ((ih k (mem_Iio.mp hk)).2 i g).symm)
    rw [r j]
    constructor
    · rw [← mul_assoc, mul_sub, mul_one, mul_sum, sum_eq_single_of_mem i (mem_Iio.mpr hij)
        (fun k hk ne => (other k hk ne).2), (ih i hij).1, sub_self, zero_mul]
    · rw [mul_assoc, keeps h r hij.le, sub_mul, one_mul, sum_mul,
        sum_eq_single_of_mem i (mem_Iio.mpr hij) (fun k hk ne => (other k hk ne).1),
        (ih i hij).1, sub_self]

theorem pairwise : Pairwise (fun i j => p i * p j = 0) := by
  intro i j ne
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact ((orthAux h r j).2 i lt).1
  · exact ((orthAux h r i).2 j lt).2

end Orth
end Rec

section Bank
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj
variable {C : Stage} [C.Tensor] {ι : Type} {B : Bank C ι}

theorem range_le_of_mul {f g : B.End} (h : f * g = g) : g.range ≤ f.range := by
  intro i j x hx
  rw [← h] at hx
  obtain ⟨_, rfl⟩ := Hom.mem_range.mp hx
  exact (f i j).range_mem _

theorem mul_of_range_le {f g : B.End} (hf : f * f = f)
    (h : g.range ≤ f.range) : f * g = g := by
  funext i j
  refine Hom.ext (fun x => ?_)
  change f i j (g i j x) = _
  obtain ⟨y, hy⟩ := Hom.mem_range.mp (h i j ((g i j).range_mem x))
  rw [← hy]
  exact congrArg (fun a : B.End => a i j y) hf

namespace Orth
open Finset

variable {Ω : Type} [LinearOrder Ω] [Fintype Ω]
variable [C.Full] {q p : Ω → B.End}

theorem ranges (h : Nested q) (r : Recursion q p) (i : Ω) :
    (⨆ k ≤ i, (p k).range) = (q i).range := by
  apply le_antisymm
  · exact iSup_le fun k => iSup_le fun hk => range_le_of_mul (keeps h r hk)
  refine (range_le_of_mul (through h r i)).trans ?_
  intro a b
  have eq : (∑ k ∈ Iic i, p k) a b = ∑ k ∈ Iic i, p k a b :=
    map_sum (B.eval a b) p (Iic i)
  rw [Bank.End.range_apply, eq]
  refine Hom.sum_map_le fun k hk => ?_

  have le : (p k).range ≤ (⨆ l ≤ i, (p l).range) :=
    le_iSup₂_of_le k (mem_Iic.mp hk) le_rfl
  exact le a b

theorem diag (h : Nested q) (r : Recursion q p)
    (cover : (⨆ i, (q i).range) = ⊤) : Diag p := by
  let f := 1 - ∑ i, p i
  suffices eq : f = 0 by
    exact ⟨fun i => (orthAux h r i).1, pairwise h r,
      by rw [finsum_eq_sum_of_fintype]; exact (sub_eq_zero.mp eq).symm⟩
  suffices ker : ⊤ ≤ f.ker by
    funext i j
    refine Hom.ext fun x => Hom.mem_ker.mp (ker i j Cut.mem_top)
  rw [← cover]
  refine iSup_le fun i => ?_
  rw [← ranges h r]
  refine iSup_le fun k => iSup_le fun _ => ?_
  have eq : f * p k = 0 := by
    dsimp only [f]
    rw [sub_mul, one_mul, sum_mul, sum_eq_single_of_mem k (mem_univ k)
      (fun l _ ne => pairwise h r ne), (orthAux h r k).1, sub_self]
  intro a b x hx
  obtain ⟨y, rfl⟩ := Hom.mem_range.mp hx
  exact Hom.mem_ker.mpr (congrArg (fun g : B.End => g a b y) eq)

end Orth
end Bank

section Toll
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj
variable {C : Stage} [C.Tensor] {ι : Type} {B : Bank C ι}
variable {Ω : Type} [Fintype Ω]

theorem signed_eq {p : Ω → B.End} (hp : Diag p) (α β : Ω → ι → ℤˣ) :
    B.signed hp α β =
      ∑ k, B.inL (fun i => (α k i : ℤ)) * B.inR (fun j => (β k j : ℤ)) * p k := by
  funext i j
  rw [Bank.signed, Finset.sum_apply, Finset.sum_apply]
  rw [Diag.sign_eq, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.mul_apply, Bank.inL_apply, Bank.inR_apply, map_intCast, Units.val_mul,
    zsmul_eq_mul, Int.cast_mul, Bank.eval_apply]

variable [C.TensorFlat] [C.TensorVol] [C.Full]
variable [DoublingRules]

variable (T : Toll C ι)
variable {η : ℝ} {p : Ω → B.End}

theorem gauge_sum {K : Type} (s : Finset K) (x : K → B.End) :
    T.gauge (∑ k ∈ s, x k) ≤ ∑ k ∈ s, T.gauge (x k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [T.gauge_zero]
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (T.gauge_add _ _).trans (add_le_add le_rfl ih)

theorem cost_signed_le (hb : T.bit ≤ η)
    (hp : Diag p) (α β : Ω → ι → ℤˣ) :
    T.cost (B.signed hp α β) ≤ 3 * ∑ k, 32 * (32 * η + T.gauge (p k)) := by
  refine (T.cost_le_gauge (B.signed_invol hp α β)).trans ?_
  rw [signed_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (gauge_sum T _ _).trans (Finset.sum_le_sum fun k _ => ?_)

  let l : B.EndL := fun i => (α k i : ℤ)
  let r : B.EndR := fun j => (β k j : ℤ)
  cash only [T.gauge_mul (B.inL l * B.inR r) (p k), T.gauge_mul (B.inL l) (B.inR r),
    T.gauge_inL l, T.gauge_inR r, hb]

variable [LinearOrder Ω]
open Finset

theorem gauge_bound {q : Ω → B.End}
    (hq : ∀ k, T.gauge (q k) ≤ η)
    (r : Orth.Recursion q p)
    (w : Ω → ℝ) (hw : ∀ i, w i = 32 * ((∑ k ∈ Iio i, w k) + 1))
    (i : Ω) : T.gauge (p i) ≤ w i * η := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have prev : T.gauge (∑ k ∈ Iio i, p k) ≤ (∑ k ∈ Iio i, w k) * η := by
      rw [sum_mul]
      exact (gauge_sum T _ _).trans (sum_le_sum fun k hk => ih k (mem_Iio.mp hk))
    let s := ∑ k ∈ Iio i, p k
    rw [r i, hw i]
    cash only [T.gauge_mul (1 - s) (q i), T.gauge_sub 1 s,
      T.gauge_one (B := B), hq i, prev]

end Toll

open ShaFiniteness
variable [DoublingRules]

/-- Cheap projectors onto the individual prefixes give a complete splitting at
low signed cost. The loss in precision depends only on Ω (number of layers),
not on the complexity of the projector construction. -/
public theorem chain (Ω : Type) [Finite Ω] [LinearOrder Ω] (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧
    ∀ {C : Stage} [C.Tensor] [C.Full] [C.TensorFlat] [C.TensorVol]
      {ι : Type} (T : Toll C ι) (B : Bank C ι) (q : Ω → B.End),
    T.bit ≤ η → (∀ k, T.gauge (q k) ≤ η) →
    (∀ k, q k * q k = q k) →
    Monotone (fun k => (q k).range) → (⨆ k, (q k).range) = ⊤ →
    ∃ (p : Ω → B.End) (hp : Diag p),
      (∀ i, (⨆ k ≤ i, (p k).range) = (q i).range) ∧
      (∀ α β, T.cost (B.signed hp α β) ≤ ε) := by
  let := Fintype.ofFinite Ω
  obtain ⟨w, hw⟩ := recSum fun _ : Ω => fun x : ℝ => 32 * (x + 1)
  let M := 3 * ∑ k, 32 * (32 + w k)
  let η := ε / (|M| + 1)
  have hm : M * η ≤ ε := by cash only [hε]
  refine ⟨η, by unfold η; positivity, ?_⟩
  intro C _ _ _ _ ι T B q hb hq idem mono cover
  obtain ⟨p, hp⟩ := Orth.exists_p q
  have h : Orth.Nested q := fun _ _ hij => mul_of_range_le (idem _) (mono hij)
  refine ⟨p, Orth.diag h hp cover, Orth.ranges h hp, fun α β => ?_⟩
  refine (cost_signed_le T hb _ _ _).trans (le_trans ?_ hm)
  unfold M
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by norm_num)
  rw [mul_assoc, add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (gauge_bound T hq hp w hw k)) (by norm_num)

end
end OAI.NumberTheory.BSD.MRP.Small

noncomputable section
namespace OAI.NumberTheory.BSD.MRP.Small
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj Filter

variable {C : Stage} [C.Tensor] {ι : Type} {B B' : Bank C ι}

/-! ## Possibility after enlargement -/

/-- Cross on ordered pairs. -/
def cross (B : Bank C ι)
    (L : ∀ i, (B.left i).Cut) (R : ∀ j, (B.right j).Cut) : B.Cut :=
  fun i j => (L i).cross (R j)

theorem cut_cross [C.TensorVol] [C.Full] (e : Enlarge B B')
    (L : ∀ i, (B.left i).Cut) (R : ∀ j, (B.right j).Cut) :
    e.cut (cross B L R) = cross B' (fun i => (e.left i).cut (L i))
      (fun j => (e.right j).cut (R j)) := by
  funext i j
  exact (e.left i).tens_cut_cross (e.right j) (L i) (R j)

def Projects (p : B.End) (U : B.Cut) : Prop :=
  ∀ i j, (p i j).IsProj (U i j)

theorem Projects.push (e : Enlarge B B') {p : B.End} {U : B.Cut}
    (hp : Projects p U) :
    Projects (e.push p) (e.cut U) :=
  fun i j => (e.pair i j).isProj (hp i j)

/-- `Cheap` now; `Possible` after further enlargement. The latter must be
applicable at any stage (enlargement), to ensure simultaneous choices. -/
def Cheap [C.TensorVol] (T : Toll C ι) (U : B.Cut) (ε : ℝ) : Prop :=
  ∃ p : B.End, Projects p U ∧ T.gauge p ≤ ε

variable [C.TensorVol] {T : Toll C ι} {ε η : ℝ}

def Possible (T : Toll C ι) (U : B.Cut) (ε : ℝ) : Prop :=
  ∀ ⦃B' : Bank C ι⦄ (e : Enlarge B B'), ∃ (D : Bank C ι) (f : Enlarge B' D),
    Cheap T (f.cut (e.cut U)) ε

variable [C.Full] [C.TensorFlat]
variable [DoublingRules]

theorem Cheap.push {U : B.Cut} (h : Cheap T U ε) (e : Enlarge B B') :
    Cheap T (e.cut U) ε := by
  obtain ⟨p, hp, h⟩ := h
  exact ⟨_, hp.push e, (T.gauge_push e p).trans_le h⟩

theorem possible_top (hε : 0 ≤ ε) :
    Possible T (⊤ : B.Cut) ε := by
  intro D e
  refine ⟨D, .refl D, 1, ?_, T.gauge_one.trans_le hε⟩
  rw [e.cut_top, Enlarge.cut_top]
  exact fun _ _ => .one

theorem possible_all {Ω : Type} [Finite Ω] {U : Ω → B.Cut}
    (h : ∀ k, Possible T (U k) ε) :
    ∃ (D : Bank C ι) (e : Enlarge B D), ∀ k, Cheap T (e.cut (U k)) ε := by
  classical
  let := Fintype.ofFinite Ω
  suffices ∀ s : Finset Ω, ∃ (D : Bank C ι) (e : Enlarge B D),
      ∀ k ∈ s, Cheap T (e.cut (U k)) ε by
    simpa using this Finset.univ

  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨B, .refl B, by simp⟩
  | @insert k s _ ih =>
    obtain ⟨D, e, he⟩ := ih
    obtain ⟨D', f, hf⟩ := h k e
    refine ⟨D', e.trans f, fun j hj => ?_⟩
    rw [Enlarge.trans_cut]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hf
    · exact (he j hj).push f

/-! ## Crosses -/

/-- If local cuts already have projectors, get a cheap projector onto
their cross by a commuting-projector formula. -/
theorem cheap_cross {L : ∀ i, (B.left i).Cut} {R : ∀ j, (B.right j).Cut}
    (hl : ∀ i, ∃ p : B.left i ⟶ₒ B.left i, p.IsProj (L i))
    (hr : ∀ j, ∃ q : B.right j ⟶ₒ B.right j, q.IsProj (R j))
    (hε : 33 * T.bit ≤ ε) :
    Cheap T (cross B L R) ε := by
  choose p hp using hl
  choose q hq using hr
  let P := B.inL p
  let Q := B.inR q
  refine ⟨P + Q - Q * P, ?_, ?_⟩
  · intro i j
    have hP := (Slot.left _ (B.right j)).isProj (hp i)
    have hQ := (Slot.right (B.left i) _).isProj (hq j)
    rw [Slot.left_cut] at hP
    rw [Slot.right_cut] at hQ
    have comm : Commute (P i j) (Q i j) :=
      (B.inL_inR_commute p q).map (B.eval i j)
    exact hP.sup hQ ((hQ.commute_iff _).mp comm).1
  · cash only [T.gauge_sub (P + Q) (Q * P), T.gauge_add P Q, T.gauge_mul Q P,
      T.gauge_inL p, T.gauge_inR q, hε]

section
variable [Catalyst C] [Finite ι]

theorem cheap_cross_after
    (L : ∀ i, (B.left i).Cut) (R : ∀ j, (B.right j).Cut)
    (hε : 33 * T.bit ≤ ε) :
    ∃ (D : Bank C ι) (e : Enlarge B D), Cheap T (e.cut (cross B L R)) ε := by
  obtain ⟨S, hS, hl, hr⟩ :=
    ((eventually_vol_one C).and
      ((eventually_all.mpr (fun i => Catalyst.eventually_proj (L i))).and
        (eventually_all.mpr (fun j => Catalyst.eventually_proj (R j))))).exists
  have hpos : 0 < S.vol := hS.symm ▸ zero_lt_one
  let D : Bank C ι :=
    { left := fun i => B.left i ⊗ₒ S
      right := fun j => B.right j ⊗ₒ S
      left_pos := by
        intro i; rw [TensorVol.vol_tens]; exact mul_pos (B.left_pos i) hpos
      right_pos := by
        intro j; rw [TensorVol.vol_tens]; exact mul_pos (B.right_pos j) hpos }
  let e : Enlarge B D := ⟨fun _ => .left _ _, fun _ => .left _ _⟩
  refine ⟨D, e, ?_⟩
  rw [cut_cross]
  exact cheap_cross
    (fun i => hl i _ _ (Slot.backed_of (.refl _)))
    (fun j => hr j _ _ (Slot.backed_of (.refl _))) hε

theorem possible_cross
    (L : ∀ i, (B.left i).Cut) (R : ∀ j, (B.right j).Cut)
    (hε : 33 * T.bit ≤ ε) : Possible T (cross B L R) ε := by
  intro D e
  rw [cut_cross]
  exact cheap_cross_after _ _ hε

end

/-! ## Intersections -/

omit [DoublingRules] in
theorem inf_formula {C' : Stage} {X : C'.Obj}
    {p q y d : X ⟶ₒ X} {U V : X.Cut}
    (hp : p.IsProj U) (hq : q.IsProj V)
    (hd : d = (1 - q) * p) (hy : d * y * d = d) :
    (p * (1 - y * d)).IsProj (U ⊓ V) := by
  have hker : d * (1 - y * d) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, hy, sub_self]
  rw [Hom.IsProj.iff]
  constructor
  · intro x
    refine ⟨hp.mem _, ?_⟩
    change (p * (1 - y * d)) x ∈ V
    rw [← hq.ker_one_sub, Hom.mem_ker, ← Hom.mul_apply, ← mul_assoc, ← hd,
      hker, Hom.zero_apply]
  · intro x hx
    have z : d x = 0 := by
      rw [hd, Hom.mul_apply, hp.fix hx.1, Hom.sub_apply, Hom.one_apply,
        hq.fix hx.2, sub_self]
    rw [Hom.mul_apply, Hom.sub_apply, Hom.one_apply, Hom.mul_apply, z, map_zero,
      sub_zero, hp.fix hx.1]

variable [ShearInversion]

/-- Intersect two cuts with cheap projectors. Given `ε`, there's a uniform
threshold `η` for tolerance on the input projectors and bit cost. -/
theorem possible_inf (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {C : Stage} [C.Tensor] [C.Full] [C.TensorFlat] [C.TensorVol]
        [Catalyst C] {ι : Type} [Finite ι]
        {T : Toll C ι} {B : Bank C ι} {U V : B.Cut},
      T.bit ≤ η → Possible T U η → Possible T V η →
      Possible T (U ⊓ V) ε := by
  let θ := ε / 100000
  have hθ : 0 < θ := by unfold θ; positivity
  obtain ⟨δ, hδ, inner⟩ := ShearInversion.inner hθ
  let η := min θ (δ / 64)
  have hη₁ : η ≤ θ := min_le_left ..
  have hη₂ : η ≤ δ / 64 := min_le_right ..
  refine ⟨η, by unfold η; positivity, ?_⟩
  intro C _ _ _ _ _ ι _ T B U V hbit hu hv D e
  obtain ⟨D₁, f, hu'⟩ := hu e
  obtain ⟨D₂, g, hv'⟩ := hv (e.trans f)
  rw [Enlarge.trans_cut] at hv'
  obtain ⟨p, hp, gp⟩ := hu'.push g
  obtain ⟨q, hq, gq⟩ := hv'

  let d := (1 - q) * p
  have gd : T.gauge d ≤ 64 * η := by
    cash only [T.gauge_mul (1 - q) p, T.gauge_sub 1 q,
      T.gauge_one (B := D₂), gp, gq]
  obtain ⟨D₃, k, y, hy, gy⟩ :=
    inner T d (by cash only [hbit, hη₂, hδ]) (by cash only [gd, hη₂])
  refine ⟨D₃, f.trans (g.trans k), k.push p * (1 - y * k.push d), ?_, ?_⟩
  · rw [Enlarge.trans_cut, Enlarge.trans_cut, e.cut_inf, f.cut_inf, g.cut_inf, k.cut_inf]
    have heq : k.push d = (1 - k.push q) * k.push p := by
      dsimp only [d]; rw [map_mul, map_sub, map_one]
    intro i j
    apply inf_formula (hp.push k i j) (hq.push k i j)
    · exact congrArg (D₃.eval i j) heq
    · exact congrArg (D₃.eval i j) hy
  · cash only [T.gauge_mul (k.push p) (1 - y * k.push d), T.gauge_sub 1 (y * k.push d),
      T.gauge_mul y (k.push d), T.gauge_push k p, T.gauge_push k d,
      T.gauge_one (B := D₃), gp, gy, gd, hη₁, hε]

theorem possible_iInf_cross (m : ℕ) (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧
      ∀ {C : Stage} [C.Tensor] [C.Full] [C.TensorFlat] [C.TensorVol]
        [Catalyst C] {ι : Type} [Finite ι]
        {T : Toll C ι} {B : Bank C ι}
        (L : Fin m → ∀ i, (B.left i).Cut) (R : Fin m → ∀ j, (B.right j).Cut),
      T.bit ≤ b → Possible T (⨅ k, cross B (L k) (R k)) ε := by
  induction m generalizing ε with
  | zero =>
    refine ⟨1, zero_lt_one, ?_⟩
    intro C _ _ _ _ _ ι _ T B L R _
    rw [iInf_of_empty]
    exact possible_top hε.le
  | succ m ih =>
    obtain ⟨η, hη, combine⟩ := possible_inf hε
    obtain ⟨b, hb, recStep⟩ := ih hη
    refine ⟨min b (η / 33), by positivity, ?_⟩
    intro C _ _ _ _ _ ι _ T B L R h
    obtain ⟨hb₁, hb₂⟩ := le_min_iff.mp h
    have succ_meet (u : Fin (m+1) → B.Cut) :
        (⨅ k, u k) = u 0 ⊓ ⨅ k : Fin m, u k.succ := by
      simp only [le_antisymm_iff, le_inf_iff, le_iInf_iff, Fin.forall_fin_succ]
      exact ⟨⟨iInf_le _ _, fun _ => iInf_le _ _⟩, inf_le_left,
        fun k => inf_le_right.trans (iInf_le _ k)⟩
    rw [succ_meet]
    exact combine (by cash only [hb₂, hη])
      (possible_cross (L 0) (R 0) (by cash only [hb₂]))
      (recStep (fun k => L k.succ) (fun k => R k.succ) hb₁)

/-! ## Rank-continuity -/

section Correct
omit [ShearInversion]
variable [Catalyst C] [Finite ι]
variable {U V : B.Cut} {δ : ℝ}

def Near (U V : B.Cut) (δ : ℝ) : Prop :=
  ∀ i j, dist (U i j) (V i j) ≤ δ * (B.pair i j).vol

omit [DoublingRules] [Catalyst C] [Finite ι] in
theorem Near.push (h : Near U V δ) (e : Enlarge B B') :
    Near (e.cut U) (e.cut V) δ := by
  intro i j
  rw [e.cut_apply, e.cut_apply, Slot.dist_cut, (e.pair i j).vol, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h i j) (Obj.vol_nonneg _)

/-- Rank-nearby cut has a cheap projector, after enlargement by catalyst. -/
theorem cheap_near (h : Cheap T U η)
    (hd : 0 ≤ δ) (n : Near U V δ) (hε : η + 4 * √δ ≤ ε) :
    ∃ (D : Bank C ι) (e : Enlarge B D), Cheap T (e.cut V) ε := by
  obtain ⟨p, hp, h⟩ := h
  obtain ⟨S, hS, he⟩ :=
    ((eventually_vol_one C).and (eventually_all.mpr fun i => eventually_all.mpr fun j =>
      Catalyst.eventually_proj_near (hp i j) (V i j))).exists
  have hs : 0 < S.vol := hS.symm ▸ zero_lt_one
  let D := B.tensorRight S hs
  let e : Enlarge B D := Enlarge.tensorRight B S hs
  have backed (i j) : (e.pair i j).Backed S := Enlarge.tensorRight_pair_backed ..
  choose q hq near using fun i j => he i j _ _ (backed i j)
  change D.End at q

  have hr : (q - e.push p).RankLE δ := by
    intro i j
    rw [(backed i j).vol, hS, mul_one]
    exact (near i j).trans (n i j)
  refine ⟨D, e, q, hq, le_trans ?_ hε⟩
  have hs := T.gauge_add (e.push p) (q - e.push p)
  rw [add_sub_cancel, T.gauge_push] at hs
  exact hs.trans (add_le_add h (T.gauge_rank hd hr))

theorem possible_near (h : Possible T U η)
    (hd : 0 ≤ δ) (n : Near U V δ) (hε : η + 4 * √δ ≤ ε) :
    Possible T V ε := by
  intro D e
  obtain ⟨D₁, f, hf⟩ := h e
  obtain ⟨D₂, g, hg⟩ := cheap_near hf hd ((n.push e).push f) hε
  exact ⟨D₂, f.trans g, by rw [Enlarge.trans_cut]; exact hg⟩

end Correct

/-! ## Assembly -/

public theorem lemma_proof : Lemma := by
  constructor
  intro Ω _ _ ε hε
  obtain ⟨η, hη, finish⟩ := chain Ω ε hε
  let δ := (η / 8)^2
  have hd : 0 < δ := by unfold δ; positivity
  have control : η / 2 + 4 * √δ ≤ η := by
    rw [Real.sqrt_sq (show 0 ≤ η / 8 by positivity)]
    cash only
  refine ⟨δ, hd, fun m => ?_⟩
  obtain ⟨b, hb, exactCase⟩ := possible_iInf_cross m (half_pos hη)
  refine ⟨min b η, lt_min hb hη, ?_⟩
  intro C _ _ _ _ _ _ ι _ T B W hbit mono cover approx
  obtain ⟨hb₁, hb₂⟩ := le_min_iff.mp hbit
  have poss (k) : Possible T (W k) η := by
    obtain ⟨L, R, h⟩ := approx k
    refine possible_near (exactCase L R hb₁) hd.le ?_ control
    intro i j
    rw [dist_comm, iInf_apply, iInf_apply]
    exact h i j
  obtain ⟨D, e, h⟩ := possible_all poss
  choose q hq gq using h
  have idem (k) : q k * q k = q k := by funext i j; exact (hq k i j).sq
  have ranges (k) : (q k).range = e.cut (W k) := by funext i j; exact (hq k i j).range

  have step := finish T D q hb₂ gq idem
  simp only [ranges, ← e.cut_iSup, cover, e.cut_top] at step
  exact ⟨D, e, step (e.cut_mono.comp mono) trivial⟩

end OAI.NumberTheory.BSD.MRP.Small
