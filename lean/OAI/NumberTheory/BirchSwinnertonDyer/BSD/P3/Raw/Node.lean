module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalRam
public import Mathlib.Topology.LocallyConstant.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
open Common Stars

abbrev G := GalAbs ℚ
abbrev Paint := ℝ → G
lemma continuous_paint (i : ℝ) : Continuous fun x : Paint => x i :=
  @continuous_apply _ _ (fun _ => inferInstance) i

abbrev Spokes := Aster ℝ G

inductive Node
  | glob (S : Finset Nat.Primes)
  | laur (v : Place ℚ)
  | disc (p : Nat.Primes)

namespace Node

inductive Arrow : Node → Node → Prop
  | enlarge {S T} (h : S ⊆ T) : Arrow (glob S) (glob T)
  | toLaur (S v) : Arrow (glob S) (laur v)
  | toDisc {S p} (h : p ∉ S) : Arrow (glob S) (disc p)
  | incl (p) : Arrow (disc p) (laur (.finite (ratPlace p)))
  | laur (v) : Arrow (laur v) (laur v)
  | disc (p) : Arrow (disc p) (disc p)

instance : Preorder Node where
  le := Arrow
  le_refl
    | glob _ => .enlarge Finset.Subset.rfl
    | laur v => .laur v
    | disc p => .disc p
  le_trans _ _ _ h k := by
    cases h with
    | enlarge h =>
      cases k with
      | enlarge k => exact .enlarge (h.trans k)
      | toLaur => exact .toLaur ..
      | toDisc k => exact .toDisc (fun hm => k (h hm))
    | toLaur => cases k; exact .toLaur ..
    | toDisc h =>
      cases k with
      | incl => exact .toLaur ..
      | disc => exact .toDisc h
    | incl => cases k; exact .incl ..
    | laur | disc => exact k

lemma enlarge {S T : Finset Nat.Primes} (h : S ⊆ T) : glob S ≤ glob T := .enlarge h
lemma toLaur (S v) : glob S ≤ laur v := .toLaur ..
lemma toDisc {S : Finset Nat.Primes} {p} (h : p ∉ S) : glob S ≤ disc p := .toDisc h
lemma incl (p) : disc p ≤ laur (.finite (ratPlace p)) := .incl p

/-- The palette kernel. -/
def ker : Node → Subgroup G
  | glob S => GalRam.subgroup ℚ S
  | laur _ => ⊥
  | disc p => GalRam.subgroup ℚ {p}ᶜ

instance (n : Node) : n.ker.Normal := by
  cases n <;> unfold ker <;> infer_instance

instance (n : Node) : IsClosed (n.ker : Set G) := by
  cases n with
  | laur => exact isClosed_singleton
  | _ => unfold ker; infer_instance

lemma primesOutside {S : Finset Nat.Primes} {p} (h : p ∉ S) :
    (S : Set Nat.Primes) ⊆ {p}ᶜ := by
  rintro q hq (rfl : q = p)
  exact h hq

lemma ker_antitone : Antitone ker := by
  intro n n' h
  cases h with
  | enlarge e => exact GalRam.subgroup_antitone e
  | toDisc e => exact GalRam.subgroup_antitone (primesOutside e)
  | toLaur | incl => exact bot_le
  | _ => exact le_rfl

/-- Full decomposition group. -/
def dec : Node → Subgroup G
  | glob _ => ⊤
  | laur v => v.decomp
  | disc p => (Place.finite (ratPlace p)).decomp

lemma dec_antitone : Antitone dec := by
  intro n n' h
  cases h with
  | enlarge | toLaur | toDisc => exact le_top
  | _ => exact le_rfl

variable {n n' : Node}

/-- Congruent modulo palette kernel. -/
def Agree (n : Node) (a b : G) := a⁻¹ * b ∈ n.ker

namespace Agree
variable {a b c d : G}
lemma mono (h : n'.Agree a b) (e : n ≤ n') : n.Agree a b := ker_antitone e h

lemma eq_iff :
    QuotientGroup.mk' n.ker a = QuotientGroup.mk' n.ker b ↔ n.Agree a b :=
  QuotientGroup.eq

@[simp, refl] lemma refl (a : G) : n.Agree a a := eq_iff.mp rfl
lemma of_eq (h : a = b) : n.Agree a b := h ▸ refl _

@[symm] lemma symm (h : n.Agree a b) : n.Agree b a := eq_iff.mp (eq_iff.mpr h).symm
@[trans] lemma trans (h : n.Agree a b) (k : n.Agree b c) : n.Agree a c :=
  eq_iff.mp ((eq_iff.mpr h).trans (eq_iff.mpr k))

lemma mul (h : n.Agree a b) (k : n.Agree c d) : n.Agree (a*c) (b*d) := by
  rw [← eq_iff, map_mul, map_mul, eq_iff.mpr h, eq_iff.mpr k]

lemma mul_right (h : n.Agree a b) (c) : n.Agree (a*c) (b*c) := h.mul (refl _)

lemma inv (h : n.Agree a b) : n.Agree a⁻¹ b⁻¹ := by
  rw [← eq_iff, map_inv, map_inv, eq_iff.mpr h]

lemma glob_iff {S} :
    (glob S).Agree a b ↔ GalS.proj ℚ S a = GalS.proj ℚ S b := eq_iff.symm

lemma disc_iff {p} :
    (disc p).Agree a b ↔ GalRam.proj ℚ {p}ᶜ a = GalRam.proj ℚ {p}ᶜ b := eq_iff.symm

lemma laur_iff {v} : (laur v).Agree a b ↔ a = b := inv_mul_eq_one

end Agree

/-- Same label. -/
def Rel (n : Node) (F : Finset ℝ) (x y : Paint) :=
  ∃ d ∈ n.dec, ∀ i ∈ F, n.Agree (x i * d) (y i)

variable {F F' : Finset ℝ} {x y z : Paint}
namespace Rel

@[refl, simp]
lemma refl (x) : n.Rel F x x := ⟨1, n.dec.one_mem, by simp⟩

@[symm]
lemma symm (h : n.Rel F x y) : n.Rel F y x := by
  obtain ⟨d, hd, h⟩ := h
  exact ⟨d⁻¹, n.dec.inv_mem hd, fun i hi =>
    (mul_inv_cancel_right (x i) d) ▸ (h i hi).symm.mul_right d⁻¹⟩

@[trans]
lemma trans (h : n.Rel F x y) (k : n.Rel F y z) : n.Rel F x z := by
  obtain ⟨d, hd, h⟩ := h
  obtain ⟨e, he, k⟩ := k
  refine ⟨d*e, n.dec.mul_mem hd he, fun i hi => ?_⟩
  rw [← mul_assoc]
  exact ((h i hi).mul_right e).trans (k i hi)

lemma mono (h : n'.Rel F' x y) (e : n ≤ n') (hF : F ⊆ F') : n.Rel F x y := by
  obtain ⟨d, hd, h⟩ := h
  exact ⟨d, dec_antitone e hd, fun i hi => (h i (hF hi)).mono e⟩

/-- Agreement on relative colours. -/
lemma relative (h : n.Rel F x y) {i j} (hi : i ∈ F) (hj : j ∈ F) :
    n.Agree (x i * (x j)⁻¹) (y i * (y j)⁻¹) := by
  obtain ⟨_, _, h⟩ := h
  simpa [← mul_assoc] using (h i hi).mul (h j hj).inv

end Rel

variable {X Y Z : Type*}

/-- A locally constant function of labels. -/
structure Label (n : Node) (F : Finset ℝ) (f : Paint → X) : Prop where
  lc : IsLocallyConstant f
  eq_of {x y : Paint} : n.Rel F x y → f x = f y

namespace Label

variable {f : Paint → X} {g : Paint → Y}

lemma mono (h : n.Label F f) (e : n ≤ n') (hF : F ⊆ F') : n'.Label F' f :=
  ⟨h.lc, fun k => h.eq_of (k.mono e hF)⟩

lemma const (x : X) : n.Label F (fun _ => x) :=
  ⟨.const x, fun _ => rfl⟩

lemma map (h : n.Label F f) (a : X → Y) : n.Label F (fun x => a (f x)) :=
  ⟨h.lc.comp a, fun e => congrArg _ (h.eq_of e)⟩

lemma zip (h : n.Label F f) (k : n.Label F g) (a : X → Y → Z) :
    n.Label F (fun x => a (f x) (g x)) :=
  ⟨(h.lc.prodMk k.lc).comp (Function.uncurry a), fun e => by rw [h.eq_of e, k.eq_of e]⟩

end Label

/-- Locally constant and factoring through palette. -/
structure Hue (n : Node) (f : G → X) : Prop where
  lc : IsLocallyConstant f
  eq_of {a b : G} : n.Agree a b → f a = f b

namespace Hue
variable {f : G → X} {g : G → Y}

lemma mono (h : n.Hue f) (e : n ≤ n') : n'.Hue f :=
  ⟨h.lc, fun k => h.eq_of (k.mono e)⟩

lemma const (x : X) : n.Hue (fun _ => x) :=
  ⟨.const x, fun _ => rfl⟩

lemma map (h : n.Hue f) (a : X → Y) : n.Hue (fun x => a (f x)) :=
  ⟨h.lc.comp a, fun e => congrArg _ (h.eq_of e)⟩

lemma zip (h : n.Hue f) (k : n.Hue g) (a : X → Y → Z) :
    n.Hue (fun x => a (f x) (g x)) :=
  ⟨(h.lc.prodMk k.lc).comp (Function.uncurry a), fun e => by rw [h.eq_of e, k.eq_of e]⟩

lemma laur {v} (h : IsLocallyConstant f) : (laur v).Hue f :=
  ⟨h, fun e => congrArg _ (Agree.laur_iff.mp e)⟩

lemma relative (h : n.Hue f) {i j} (hi : i ∈ F) (hj : j ∈ F) :
    n.Label F (fun x => f (x i * (x j)⁻¹)) :=
  ⟨h.lc.comp_continuous ((continuous_paint i).mul (continuous_paint j).inv),
    fun e => h.eq_of (e.relative hi hj)⟩

end Hue

/-- Star palette: locally constant windows, unramified outside node bound. -/
def palette (n : Node) : Palette G where
  good := n.Hue
  const := Hue.const
  zip := Hue.zip
  finite h := h.lc.range_finite

abbrev base (n : Node) (live : Set ℝ) : Base ℝ G := ⟨live, n.palette⟩

/-! ## Horizon

Global S: minimum log p outside S. Disc: log p. Local Laurent: none.
-/

def reach (S : Finset Nat.Primes) : ℝ :=
  ⨅ p : {p : Nat.Primes // p ∉ S}, Real.log (p.val : ℕ)

variable {S : Finset Nat.Primes} {p : Nat.Primes}

lemma log_two_le (p : Nat.Primes) : Real.log 2 ≤ Real.log (p:ℕ) :=
  Real.log_le_log (by norm_num) (by exact_mod_cast p.property.two_le)

lemma reach_le (h : p ∉ S) : reach S ≤ Real.log (p:ℕ) :=
  ciInf_le (show BddBelow (Set.range fun p : {p : Nat.Primes // p ∉ S} =>
    Real.log (p.val : ℕ)) from ⟨Real.log 2, by rintro _ ⟨q, rfl⟩; exact log_two_le _⟩) ⟨p, h⟩

lemma le_reach {ℓ : ℝ} (h : ∀ p : Nat.Primes, p ∉ S → ℓ ≤ Real.log (p:ℕ)) : ℓ ≤ reach S := by
  have : Nonempty {p : Nat.Primes // p ∉ S} := by
    obtain ⟨p,hp⟩ := Infinite.exists_notMem_finset S; exact ⟨⟨p,hp⟩⟩
  exact le_ciInf (fun p => h p.val p.property)

lemma reach_mono : Monotone reach :=
  fun _ _ e => le_reach (fun _ h => reach_le (fun hp => h (e hp)))

lemma reach_pos (S : Finset Nat.Primes) : 0 < reach S :=
  (Real.log_pos (by norm_num : (1:ℝ) < 2)).trans_le (le_reach fun p _ => log_two_le p)

lemma exists_reach (S : Finset Nat.Primes) (ℓ : ℝ) :
    ∃ T, S ⊆ T ∧ ℓ ≤ reach T := by
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp ℓ)
  let f := (Set.finite_Iic n).preimage Nat.Primes.coe_nat_injective.injOn
  refine ⟨S ∪ f.toFinset, Finset.subset_union_left, le_reach fun p hp => ?_⟩
  have : n < (p:ℕ) := lt_of_not_ge fun e =>
    hp (Finset.mem_union_right S (f.mem_toFinset.mpr e))
  exact (Real.le_log_iff_exp_le (by exact_mod_cast p.property.pos)).mpr
    (hn.le.trans (by exact_mod_cast this.le))

/-- Admissible stars at a node. -/
def Ok (n : Node) (live : Set ℝ) : Spokes → Prop :=
  let b := n.base live
  match n with
  | glob S => b.Short (reach S)
  | disc p => b.Short (Real.log (p:ℕ))
  | laur _ => b.Valid

variable {live : Set ℝ} {a : Spokes}

lemma Ok.valid (h : n.Ok live a) : (n.base live).Valid a := by
  cases n with
  | laur => exact h
  | _ => exact h.1

lemma Ok.hue (h : n.Ok live a) (i) : n.Hue (a.wind i) := h.valid.2 i

lemma Ok.mono (h : n.Ok live a) (e : n ≤ n') : n'.Ok live a := by
  have k : (n'.base live).Valid a := ⟨h.valid.1, fun i => (h.hue i).mono e⟩
  cases e with
  | toLaur | incl => exact k
  | enlarge e => exact ⟨k, fun i hi => (h.2 i hi).mono (reach_mono e)⟩
  | toDisc e => exact ⟨k, fun i hi => (h.2 i hi).mono (reach_le e)⟩
  | _ => exact h

lemma ok_mono (e : n ≤ n') : n.Ok live ≤ n'.Ok live := fun _ h => h.mono e

/-- Universal admissible horizon. -/
lemma ok_short :
    (n.base live).Short (Real.log 2) ≤ n.Ok live := by
  cases n with
  | laur => exact fun _ h => h.1
  | glob =>
    exact fun _ h => ⟨h.1, fun i hi => (h.2 i hi).mono (le_reach fun p _ => log_two_le p)⟩
  | disc => exact fun _ h => ⟨h.1, fun i hi => (h.2 i hi).mono (log_two_le _)⟩

end Node

/-- Paint is relevant for the star. -/
def Good (a : Spokes) (x : Paint) :=
  ∀ i, a.Leaf i → a.wind i (x i * (x a.root)⁻¹) ≠ 0

variable {a b : Spokes} {x : Paint}

lemma Good.of_mask {z : Stars.Box ℝ G} (h : z ∈ a.mask) : Good a z.g := by
  intro i hi e
  have k := h.2 i hi
  rw [e, Window.zero_apply] at k
  exact (add_pos (h.1 i hi.1) (mul_pos (Real.exp_pos _) (h.1 _ a.root_mem))).not_gt k

open Filter Topology in
lemma Good.mask (h : Good a x) : ∃ z ∈ a.mask, z.g = x := by
  let w i := a.wind i (x i * (x a.root)⁻¹)
  have this (i) : ∃ t, (a.Leaf i → 0 < w i t) ∧ (i = a.root → t = 0) := by
    by_cases hi : a.Leaf i
    · have : ∃ t, 0 < w i t := by
        by_contra! hn
        exact h i hi (le_antisymm hn (Window.zero_le _))
      obtain ⟨t, ht⟩ := this
      exact ⟨t, fun _ => ht, fun e => (hi.2 e).elim⟩
    · exact ⟨0, fun hi' => (hi hi').elim, fun _ => rfl⟩
  choose t ht ht0 using this
  have e := ht0 _ rfl
  have : ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ i : a.face,
      a.Leaf i → c + Real.exp (t a.root - t i) * c < w i (t i - t a.root) := by
    rw [eventually_all]
    intro i
    by_cases hi : a.Leaf i
    · have : 0 + Real.exp (t a.root - t i) * 0 < w i (t i - t a.root) := by
        simpa [e] using ht i hi
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((continuous_id'.add (continuous_const.mul continuous_id')).continuousAt
          (gt_mem_nhds this))] with c hc
      exact fun _ => hc
    · exact Eventually.of_forall fun _ hi' => (hi hi').elim
  obtain ⟨c, hc, hc0⟩ := (this.and self_mem_nhdsWithin).exists
  exact ⟨⟨t,fun _ => c,x⟩, ⟨fun _ _ => hc0, fun i hi => hc ⟨i,hi.1⟩ hi⟩, rfl⟩

lemma Good.of_le (h : Good b x) (e : a ≤ b) : Good a x := by
  obtain ⟨z,hz,rfl⟩ := h.mask
  exact .of_mask (e.2 hz)

open Filter Topology in
lemma label_good {n : Node} {live} (h : n.Ok live a) : n.Label a.face (Good a) := by
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    let g (i : ℝ) (x : Paint) := a.wind i (x i * (x a.root)⁻¹)
    have : ∀ᶠ y in 𝓝 x, ∀ i : a.face, g i y = g i x := by
      rw [eventually_all]
      exact fun i => ((h.hue i).relative i.property a.root_mem).lc.eventually_eq x
    filter_upwards [this] with y hy
    change (∀ i, _ → g i y ≠ 0) = (∀ i, _ → g i x ≠ 0)
    exact propext (forall₂_congr fun i hi => by rw [show g i y = g i x from hy ⟨i,hi.1⟩])
  · intro x y e
    unfold Good
    exact propext (forall₂_congr fun i hi => by rw [(h.hue i).eq_of (e.relative hi.1 a.root_mem)])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
