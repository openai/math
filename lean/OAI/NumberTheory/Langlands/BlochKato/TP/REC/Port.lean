module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op
public import Mathlib.Order.Filter.AtTopBot.Basic
import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Square
import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Diagram

/-!
# Ports as inverse limits across pole budgets

At a rectangular vertex or an unmarked edge/tree slot, Twist cost d(n)
morally pays down on a root along stamps at S to depth Nⁿ (N the
adiabatic scale). The port takes H¹ of this slot coherently across n.
This file defines it more generally along any decreasing sequence of
costs. Proves gluing with abstract vanishing hypotheses, and joint
detection by subdivision operators.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Studio DC Filter

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]

abbrev file (F : Fabric R D) (J : Type) (K : Set D) (d : ℕ → D) :=
  ∀ n, J → (F.slot K (d n)).H 1

variable {F : Fabric R D} {J : Type} {K L : Set D} {d e : ℕ → D}

def Keeps (u : file F J K d) : Prop :=
  ∀ ⦃n m⦄ (h : d n ≤ d m) j, (F.up K h).H 1 (u n j) = u m j

/-- The port (inverse limit). -/
def port (F : Fabric R D) (J : Type) (K : Set D) (d : ℕ → D) :
    Submodule R (file F J K d) where
  carrier := {u | Keeps u}
  add_mem' hx hy _ _ h j := (map_add _ _ _).trans (congrArg₂ _ (hx h j) (hy h j))
  zero_mem' _ _ _ _ := map_zero _
  smul_mem' _ _ hx _ _ h j := (map_smul _ _ _).trans (congrArg _ (hx h j))

abbrev Port (F : Fabric R D) (J : Type) (K : Set D) (d : ℕ → D) :=
  ↥(port F J K d)

lemma Port.eq_tail (anti : Antitone d) {u v : Port F J K d}
    (h : ∀ᶠ n in atTop, ∀ j, u.val n j = v.val n j) : u = v := by
  apply Subtype.ext
  funext m j
  obtain ⟨n, hn, hn'⟩ := (h.and (eventually_ge_atTop m)).exists
  rw [← u.property (anti hn') j, ← v.property (anti hn') j, hn]

lemma cov_up (h : F.Covers K L) {a b : D} (k : a ≤ b) (x) :
    (h.map b).H 1 ((F.up K k).H 1 x) =
      (F.up L k).H 1 ((h.map a).H 1 x) :=
  square_H (h.map_up k) 1 x

/-- Restriction to a further cut on ports. -/
def restrict (h : F.Covers K L) : Port F J K d →ₗ[R] Port F J L d where
  toFun u := ⟨fun n j => (h.map _).H 1 (u.val n j), fun _ _ k j =>
    (cov_up h k _).symm.trans (congrArg _ (u.property k j))⟩
  map_add' x y := Subtype.ext (funext fun n => funext fun j =>
    map_add ((h.map _).H 1) (x.val n j) (y.val n j))
  map_smul' r x := Subtype.ext (funext fun n => funext fun j =>
    map_smul ((h.map _).H 1) r (x.val n j))

lemma restrict_val (h : F.Covers K L) (u : Port F J K d) (n j) :
    (restrict h u).val n j = (h.map _).H 1 (u.val n j) := rfl

abbrev inc (F : Fabric R D) (L : Set D) : Port F J ∅ d →ₗ[R] Port F J L d :=
  restrict (F.covers_subset (Set.empty_subset L))

lemma restrict_inj (h : F.Covers K L) (anti : Antitone d)
    (inj : ∀ᶠ n in atTop, Function.Injective ((h.map (d n)).H 1)) :
    Function.Injective (restrict h : Port F J K d →ₗ[R] _) := by
  intro u v huv
  apply Port.eq_tail anti
  filter_upwards [inj] with n hn j
  apply hn
  rw [← restrict_val, huv, restrict_val]

lemma up_comp {a b c : D} (p : a ≤ b) (q : b ≤ c) (x) :
    (F.up K q).H 1 ((F.up K p).H 1 x) = (F.up K (p.trans q)).H 1 x := by
  rw [← LinearMap.comp_apply, ← Hom.comp_H]
  congr 2
  ext
  exact F.up_up K p q _

/-- Construct port as eventual unique solution. -/
lemma mk_port (anti : Antitone d) (P : ∀ n, (J → (F.slot K (d n)).H 1) → Prop)
    (unique : ∀ᶠ n in atTop, ∃! x, P n x)
    (down : ∀ n m h x, P n x → P m (fun j => (F.up K h).H 1 (x j))) :
    ∃ x : Port F J K d, ∀ n, P n (x.val n) := by
  obtain ⟨l, hl⟩ := eventually_atTop.mp unique
  let top (n : ℕ) := max n l
  have up (n) : d (top n) ≤ d n := anti (le_max_left ..)
  have uq (n) : ∃! x, P (top n) x := hl _ (le_max_right ..)
  choose x hx using fun n => (uq n).exists
  let u : file F J K d := fun n j => (F.up K (up n)).H 1 (x n j)
  have calc' (n m) (nm : n ≤ m) (j) :
      (F.up K (anti (nm.trans (le_max_left m l)))).H 1 (x m j) = u n j := by
    have p : d (top m) ≤ d (top n) := anti (max_le_max_right l nm)
    have eq := (uq n).unique (down _ _ p _ (hx m)) (hx n)
    unfold u
    rw [← eq, up_comp]
  refine ⟨⟨u, ?_⟩, fun n => down _ _ (up n) _ (hx n)⟩
  intro n m h j
  rw [← calc' n _ (le_max_left n m), up_comp]
  exact calc' m _ (le_max_right n m) j

omit [IsOrderedAddMonoid D] in
lemma extendsPair (F : Fabric R D) (a b : D) {c : D} (h : c=a ∨ c=b) :
    F.Covers {c} {a,b} :=
  F.covers_subset (Set.singleton_subset_iff.mpr h)

lemma inc_injective (anti : Antitone d) {a : D} (ha : 0 ≤ a)
    (vanish : ∀ᶠ n in atTop, (F.slot ∅ (d n - a)).Van 1) :
    Function.Injective (inc F {a} : Port F J ∅ d →ₗ[R] _) :=
  restrict_inj _ anti (vanish.mono fun _ => slot_inj ha _ 1)

/-- Glue compatible ports on `{a}` and `{b}` under cold vanishing hypotheses. -/
lemma glue (anti : Antitone d) {a b : D} (hb : 0 ≤ b) (ha : F.Monic {b} a)
    (cold : ∀ᶠ n in atTop, (F.slot ∅ (d n - a)).Van 1)
    (colder : ∀ᶠ n in atTop, (F.slot ∅ (d n - a - b)).Van 2)
    {x : Port F J {a} d} {y : Port F J {b} d}
    (h : restrict (extendsPair F a b (.inl rfl)) x =
      restrict (extendsPair F a b (.inr rfl)) y) :
    ∃ z, inc F {a} z = x ∧ inc F {b} z = y := by
  let l := F.covers_subset (Set.empty_subset {a})
  let r := F.covers_subset (Set.empty_subset {b})
  let P := fun n (z : J → (F.slot ∅ (d n)).H 1) => ∀ j : J,
    (l.map (d n)).H 1 (z j) = x.val n j ∧ (r.map (d n)).H 1 (z j) = y.val n j
  have uq : ∀ᶠ n in atTop, ∃! z, P n z := by
    filter_upwards [cold, colder] with n ha1 hab
    have ok (j) :
        ∃ z, (l.map (d n)).H 1 z = x.val n j ∧ (r.map (d n)).H 1 z = y.val n j := by
      have gap := congrArg (fun u => u.val n j) h
      rw [restrict_val, restrict_val] at gap
      exact slot_glue hb ha (d n) 1 hab (za := x.val n j) (zb := y.val n j) gap
    choose z hz using ok
    refine ⟨z,hz,fun t ht => funext fun j => ?_⟩
    exact slot_inj ha.nonneg _ _ ha1 ((ht j).1.trans (hz j).1.symm)
  have down (n m) (p : d n ≤ d m) (z) (hz : P n z) :
      P m (fun j => (F.up ∅ p).H 1 (z j)) := by
    intro j
    rw [cov_up, cov_up, (hz j).1, (hz j).2]
    exact ⟨x.property p j, y.property p j⟩
  obtain ⟨z,hz⟩ := mk_port anti P uq down
  exact ⟨z,
    Subtype.ext (funext fun n => funext fun j => (hz n j).1),
    Subtype.ext (funext fun n => funext fun j => (hz n j).2)⟩

/-! ### Subdivision via splitting operators -/

private lemma kills_H {X Y Z : DC R} {f : X ⟶d Y} {g : X ⟶d Z}
    (surj : Function.Surjective f.f) (kill : ∀ x, f.f x = 0 → g.f x = 0)
    {i} {x : X.H i} (hx : f.H i x = 0) : g.H i x = 0 := by
  obtain ⟨x,hp,hd,rfl⟩ := X.exists_cls x
  rw [f.H_cls _ hd, Y.cls_eq_zero (f.homog hp) (f.cycle hd)] at hx
  rw [g.H_cls _ hd, Z.cls_eq_zero (g.homog hp) (g.cycle hd)]
  obtain ⟨y,hy⟩ := hx
  obtain ⟨z,rfl⟩ := surj y
  refine ⟨g.f z, ?_⟩
  rw [g.d_f, ← sub_eq_zero, ← map_sub]
  exact kill _ (by rw [map_sub, ← f.d_f, hy, sub_self])

variable {a b r : D}

/-- Kernel of the map to a single cut is in the image after twisting. -/
lemma from_up (ha : 0 ≤ a) (cov : F.Covers K {a}) {e : D} {x : F.slot K e}
    (hx : (cov.map e).f x = 0) :
    ∃ y, (F.up K (sub_le_self e ha)).f y = x := by
  obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
  rw [cov.map_rf, F.rf_zero, F.den_singleton ha] at hx
  exact ⟨(F.rf K _).f ⟨x.val,hx⟩, F.up_rf _ _ _⟩

lemma restrict_kills
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ca : F.Covers K {a}) (cb : F.Covers K {b}) (hg : F.Guard K (a+b))
    (f : F.Op F K r) (hf : f.restrict cb = 0)
    {i} {d e : D} (pay : d+r ≤ e)
    {x : (F.slot K d).H i} (hx : (ca.map d).H i x = 0) :
    (f.map pay).H i x = 0 := by
  refine kills_H (ca.surj d) (fun z hz => ?_) hx
  obtain ⟨y,rfl⟩ := from_up ha ca hz
  have cheap : d-a+r ≤ e-a := by
    rw [sub_add_eq_add_sub]
    exact sub_le_sub_right pay _
  have gone : (cb.map _).f ((f.map cheap).f y) = 0 := by
    rw [← f.restrict_map_apply cb cb, hf]
    simp
  obtain ⟨t,ht⟩ := from_up hb cb gone
  rw [f.pre_apply, ← f.post_apply cheap (sub_le_self e ha), ← ht, F.up_up]
  exact hg.zero _ (by rw [sub_sub, sub_add_cancel]) t

/-- Joint detection on a port across two subcuts covering the original,
using an operator that separates the differences. No need to glue here. -/
lemma detect
    {a' b' : D} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a') (hb' : 0 ≤ b')
    (ca : F.Covers K {a}) (cb : F.Covers K {b})
    (ca' : F.Covers K {a'}) (cb' : F.Covers K {b'})
    (ga : F.Guard K (a+b')) (gb : F.Guard K (b+a'))
    (hr : 0 ≤ r) (f : F.Op F K r)
    (fa : f.restrict ca' = (Fabric.Op.id F _).pay hr)
    (fb : f.restrict cb' = 0)
    (depth : ∀ m, ∃ n, d n + r ≤ d m)
    {x : Port F J K d} (xa : restrict ca x = 0) (xb : restrict cb x = 0) :
    x = 0 := by
  let g := (Fabric.Op.id F _).pay hr - f
  have fg : f + g = (Fabric.Op.id F _).pay hr := add_sub_cancel ..
  have g0 : g.restrict ca' = 0 := by
    have sum := congrArg (fun u => u.restrict ca') fg
    rw [Fabric.Op.restrict_add, Fabric.Op.restrict_pay, Fabric.Op.restrict_id, fa] at sum
    exact add_left_cancel (sum.trans (add_zero _).symm)
  refine Subtype.ext (funext fun m => funext fun j => ?_)
  change x.val m j = 0
  obtain ⟨n,hn⟩ := depth m
  have ha0 := congrArg (fun u => u.val n j) xa
  have hb0 := congrArg (fun u => u.val n j) xb
  rw [restrict_val] at ha0 hb0
  have sum : ((f+g).map hn).H 1 (x.val n j) = 0 := by
    rw [Fabric.Op.add_map, Hom.add_H, LinearMap.add_apply,
      restrict_kills ha hb' ca cb' ga f fb hn ha0,
      restrict_kills hb ha' cb ca' gb g g0 hn hb0, add_zero]
  rw [fg, Fabric.Op.pay_map, Fabric.Op.id_map] at sum
  rwa [x.property _ j] at sum

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
