module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Inventory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Geography
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Pin

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Puffs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Finite


noncomputable section


namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Spec.Bandwise

open _root_.CategoryTheory CategoryTheory Preadditive Real

private def D := (log 4 + 1) / log 2 + 1

private lemma one_D : 1 ≤ D :=
  le_add_of_nonneg_left
    (div_nonneg (add_nonneg (log_nonneg (by norm_num)) zero_le_one) (log_nonneg (by norm_num)))

/-- Fee coefficient depending on height alone. -/
def fee (H : ℕ) : ℝ := (D * (H + 1)) * 32

lemma one_fee (H : ℕ) : 1 ≤ fee H :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le one_D (le_add_of_nonneg_left (by positivity))) (by norm_num)

section
variable (H : ℕ) (p : Nat.Primes) {q r s : ℝ} (hs : 0 ≤ s)
include hs

private lemma step (h : q ≤ r) (close : r ≤ q + 1) :
    (↑(repay p q r s * H) : ℝ) ≤ fee H * ((s / exp q) / 2 + 1) := by
  have d : (dilate p q r : ℝ) ≤ D := by
    have m := dilate_bound p q r
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at m
    apply m.trans
    unfold D

    have : 0 ≤ log 2 := log_nonneg (by norm_num)
    gcongr
    linarith
  have t := slices_bound q r s hs
  rw [min_eq_left h] at t
  have t' : (slices q r s : ℝ) ≤ 16 * (s / exp q) + 32 := by linarith
  have d0 : 0 ≤ D := zero_le_one.trans one_D
  calc
    _ = (dilate p q r : ℝ) * slices q r s * H := by simp only [repay, Nat.cast_mul]
    _ ≤ D * (16 * (s / exp q) + 32) * (H + 1 : ℝ) := by
      gcongr
      exact le_add_of_nonneg_right zero_le_one
    _ = _ := by unfold fee; ring

private lemma step_close (h : q ≤ r) (close : r ≤ q + 1) :
    (↑(repay p q r s * H) : ℝ) ≤ fee H * (s / exp q + (r - q) + 1) :=
  (step H p hs h close).trans (mul_le_mul_of_nonneg_left
    (by linarith [div_nonneg hs (exp_pos q).le]) (zero_le_one.trans (one_fee H)))

private lemma step_then :
    (↑(repay p q (q+1) s * H) : ℝ) + fee H * (s / exp (q+1) + (r - (q+1)) + 1) ≤
      fee H * (s / exp q + (r - q) + 1) := by
  have : s / exp (q+1) ≤ s / exp q / 2 := by
    rw [exp_add, div_div]
    exact div_le_div_of_nonneg_left hs (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (1:ℝ)]) (exp_pos q).le)

  apply (add_le_add (step H p hs (by linarith : q ≤ q+1) le_rfl) le_rfl).trans
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [this]) (zero_le_one.trans (one_fee H))

end

universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
section
variable {X Y Z : C}

def Paid (p : Nat.Primes) (e : ℕ) (f : X ⟶ Y) :=
  ∃ g, f ≫ g = p.val ^ e • 𝟙 _ ∧ g ≫ f = p.val ^ e • 𝟙 _

lemma Paid.comp {p : Nat.Primes} {e d : ℕ} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Paid p e f) (hg : Paid p d g) :
    Paid p (e+d) (f ≫ g) := by
  obtain ⟨f',a,b⟩ := hf
  obtain ⟨g',c,k⟩ := hg
  refine ⟨g' ≫ f', ?_, ?_⟩
  · rw [Category.assoc, ← Category.assoc g, c, nsmul_comp, Category.id_comp,
      comp_nsmul, a, pow_add, mul_comm, mul_smul]
  · rw [Category.assoc, ← Category.assoc f', b, nsmul_comp, Category.id_comp,
      comp_nsmul, k, pow_add, mul_smul]

end

variable {V : Type} [Nontrivial V] (X : Tide V C) (w : V) (p : Nat.Primes)
    (H : ℕ) {k l : ℝ}

def Steps : Prop :=
  ∀ ⦃q r : ℝ⦄ (h : q ≤ r) (k l : ℝ), Paid p (repay p q r (max (l-k) 0) * H) (X.alphaBand h w k l)

lemma chain {X : Tide V C} {w : V} {p : Nat.Primes} {H : ℕ} (steps : Steps X w p H)
    (kl : k ≤ l) {q r : ℝ} (h : q ≤ r) :
    ∃ e : ℕ, (e : ℝ) ≤ fee H * ((l-k) / exp q + (r-q) + 1) ∧ Paid p e (X.alphaBand h w k l) := by
  have m := sub_nonneg.mpr kl
  have go {a b} (h : a ≤ b) : Paid p (repay p a b (l-k) * H) (X.alphaBand h w k l) := by
    simpa only [max_eq_left m] using steps h k l
  obtain ⟨n, span⟩ : ∃ n : ℕ, r-q ≤ (n:ℝ)+1 :=
    ⟨⌈r-q⌉₊,(Nat.le_ceil (r-q)).trans (by linarith)⟩
  induction n generalizing q with
  | zero =>
    rw [Nat.cast_zero] at span
    exact ⟨_,step_close H p m h (by linarith),go h⟩
  | succ n ih =>
    rcases le_total r (q+1) with s | s
    · exact ⟨_,step_close H p m h s,go h⟩
    · rw [Nat.cast_succ] at span
      obtain ⟨d,bd,y⟩ := ih s (by linarith)
      refine ⟨repay p q (q+1) (l-k) * H + d, ?_, ?_⟩
      · rw [Nat.cast_add]
        exact (add_le_add le_rfl bd).trans (step_then H p m)
      · rw [← X.alphaBand_alphaBand (show q ≤ q+1 by linarith) s]
        exact (go _).comp y

end BSD.P4.Spec.Bandwise

/-!
## Finite matrix on a depth band

In integer Laurent coordinates (`Coords`), basis slot per depth.
Express any map restricted to band by a matrix. Sits inside
the full Laurent matrix for a rise since transitions triangular.
A band-level scaled inverse therefore gives entrywise scaled inverse on
the finite set of slots.
-/

namespace BSD.P4.Spec.Bandwise

open _root_.CategoryTheory CategoryTheory Preadditive Depth DSeq Wide

universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
  {X Y : Band C} (c : X.Coords) (d : Y.Coords) {k l : ℤ}

private lemma proj_incl {i : ℤ} (hi : i ∈ Set.Ico k l) (i' : ℤ) :
    c.proj k l () i ≫ c.incl k l i' () = Mat.id X.LA i' i := by
  rw [← comp_core_apply, c.proj_incl, mask_apply _ _ _ hi]

private lemma incl_proj {s : Finset ℤ} (hs : ∀ i, i ∈ s ↔ i ∈ Set.Ico k l) :
    ∑ i ∈ s, c.incl k l i () ≫ c.proj k l () i = 𝟙 _ := by
  have h := (c.incl k l).hasSum (c.proj k l) () ()
  rw [c.incl_proj] at h
  change HasSum _ (Mat.id (core (X.B k l)) () ()) at h
  rw [Mat.id_self] at h
  refine HasSum.unique (hasSum_sum_of_ne_finset_zero ?_) h
  intro i hi
  have : c.proj k l () i = 0 := by
    by_contra e
    exact hi ((hs i).mpr (c.proj_mid e))
  rw [this, Limits.comp_zero]

def cell (k l : ℤ) (f : X.B k l ⟶ Y.B k l) (j i : ℤ) : X.LA.obj i ⟶ Y.LA.obj j :=
  c.proj k l () i ≫ f ≫ d.incl k l j ()

lemma laurent_mem (f : X ⟶ Y) (h : f.Fits 1) {i j : ℤ}
    (hi : i ∈ Set.Ico k l) (hj : j ∈ Set.Ico k l) :
    f.laurent c d j i = cell c d k l (f.app (h.refl _) (h.refl _)) j i :=
  f.laurent_apply c d _ _ hi.1 hj.2

lemma mul_cells {f : X.B k l ⟶ Y.B k l} {g : Y.B k l ⟶ X.B k l} {n : ℕ}
    (e : f ≫ g = n • 𝟙 _) {s : Finset ℤ} (hs : ∀ j, j ∈ s ↔ j ∈ Set.Ico k l)
    {i : ℤ} (hi : i ∈ Set.Ico k l) (i' : ℤ) :
    ∑ j ∈ s, cell c d k l f j i ≫ cell d c k l g i' j = n • Mat.id X.LA i' i := by
  calc
    _ = (c.proj k l () i ≫ f) ≫ (𝟙 _) ≫ (g ≫ c.incl k l i' ()) := by
      rw [← incl_proj d hs, sum_comp, comp_sum]
      simp only [cell, Category.assoc]
    _ = _ := by
      rw [Category.id_comp, Category.assoc, ← Category.assoc f, e, nsmul_comp, comp_nsmul,
        Category.id_comp, proj_incl c hi]

end BSD.P4.Spec.Bandwise

/-!
## Archimedean band price

We need archimedean control of the actual inverse, not the lattice
map clearing denominators. Crosswind gives this estimate directly.
-/

namespace BSD.P4.Spec.Bandwise

open _root_.CategoryTheory CategoryTheory Shore _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol

variable (C : Context) (X : Shore C.R) (v : Place ℚ)

abbrev layer (q : ℝ) := (X.X q).band v
abbrev coords (q : ℝ) : (layer C X v q).Coords :=
  (X.frame q).coords.band v

variable {q r : ℝ}

abbrev air (h : q ≤ r) (k l : ℤ) :
    (realA C.R).obj ((layer C X v r).B k l) ⟶ (realA C.R).obj ((layer C X v q).B k l) :=
  Tide.Regular.back X.spindrift_regular h v k l

lemma air_eq (h : q ≤ r) (k l : ℤ) {N : ℕ} (hn : N ≠ 0)
    (g : (layer C X v r).B k l ⟶ (layer C X v q).B k l)
    (a : X.alphaBand h v k l ≫ g = N • 𝟙 _) :
    (N : ℝ)⁻¹ • (realA C.R).map g = air C X v h k l := by
  have : IsIso ((X.toTide.push (realA C.R)).alphaBand h v k l) :=
    X.spindrift_regular ..
  change _ = inv ((X.toTide.push (realA C.R)).alphaBand h v k l)
  apply IsIso.eq_inv_of_hom_inv_id
  rw [Linear.comp_smul, Tide.push_alphaBand, ← Functor.map_comp, a, Functor.map_nsmul,
    CategoryTheory.Functor.map_id, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn)]

abbrev price (h : q ≤ r) (k l i j : ℤ) :=
  (realA C.R).map ((coords C X v r).proj k l () j) ≫
  air C X v h k l ≫
  (realA C.R).map ((coords C X v q).incl k l i ())

lemma price_eq (h : q ≤ r) (k l i j : ℤ) {N : ℕ} (hn : N ≠ 0)
    (g : (layer C X v r).B k l ⟶ (layer C X v q).B k l)
    (a : X.alphaBand h v k l ≫ g = N • 𝟙 _) :
    (N : ℝ)⁻¹ • (realA C.R).map (cell (coords C X v r) (coords C X v q) k l g i j) =
      price C X v h k l i j := by
  unfold cell price
  rw [← air_eq C X v h k l hn g a, Linear.smul_comp, Linear.comp_smul, Functor.map_comp,
    Functor.map_comp]

variable {I : Type} {u : I → ℝ}

lemma coords_tame {q : I → ℝ} (hq : Poly u q) :
    Wide.Band.Coords.Tame C.R.W.tameA u (fun i => coords C X v (q i)) :=
  ((((X.tame.reindex (fun _ => ())).mono (.const ..)).frame hq).coords.band (.const ..))

lemma weight (b : X.Breezy) (hv : v ≠ Shore.arch)
    {q r : I → ℝ} {k l i j : I → ℤ} (h : q ≤ r)
    (hq : Poly u q) (hr : Poly u r) (mk : Moderate u (fun x => k x)) (ml : Moderate u (fun x => l x))
    (mi : Moderate u (fun x => i x)) (mj : Moderate u (fun x => j x)) :
    Weight u 0 (fun x => price C X v (h x) (k x) (l x) (i x) (j x)) := by
  have flex := b.crosswind (w := u) (q := q) (r := r) (fun _ => ()) (.const ..)
  have windy := flex hq hr h (w := fun _ => v) (.const ..) (fun _ => hv) mk ml
  have add := ((coords_tame C X v hr).proj mk ml).get (fun _ => ()) j (.const _ (0:ℤ)) mj
  have sub := ((coords_tame C X v hq).incl mk ml).get i (fun _ => ()) mi (.const _ (0:ℤ))
  exact (C.R.W.preservesArchA.map_all add).comp (windy.comp (C.R.W.preservesArchA.map_all sub))

structure Tag where
  q : ℝ
  r : ℝ
  h : q ≤ r
  k : ℤ
  l : ℤ
  i : ℤ
  j : ℤ
  hi : i ∈ Set.Ico k l
  hj : j ∈ Set.Ico k l

namespace Tag

def size (t : Tag) := |t.q| + |t.r| + ell t.k + ell t.l

lemma size_le (t : Tag) :
    0 ≤ t.size ∧ |t.q| ≤ t.size ∧ |t.r| ≤ t.size ∧
    |ell t.k| ≤ t.size ∧ |ell t.l| ≤ t.size := by
  rw [abs_of_nonneg (ell_nonneg _), abs_of_nonneg (ell_nonneg _)]
  unfold size
  constructor
  · exact add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (ell_nonneg _)) (ell_nonneg _)
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    linarith only [abs_nonneg t.q, abs_nonneg t.r, ell_nonneg t.k, ell_nonneg t.l]

lemma mkMod : Moderate size (fun t => t.k) :=
  (Poly.refl _).of_le' (fun t => t.size_le.2.2.2.1)

lemma mlMod : Moderate size (fun t => t.l) :=
  (Poly.refl _).of_le' (fun t => t.size_le.2.2.2.2)

lemma mod {f : Tag → ℤ} (h : ∀ t, f t ∈ Set.Ico t.k t.l) :
    Moderate size (fun t => f t) := by
  refine (mkMod.abs.max mlMod.abs).of_le' (fun t => ?_)
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left ..)).trans
    ((neg_abs_le _).trans (Int.cast_le.mpr (h t).1)),
    (Int.cast_le.mpr (h t).2.le).trans ((le_abs_self _).trans (le_max_right ..))⟩

lemma prices (b : X.Breezy) (hv : v ≠ Shore.arch) :
    ∃ n : ℕ, ∀ (t : Tag) (s : ℝ), 1 ≤ s →
      ocost (price C X v t.h t.k t.l t.i t.j) ((2 + (t.size + s))^n) ≤
        ENNReal.ofReal (Real.exp (-s)) := by
  have mq : Poly size Tag.q := (Poly.refl _).of_le' fun t => t.size_le.2.1
  have mr : Poly size Tag.r := (Poly.refl _).of_le' fun t => t.size_le.2.2.1
  obtain ⟨n,hn⟩ := (weigh_iff C).mpr (weight C X v b hv Tag.h mq mr mkMod mlMod (mod hi) (mod hj))
  refine ⟨n,fun t s hs => ?_⟩
  have e := hn t s hs
  rw [Pi.zero_apply, zero_add, abs_of_nonneg t.size_le.1] at e
  exact e

end Tag
end BSD.P4.Spec.Bandwise

/-!
## Pinning at Breezy Shores

Put the scaled inverses onto literal matrices, with estimate.
-/

namespace BSD.P4.Spec.Bandwise

open _root_.CategoryTheory CategoryTheory Shore Depth P3.Vol BSDSpec.Ports

variable (C : Context) (X : Shore C.R) (v : Place ℚ)

abbrev drum (q : ℝ) := Afloat.L C (X.sea q) v

lemma delta (q : ℝ) (i i' : ℤ) :
    (realA C.R).map (Mat.id (layer C X v q).LA i' i) = Overflow.delta (drum C X v q).slot i' i := by
  unfold Overflow.delta
  split_ifs with h
  · subst i'
    rw [Mat.id_self, CategoryTheory.Functor.map_id, eqToHom_refl]
    rfl
  · rw [Mat.id_ne (Ne.symm h), Functor.map_zero]

variable {q r : ℝ}

abbrev archCell (k l : ℤ) (f : (layer C X v q).B k l ⟶ (layer C X v r).B k l) (j i : ℤ) :
    ((drum C X v q).slot i).arch ⟶ ((drum C X v r).slot j).arch :=
  (realA C.R).map (cell (coords C X v q) (coords C X v r) k l f j i)

lemma mul (k l : ℤ)
    {f : (layer C X v q).B k l ⟶ (layer C X v r).B k l}
    {g : (layer C X v r).B k l ⟶ (layer C X v q).B k l}
    {N : ℕ} (e : f ≫ g = N • 𝟙 _)
    {s : Finset ℤ} (hs : ∀ j, j ∈ s ↔ j ∈ Set.Ico k l)
    {i : ℤ} (hi : i ∈ Set.Ico k l) (i' : ℤ) :
    ∑ j ∈ s, archCell C X v k l f j i ≫ archCell C X v k l g i' j =
      N • Overflow.delta (drum C X v q).slot i' i := by
  have H := congrArg (realA C.R).map (mul_cells (coords C X v q) (coords C X v r) e hs hi i')
  rw [Functor.map_sum, Functor.map_nsmul, delta] at H
  simp_rw [Functor.map_comp] at H
  exact H

variable (h : q ≤ r)
  (lift : (X.sea q).Lifts (X.sea r) (X.inc h))

abbrev go : Roll (drum C X v q) (drum C X v r) :=
  Afloat.lmove C _ _ _ lift v

lemma go_lt (i j : ℤ) (lt : j < i) : ((go C X v h lift).entry j i).arch = 0 := by
  exact (congrArg (realA C.R).map ((((X.fits h v).refl (i:ℝ)).laurent
    (coords C X v q) (coords C X v r)).eq_zero (le_refl i) lt)).trans ((realA C.R).map_zero ..)

lemma go_mem {k l i j : ℤ} (hi : i ∈ Set.Ico k l) (hj : j ∈ Set.Ico k l) :
    ((go C X v h lift).entry j i).arch =
      archCell C X v k l (X.alphaBand h v k l) j i :=
  congrArg (realA C.R).map (laurent_mem (coords C X v q) (coords C X v r) _ (X.fits h v) hi hj)

lemma boat (b : X.Breezy) (hv : v ≠ Shore.arch) (p : Nat.Primes) (H : ℕ)
    (steps : Steps X.toTide v p H) :
    ∃ n : ℕ, ∀ (q r : ℝ) (h : q ≤ r) lift, Pinning (go C X v h lift) p q r (fee H) n := by
  obtain ⟨n, prices⟩ := Tag.prices C X v b hv
  refine ⟨n, fun q r h lift => ⟨go_lt C X v h lift, fun k l kl A B ha hb => ?_⟩⟩
  change ∀ i, i ∈ A ↔ i ∈ Set.Ico k l at ha
  change ∀ j, j ∈ B ↔ j ∈ Set.Ico k l at hb
  obtain ⟨e, bound, g, a, d⟩ := chain steps (Int.cast_le.mpr kl) h
  refine ⟨e, bound, (fun i j => dust C
    (cell (coords C X v r) (coords C X v q) k l g i j)), ?_, ?_, ?_⟩
  · intro i hi i' _
    refine Eq.trans ?_ (mul C X v k l a hb ((ha i).mp hi) i')
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [go_mem C X v _ _ ((ha i).mp hi) ((hb j).mp hj)]
    rfl
  · intro j hj j' hj'
    refine Eq.trans ?_ (mul C X v k l d ha ((hb j).mp hj) j')
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [go_mem C X v _ _ ((ha i).mp hi) ((hb j').mp hj')]
    rfl
  · intro i hi j hj s hs
    change ocost ((↑(p.val ^ e) : ℝ)⁻¹ • (realA C.R).map _) _ ≤ _
    rw [price_eq C X v h k l i j (pow_ne_zero e p.property.ne_zero) g a]
    exact prices ⟨q, r, h, k, l, i, j, (ha i).mp hi, (hb j).mp hj⟩ s hs

end BSD.P4.Spec.Bandwise

/-! ## Our inventory -/

namespace BSD.P4.Spec

open BSDSpec.Ports Bandwise

variable (B : Basin) (S : Finset Nat.Primes)

private lemma steps (X : Primary) (a : Test) (p : Nat.Primes) :
    Steps (quay B X a).toTide (.finite p) p X.height := by
  intro q r h k l
  obtain ⟨g,c,d,_⟩ := Ribbon.primary_le_finite (B.rock_valid (sandbar B a)) h X p k l
  exact ⟨g,c,d⟩

public theorem bandwise :
    (inventory B S _ (scene_opens S)).Bandwise (scene S) := by
  intro X
  refine ⟨_, one_fee (Primary.height X.obj), fun a v p h => ?_⟩
  let x := quay B X.obj a
  have w : x.Breezy := B.breezy_buoy X.obj (sandbar B a)
  have r := (scene_range S v p).mp h
  have hv : v.val ≠ Shore.arch := by rw [r]; exact nofun
  have st : Steps x.toTide v.val p (Primary.height X.obj) := by rw [r]; exact steps ..
  obtain ⟨n,hn⟩ := boat B.toContext x v.val w hv p _ st
  exact ⟨n, fun q r h => hn q r h (convey_lifts B X.obj le_rfl (a.fits_self h))⟩

end BSD.P4.Spec

end OAI.NumberTheory.BirchSwinnertonDyer
