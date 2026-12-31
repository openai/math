module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Reel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Fare
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

set_option autoImplicit false

noncomputable section

/-! ## Chain: Successive layer entropy -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

open Set
open scoped ENNReal

structure Shrinks (E : Point) {X : Type} [MulAction E.M X] [Zero X] (A : Set X) : Prop where
  stable : E.Stable A
  ne : A.Nonempty
  tight : Tight E ({0} : Set X)
  lim : ∃ (ι : Type) (_ : Nonempty ι) (U : ι → Set X),
    Directed (· ⊇ ·) U ∧ (∀ i, Tight E (U i)) ∧ (∀ i, E.h A (U i) ≠ ⊤) ∧ ⋂ i, U i = {0}

variable {E : Point} {X Y : Type} [MulAction E.M X] [MulAction E.M Y] [Zero X]

theorem Shrinks.prod {A : Set X} {B : Set Y} (a : Shrinks E A) (b : E.Stable B)
    (x : Solid E X) (y : Solid E Y) (n : B.Nonempty)
    {T : Set (X × Y)} (c : E.Compact T) :
    let S := Prod.snd '' (T ∩ Prod.fst ⁻¹' {0})
    E.Compact S ∧ E.h A (Prod.fst '' T) + E.h B S ≤ E.h (A ×ˢ B) T := by
  obtain ⟨_, _, U, d, u, f, eq⟩ := a.lim
  dsimp only
  refine ⟨((x.prod y).compact c (a.tight.pre Point.equivar_fst)).image Point.equivar_snd, ?_⟩
  have D : Directed (· ⊇ ·) (fun i => T ∩ Prod.fst ⁻¹' U i) := fun i j => by
    obtain ⟨k, h, l⟩ := d i j
    exact ⟨k, inter_subset_inter Subset.rfl (preimage_mono h),
      inter_subset_inter Subset.rfl (preimage_mono l)⟩
  have C (i) := (x.prod y).compact c ((u i).pre Point.equivar_fst)
  rw [← eq, preimage_iInter, inter_iInter, (x.prod y).image_iInter y Point.equivar_snd D C,
    y.h_iInter (image_dir D _) (fun i => (C i).image Point.equivar_snd), ENNReal.add_iSup]
  exact iSup_le fun i => a.stable.h_chain b a.ne n T (f i)

variable {n : ℕ}

def cube {ι X : Type} (A : ι → Set X) : Set (ι → X) := {x | ∀ i, x i ∈ A i}

def layer {X : Type} [Zero X] (T : Set (Fin n → X)) (i : Fin n) : Set X :=
  (fun x => x i) '' {x | x ∈ T ∧ ∀ j, j < i → x j = 0}

theorem Shrinks.chain (x : Solid E X) {A : Fin n → Set X} (a : ∀ i, Shrinks E (A i))
    {T} (c : E.Compact T) :
    ∑ i, E.h (A i) (layer T i) ≤ E.h (cube A) T := by
  induction n with
  | zero => simp
  | succ n ih =>
    let f := fun (z : Fin (n+1) → X) => (z 0, fun i : Fin n => z i.succ)
    have e : E.Equivar f := fun _ _ => rfl
    let B (i : Fin n) := A i.succ
    have b : E.Stable (cube B) := fun m _ h i => (a i.succ).stable m (h i)
    have ne : (cube B).Nonempty := Classical.skolem.mp (fun i => (a i.succ).ne)
    obtain ⟨ct, l⟩ := (a 0).prod b x (Solid.pi fun _ => x) ne (c.image e)
    rw [Fin.sum_univ_succ]
    refine (add_le_add ?_ ((Finset.sum_le_sum ?_).trans
      (ih (fun i => a i.succ) ct))).trans (l.trans
      ((E.h_mono ?_ Subset.rfl).trans (e.h_image_le _ _)))
    · refine E.h_mono Subset.rfl ?_
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, ⟨hz, by simp⟩, rfl⟩
    · intro i _
      refine E.h_mono Subset.rfl ?_
      rintro _ ⟨_, ⟨⟨_, ⟨⟨z, hz, rfl⟩, h0⟩, rfl⟩, h⟩, rfl⟩
      refine ⟨z, ⟨hz, ?_⟩, rfl⟩
      intro j
      cases j using Fin.cases with
      | zero => exact fun _ => h0
      | succ j => exact fun p => h j (Fin.succ_lt_succ_iff.mp p)
    · rintro ⟨z, w⟩ ⟨hz, hw⟩
      exact ⟨Fin.cons z w, Fin.forall_fin_succ.mpr ⟨hz, hw⟩, rfl⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit

/-! ## Meter: Entropy slope -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

open Filter

/-- Width base at stage n is jump⁴; cooled target radius is jump⁻¹. -/
def jump (n : ℕ) : ℝ := 2 ^ n

theorem jump_pos (n) : 0 < jump n := pow_pos (by norm_num) _
theorem jump_ge (n) : 1 ≤ jump n := one_le_pow₀ (by norm_num)
theorem jump_lim : Tendsto jump atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

namespace Tin
variable {E : Point}

structure Body (T : Tin E) : Prop where
  solid : Solid E T.X
  compact {r} : 0 < r → E.Compact (T.B r)
  mono {r s} : 0 < r → r ≤ s → T.B r ⊆ T.B s

theorem Body.tight {T : Tin E} (b : T.Body) {r} (p : 0 < r) : Tight E (T.B r) :=
  b.solid.tight (b.compact p)

def bill (T : Tin E) (r : ℝ) : ℝ :=
  (E.h (T.B (2*r)) (T.B 1)).toReal

def Gain (T : Tin E) (δ : ℝ) (n : ℕ) (r : ℝ) : Prop :=
  0 < r ∧ ENNReal.ofReal (T.bill r + δ * n) ≤ E.h (T.B r) (T.B (jump n)⁻¹)

structure Meter (T : Tin E) : Prop extends T.Body where
  zero {r} : 0 < r → 0 ∈ T.B r
  add {r x y} : 0 < r → x ∈ T.B r → y ∈ T.B r → x + y ∈ T.B (2*r)
  pad (s) : E.Compact s → ∀ᶠ r in atTop, E.h s (T.B r) ≤ .ofReal 1
  shrinks {r} : 0 < r → Shrinks E (T.B r)
  finite {r} : 0 < r → E.h (T.B r) (T.B 1) ≠ ⊤
  slope : Nontrivial T.X → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∃ᶠ r in atTop, T.Gain δ n r

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Tin

/-! ## Pad: Triangular padding -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

open Filter Set

namespace Tin
variable {E : Point} {T : Tin E} {W : ℕ}

abbrev Coordinates (T : Tin E) (W : ℕ) := Fin W → (Fin W → T.X) →ₗ[E.R] T.X

def Upper (c : Coordinates T W) : Prop :=
  ∀ j x, (∀ i, j < i → x i = 0) → c j x = x j

private theorem recursive {α : Type} (P : ∀ j : Fin W, (∀ k, j < k → α) → α → Prop)
    (h : ∀ j r, ∃ a, P j r a) :
    ∃ r : Fin W → α, ∀ j, P j (fun k _ => r k) (r j) := by
  choose f s using h
  refine ⟨wellFounded_gt.fix f, fun j => ?_⟩
  rw [WellFounded.fix_eq _ f j]
  exact s ..

private theorem next (a : T.Meter) {c : Coordinates T W} (u : Upper c)
    (j : Fin W) (r : ∀ i, j < i → ℝ) (p : ∀ i h, 0 < r i h) :
    ∀ᶠ t in atTop,
      Fare E {x | x j ∈ T.B t ∧ ∀ i h, x i ∈ T.B (r i h)}
        ((c j) ⁻¹' T.B 1) (1 + T.bill t) := by
  let v (i) := if h : j < i then r i h else 1
  have hp (i) : 0 < v i := by unfold v; split_ifs; exact p ..; exact zero_lt_one
  let s := c j '' cube (fun i => T.B (v i))
  have K : E.Compact s :=
    (Solid.compact_pi (fun _ => a.solid) (fun i => a.compact (hp i))).image (E.equivar_linearMap _)
  filter_upwards [eventually_gt_atTop 0, a.pad _ K] with t pt h
  have first := (Fare.mk zero_le_one (a.tight pt) h).pull (c j - LinearMap.proj j)
  have end_ : Fare E (T.B (2*t)) (T.B 1) (T.bill t) :=
    .mk ENNReal.toReal_nonneg (a.tight zero_lt_one)
      (ENNReal.ofReal_toReal (a.finite (by positivity))).ge
  refine (first.onSet ?_).step ((end_.pull (c j)).onSet ?_)
  · rintro x ⟨_, hx⟩
    let y (i) := if j < i then x i else 0
    refine ⟨y, fun i => ?_, ?_⟩
    · by_cases h : j < i
      · simpa [y, v, h] using hx i h
      · simpa [y, h] using a.zero (hp i)
    · change c j y = c j x - x j
      have e := u j (x - y) (fun i h => by simp [y, h])
      rw [map_sub, Pi.sub_apply, show y j = 0 by simp [y], sub_zero] at e
      rw [← e, sub_sub_cancel]
  · rintro x ⟨⟨hx, _⟩, k⟩
    change c j x - x j ∈ T.B t at k
    simpa using a.add pt k hx

theorem Meter.beginning (a : T.Meter) {c : Coordinates T W} (u : Upper c)
    {δ : ℝ} {n} (g : ∃ᶠ t in atTop, T.Gain δ n t) :
    ∃ r : Fin W → ℝ, (∀ i, T.Gain δ n (r i)) ∧
      Fare E (cube (fun i => T.B (r i))) {x | ∀ i, c i x ∈ T.B 1}
        (∑ i, (1 + T.bill (r i))) := by
  let P (j : Fin W) (r : ∀ i, j < i → {t // T.Gain δ n t}) (t : {t // T.Gain δ n t}) :=
    Fare E {x | x j ∈ T.B t ∧ ∀ i h, x i ∈ T.B (r i h)}
      ((c j) ⁻¹' T.B 1) (1 + T.bill t)
  have h (j r) : ∃ t, P j r t := by
    obtain ⟨_, q, f⟩ := (g.and_eventually
      (next a u j (fun i h => r i h) (fun i h => (r i h).2.1))).exists
    exact ⟨⟨_, q⟩, f⟩
  obtain ⟨r, p⟩ := recursive _ h
  exact ⟨fun i => (r i).1, fun i => (r i).2,
    Fare.finite fun j => (p j).onSet (fun _ h => ⟨h j, fun i _ => h i⟩)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Tin

/-! ## Shrink: Volume criterion -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

open Filter Set

def trail {X : Type} [Zero X] {W : ℕ} (s : Set (Fin W → X)) (j : Fin W) :=
  {x | x ∈ s ∧ ∀ i, i < j → x i = 0}

namespace Tin.Meter
variable {E : Point} {T : Tin E} {W : ℕ}

private theorem via {n : ℕ} {U S : Set (Fin W → T.X)} (s : E.Stable S)
    (u : S ⊆ U) (j : Fin W) {l : ℝ}
    (f : Fare E (trail U j) {x | x j ∈ T.B (jump n)⁻¹} l) :
    E.h (layer S j) (T.B (jump n)⁻¹) ≤ .ofReal l := by
  rw [layer, ← Point.Equivar.h_preimage (fun _ _ => rfl)]
  refine (f.onSet (show trail S j ⊆ trail U j from fun _ h => ⟨u h.1, h.2⟩)).bound ?_
  exact fun m _ h => ⟨s m h.1, fun i p => by rw [Pi.smul_apply, h.2 i p, smul_zero]⟩

theorem obstruction (a : T.Meter) (w : 0 < W)
    {c : Coordinates T W} (u : Upper c)
    {δ : ℝ} (d : 0 < δ) {n} (g : ∃ᶠ t in atTop, T.Gain δ n t)
    {U : Set (Fin W → T.X)} {C b : ℝ}
    (fus : Fare E {x | ∀ j, c j x ∈ T.B 1} U (C * W))
    (split : ∀ j, Fare E (trail U j) {x | x j ∈ T.B (jump n)⁻¹} b) :
    δ * n ≤ 1 + C + b := by
  obtain ⟨r, p, f⟩ := a.beginning u g
  obtain ⟨S, k, sub, h⟩ := (f.trans fus).supply (Solid.pi fun _ => a.solid)
    (Solid.compact_pi (fun _ => a.solid) (fun i => a.compact (p i).1))
  have one (j) := (p j).2.trans
    (((a.shrinks (p j).1).stable.h_triangle (layer S j) _).trans
      (add_le_add le_rfl (via k.stable sub j (split j))))
  have all := Finset.sum_le_sum (s := Finset.univ) (fun j _ => one j)
  rw [Finset.sum_add_distrib] at all
  have lo :=
    (all.trans (add_le_add
      ((Shrinks.chain a.solid (fun i => a.shrinks (p i).1) k).trans h) le_rfl))
  have ps : 0 ≤ ∑ _ : Fin W, b := Finset.sum_nonneg fun i _ => (split i).1
  have pf := (f.trans fus).1
  rw [← ENNReal.ofReal_sum_of_nonneg, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => (split i).1),
    ← ENNReal.ofReal_add pf ps, ENNReal.ofReal_le_ofReal_iff (add_nonneg pf ps)] at lo
  · simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at lo
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < W by positivity)
    linarith only [lo]
  · exact fun _ _ => add_nonneg ENNReal.toReal_nonneg (by positivity)

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Tin.Meter
