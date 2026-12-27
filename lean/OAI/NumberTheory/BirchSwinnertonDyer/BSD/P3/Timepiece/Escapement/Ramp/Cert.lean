module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Market

/-!
# Certificates on window systems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits Filter
open BSD.SharedCat

variable {C : Type*} [Category* C]

namespace WSys

/-- An assignment of a cut per window. -/
abbrev Ink (W : WSys C) := ∀ R, Subobject (W.obj R)

def swapInk (W : WSys C) (I : W.Ink) : W.swap.Ink := fun R => I R.swap

@[simp] lemma swapInk_swapInk (W : WSys C) (I : W.Ink) :
    W.swap.swapInk (W.swapInk I) = I := rfl

variable [Abelian C] [Length C]

/-- An ink of width `r`, with the basic colength formula on tall boxes. -/
structure Billed (W : WSys C) (d : ℝ) (I : W.Ink) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  push_le {R S : Quad} (h : S ≤ R) : (I R).push (W.arr h) ≤ I S
  pre {R S : Quad} (h : S.Pre R) : (I R).push (W.arr h.le) = I S
  tall {R : Quad} : R.Tall r → cost (I R) = d * R.x.w * r

/-- A consistent band lifting the bottom strip. No hypotheses on motion in `Y`. -/
structure Shelf (W : WSys C) (Y Z : Seg) (B : ∀ X, Subobject (W.obj ⟨X, Y⟩)) : Prop where
  pre : Z.Pre Y
  compl (X : Seg) : IsCompl (B X) (kernelSubobject (W.arr (Quad.preY X pre).le))
  push_le {X X' : Seg} (h : X' ≤ X) : (B X).push (W.arr (Quad.leX Y h)) ≤ B X'

section

variable {W : WSys C} {d r s : ℝ} {I J : W.Ink}

lemma Billed.cost_le (h : W.Billed d I r) (e : W.Exact d) (R : Quad) :
    cost (I R) ≤ d * R.x.w * r := by
  obtain ⟨Y, p, t⟩ := R.exists_tall r
  have q : R.Pre ⟨R.x, Y⟩ := Quad.preY _ p
  have := e.pre q
  rw [← h.pre q]
  exact (cost_push_le _ _).trans (h.tall t).le

lemma Billed.zero (h : W.Billed d I r) (e : W.Exact d) (hr : r = 0) (R : Quad) :
    I R = ⊤ := by
  have := h.cost_le e R
  rw [hr, mul_zero] at this
  exact cost_eq_zero.mp (this.antisymm (cost_nonneg _))

lemma Billed.dist_le (h : W.Billed d I r) (k : W.Billed d J s) (R : Quad)
    (sub : ∀ S : Quad, S.x = R.x → I S ≤ J S) :
    dist (I R) (J R) ≤ d * R.x.w * (r - s) := by
  obtain ⟨Y, p, t⟩ := R.exists_tall (max r s)
  have q : R.Pre ⟨R.x, Y⟩ := Quad.preY _ p
  rw [← h.pre q, ← k.pre q]
  refine (dist_push_le ..).trans ?_
  rw [dist_eq_cost_sub (sub ⟨R.x, Y⟩ rfl), h.tall, k.tall, mul_sub]
  · exact lt_of_le_of_lt (by gcongr; exact le_max_right _ _) t
  · exact lt_of_le_of_lt (by gcongr; exact le_max_left _ _) t

end

variable [Length.Complete C]

/-- Radial filtration, by strict corner tails. -/
def F (W : WSys C) (R : Quad) (t : ℝ) : Subobject (W.obj R) :=
  ⨆ S, ⨆ h : Quad.Suf S R, ⨆ _ : t < S.x.lo + S.y.lo, imageSubobject (W.arr h.le)

lemma F_le {W : WSys C} {R : Quad} {t : ℝ} {U : Subobject (W.obj R)}
    (h : ∀ S, ∀ k : Quad.Suf S R, t < S.x.lo + S.y.lo → imageSubobject (W.arr k.le) ≤ U) :
    W.F R t ≤ U := iSup_le fun S => iSup_le fun k => iSup_le (h S k)

lemma image_le_F (W : WSys C) {R S : Quad} {t : ℝ}
    (k : S.Suf R) (h : t < S.x.lo + S.y.lo) :
    imageSubobject (W.arr k.le) ≤ W.F R t :=
  le_iSup_of_le S (le_iSup_of_le k (le_iSup_of_le h le_rfl))

lemma F_anti (W : WSys C) (R : Quad) : Antitone (W.F R) :=
  fun _ _ h => F_le fun _ k h' => W.image_le_F k (h.trans_lt h')

lemma swap_F (W : WSys C) (R : Quad) (t : ℝ) : W.swap.F R t = W.F R.swap t := by
  refine le_antisymm (F_le fun S k h => ?_) (F_le fun S k h => ?_)
  · exact W.image_le_F k.swap (by rw [add_comm]; exact h)
  · exact W.swap.image_le_F k.swap (by rw [add_comm]; exact h)

/-- Bill together with radial colength. -/
structure Deep (W : WSys C) (d : ℝ) (I : W.Ink) (r : ℝ) : Prop extends W.Billed d I r where
  cost_radial {R : Quad} {Z : Seg} :
    R.Tall r → Z.Pre R.y → Z.w = r → ∀ t,
    cost (I R ⊔ W.F R t) = cost (W.F ⟨R.x, Z⟩ t)

structure Strong (W : WSys C) (d : ℝ) (I : W.Ink) (r : ℝ) : Prop extends W.Deep d I r where
  swapDeep : W.swap.Deep d (W.swapInk I) r

lemma Strong.swap {W : WSys C} {d r : ℝ} {I : W.Ink} (h : W.Strong d I r) :
    W.swap.Strong d (W.swapInk I) r :=
  ⟨h.swapDeep, h.toDeep⟩

/-- Gluing certificate. Width margin w, fee δ. -/
structure Knot (W : WSys C) (I J K : W.Ink) (w δ : ℝ) : Prop where
  left : K ≤ I
  right : K ≤ J
  nonneg : 0 ≤ δ
  beta {R : Quad} {t : ℝ} : R.Focus w δ t →
    W.F R (t + δ) ≤ (I R ⊓ W.F R t) ⊔ (J R ⊓ W.F R t)
  gamma {R : Quad} {t : ℝ} : R.Focus w δ t →
    (I R ⊔ W.F R (t + δ)) ⊓ (J R ⊔ W.F R (t + δ)) ≤ K R ⊔ W.F R t

lemma Knot.swap {W : WSys C} {w δ : ℝ} {I J K : W.Ink} (h : W.Knot I J K w δ) :
    W.swap.Knot (W.swapInk I) (W.swapInk J) (W.swapInk K) w δ where
  nonneg := h.nonneg
  left R := h.left R.swap
  right R := h.right R.swap
  beta c := by simp only [swap_F]; exact h.beta c.swap
  gamma c := by simp only [swap_F]; exact h.gamma c.swap

/-- Certificate to split between two branches. -/
structure Splice (W : WSys C) (d : ℝ) (I J K : W.Ink) (r s M E : ℝ) : Prop
    extends W.Knot I J K (r + s) ((M - 1) * (r + s)) where
  wide {R : Quad} : R.Wide (M * (r + s)) → cost (I R ⊔ J R) = d * E

lemma Splice.swap {W : WSys C} {d r s M E : ℝ} {I J K : W.Ink} (h : W.Splice d I J K r s M E) :
    W.swap.Splice d (W.swapInk I) (W.swapInk J) (W.swapInk K) r s M E where
  toKnot := h.toKnot.swap
  wide w := h.wide w.swap

section
open scoped Topology
variable {W : WSys C} {d r s M E : ℝ} {I J K : W.Ink}
variable {α : Type*} {l : Filter α} [l.NeBot] {i j k : α → W.Ink}

/-! ### Permanence under limits -/

omit [Length.Complete C] in
lemma Billed.of_tendsto (h : ∀ᶠ a in l, W.Billed d (i a) r)
    (ti : ∀ R, Tendsto (fun a => i a R) l (𝓝 (I R))) : W.Billed d I r where
  nonneg := h.exists.choose_spec.nonneg
  push_le k :=
    le_of_tendsto_of_tendsto ((continuous_push _).continuousAt.tendsto.comp (ti _)) (ti _)
      (h.mono fun _ w => w.push_le k)
  pre k :=
    tendsto_nhds_unique_of_eventuallyEq
      ((continuous_push _).continuousAt.tendsto.comp (ti _)) (ti _) (h.mono fun _ w => w.pre k)
  tall k :=
    tendsto_nhds_unique_of_eventuallyEq (continuous_cost.continuousAt.tendsto.comp (ti _))
      tendsto_const_nhds (h.mono fun _ w => w.tall k)

lemma Deep.of_tendsto (h : ∀ᶠ a in l, W.Deep d (i a) r)
    (ti : ∀ R, Tendsto (fun a => i a R) l (𝓝 (I R))) : W.Deep d I r where
  toBilled := .of_tendsto (h.mono fun _ w => w.toBilled) ti
  cost_radial t p w u := tendsto_nhds_unique_of_eventuallyEq
    (continuous_cost.continuousAt.tendsto.comp ((ti _).sup_nhds tendsto_const_nhds))
    tendsto_const_nhds (h.mono fun _ g => g.cost_radial t p w u)

lemma Strong.of_tendsto (h : ∀ᶠ a in l, W.Strong d (i a) r)
    (ti : ∀ R, Tendsto (fun a => i a R) l (𝓝 (I R))) : W.Strong d I r where
  toDeep := .of_tendsto (h.mono fun _ w => w.toDeep) ti
  swapDeep := .of_tendsto (i := fun a => W.swapInk (i a)) (h.mono fun _ w => w.swapDeep)
    (fun R => ti R.swap)

lemma Knot.of_tendsto {v δ : ℝ} (h : ∀ᶠ a in l, W.Knot (i a) (j a) (k a) v δ)
    (ti : ∀ R, Tendsto (fun a => i a R) l (𝓝 (I R)))
    (tj : ∀ R, Tendsto (fun a => j a R) l (𝓝 (J R)))
    (tk : ∀ R, Tendsto (fun a => k a R) l (𝓝 (K R))) :
    W.Knot I J K v δ where
  nonneg := h.exists.choose_spec.nonneg
  left R := le_of_tendsto_of_tendsto (tk R) (ti R) (h.mono fun _ w => w.left R)
  right R := le_of_tendsto_of_tendsto (tk R) (tj R) (h.mono fun _ w => w.right R)
  beta c := le_of_tendsto_of_tendsto tendsto_const_nhds
    (((ti _).inf_nhds tendsto_const_nhds).sup_nhds ((tj _).inf_nhds tendsto_const_nhds))
    (h.mono fun _ w => w.beta c)
  gamma c := le_of_tendsto_of_tendsto
    (((ti _).sup_nhds tendsto_const_nhds).inf_nhds ((tj _).sup_nhds tendsto_const_nhds))
    ((tk _).sup_nhds tendsto_const_nhds) (h.mono fun _ w => w.gamma c)

lemma Splice.of_tendsto {e : α → ℝ} (h : ∀ᶠ a in l, W.Splice d (i a) (j a) (k a) r s M (e a))
    (ti : ∀ R, Tendsto (fun a => i a R) l (𝓝 (I R)))
    (tj : ∀ R, Tendsto (fun a => j a R) l (𝓝 (J R)))
    (tk : ∀ R, Tendsto (fun a => k a R) l (𝓝 (K R))) (te : Tendsto e l (𝓝 E)) :
    W.Splice d I J K r s M E where
  toKnot := Knot.of_tendsto (h.mono fun _ w => w.toKnot) ti tj tk
  wide b := tendsto_nhds_unique_of_eventuallyEq
    (continuous_cost.continuousAt.tendsto.comp ((ti _).sup_nhds (tj _)))
    (te.const_mul d) (h.mono fun _ w => w.wide b)

end

/-! ### Tightness through the raw kernel -/

variable {W : WSys C} {ι : Type*}

/-- Kill the raw kernel of restriction to separate branches, up to high radius.
Combines the binary γ estimates on suffixes of the family. Fees can accumulate:
this is the qualitative part of separating branches. -/
lemma raw_kernel [DecidableEq ι] (s : Finset ι) (K : Finset ι → W.Ink)
    (base : ∀ R, K ∅ R = ⊤)
    (step : ∀ i u, i ∉ u → insert i u ⊆ s →
      ∃ w δ, W.Knot (K {i}) (K u) (K (insert i u)) w δ) :
    ∃ w d, ∀ ⦃R : Quad⦄ ⦃t : ℝ⦄, R.Focus w d t →
      (⨅ i ∈ s, K {i} R) ≤ K s R ⊔ W.F R t := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, 0, fun R _ _ => by rw [base R, top_sup_eq]; exact le_top⟩
  | @insert i s hi ih =>
    obtain ⟨w, δ, k⟩ := step i s hi le_rfl
    obtain ⟨v, d, h⟩ := ih (fun j u hj sub => step j u hj (sub.trans (Finset.subset_insert ..)))
    refine ⟨max w v, max δ (δ + d), ?_⟩
    rintro R t ⟨lo, hx, hy⟩
    rw [add_max, max_le_iff] at lo
    rw [add_max, max_lt_iff, ← add_assoc] at hx hy
    rw [Finset.iInf_insert]
    exact (inf_le_inf le_sup_left (h
      ⟨lo.2.trans (le_add_of_nonneg_right k.nonneg), hx.2, hy.2⟩)).trans
      (k.gamma ⟨lo.1, hx.1, hy.1⟩)

/-- Combine independent corrections: one per branch, each in all the other ideals. -/
lemma corrections {L : Type*} [CompleteLattice L] [IsModularLattice L]
    (s : Finset ι) (I B : ι → L) (D : L)
    (one : ∀ i ∈ s, D ≤ I i ⊔ B i)
    (others : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → B i ≤ I j) :
    D ≤ (⨅ i ∈ s, I i) ⊔ (⨆ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have l := Finset.mem_insert_self i s
    have k := Finset.subset_insert i s
    have next := ih (fun j hj => one j (k hj)) (fun j hj a ha => others j (k hj) a (k ha))
    have ne : ∀ j ∈ s, i ≠ j := fun _ hj e => hi (e ▸ hj)
    have a : B i ≤ ⨅ j ∈ s, I j := le_iInf₂ fun j hj => others i l j (k hj) (ne j hj)
    have b : (⨆ j ∈ s, B j) ≤ I i := iSup₂_le fun j hj => others j (k hj) i l (ne j hj).symm
    have both := le_inf (one i l) next
    rw [← inf_sup_assoc_of_le _ (b.trans le_sup_left), sup_comm (I i) (B i),
      sup_inf_assoc_of_le _ a, sup_comm (B i), sup_assoc] at both
    rw [Finset.iInf_insert, Finset.iSup_insert]
    exact both

end WSys

/-! ### Pressure market -/

variable {P : Type*} [PartialOrder P] [AddCommGroup P] [Module ℝ P]

namespace WSys

variable [Abelian C] [Length C] [Length.Complete C]

/-- Certificates for an assignment of inks. Does not include `W.Exact`. -/
structure License (W : WSys C) (d : ℝ) (m : Market P) (I : P → W.Ink) : Prop where
  strong {p : P} : 0 ≤ p → W.Strong d (I p) (m.mass p)
  wide {p q : P} {M E : ℝ} : 0 ≤ p → 0 ≤ q → 1 ≤ M → m.touch p q M E →
    ∀ {R : Quad}, R.Wide (M * (m.mass p + m.mass q)) → cost (I p R ⊔ I q R) = d * E
  knot {p q : P} {k b δ : ℝ} : m.Cable p q k b → 0 ≤ δ →
    (k - 1) * m.mass p + b - m.mass q ≤ δ →
    W.Knot (I p) (I q) (I (p + q)) (m.mass p + m.mass q) δ
  over {p q : P} {a : ℝ} : m.Over p q a → ∀ R : Quad, R.x.w ≤ a → I p R ≤ I q R

lemma License.splice {W : WSys C} {d : ℝ} {m : Market P} {I : P → W.Ink}
    (h : W.License d m I) {p q : P} {M E : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hM : 1 ≤ M) (g : m.touch p q M E) :
    W.Splice d (I p) (I q) (I (p + q)) (m.mass p) (m.mass q) M E where
  toKnot := h.knot (.contact hp hq hM le_rfl g)
    (mul_nonneg (sub_nonneg.mpr hM) (add_nonneg (h.strong hp).nonneg (h.strong hq).nonneg))
    (by apply le_of_eq; ring)
  wide := h.wide hp hq hM g

lemma License.dist_le [IsOrderedAddMonoid P] {W : WSys C} {d : ℝ} {m : Market P} {I : P → W.Ink}
    (h : W.License d m I) {p q : P} {a : ℝ} (c : m.Over p q a) (R : Quad) (ha : R.x.w ≤ a) :
    dist (I p R) (I q R) ≤ d * R.x.w * (m.mass p - m.mass q) :=
  (h.strong c.nonneg.1).toBilled.dist_le (h.strong c.nonneg.2).toBilled R
    (fun S k => h.over c S (by rw [k]; exact ha))

end WSys

/-- Systems for a whole family of twists, covariant in the twist. -/
structure Room (P : Type*) (C : Type*) [Preorder P] [Category* C] where
  atTwist : P → WSys C
  grow {t u : P} : t ≤ u → ∀ R, (atTwist t).obj R ⟶ (atTwist u).obj R
  grow_id (t : P) (R) : grow (le_refl t) R = 𝟙 _
  grow_comp {t u v : P} (h : t ≤ u) (k : u ≤ v) (R) :
    grow h R ≫ grow k R = grow (h.trans k) R
  natural {t u : P} (h : t ≤ u) {R S : Quad} (k : S ≤ R) :
    (atTwist t).arr k ≫ grow h S = grow h R ≫ (atTwist u).arr k

namespace Room

attribute [simp] Room.grow_id
attribute [reassoc] Room.grow_comp Room.natural

variable [IsOrderedAddMonoid P] [Abelian C]

open Classical in
/-- At twist t, the ideal of pressure p. Only for nonnegative pressure (junk otherwise). -/
def ink (U : Room P C) (t p : P) : (U.atTwist t).Ink :=
  if hp : 0 ≤ p then fun R => imageSubobject (U.grow (sub_le_self t hp) R)
  else fun _ => ⊥

omit [Module ℝ P] in
lemma ink_eq (U : Room P C) (t : P) {p : P} (hp : 0 ≤ p) (R : Quad) :
    U.ink t p R = imageSubobject (U.grow (sub_le_self t hp) R) := by
  rw [ink, _root_.dite_eq_left hp]

variable [Length C]

/-- The single and double colength hypotheses. -/
structure Fair (U : Room P C) (d : ℝ) (m : Market P) : Prop where
  exact (t : P) : (U.atTwist t).Exact d
  mass_nonneg {p : P} : 0 ≤ p → 0 ≤ m.mass p
  mass_smul (a : ℝ) (p : P) : m.mass (a • p) = a * m.mass p
  tall {p : P} : 0 ≤ p → ∀ (t : P) (R : Quad), R.Tall (m.mass p) →
    cost (U.ink t p R) = d * R.x.w * m.mass p
  tall_swap {p : P} : 0 ≤ p → ∀ (t : P) (R : Quad), R.swap.Tall (m.mass p) →
    cost (U.ink t p R) = d * R.y.w * m.mass p
  wide {p q : P} {M E : ℝ} : 0 ≤ p → 0 ≤ q → 1 ≤ M → m.touch p q M E →
    ∀ a : ℝ, 0 ≤ a → ∀ (t : P) (R : Quad), R.Wide (M * (m.mass (a • p) + m.mass q)) →
    cost (U.ink t (a • p) R ⊔ U.ink t q R) = d * (a * E)

end Room
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp
