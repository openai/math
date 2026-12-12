module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Raw
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Ulim

/-!
# Compactness argument for transfer from virtual spectral algebras

If the requested tag in Theorem r:interface can't be certified, after *any* inexpensive
program there is a failure. We will realize finite stages of an algebra by such programs,
then obtain a genuine virtual spectral algebra with a failing tag as their limit.

This file proves the passage to the limit. It is independent of programs, prices and tags
on Bose systems. It's a variant of §"A limiting algebra of counterexamples" in which
we develop finite pools of elements stage by stage, rather than working with term syntax.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

open Set Filter Topology
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {R k L : Type} [CommRing R] [Field k] {π : R →+* k} {m : ℕ}

/-- Which failure to arrange, subject to which closed constraints. -/
structure Problem (R L : Type) where
  D : Set Momentum
  closed : IsClosed D
  z : L → R
  n : ℕ
  /-- Constraint on `Q` in the spectrum (at given label and tag), as a function of the
  momentum `P` of the failure. -/
  constraint : (L → R) → ℕ → Momentum → Momentum → Prop
  closed_constraint (f : L → R) (i : ℕ) :
    IsClosed {p : Momentum × Momentum | constraint f i p.1 p.2}

/-- A cut with positive threshold. -/
structure Cut where
  u : Plane
  b : ℝ
  pos : 0 < b

/-- Neither point is strictly right of a cut for which the other is strictly left. -/
def Close (C : Finset Cut) (X Y : Momentum) : Prop :=
  ∀ c ∈ C, (X.coord c.u ≤ c.b ∧ Y.coord c.u ≤ c.b) ∨
    (c.b ≤ X.coord c.u ∧ c.b ≤ Y.coord c.u)

/-- A stage of the compactness argument.

For each specified arrangement of cuts, we want spectra and an increasing sequence of
"pools" of elements, eventually containing any given labels. Below a given depth, each pool
must support the following operations:

* Sum, negation, product, giving elements in the next pool.
* For each cut, splitting with spectra confined to the open sides, giving elements in the
  next pool.

We also require the product axiom to hold approximately on these pools.
-/
structure Stage (π : R →+* k) (m : ℕ) (p : Problem R L)
    (d : ℕ) (C : Finset Cut) (F : Finset (L → R)) where
  B : Type
  [ring : CommRing B]
  s : Spectra π L m B
  P : Momentum
  mem : P ∈ p.D
  fail : P ∈ s.spec p.n (s.label p.z)
  respects (f : L → R) (i : ℕ) (Q : Momentum) (h : Q ∈ s.spec i (s.label f)) :
    p.constraint f i P Q
  pool : ℕ → Set B
  mono : Monotone pool
  base (f : L → R) (h : f ∈ F) : s.label f ∈ pool 0
  operations (j : ℕ) (h : j < d) (x : B) (hx : x ∈ pool j) (y : B) (hy : y ∈ pool j) :
    -x ∈ pool (j + 1) ∧ x + y ∈ pool (j + 1) ∧ x * y ∈ pool (j + 1)
  split (j : ℕ) (h : j < d) (x : B) (hx : x ∈ pool j) (c : Cut) (hc : c ∈ C) :
    ∃ y ∈ pool (j + 1), ∃ z ∈ pool (j + 1),
      y + z = x ∧ s.spec m y ⊆ {X | X.coord c.u < c.b} ∧
      s.spec m z ⊆ {X | c.b < X.coord c.u}
  product (j : ℕ) (h : j < d) (x : B) (hx : x ∈ pool j) (y : B) (hy : y ∈ pool j)
      (i : ℕ) (P : Momentum) (hp : P ∈ s.spec i (x * y)) :
    ∃ (X Y X' Y' : Momentum) (a b : ℕ),
      Close C X X' ∧ Close C Y Y' ∧ X'.SumsTo Y' P ∧
      X ∈ s.spec (a + 1) x ∧ Y ∈ s.spec (b + 1) y ∧
      a < i ∧ b < i ∧ (a + b < i ∨ (Close C X 0 ∧ Close C Y 0))

attribute [instance] Stage.ring

/-- A net of stages, growing to cover all finite requirements. -/
structure Net (π : R →+* k) (m : ℕ) (p : Problem R L) where
  I : Type
  U : Ultrafilter I
  d : I → ℕ
  C : I → Finset Cut
  F : I → Finset (L → R)
  large (j : ℕ) : ∀ᶠ i in U, j < d i
  cut (u : Plane) (b : ℝ) (hb : 0 ≤ b) : ∃ c : I → Cut,
    Tendsto (fun i => (c i).b) U (𝓝 b) ∧
    (∀ i, (c i).u = u) ∧ ∀ᶠ i in U, c i ∈ C i
  labels (f : L → R) : ∀ᶠ i in U, f ∈ F i
  st (i : I) : Stage π m p (d i) (C i) (F i)

variable {p : Problem R L}

/-- Increase the thresholds by a positive infinitesimal (so that no finite stage
needs a cut through zero). -/
private lemma exists_net
    (h : ∀ d C F, C.Nonempty → Nonempty (Stage π m p d C F)) : Nonempty (Net π m p) := by
  classical
  let A := Plane × {b : ℝ // 0 ≤ b}
  let I := ℕ × Finset A × Finset (L → R)
  let cut (i : I) (a : A) : Cut :=
    ⟨a.1, a.2 + 1 / (i.1 + 1 : ℝ), add_pos_of_nonneg_of_pos a.2.2 (by positivity)⟩
  let dummy : Cut := ⟨0, 1, one_pos⟩
  let U : Ultrafilter I := Ultrafilter.of atTop
  have big (i : I) : ∀ᶠ j in U, i ≤ j := Ultrafilter.of_le _ (eventually_ge_atTop i)
  have td : Tendsto (fun i : I => i.1) U atTop :=
    tendsto_atTop.2 fun n => (big (n, ∅, ∅)).mono fun _ hi => hi.1
  refine ⟨⟨I, U, Prod.fst, fun i => insert dummy (i.2.1.image (cut i)), fun i => i.2.2,
    fun j => td.eventually (eventually_gt_atTop _), ?_, ?_,
    fun _ => (h _ _ _ (Finset.insert_nonempty ..)).some⟩⟩
  · intro u b hb
    let a : A := (u, ⟨b, hb⟩)
    refine ⟨fun i => cut i a, ?_, fun _ => rfl, ?_⟩
    · simpa only [add_zero] using!
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp td).const_add b
    · filter_upwards [big (0, {a}, ∅)] with i hi
      exact Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (hi.2.1 (Finset.mem_singleton_self a)))
  · intro f
    filter_upwards [big (0, ∅, {f})] with i hi
    exact hi.2.2 (Finset.mem_singleton_self f)

namespace Net

variable (N : Net π m p)

/-- Representative sequences of bounded complexity. -/
def Bounded (x : ∀ i, (N.st i).B) : Prop :=
  ∃ j, ∀ᶠ i in N.U, x i ∈ (N.st i).pool j

lemma bounded_label (f : L → R) : N.Bounded (fun i => (N.st i).s.label f) :=
  ⟨0, (N.labels f).mono fun i hi => (N.st i).base f hi⟩

lemma both {x y : ∀ i, (N.st i).B} (hx : N.Bounded x) (hy : N.Bounded y) :
    ∃ j, ∀ᶠ i in N.U, j < N.d i ∧
      x i ∈ (N.st i).pool j ∧ y i ∈ (N.st i).pool j := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨max a b, ?_⟩
  filter_upwards [ha, hb, N.large (max a b)] with i hx hy hd
  exact ⟨hd, (N.st i).mono (le_max_left ..) hx, (N.st i).mono (le_max_right ..) hy⟩

/-- Boundedness is stable under ring operations by design of the pools. -/
def ring : Subring (∀ i, (N.st i).B) where
  carrier := {x | N.Bounded x}
  zero_mem' := by simpa using! N.bounded_label 0
  one_mem' := by simpa using! N.bounded_label 1
  neg_mem' hx := by
    obtain ⟨j, h⟩ := N.both hx hx
    exact ⟨_, h.mono fun i hi => ((N.st i).operations j hi.1 _ hi.2.1 _ hi.2.2).1⟩
  add_mem' hx hy := by
    obtain ⟨j, h⟩ := N.both hx hy
    exact ⟨_, h.mono fun i hi => ((N.st i).operations j hi.1 _ hi.2.1 _ hi.2.2).2.1⟩
  mul_mem' hx hy := by
    obtain ⟨j, h⟩ := N.both hx hy
    exact ⟨_, h.mono fun i hi => ((N.st i).operations j hi.1 _ hi.2.1 _ hi.2.2).2.2⟩

def spectra : Spectra π L m N.ring where
  label := (RingHom.pi (fun i => (N.st i).s.label)).codRestrict _ N.bounded_label
  spec j x := ulim N.U (fun i => (N.st i).s.spec j (x.val i))
  spec_bot x := ulim.empty (.of_forall fun i => (N.st i).s.spec_bot _)
  spec_mono h x := ulim.mono (.of_forall fun i => (N.st i).s.spec_mono h)
  spec_subset_last j x := ulim.mono (.of_forall fun i => (N.st i).s.spec_subset_last _)
  spec_one_subset := ulim.subset_closed isClosed_singleton
    (.of_forall fun i => (N.st i).s.spec_one_subset)
  spec_add j x y := by
    rw [← ulim.union]
    exact ulim.mono (.of_forall fun i => (N.st i).s.spec_add j (x.val i) (y.val i))
  spec_scalar j c x := ulim.mono (.of_forall fun i => (N.st i).s.spec_scalar j c (x.val i))
  spec_kernel h := ulim.empty (.of_forall fun i => (N.st i).s.spec_kernel h)

/-! ### Obtaining spectral splittings -/

/-- Strict separation of spectra at almost all finite stages. -/
private def Sides (c : N.I → Cut) (x y : N.ring) : Prop :=
  ∀ᶠ i in N.U, (N.st i).s.spec m (x.val i) ⊆ {X | X.coord (c i).u < (c i).b} ∧
    (N.st i).s.spec m (y.val i) ⊆ {X | (c i).b < X.coord (c i).u}

/-- Find splittings of sequence elements from the stage splittings; the summands can be
taken with bounded complexity. -/
private lemma sides_total (c : N.I → Cut) (hc : ∀ᶠ i in N.U, c i ∈ N.C i)
    (x : N.ring) : ∃ y z, N.Sides c y z ∧ y + z = x := by
  classical
  obtain ⟨j, h⟩ := N.both x.property x.property
  have loc (i : N.I) (hi : c i ∈ N.C i ∧ j < N.d i ∧ x.val i ∈ (N.st i).pool j) :
      ∃ y ∈ (N.st i).pool (j + 1),
        (N.st i).s.spec m y ⊆ {X | X.coord (c i).u < (c i).b} ∧
        (N.st i).s.spec m (x.val i - y) ⊆ {X | (c i).b < X.coord (c i).u} := by
    obtain ⟨y, hy, z, _, e, hL, hR⟩ := (N.st i).split _ hi.2.1 _ hi.2.2 _ hi.1
    rw [← e]
    exact ⟨y, hy, hL, by simpa only [add_sub_cancel_left]⟩
  choose! y hy using loc
  have hyb : N.Bounded y := by
    refine ⟨j + 1, ?_⟩
    filter_upwards [hc, h] with i hci hi using (hy i ⟨hci, hi.1, hi.2.1⟩).1
  refine ⟨⟨y, hyb⟩, x - ⟨y, hyb⟩, ?_, add_sub_cancel ..⟩
  filter_upwards [hc, h] with i hci hi using (hy i ⟨hci, hi.1, hi.2.1⟩).2

private lemma sides_disjoint {c : N.I → Cut} {x y : N.ring} (h : N.Sides c x y) :
    ∀ᶠ i in N.U, Disjoint ((N.st i).s.spec m (x.val i)) ((N.st i).s.spec m (y.val i)) := by
  filter_upwards [h] with i hi
  exact Set.disjoint_left.mpr fun P hx hy =>
    lt_asymm (show P.coord _ < (c i).b from hi.1 hx) (hi.2 hy)

lemma witness {P : Momentum} {x : N.ring} {j : ℕ} (hp : P ∈ N.spectra.spec j x) :
    ∃ (J : Type) (V : Ultrafilter J) (f : J → N.I) (X : J → Momentum),
      Tendsto f V N.U ∧ Tendsto X V (𝓝 P) ∧
      ∀ᶠ t in V, X t ∈ (N.st (f t)).s.spec j (x.val (f t)) :=
  ulim.witness (S := fun i => (N.st i).s.spec j (x.val i)) hp

lemma split (u : Plane) (b : ℝ) (hb : 0 ≤ b) :
    Nonempty (N.spectra.Split u b) := by
  obtain ⟨c, hb, hu, hc⟩ := N.cut u b hb
  have tb := EReal.tendsto_coe.mpr hb
  refine ⟨{ rel := N.Sides c
            total := N.sides_total c hc
            add := ?_
            scalar := ?_
            fst := ?_
            snd := ?_ }⟩
  · intro x y x' y' h h'
    filter_upwards [h, h'] with i hi hi'
    exact ⟨((N.st i).s.spec_add _ _ _).trans (union_subset hi.1 hi'.1),
      ((N.st i).s.spec_add _ _ _).trans (union_subset hi.2 hi'.2)⟩
  · intro a x y h
    filter_upwards [h] with i hi
    exact ⟨((N.st i).s.spec_scalar _ a _).trans hi.1,
      ((N.st i).s.spec_scalar _ a _).trans hi.2⟩
  · intro j x y h
    refine subset_inter ?_ ?_
    · exact ulim.mono ((N.sides_disjoint h).mono fun i hd => (N.st i).s.subset_sum_of_disjoint hd j)
    · intro P hp
      obtain ⟨J, V, f, X, hf, hx, hmem⟩ := N.witness (N.spectra.spec_subset_last _ hp)
      apply le_of_tendsto_of_tendsto
        (((Momentum.continuous_coord u).tendsto _).comp hx) (tb.comp hf)
      filter_upwards [hmem, hf.eventually h] with t ht hi
      change (X t).coord u ≤ _
      rw [← hu (f t)]
      exact le_of_lt (hi.1 ht)
  · intro j x y h
    rw [add_comm]
    refine subset_inter ?_ ?_
    · exact ulim.mono ((N.sides_disjoint h).mono fun i hd =>
        (N.st i).s.subset_sum_of_disjoint hd.symm j)
    · intro P hp
      obtain ⟨J, V, f, Y, hf, hy, hmem⟩ := N.witness (N.spectra.spec_subset_last _ hp)
      apply le_of_tendsto_of_tendsto (tb.comp hf)
        (((Momentum.continuous_coord u).tendsto _).comp hy)
      filter_upwards [hmem, hf.eventually h] with t ht hi
      change _ ≤ (Y t).coord u
      rw [← hu (f t)]
      exact le_of_lt (hi.2 ht)

/-! ### Obtaining the product rule -/

variable {J : Type} {V : Ultrafilter J} {f : J → N.I}

/-- Cut cells shrink in the limit. -/
lemma eq_of_close {x y : J → Momentum} {X Y : Momentum} (hf : Tendsto f V N.U)
    (tx : Tendsto x V (𝓝 X)) (ty : Tendsto y V (𝓝 Y))
    (h : ∀ᶠ t in V, Close (N.C (f t)) (x t) (y t)) : X = Y := by
  by_contra hne
  obtain ⟨u, b, hb, hsep⟩ := Momentum.exists_separating_cut hne
  obtain ⟨c, hb, hu, hc⟩ := N.cut u b hb
  have sx := ((Momentum.continuous_coord u).tendsto _).comp tx
  have sy := ((Momentum.continuous_coord u).tendsto _).comp ty
  have sb := (EReal.tendsto_coe.mpr hb).comp hf
  rcases hsep with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · obtain ⟨t, ht, hc, hx, hy⟩ := (h.and ((hf.eventually hc).and ((sx.eventually_lt sb hl).and
      (sb.eventually_lt sy hr)))).exists
    specialize ht _ hc
    rw [hu] at ht
    exact ht.elim (fun he => hy.not_ge he.2) (fun he => hx.not_ge he.1)
  · obtain ⟨t, ht, hc, hy, hx⟩ := (h.and ((hf.eventually hc).and ((sy.eventually_lt sb hl).and
      (sb.eventually_lt sx hr)))).exists
    specialize ht _ hc
    rw [hu] at ht
    exact ht.elim (fun he => hx.not_ge he.1) (fun he => hy.not_ge he.2)

private lemma choose_tag {i : ℕ} {q : J → ℕ → Prop} (h : ∀ᶠ t in V, ∃ a < i, q t a) :
    ∃ a < i, ∀ᶠ t in V, q t a := by
  refine (Ultrafilter.finite_biUnion_mem_iff (s := fun a => {t | q t a})
    (Set.finite_Iio i)).mp ?_
  refine Filter.mem_of_superset h ?_
  intro t ht
  obtain ⟨a, ha, h⟩ := ht
  exact mem_iUnion₂_of_mem (show a ∈ Set.Iio i from ha) h

private lemma limit (V : Ultrafilter J) (x : J → Momentum) :
    ∃ X, Tendsto x V (𝓝 X) :=
  ⟨_, (V.map x).le_nhds_lim⟩

/-- Pass the approximate product axiom to an exact one. -/
lemma product : N.spectra.Product := by
  intro i x y P hp
  obtain ⟨J, V, f, R, hf, tR, hr⟩ := N.witness hp
  obtain ⟨j, hj⟩ := N.both x.property y.property
  have he : ∀ᶠ t in V, ∃ a < i, ∃ b < i,
      ∃ X Y X' Y' : Momentum,
        X ∈ (N.st (f t)).s.spec (a + 1) (x.val (f t)) ∧
        Y ∈ (N.st (f t)).s.spec (b + 1) (y.val (f t)) ∧
        Close (N.C (f t)) X X' ∧ Close (N.C (f t)) Y Y' ∧
        X'.SumsTo Y' (R t) ∧
        (a + b < i ∨ (Close (N.C (f t)) X 0 ∧ Close (N.C (f t)) Y 0)) := by
    filter_upwards [hr, hf.eventually hj] with t ht hj
    obtain ⟨X, Y, X', Y', a, b, hc, hd, hs, hx, hy, ha, hb, hab⟩ :=
      (N.st _).product _ hj.1 _ hj.2.1 _ hj.2.2 _ _ ht
    exact ⟨a, ha, b, hb, X, Y, X', Y', hx, hy, hc, hd, hs, hab⟩
  obtain ⟨a, ha, he⟩ := choose_tag he
  obtain ⟨b, hb, he⟩ := choose_tag he
  obtain ⟨u, he⟩ := he.choice
  obtain ⟨v, he⟩ := he.choice
  obtain ⟨u', he⟩ := he.choice
  obtain ⟨v', he⟩ := he.choice
  simp only [eventually_and] at he
  obtain ⟨hu, hv, hc, hd, hs, hab⟩ := he
  obtain ⟨X, tx⟩ := limit V u
  obtain ⟨Y, ty⟩ := limit V v
  obtain ⟨X', tx'⟩ := limit V u'
  obtain ⟨Y', ty'⟩ := limit V v'
  obtain rfl := N.eq_of_close hf tx tx' hc
  obtain rfl := N.eq_of_close hf ty ty' hd
  refine ⟨X, Y, a, b, Momentum.isClosed_sumsTo.mem_of_tendsto
    (tx'.prodMk_nhds (ty'.prodMk_nhds tR)) hs, ?_, ?_, ha, hb, ?_⟩
  · exact ulim.of_witness (S := fun i => (N.st i).s.spec (a + 1) (x.val i)) hf tx hu
  · exact ulim.of_witness (S := fun i => (N.st i).s.spec (b + 1) (y.val i)) hf ty hv
  · rcases Ultrafilter.eventually_or.mp hab with h | h
    · exact fun _ => h.exists.choose_spec
    · intro hn
      obtain ⟨hc, hd⟩ := eventually_and.mp h
      obtain rfl := N.eq_of_close hf tx tendsto_const_nhds hc
      obtain rfl := N.eq_of_close hf ty tendsto_const_nhds hd
      simp at hn

end Net

/-- If finite pools can be constructed at arbitrarily large finite depth for arbitrary
finite sets of cuts and labels, we obtain an actual virtual spectral algebra over the
residue field witnessing the failure, with all initial spectral constraints. -/
theorem compactness
    (hπ : Function.Surjective π)
    (h : ∀ d C F, C.Nonempty → Nonempty (Stage π m p d C F)) :
    ∃ (A : SpectralAlgebra k m) (φ : (L → k) →ₐ[k] A), ∃ P ∈ p.D,
      P ∈ A.spec p.n (φ (π ∘ p.z)) ∧
      ∀ f i Q, Q ∈ A.spec i (φ (π ∘ f)) → p.constraint f i P Q := by
  obtain ⟨N⟩ := exists_net h
  obtain ⟨A, φ, hφ⟩ := Spectra.descend hπ
    (fun j x => ulim.isClosed N.U (fun i => (N.st i).s.spec j (x.val i))) N.product N.split
  obtain ⟨P, tp⟩ := Net.limit N.U (fun i => (N.st i).P)
  refine ⟨A, φ, P, p.closed.mem_of_tendsto tp (.of_forall fun i => (N.st i).mem), ?_, ?_⟩
  · rw [hφ]
    change P ∈ ulim N.U (fun i => (N.st i).s.spec p.n ((N.st i).s.label p.z))
    apply ulim.of_witness tendsto_id tp
    exact .of_forall fun i => (N.st i).fail
  · intro f j Q
    rw [hφ]
    intro hq
    obtain ⟨J, V, i, y, hi, ty, hy⟩ := N.witness hq
    exact (p.closed_constraint f j).mem_of_tendsto ((tp.comp hi).prodMk_nhds ty)
      (hy.mono fun _ h => (N.st _).respects _ _ _ h)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
