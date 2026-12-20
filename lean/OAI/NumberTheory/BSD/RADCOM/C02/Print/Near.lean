module

public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Printer
import OAI.NumberTheory.HeckeWeil.T.Comparison
import OAI.NumberTheory.HeckeWeil.T.Width.Hub

/-!
# Near arrays, small-set filter, and 'before' calculus

We use one directing filter `pouch` on small finite sets of sites varying
with i. Along it:
* all sets as small as desired, in particular tariff unit tends to 0;
* the filter on i is exactly u;
* a given finite set varying with i, confined to an infinitesimal ball,
  is eventually included;
* `Before` means arbitrarily small `Gets`.

This makes checking nearness and cheapness amounts essentially to
fixed-finite-set calculations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Print
open OAI.NumberTheory.HeckeWeil.T Stamp Filter
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped Topology Classical

variable {I : Type 1}
abbrev Sites := Finset Plane

/-- Sites confined to a ball around zero. -/
def Small (r : ℝ) (s : Sites) : Prop :=
  ∀ p ∈ s, ‖p‖ ≤ r

variable {r R : ℝ} {s t : Sites}

theorem Small.mono (h : Small r s) (h' : r ≤ R) : Small R s :=
  fun _ hi => (h _ hi).trans h'

theorem Small.empty : Small r ∅ :=
  fun _ hi => (Finset.notMem_empty _ hi).elim

theorem Small.union (hs : Small r s) (ht : Small r t) : Small r (s ∪ t) :=
  fun _ hi => (Finset.mem_union.mp hi).elim (hs _) (ht _)

theorem Small.insert (hs : Small r s) (hr : 0 ≤ r) : Small r (insert 0 s) := by
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | h
  · rwa [norm_zero]
  · exact hs _ h


/-- Filter directing larger and larger near sets. -/
def pouch (u : Ultrafilter I) : Filter (I × Sites) where
  sets := {p | ∃ r : ℝ, 0 < r ∧ ∀ δ : ℝ, 0 < δ →
    ∀ᶠ i in u, ∃ s : Sites, Small δ s ∧ ∀ t : Sites, s ⊆ t → Small r t → (i, t) ∈ p}
  univ_sets := ⟨1, one_pos, fun _ _ =>
    .of_forall fun _ => ⟨∅, .empty, fun _ _ _ => Set.mem_univ _⟩⟩
  sets_of_superset := by
    rintro _ _ ⟨r, hr, h⟩ sub
    refine ⟨r, hr, fun δ hδ => ?_⟩
    filter_upwards [h δ hδ] with i ⟨s, hs, hp⟩
    exact ⟨s, hs, fun a b c => sub (hp a b c)⟩
  inter_sets := by
    rintro _ _ ⟨r, hr, h⟩ ⟨r', hr', h'⟩
    refine ⟨min r r', lt_min hr hr', fun δ hδ => ?_⟩
    filter_upwards [h δ hδ, h' δ hδ] with i ⟨s, hs, hp⟩ ⟨s', hs', hp'⟩
    exact ⟨s ∪ s', hs.union hs', fun _ sub small =>
      ⟨hp _ (Finset.subset_union_left.trans sub) (small.mono (min_le_left ..)),
       hp' _ (Finset.subset_union_right.trans sub) (small.mono (min_le_right ..))⟩⟩

variable {u : Ultrafilter I}


theorem pouch_lift {p : I → Prop} (h : ∀ᶠ i in u, p i) : ∀ᶠ a in pouch u, p a.1 := by
  exact ⟨1, one_pos, fun _ _ => h.mono fun _ hp => ⟨∅, .empty, fun _ _ _ => hp⟩⟩

theorem pouch_lower {p : I × Sites → Prop} (h : ∀ᶠ a in pouch u, p a) :
    ∀ᶠ i in u, ∃ s, p (i, s) := by
  obtain ⟨r, hr, h⟩ := h
  filter_upwards [h r hr] with i ⟨s, hs, hp⟩
  exact ⟨s, hp _ (by exact Finset.Subset.refl _) hs⟩

theorem pouch_small (u : Ultrafilter I) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ a in pouch u, Small δ a.2 :=
  ⟨δ, hδ, fun _ _ => .of_forall fun _ => ⟨∅, .empty, fun _ _ hs => hs⟩⟩

def CloseSites (u : Ultrafilter I) (s : I → Sites) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ i in u, Small δ (s i)

theorem CloseSites.in_pouch {s : I → Sites} (h : CloseSites u s) :
    ∀ᶠ a in pouch u, s a.1 ⊆ a.2 :=
  ⟨1, one_pos, fun δ hδ => (h δ hδ).mono fun _ hs => ⟨_, hs, fun _ sub _ => sub⟩⟩

theorem CloseSites.empty : CloseSites u (fun _ => ∅) :=
  fun _ _ => .of_forall fun _ => .empty


theorem CloseSites.union {s t : I → Sites} (hs : CloseSites u s) (ht : CloseSites u t) :
    CloseSites u (fun i => s i ∪ t i) := by
  intro δ hδ
  filter_upwards [hs _ hδ, ht _ hδ] with i hi hi' using hi.union hi'

variable {K : Type}
section
variable {A B : I → Type} {x : ∀ i, Gen K (A i)}

def uses {R : Type} (g : Gen K R) : Sites := g.view.finite_supp.toFinset

theorem in_uses {R : Type} (g : Gen K R) : g.In (uses g) :=
  fun _ hp => .inr (g.view.finite_supp.mem_toFinset.mpr hp)

theorem Near.uses_close (hx : Near u x) : CloseSites u (fun i => uses (x i)) := by
  intro ε hε
  filter_upwards [hx ε hε] with i hi p hp
  exact hi _ ((x i).view.finite_supp.mem_toFinset.mp hp)

theorem Near.of_pouch (h : ∀ᶠ a in pouch u, (x a.1).In a.2) : Near u x := by
  intro δ hδ
  filter_upwards [pouch_lower (h.and (pouch_small u hδ))] with i ⟨s, hx, hs⟩ p hp
  rcases hx hp with rfl | h
  · simpa using hδ.le
  · exact hs _ h

theorem Near.in_pouch (hx : Near u x) : ∀ᶠ a in pouch u, (x a.1).In a.2 :=
  hx.uses_close.in_pouch.mono fun _ hs _ hp =>
    .inr (hs ((x _).view.finite_supp.mem_toFinset.mpr hp))


theorem Near.caged (hx : Near u x) : Caged u x :=
  ⟨1, hx 1 one_pos⟩

namespace Near

theorem supp_subset {y : ∀ i, Gen K (B i)} (hx : Near u x)
    (h : ∀ᶠ i in u, (y i).supp ⊆ (x i).supp) : Near u y := by
  intro ε hε
  filter_upwards [hx ε hε, h] with i hi sub p hp using hi p (sub hp)

theorem rows (hx : Near u x) (f : ∀ i, B i → A i) :
    Near u (fun i => (x i).rows (f i)) := hx

theorem shift (hx : Near u x) (f : I → ℝ) :
    Near u (fun i => (x i).shift (f i)) := hx

variable [Field K]

theorem left [∀ i, Fintype (A i)] (hx : Near u x) (m : ∀ i, Matrix (B i) (A i) K) :
    Near u (fun i => (x i).left (m i)) := hx

theorem prod {y : ∀ i, Gen K (B i)} (hx : Near u x) (hy : Near u y) :
    Near u (fun i => (x i).prod (y i)) :=
  .of_pouch ((hx.in_pouch.and hy.in_pouch).mono fun _ h => h.1.prod h.2)

theorem wire [∀ i, Finite (A i)] : Near u (fun i => Gen.wire K (A i) 0) :=
  .of_pouch (.of_forall fun _ => Gen.in_wire (Finset.mem_insert_self ..))


theorem iso {y : ∀ i, Gen K (A i)} (hx : Near u x)
    (h : ∀ᶠ i in u, ∃ e, (x i).Iso (y i) e) : Near u y := by
  refine .of_pouch ?_
  filter_upwards [hx.in_pouch, pouch_lift h] with a ha ⟨_, e⟩ using ha.iso e

theorem concat {J : Type} [Finite J] {x : J → ∀ i, Gen K (A i)}
    (hx : ∀ j, Near u (x j)) {s : I → Sites} (hs : CloseSites u s) :
    Near u (fun i => Gen.concat (s i) (fun j => x j i)) := by
  refine .of_pouch ?_
  filter_upwards [eventually_all.mpr (fun j => (hx j).in_pouch), hs.in_pouch] with a h h'
  exact Gen.in_concat h h'

theorem stack {P : OAI.NumberTheory.HeckeWeil.G.Slots} {x : P → ∀ i, Gen K (A i)} (hx : ∀ j, Near u (x j)) :
    Near u (fun i => stackGen P (fun j => x j i)) :=
  concat hx .empty

theorem mix {P : OAI.NumberTheory.HeckeWeil.G.Slots} (g : P.GLQ)
    {x : ∀ i, Gen K (P × A i)} (hx : Near u x) :
    Near u (fun i => mixGen P g (x i)) := hx

theorem centered (h : ∀ᶠ i in u, (x i).Centered) : Near u x :=
  .of_pouch ((pouch_lift h).mono fun _ hi => Gen.In.mono hi (Finset.empty_subset _))

end Near
end


variable [Field K] [CharZero K] {S : Setup K I}

theorem na_full (S : Setup K I) (i) : (S.C i).Full := ⟨fun h => (S.na i h).elim⟩

attribute [local instance] na_full

theorem unit_pouch (S : Setup K I) :
    Tendsto (fun a => (S.C a.1).unit 1 a.2) (pouch S.u) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp : 0 < ε / 11 := by positivity
  filter_upwards [pouch_small S.u hp] with a ha
  rw [Real.dist_eq, sub_zero, Tariff.unit, tariffUnit, Tariff.c, ite_eq_right (S.na _),
    mul_zero, add_zero, ← width_cloud, abs_of_nonneg (width_nonneg _)]
  refine lt_of_le_of_lt (width_ball hp.le ?_) (by linarith)
  intro p hp'
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp'
  have e : cloud 1 0 = 0 := by simp [cloud]
  rw [← dist_zero_right, ← e, isometry_cloud_one.dist_eq, dist_zero_right]
  exact ha.insert hp.le q hq

private theorem loss_pouch (S : Setup K I) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in pouch S.u, ε / 2 + 2 * (S.C a.1).unit 1 a.2 * c ≤ ε :=
  (((unit_pouch S).const_mul 2).mul_const c).const_add (ε / 2) |>.eventually
    (ge_mem_nhds (by linarith))


abbrev Slip (K : Type) (A : Rows I) := ∀ i, Gen K (A i)

namespace Printer.Before

variable {A B : Rows I} {x y z : Slip K A}

theorem in_pouch (h : Before S x y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in pouch S.u, Gen.Gets (S.C a.1) 1 a.2 ε (x a.1) (y a.1) := by
  refine ⟨1, one_pos, fun δ hδ => ?_⟩
  filter_upwards [h _ (lt_min hδ hε)] with i ⟨s, hs, hg⟩
  exact ⟨s, Small.mono hs (min_le_left ..), fun _ sub _ =>
    (hg.weaken sub).mono (min_le_right ..)⟩

theorem of_pouch (h : ∀ ε : ℝ, 0 < ε →
    ∀ᶠ a in pouch S.u, Gen.Gets (S.C a.1) 1 a.2 ε (x a.1) (y a.1)) : Before S x y := by
  intro ε hε
  exact pouch_lower ((pouch_small _ hε).and (h ε hε))

theorem near_out (h : Before S x y) : Near S.u x :=
  .of_pouch ((h.in_pouch one_pos).mono fun _ hg => hg.outIn)

theorem near_in (h : Before S x y) : Near S.u y :=
  .of_pouch ((h.in_pouch one_pos).mono fun _ hg => hg.inIn)

theorem refl (hx : Near S.u x) : Before S x x :=
  .of_pouch fun _ hε => hx.in_pouch.mono fun _ hg => (Gen.Gets.refl hg).mono hε.le


theorem trans (h : Before S x y) (h' : Before S y z) : Before S x z := by
  refine .of_pouch fun ε hε => ?_
  filter_upwards [h.in_pouch (half_pos hε), h'.in_pouch (half_pos hε)] with _ hg hg'
  exact (hg.trans hg').mono (add_halves ε).le

theorem prod (h : Before S x y) {x' y' : Slip K B} (h' : Before S x' y') :
    Before S (A := A.prod B) (fun i => (x i).prod (x' i)) (fun i => (y i).prod (y' i)) := by
  refine .of_pouch fun ε hε => ?_
  filter_upwards [h.in_pouch (half_pos hε), h'.in_pouch (half_pos hε)] with _ hg hg'
  exact (hg.prod hg').mono (add_halves ε).le

theorem left (h : Before S x y) (m : ∀ i, Matrix (B i) (A i) K) :
    Before S (fun i => (x i).left (m i)) (fun i => (y i).left (m i)) :=
  .of_pouch fun _ hε => (h.in_pouch hε).mono fun _ hg => hg.left _

theorem rows (h : Before S x y) (f : ∀ i, B i → A i) :
    Before S (fun i => (x i).rows (f i)) (fun i => (y i).rows (f i)) :=
  .of_pouch fun _ hε => (h.in_pouch hε).mono fun _ hg => hg.rows _


theorem shift_le (h : Before S x y) {a b : I → ℝ}
    (le : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in S.u, a i ≤ b i + δ) :
    Before S (fun i => (x i).shift (a i)) (fun i => (y i).shift (b i)) := by
  refine .of_pouch fun ε hε => ?_
  filter_upwards [h.in_pouch (half_pos hε), pouch_lift (le _ (half_pos hε))] with _ hg hi
  exact (hg.shift ..).mono (by linarith)

theorem shift (h : Before S x y) (a : I → ℝ) :
    Before S (fun i => (x i).shift (a i)) (fun i => (y i).shift (a i)) :=
  h.shift_le fun _ hδ => .of_forall fun _ => le_add_of_nonneg_right hδ.le

theorem iso (hx : Near S.u x) (h : ∀ᶠ i in S.u, ∃ e, (x i).Iso (y i) e) :
    Before S x y := by
  refine .of_pouch fun _ hε => ?_
  filter_upwards [hx.in_pouch, pouch_lift h] with _ hg ⟨_, he⟩
  exact (Gen.Gets.iso hg he).mono hε.le

theorem zero (hx : Near S.u x) (hy : Near S.u y) (h : ∀ᶠ i in S.u, (x i).T = 0) :
    Before S x y := by
  refine .of_pouch fun _ _ => ?_
  filter_upwards [hx.in_pouch, hy.in_pouch, pouch_lift h] with _ a b c
  exact .zero a b c _


variable {J : Type} [Finite J]

theorem branch {g : J → Slip K A} (hg : ∀ j, Near S.u (g j))
    {s : I → Sites} (hs : CloseSites S.u s) (j : J) :
    Before S (g j) (fun i => Gen.concat (s i) (fun k => g k i)) := by
  refine .of_pouch fun _ hε => ?_
  filter_upwards [eventually_all.mpr (fun j => (hg j).in_pouch), hs.in_pouch] with _ h sub
  exact (Gen.Gets.of_branch h j sub).mono hε.le

theorem concat {g : J → Slip K A} (hy : Near S.u y) (h : ∀ j, Before S (g j) y)
    {s : I → Sites} (hs : CloseSites S.u s) :
    Before S (fun i => Gen.concat (s i) (fun j => g j i)) y := by
  refine .of_pouch fun ε hε => ?_
  filter_upwards [hy.in_pouch, eventually_all.mpr (fun j => (h j).in_pouch (half_pos hε)),
    hs.in_pouch, loss_pouch S (Real.log (Nat.card J)) hε] with _ a b c d
  exact (Gen.Gets.fork a b c).mono d

omit [Finite J] in
theorem of_sum [Fintype J] (hx : Near S.u x) (hy : Near S.u y)
    (m : J → ∀ i, Matrix (A i) (x i).X K) (he : ∀ᶠ i in S.u, (x i).T = ∑ j, m j i)
    (h : ∀ j, Before S (fun i => (x i).set (m j i)) y) : Before S x y := by
  refine .of_pouch fun ε hε => ?_

  filter_upwards [hx.in_pouch, hy.in_pouch, pouch_lift he,
    eventually_all.mpr (fun j => (h j).in_pouch (half_pos hε)),
    loss_pouch S (Real.log (Nat.card J)) hε] with _ a b c d e
  exact (Gen.Gets.of_sum a b _ c d).mono e

end Printer.Before
end OAI.NumberTheory.BSD.RADCOM.Print
