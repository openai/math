module

public import OAI.NumberTheory.Langlands.Bose.Forest
import Mathlib.Data.Fintype.BigOperators

/-!
# Forest comparison (distinct fees)

All paths add to the same observable. Pay single-observable profile
excess over the whole forest.

* Independent polynomial variable rooted at each edge.
* Choose the path with highest minimum fee as reference. For each path
  model also a tap on the difference between reference and that path (zero
  in reality), at the endpoint of a bottleneck edge of that path. Fees meet
  the strict-gap-or-aligned criterion for finite cost.
* Thicken. All paths serve to read the sum over the reference path, even
  in the independent model, because we have the correction taps. Thus the
  union of intersection fans as backup.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Bose.Forest

open Tensor Roots Panel MvPolynomial _root_.MeasureTheory

variable {E : Type} {J : Type}

private abbrev Edge (P : J → Fan E) := Σ j, (P j).I

open Classical in
private def mark (P : J → Fan E) (j : J) (e : Edge P) : ℤ :=
  if e.1 = j then 1 else 0

private def model (P : J → Fan E) (q : ℕ) : Roots E (Edge P) :=
  ⟨q, fun e => (P e.1).e e.2⟩

variable [Fintype J]

private def adjust (P : J → Fan E) (r : J) (p : ∀ j, (P j).I) :
    Panel E (Edge P) :=
  ⟨J, fun j => mark P r - mark P j, fun j => (P j).e (p j)⟩

variable {P : J → Fan E} {q : ℕ} {A : Type} [CommRing A]

set_option backward.isDefEq.respectTransparency.types false in
private theorem mark_dot (j : J) (u : Edge P → A) :
    dot (mark P j) u = ∑ i, u ⟨j, i⟩ := by
  classical
  simp [dot, Fintype.sum_sigma, mark, ite_smul]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun k _ ne => by simp [ne])]
  simp

private theorem cancel (r j : J) (u : Edge P → A) :
    dot (mark P r - mark P j) u =
      dot (mark P r) u - dot (mark P j) u := by
  simp [dot, sub_smul, Finset.sum_sub_distrib]

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Type} [Field K] [Algebra K A]

set_option backward.isDefEq.respectTransparency.types false in
private theorem finite [Nonempty J] (σ : Stage E K) (hok : CutOK K q)
    {t} (pt : On P t) (inj : Set.InjOn Prod.snd (t : Set (AffineEnd E)))
    {r p} (hr : profile P 0 = low (P r) 0) (hp : ∀ j, low (P j) 0 = aff ((P j).e (p j)) 0) :
    (model P q).price σ (adjust P r p) < ⊤ := by
  refine (model P q).price_lt_top σ hok _ ?_
  rintro j ⟨k, i⟩ h
  have : k = r ∨ k = j := by
    change mark P r ⟨k, i⟩ - mark P j ⟨k, i⟩ ≠ 0 at h
    contrapose! h
    simp [mark, h]
  have le : low (P j) 0 ≤ low (P k) 0 := by
    rcases this with e|e
    · rw [e, ← hr]; exact le_profile P j _
    · rw [e]
  have l := le.trans (low_le _ i _)
  rw [hp, aff_zero, aff_zero] at l
  exact l.eq_or_lt.imp_left (inj (pt _ _) (pt _ _))

private theorem cover {σ : Stage E K} {s : Back E K A} {x : Sheet E A}
    {r p} {u : Edge P → A} {Z}
    (av : ((adjust P r p + (model P q).panel).thicken Z).Available σ s x u)
    {a : AffineEnd E} {j} (h : Common (P j) Z a) :
    Taps σ s x (dot (mark P r) u) a := by
  rw [← sub_add_cancel (dot (mark P r) u) (dot (mark P j) u), ← cancel]
  apply Taps.add
  · obtain ⟨w, hw, e⟩ := h (p j)
    exact av.taps (has_thicken.mpr
      ⟨_, has_add.mpr (.inl ((adjust P r p).has j)), _, hw, e⟩)
  · rw [mark_dot]
    refine Taps.sum (fun i _ => ?_)
    obtain ⟨w, hw, e⟩ := h i
    rw [← dot_coord ⟨j, i⟩ u]
    exact av.taps (has_thicken.mpr
      ⟨_, has_add.mpr (.inr ((model P q).panel.has ⟨j, i⟩)), _, hw, e⟩)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E] [Nonempty J]

public theorem distinct {t} (pt : On P t)
    (inj : Set.InjOn Prod.snd (t : Set (AffineEnd E)))
    {σ : Stage E K} (hok : CutOK K q) (hd : σ.Euclidean)
    {s : Back E K A} {x : Sheet E A} {y : A}
    (paths : ∀ j, Path (P j) σ q s x y)
    {F : Fan E} (lt : q = 0 → F.prof 0 < profile P 0) :
    Pays σ.p s x (F.sheet σ.b y)
      (∫ z, delta F.prof (profile P) z ∂cutNu E σ.b q) := by
  obtain ⟨r, hr⟩ := best P 0
  choose p hp using fun j => bottleneck (P j) 0
  let R := model P q
  let Q := adjust P r p + R.panel
  choose v sum hid taps using paths
  let u : Edge P → A := fun e => v e.1 e.2
  have total (j) : dot (mark P j) u = y := (mark_dot ..).trans (sum j)
  have rav : R.panel.Available σ s x u :=
    R.panel_available.mpr (fun e => taps e.1 e.2)
  have av : Q.Available σ s x u := by
    refine Available.add ?_ rav
    intro j
    change Taps σ s x (dot (mark P r - mark P j) u) _
    erw [cancel, total, total, sub_self]
    exact Taps.zero
  rw [← total r, ← F.panel_sheet]
  refine R.pays σ s hok _ (fun _ => hid _ _) rav av ?_ ?_
  · unfold Q; rw [R.price_add_panel]
    exact finite σ hok pt inj hr hp
  obtain ⟨Z, hZ, fit⟩ := Zone.exists_fits t inj
  obtain ⟨G, d, hG, prof, pk⟩ := common pt inj hZ fit
  refine R.backup σ hok hd hZ le_add_right (fun a ha => ?_) prof pk lt
  obtain ⟨j, hj⟩ := hG a ha
  exact cover Available.self hj

end OAI.NumberTheory.Langlands.Bose.Forest
