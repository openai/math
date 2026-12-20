module

public import OAI.NumberTheory.EllipticRank.Star.Capacity.Sample
public import OAI.NumberTheory.RankCircuits.PriceGeometry.Compact
public import OAI.NumberTheory.EllipticRank.Star.Screen.Test

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

namespace Capacity
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {S T I X : Type}

open OAI.NumberTheory.RankCircuits.Modular
variable [Fintype I] [Nonempty I] {W : Finset S → ℝ} {p : Rate W}
variable {f : I → S} {t : S} {N : ℕ} {D : ℝ}

attribute [local instance high] classicalEq
open Filter Topology

private theorem trial (h : ¬ Hit p f t D N) (b : Finset S) :
    ∃ V, ∃ q : Rate (S := Option S) V,
      (∀ x ∈ b, ∀ y ∈ b, q.d (some x) (some y) = p.d x y) ∧
      V (insert none (Finset.univ.image (some ∘ f))) ≤ V (Finset.univ.image (some ∘ f)) ∧
      q.d (some t) none ≤ D := by
  let s := insert t (Finset.univ.image f ∪ b)
  let t' : s := ⟨t,Finset.mem_insert_self ..⟩
  let f' (i : I) : s := ⟨f i, Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩
  have : Nonempty s := ⟨t'⟩
  obtain ⟨V,q,e,free,g⟩ := sample
    (mt (hit_pull (Subtype.val : s → S) f' t').mp h)
  obtain ⟨r,hr⟩ := (Subtype.val_injective (p := (· ∈ s))).hasLeftInverse
  refine ⟨_, q.pull (Option.map r), ?_, ?_, ?_⟩
  · intro x hx y hy
    have on_b x (hx : x ∈ b) : r x = ⟨x,Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)⟩ :=
      hr ⟨x, _⟩
    rw [OAI.NumberTheory.ExtendedRiemannHypothesis.Price.pull_d, Option.map_some, Option.map_some, e.d, OAI.NumberTheory.ExtendedRiemannHypothesis.Price.pull_d, on_b x hx, on_b y hy]
  · have w : (Finset.univ.image (some ∘ f)).image (Option.map r) =
        (Finset.univ.image f').image some := by
      rw [Finset.image_image, Finset.image_image]
      exact congrArg Finset.univ.image (funext fun i => congrArg some (hr (f' i)))
    have lab : insert none ((Finset.univ.image f').image some) = Finset.univ.image (Option.map f') := by
      ext (_|_) <;> simp [Option.exists]
    rw [Finset.image_insert, Option.map_none, w, lab, e.width (Finset.univ_nonempty.image _)]
    exact free
  · rw [OAI.NumberTheory.ExtendedRiemannHypothesis.Price.pull_d, Option.map_some, show r t = t' from hr t']; exact g

/-- The added site costs no extra wall width, yet is close to t. -/
theorem dual (h : ¬ Hit p f t D N) :
    ∃ V, ∃ q : Rate (S := Option S) V,
      (∀ x y, q.d (some x) (some y) = p.d x y) ∧
      V (insert none (Finset.univ.image (some ∘ f))) ≤ V (Finset.univ.image (some ∘ f)) ∧
      q.d (some t) none ≤ D := by
  choose Vs qs eqd free near using trial h
  let u : Ultrafilter (Finset S) := Ultrafilter.of atTop
  have exactd x y : ∀ᶠ b in u, (qs b).d (some x) (some y) = p.d x y :=
    Ultrafilter.of_le atTop (eventually_atTop.mpr ⟨{x,y}, fun b hb =>
      eqd b x (hb (by simp)) y (hb (by simp))⟩)
  have rad (x) : ∃ c, ∀ᶠ b in u, (qs b).d (some t) x ≤ c := by
    cases x with
    | none => exact ⟨_, Eventually.of_forall near⟩
    | some x => exact ⟨_, (exactd t x).mono (fun _ => Eq.le)⟩
  have bdd x y : ∃ c, ∀ᶠ b in u, (qs b).d x y ≤ c := by
    obtain ⟨a,ha⟩ := rad x
    obtain ⟨c,hc⟩ := rad y
    refine ⟨a+c, ?_⟩
    filter_upwards [ha,hc] with b hx hy
    rw [OAI.NumberTheory.ExtendedRiemannHypothesis.Price.d_comm] at hx
    exact (OAI.NumberTheory.ExtendedRiemannHypothesis.Price.d_triangle ..).trans (add_le_add hx hy)
  obtain ⟨V,q,-,dd,ww⟩ := OAI.NumberTheory.ExtendedRiemannHypothesis.Price.compact u qs bdd
  refine ⟨V, q, fun x y => tendsto_nhds_unique_of_eventuallyEq (dd ..) tendsto_const_nhds (exactd x y),
    ?_, le_of_tendsto' (dd ..) near⟩
  exact le_of_tendsto_of_tendsto' (ww _ (Finset.insert_nonempty ..))
    (ww _ (Finset.univ_nonempty.image _)) free

/-- Orthogonal dimensions turn width control into capacity. -/
theorem screen [OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry] {ι : Type} [Fintype ι] {ρ : ℝ} (hρ : 1 < ρ)
    (hn : Fintype.card I ≤ ρ ^ (Fintype.card ι + 1))
    (g : Screen.Loft ι → S) (he : ∀ x y, p.d (g x) (g y) = dist x y)
    {A : ℝ} (hA : 0 ≤ A)
    (hp : ∀ i, ∃ a ∈ Set.Ioc (0:ℝ) A, Screen.Pillar p.d g (f i) a)
    (far : D + ρ * A < p.d t (g 0)) (N : ℕ) :
    Hit p f t D N := by
  by_contra h
  obtain ⟨_,q,d,free,near⟩ := dual h
  apply far.not_ge
  rw [← d]
  refine (q.d_triangle _ none _).trans (add_le_add near ?_)
  rw [q.d_comm]
  refine Screen.test hρ hn free (fun x => some (g x)) (by simp [d,he]) hA (fun i => ?_)
  obtain ⟨a,ha,j,j0,j1,jd⟩ := hp i
  exact ⟨a,ha,fun x t => some (j x t), by simp [j0], congrArg some j1, by simp [d,jd]⟩

end Capacity
end OAI.NumberTheory.EllipticRank.Star
