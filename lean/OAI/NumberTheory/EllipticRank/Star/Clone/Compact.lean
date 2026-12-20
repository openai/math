module

public import OAI.NumberTheory.EllipticRank.Star.Clone.Pay

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

namespace Clone

open OAI.NumberTheory.RankCircuits.Modular Mid
open Twist Capacity
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {S : Type} {C : Cut S}

open Filter Topology

/-- Setup for cloning on two pages. d is the folded metric (pseudo). -/
structure Ready (C : Cut S) (d : S → S → ℝ) (a b v : S) : Prop where
  left : a ∉ C.right
  right : b ∉ C.left
  wall : v ∈ C.wall
  collapse : d a b = 0
  unit : d v C.root = 1
  one : d a C.root = 1
  two : d b C.root = 1
  supply {I : Type} [Fintype I] [Nonempty I] (f : I → S) (hf : ∀ i, f i ∈ C.wall)
      {D : ℝ} (hD : D < 1) :
    ∃ p : MPrice S, (∀ x y, p.d x y = d x y) ∧ ∀ N, Hit p.price f a D N

variable {d : S → S → ℝ} {a b v : S}

private lemma small (h : Ready C d a b v) (t : Finset S) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : MPrice S,
      (∀ x ∈ t, ∀ y ∈ t, Together C x y → |q.d x y - d x y| ≤ ε) ∧
      q.d a C.root + q.d b C.root - q.d a b ≤ ε := by
  let s := ({a,b,v,C.root} : Finset S) ∪ t
  let i : s → S := Subtype.val
  let c : Cut s := ⟨i ⁻¹' C.left, i ⁻¹' C.right, C.disjoint.preimage _,
    ⟨C.root, by simp [s]⟩, C.left_out, C.right_out⟩
  let a' : s := ⟨a, by simp [s]⟩
  let b' : s := ⟨b, by simp [s]⟩
  let v' : s := ⟨v, by simp [s]⟩
  let f : c.wall → s := Subtype.val
  have : Nonempty s := ⟨a'⟩
  have : Nonempty c.wall := ⟨⟨_,c.on_wall⟩⟩
  obtain ⟨p,pd,hit⟩ := h.supply (i ∘ f) (fun x => x.property)
    (show 1 - ε/4 < 1 by linarith)
  have eq x y : (p.pull i).d x y = d (i x) (i y) := by simp [pd]
  obtain ⟨q,near,endpt⟩ := approx (C := c) (p := p.pull i) (a := a') (b := b') (v := v')
    (f := f) h.left h.right ((eq ..).trans h.collapse) (fun x hx => ⟨⟨x,hx⟩,rfl⟩) h.wall
    ((eq ..).trans h.unit) ((eq ..).trans h.one) ((eq ..).trans h.two)
    hε (fun n => (hit_pull i f a').mpr (hit n))
  obtain ⟨r,hr⟩ := (show Function.Injective i from Subtype.val_injective).hasLeftInverse
  have qr x y : (q.pull r).d (i x) (i y) = q.d x y := by rw [MPrice.pull_d,hr,hr]
  simp_rw [eq,← qr] at near
  rw [← qr,← qr b',← qr a' b'] at endpt
  exact ⟨_, fun x hx y hy => near ⟨x,Finset.mem_union_right _ hx⟩
    ⟨y,Finset.mem_union_right _ hy⟩, endpt⟩

theorem Ready.clone (h : Ready C d a b v) : ∃ p : MPrice S,
    (∀ x y, Together C x y → p.d x y = d x y) ∧ p.d a b = 2 := by
  let B := Finset S × ℕ
  let u : Ultrafilter B := Ultrafilter.of atTop
  have nlim : Tendsto (fun z : B => z.2) u atTop :=
    tendsto_atTop.2 (fun n => Ultrafilter.of_le atTop
      (eventually_atTop.mpr ⟨(∅,n),fun _ h => h.2⟩))
  let fee (z : B) := 1 / (z.2 + (1:ℝ))
  have lim : Tendsto fee u (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp nlim
  choose q near endpt using fun z : B => small h z.1 (show 0 < fee z by unfold fee; positivity)
  have reach x y (ht : Together C x y) :
      Tendsto (fun z => (q z).d x y) u (𝓝 (d x y)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ lim
    exact Ultrafilter.of_le atTop (eventually_atTop.mpr ⟨({x,y},0),fun z hz => by
      rw [Real.dist_eq]
      exact near z x (hz.1 (by simp)) y (hz.1 (by simp)) ht⟩)
  have bd x y : ∃ K, ∀ᶠ z in u, (q z).d x y ≤ K := by
    have tend := (reach _ _ (together_root C x)).add (reach _ _ (together_root C y))
    refine ⟨_,(tend.eventually (ge_mem_nhds (lt_add_one _))).mono (fun z hz => le_trans ?_ hz)⟩
    rw [MPrice.d_comm _ y]
    exact MPrice.d_triangle ..
  obtain ⟨p,hp⟩ := MPrice.compact u q bd
  have same x y ht := tendsto_nhds_unique (hp.d x y) (reach x y ht)
  refine ⟨p,same,?_⟩
  have g := le_of_tendsto_of_tendsto' (((hp.d ..).add (hp.d ..)).sub (hp.d ..)) lim endpt
  have t := p.d_triangle a C.root b
  rw [p.d_comm C.root b] at t
  linarith only [t,g,same _ _ (together_root C a),same _ _ (together_root C b),h.one,h.two]

end Clone
end OAI.NumberTheory.EllipticRank.Star
