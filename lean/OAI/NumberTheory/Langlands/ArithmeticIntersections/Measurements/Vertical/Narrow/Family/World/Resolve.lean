module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Beam
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Diagonal

/-!
# Passing to diagonals with uniform sectionwise bounds
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World

open Oscillator Literal Assembly Filter

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]
variable {A : Family p N κ} {v : ℕ → A.World} {X : ℕ → Raw p Ls}
variable {l u d : ℝ}

private lemma diag_seen
    (h : ∀ i r, ((v i).via r).Sight Set.univ (X i)) :
    ∀ᶠ g in A.diagonal, ∀ r, ((diag g v).via r).Sight Set.univ (splice g X) := by
  obtain ⟨r⟩ := (inferInstance : Nonempty A.Route)
  suffices ∀ᶠ g in A.diagonal, ((diag g v).via r).Sight Set.univ (splice g X) from
    this.mono fun _ h _ => h
  refine eventually_countable_forall.mpr fun k => ?_
  simp only
  filter_upwards [diag_k v,eventually_slow (.of_forall fun i => h i r k)] with g he k
  rwa [he]

variable [Engine]

private lemma diag_full_broad {b} {x : Book N}
    (h : ∀ i r, ((v i).via r).Full x (X i) b) :
    ∀ᶠ g in A.diagonal, ∀ r, ((diag g v).via r).Full x (splice g X) b := by
  suffices ∀ᶠ g in A.diagonal, ∀ c, c < b →
      (diag g v).Room (A.full x (splice g X) c) 0 from
    this.mono fun _ h r c hc => h c hc r
  refine Vertical.World.eventually_lt
    (fun _ _ _ he hv r => Vertical.World.Has.full_lower (hv r) he)
    (fun c hc => diag_room (S := fun i => A.full x (X i) c)
      (.of_forall fun i r => h i r c hc))

open scoped NNRat in
private lemma diag_read_broad {b} {x : Book N}
    (h : ∀ᶠ i in atTop, ∀ r, ((v i).via r).Read x (X i) b) :
    ∀ᶠ g in A.diagonal, ∀ r, ((diag g v).via r).Read x (splice g X) b := by
  suffices ∀ᶠ g in A.diagonal, ∀ c, c < b → ∀ q : ℚ≥0,
      (diag g v).Room (A.step x (splice g X) c q) 0 from
    this.mono fun _ h r c hc q => h c hc q r
  exact Vertical.World.eventually_lt
    (fun _ _ _ he hv q r => Vertical.World.Has.step_lower (hv q r) he)
    (fun c hc => eventually_countable_forall.mpr fun q =>
      diag_room (S := fun i => A.step x (X i) c q) (h.mono fun _ h r => h r c hc q))

variable [Nontrivial N]

lemma diag_tracks (k : ∀ i, (v i).Tracks (X i) l u d)
    (h : ∀ i r, ((v i).via r).Sight Set.univ (X i)) :
    ∀ᶠ g in A.diagonal, (diag g v).Tracks (splice g X) l u d ∧
      ∀ r, ((diag g v).via r).Sight Set.univ (splice g X) := by
  have L' : ∀ᶠ g in A.diagonal, ∀ j : ℕ, ∀ r,
      ((diag g v).via r).Full (0,0-j) (splice g X) (d+j*l) := by
    refine eventually_countable_forall.mpr fun j => diag_full_broad (fun i r => ?_)
    simpa using Vertical.World.Val.full ((k i r).left (0-j) (by simp))
  have R : ∀ᶠ g in A.diagonal, ∀ j : ℕ, ∀ r,
      ((diag g v).via r).Full (0,0+j) (splice g X) (d-j*u) := by
    refine eventually_countable_forall.mpr fun j => diag_full_broad (fun i r => ?_)
    simpa using Vertical.World.Val.full ((k i r).right (0+j) (by simp))
  filter_upwards [diag_seen h,L',R] with g s p q
  exact ⟨fun r => ⟨((s r).mono (Set.subset_univ _)).left fun j =>
        (p j r).val ((s r).liveAt (Set.mem_univ _)),
      ((s r).mono (Set.subset_univ _)).right fun j =>
        (q j r).val ((s r).liveAt (Set.mem_univ _))⟩, s⟩

lemma diag_segments {a : Apt N} {h : Price}
    (k : ∀ i, (v i).Tracks (X i) l u d)
    (hs : ∀ i r, ((v i).via r).Secured a (X i) (vert 0 d + ((i:ℝ)+1) • h)) :
    ∀ᶠ g in A.diagonal, (diag g v).Tracks (splice g X) l u d →
      (diag g v).AllRay a (splice g X) h := by
  have hx : ∀ᶠ g in A.diagonal, ∀ n : ℕ, ∀ r,
      ((diag g v).via r).Secured a (splice g X) (vert 0 d + (n:ℝ) • h) := by
    refine eventually_countable_forall.mpr fun n => diag_read_broad ?_
    filter_upwards [eventually_ge_atTop n] with i hi r
    exact Vertical.World.shorter ((k i r).live 0) ((k i r).baseline a) (hs i r)
      (Nat.cast_nonneg n) ((Nat.cast_le.mpr hi).trans (lt_add_one _).le)
  filter_upwards [hx] with g hx hk
  refine ⟨vert 0 d,fun r z hz => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt z
  exact Vertical.World.shorter ((hk r).live 0) ((hk r).baseline a) (hx n r) hz hn.le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World
