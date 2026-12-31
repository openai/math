module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Arcs.Conclusion
public import OAI.NumberTheory.Langlands.BlochKato.Price.SpaceAPI
import OAI.NumberTheory.Langlands.SpaceAlong

/-!
# Segment uniqueness from a coupling bound
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Arcs

variable {k : Type} [NormedField k] [IsUltrametricDist k]

def Bend (k : Type) [NormedField k] [IsUltrametricDist k] : Prop :=
  ∀ {I : Type} {S : Set I} {p : Profile k I}, p.Space S →
    ∀ (a b c d x y : S) {u t : ℝ}, u ≤ t → Spot p a b x u → Spot p c d y t →
      p.dist x y ≤ (1 - t) * p.dist a c + (t - u) * p.dist a d + u * p.dist b d

namespace Bend

variable {I : Type} {S : Set I} {p : Profile k I}

lemma convexity (B : Bend k) (hp : p.Space S)
    (a b c d x y : S) {t} (hx : Spot p a b x t) (hy : Spot p c d y t) :
    p.dist x y ≤ (1 - t) * p.dist a c + t * p.dist b d := by
  simpa using B hp a b c d x y le_rfl hx hy

variable [SpaceAPI]

lemma distance (B : Bend k) (hp : p.Space S)
    (a b x y : S) {u t} (le : u ≤ t)
    (hx : Spot p a b x u) (hy : Spot p a b y t) :
    p.dist x y = (t - u) * p.dist a b := by
  apply le_antisymm
  · simpa [hp.geo.dist_self a.2, hp.geo.dist_self b.2] using B hp a b a b x y le hx hy
  · have h := hp.geo.triangle a.2 x.2 y.2
    rw [hx.left, hy.left] at h
    rw [sub_mul]
    linarith

/-- Width on a finite subset of a line. -/
private lemma span (hp : p.Space S) (f : I → ℝ)
    {F : Finset I} (hf : Active S F)
    (line : ∀ x ∈ F, ∀ y ∈ F, f x ≤ f y → p.dist x y = f y - f x) :
    ∃ x ∈ F, ∃ y ∈ F, f x ≤ f y ∧ p.width F ≤ f y - f x := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    obtain ⟨z, hz, min⟩ := Finset.exists_min_image F f hf.1
    let G := F.erase z
    have sub : G ⊂ F := Finset.erase_ssubset hz
    have e : insert z G = F := Finset.insert_erase hz
    rcases G.eq_empty_or_nonempty with empty|ne
    · refine ⟨z, hz, z, hz, le_rfl, ?_⟩
      rw [← e, empty]
      simp [hp.geo.singleton (hf.2 hz)]
    have hg : Active S G := ⟨ne, fun _ h => hf.2 (sub.1 h)⟩
    obtain ⟨x, hx, y, hy, -, h⟩ := ih G sub hg
      (fun x hx y hy => line x (sub.1 hx) y (sub.1 hy))
    refine ⟨z, hz, y, sub.1 hy, min _ (sub.1 hy), ?_⟩
    have patch : Active S {z, x} := by
      simp [Active, Set.insert_subset_iff, hf.2 hz, hg.2 hx]
    have t := hp.geo.union patch hg ⟨x, by simp [hx]⟩
    rw [Finset.insert_union, Finset.singleton_union, Finset.insert_eq_of_mem hx, e,
      ← Profile.dist, line z hz x (sub.1 hx) (min _ (sub.1 hx))] at t
    linarith

end Bend

omit [IsUltrametricDist k] in
lemma Spot.map {I J : Type} {p : Profile k I} {a b x t}
    (h : Spot p a b x t) {r : Profile k J} {f : I → J}
    (e : r.pull f = p) :
    Spot r (f a) (f b) (f x) t := by
  subst p
  exact ⟨h.mem, by simpa [Profile.pull_dist] using h.left,
    by simpa [Profile.pull_dist] using h.right⟩

variable [SpaceAPI]

theorem segment_of_bend (B : Bend k) : SegmentLaw k where
  tuple {I J L S T p q} hp hq a b c d edge t x y hx hy := by
    obtain ⟨r, hr, hl, hg, eq⟩ := hp.atlas.join hq _ _
      (fun i => by cases i; exact a.2; exact b.2)
      (fun i => by cases i; exact c.2; exact d.2) edge
    rw [← hl, ← hg, hr.atlas.comp, hr.atlas.comp]
    let U := Sum.inl '' S ∪ Sum.inr '' T
    let l (z : S) : U := ⟨.inl z, Or.inl ⟨_, z.2, rfl⟩⟩
    let g (z : T) : U := ⟨.inr z, Or.inr ⟨_, z.2, rfl⟩⟩
    refine hr.tuple_eq (fun i => (l (x i)).2) (fun i => (g (y i)).2) fun i => ?_
    have h := B.convexity hr (l a) (l b) (g c) (g d) (l (x i)) (g (y i))
      ((hx i).map hl) ((hy i).map hg)
    have hc : r.dist (l a) (g c) = 0 := eq false
    have hd : r.dist (l b) (g d) = 0 := eq true
    rw [hc, hd, mul_zero, mul_zero, add_zero] at h
    exact h.antisymm (hr.geo.dist_nonneg (l _).2 (g _).2)
  distance hp := B.distance hp
  convexity hp := B.convexity hp
  width {I S p} hp a b {F} hf all := by
    classical
    have small (x) (hx : x ∈ F) (y) (hy : y ∈ F) : p.dist x y ≤ p.width F := by
      refine hp.geo.mono ?_ hf (by simp [Finset.insert_subset_iff, hx, hy])
      simp [Active, Set.insert_subset_iff, hf.2 hx, hf.2 hy]
    refine ⟨?_, small⟩
    have line (x) (hx : x ∈ F) (y) (hy : y ∈ F)
        (le : p.dist a x ≤ p.dist a y) : p.dist x y = p.dist a y - p.dist a x := by
      obtain ⟨u, hu⟩ := all x hx
      obtain ⟨t, ht⟩ := all y hy
      rw [hu.left, ht.left] at le ⊢
      rcases le_total u t with h|h
      · rw [← sub_mul]
        exact B.distance hp a b ⟨_, hf.2 hx⟩ ⟨_, hf.2 hy⟩ h hu ht
      · have e : p.dist y x = (u - t) * p.dist a b :=
          B.distance hp a b ⟨_, hf.2 hy⟩ ⟨_, hf.2 hx⟩ h ht hu
        rw [p.dist_comm x y]
        linarith [hp.geo.dist_nonneg (hf.2 hy) (hf.2 hx)]
    obtain ⟨x, hx, y, hy, l, h⟩ := Bend.span hp (p.dist a) hf line
    exact ⟨x, hx, y, hy, (small x hx y hy).antisymm' (by rw [line x hx y hy l]; exact h)⟩

variable {φ : Profile k ℝ} {s : ℝ} {p : Profile k ℝ} {T : Set ℝ}

namespace Piece

lemma dist_le_eq (P : Piece φ s T p) {i j} (hi : i ∈ T) (hj : j ∈ T) (le : i ≤ j) :
    p.dist i j = s * (j - i) := by
  rcases le.eq_or_lt with rfl|lt
  · simp [P.space.geo.dist_self hi]
  exact P.dist hi hj lt

lemma spot (P : Piece φ s T p) (hT : Knots T) {x} (hx : x ∈ T) :
    Spot p 0 1 x x where
  mem := hT.sub hx
  left := by
    rw [P.dist_le_eq hT.zero hx (hT.sub hx).1, P.dist hT.zero hT.one zero_lt_one]
    ring
  right := by
    rw [P.dist_le_eq hx hT.one (hT.sub hx).2, P.dist hT.zero hT.one zero_lt_one]
    ring

omit [SpaceAPI] in
lemma edge (P : Piece φ s T p) :
    p.pull (ends 0 1) = φ.pull (ends 0 1) := by
  rw [← P.endpoints, p.face_pull (by intro i; cases i <;> simp [ends])]

end Piece

omit [SpaceAPI] in
lemma knots : Knots knotsAll :=
  ⟨Set.Subset.rfl, ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩

lemma prescribed (law : SegmentLaw k) (seg : Segment φ s p)
    {I L : Type} {S : Set I} {q : Profile k I} (hq : q.Space S)
    (a b : S) (edge : q.pull (ends a.val b.val) = φ.pull (ends 0 1))
    (t : L → ℝ) (x : L → S) (hx : ∀ i, Spot q a b (x i) (t i)) :
    q.pull (fun i => (x i).val) = p.pull t :=
  law.tuple hq seg.space a b ⟨_, knots.zero⟩ ⟨_, knots.one⟩
    (edge.trans seg.edge.symm)
    t x (fun i => ⟨t i, (hx i).mem⟩) hx (fun i => seg.spot knots (hx i).mem)

lemma face (law : SegmentLaw k) (seg : Segment φ s p)
    {q} (piece : Piece φ s T q) (hT : Knots T) :
    q = p.cut T := by
  classical
  let x (i : ℝ) : T := if h : i ∈ T then ⟨i, h⟩ else ⟨_, hT.zero⟩
  let t (i : ℝ) := (x i).val
  have e : q.pull t = p.pull t :=
    prescribed law seg piece.space ⟨_, hT.zero⟩ ⟨_, hT.one⟩ piece.edge
      t x (fun i => piece.spot hT (x i).2)
  have h : Set.EqOn t id T := fun i hi => by simp [t, x, hi]
  have e' := congrArg (fun z => z.cut T) e
  rwa [q.pull_congr h, p.pull_congr h, q.pull_id, p.pull_id, piece.space.cut] at e'

end Arcs
end OAI.NumberTheory.Langlands.BlochKato.Price
