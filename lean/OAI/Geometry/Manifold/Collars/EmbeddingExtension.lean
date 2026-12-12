import OAI.Geometry.Manifold.Collars.IncreasingDiffeomorphisms

/-!
A smooth function with positive derivative on a compact interval extends to a diffeomorphism of
the line. Compatible embeddings on a two-set cover glue to an embedding.
-/

namespace OAI.Geometry

noncomputable section

namespace Manifold.Collars.IncreasingDiffeo

open Set Function Filter _root_.Topology
open Skein.FramedFamily

lemma extend_interval {a b : ℝ} (h : a ≤ b) {f : ℝ → ℝ}
    (s : ∀ x ∈ Icc a b, SmoothAt R R f x)
    (d : ∀ x ∈ Icc a b, 0 < deriv f x) :
    ∃ p : IncreasingDiffeo, ∀ x ∈ Icc a b, f =ᶠ[𝓝 x] p := by
  obtain ⟨l, hl⟩ := extend_germ (s a ⟨le_rfl, h⟩) (d _ ⟨le_rfl, h⟩)
  obtain ⟨r, hr⟩ := extend_germ (s b ⟨h, le_rfl⟩) (d _ ⟨h, le_rfl⟩)
  let g x := if x < a then l x else if b < x then r x else f x
  have e : ∀ x ∈ Icc a b, f =ᶠ[𝓝 x] g := by
    intro x hx
    have left : ∀ᶠ y in 𝓝 x, y < a → f y = l y := by
      rcases hx.1.eq_or_lt with rfl|lt
      · exact hl.mono fun _ h _ => h
      exact (eventually_gt_nhds lt).mono fun _ hy g => False.elim (hy.not_gt g)
    have right : ∀ᶠ y in 𝓝 x, b < y → f y = r y := by
      rcases hx.2.eq_or_lt with rfl|lt
      · exact hr.mono fun _ h _ => h
      exact (eventually_lt_nhds lt).mono fun _ hy g => False.elim (hy.not_gt g)
    filter_upwards [left, right] with y hl hr
    dsimp [g]
    split
    · exact hl ‹_›
    split
    · exact hr ‹_›
    rfl
  have lo (x) (hx : x < a) : l x = g x := (ite_eq_left hx).symm
  have hi (x) (hx : b < x) : r x = g x := by simp [g,hx,(h.trans_lt hx).not_gt]
  have p (x) : ContDiffAt ℝ (⊤ : ℕ∞) g x ∧ 0 < deriv g x := by
    rcases lt_or_ge x a with hx|hx
    · have q : l.fn =ᶠ[𝓝 x] g := (eventually_lt_nhds hx).mono lo
      exact ⟨l.smooth.contDiffAt.congr_of_eventuallyEq q.symm, q.deriv_eq ▸ l.speed x⟩
    rcases lt_or_ge b x with hy|hy
    · have q : r.fn =ᶠ[𝓝 x] g := (eventually_gt_nhds hy).mono hi
      exact ⟨r.smooth.contDiffAt.congr_of_eventuallyEq q.symm, q.deriv_eq ▸ r.speed x⟩
    have q := e x ⟨hx, hy⟩
    exact ⟨(contMDiffAt_iff_contDiffAt.mp (s x ⟨hx, hy⟩).atPoint).congr_of_eventuallyEq q.symm,
      q.deriv_eq ▸ d x ⟨hx, hy⟩⟩
  have sm := contDiff_iff_contDiffAt.mpr (fun x => (p x).1)
  exact ⟨⟨g, sm, fun x => (p x).2, sm.continuous.surjective
    (r.top.congr' ((eventually_gt_atTop b).mono hi))
    (l.bot.congr' ((eventually_lt_atBot a).mono lo))⟩, e⟩

end Manifold.Collars.IncreasingDiffeo

end

noncomputable section

namespace Manifold.Collars
open Set Function

variable {n : ℕ} {A B X Y : OrientedManifold n}

structure CompatibleOverlap (a : OrientedEmbedding A X) (b : OrientedEmbedding B X)
    (c : OrientedEmbedding A Y) (d : OrientedEmbedding B Y) : Prop where
  cover : ∀ x, x ∈ range a.f ∨ x ∈ range b.f
  meets : ∀ x y, a.f x = b.f y ↔ c.f x = d.f y

namespace CompatibleOverlap
variable {a : OrientedEmbedding A X} {b : OrientedEmbedding B X}
  {c : OrientedEmbedding A Y} {d : OrientedEmbedding B Y}

lemma iff_of_pair {y : B.X} (x) {z : A.X} (h : a.f z = b.f y) (k : c.f z = d.f y) :
    a.f x = b.f y ↔ c.f x = d.f y := by
  rw [← h, ← k, a.inj.eq_iff, c.inj.eq_iff]

lemma iff_of_neither {y : B.X} (x) (h : b.f y ∉ range a.f) (k : d.f y ∉ range c.f) :
    a.f x = b.f y ↔ c.f x = d.f y :=
  iff_of_false (fun e => h ⟨_, e⟩) (fun e => k ⟨_, e⟩)

open Classical in
private def glue (F : CompatibleOverlap a b c d) (x : X.X) : Y.X :=
  if h : x ∈ range a.f then c.f h.choose else d.f ((F.cover x).resolve_left h).choose

variable (F : CompatibleOverlap a b c d)

private lemma glue_l (x) : F.glue (a.f x) = c.f x := by
  have h := mem_range_self (f := a.f) x
  rw [glue, dite_eq_left h, a.inj h.choose_spec]

private lemma glue_r (x) : F.glue (b.f x) = d.f x := by
  unfold glue
  split
  next h => exact (F.meets ..).mp h.choose_spec
  next h => rw [b.inj ((F.cover _).resolve_left h).choose_spec]

def place : OrientedEmbedding X Y where
  f := F.glue
  preservesOrientation := by
    apply Orientation.positive_of
    intro x
    rcases F.cover x with ⟨x,rfl⟩|⟨x,rfl⟩
    · apply (a.preservesOrientation.pointwise x).of_comp_right
      rw [show F.glue ∘ a.f = c.f from funext F.glue_l]
      exact c.preservesOrientation.pointwise _
    · apply (b.preservesOrientation.pointwise x).of_comp_right
      rw [show F.glue ∘ b.f = d.f from funext F.glue_r]
      exact d.preservesOrientation.pointwise _
  inj := by
    intro x y
    rcases F.cover x with ⟨x,rfl⟩|⟨x,rfl⟩ <;>
      rcases F.cover y with ⟨y,rfl⟩|⟨y,rfl⟩ <;>
      simp only [glue_l, glue_r]
    · exact fun h => congrArg _ (c.inj h)
    · exact (F.meets ..).mpr
    · exact fun h => ((F.meets ..).mpr h.symm).symm
    · exact fun h => congrArg _ (d.inj h)

lemma left (x) : F.place.f (a.f x) = c.f x := F.glue_l x

lemma right (x) : F.place.f (b.f x) = d.f x := F.glue_r x

end CompatibleOverlap
end Manifold.Collars

end

end OAI.Geometry
