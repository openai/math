module

public import OAI.NumberTheory.HeckeWeil.Prism.FeatureAPI

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open T
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)

variable {A B C : Type}

/-- Moving sites. -/
abbrev Stops := Site × Site

/-- Affine path. -/
def Stops.run (t : ℝ) (a : Stops) := (1 - t) • a.1 + t • a.2

lemma Stops.aff (a : Stops) (u v t : ℝ) :
    a.run ((1 - t) * u + t * v) = (1 - t) • a.run u + t • a.run v := by
  unfold run
  module

/-- Affine motion of a score. -/
def Traces (s : ℝ → ℝ) : Prop :=
  ∀ u v t, s ((1 - t) * u + t * v) = (1 - t) * s u + t * s v

/-- Packet path. -/
structure Track (A : Type) where
  /-- Words, independent of time. -/
  X : Type
  /-- View indexed by tracks of sites. -/
  v : View Stops X
  sep : v.Separates
  /-- Scores over time. -/
  s : ℝ → X → ℝ
  hs : ∀ t, v.Score (s t)
  aff : ∀ x, Traces (s · x)
  /-- Entries, independent of time. -/
  val : X → A

namespace Track

/-- At time t but recording site itineraries. -/
@[reducible] def spot (r : Track A) (t : ℝ) : Feature Stops A where
  X := r.X
  v := r.v
  sep := r.sep
  s := r.s t
  hs := r.hs t
  val := r.val

/-- At time t after site placement. -/
@[reducible] def run (r : Track A) (t : ℝ) : Feat A :=
  (r.spot t).move (Stops.run t)

end Track

/-- Moves along one track. -/
def Moves (F : ℝ → Feat A) : Prop := ∃ r : Track A, r.run = F

lemma Feature.mk_view {S X : Type} {v w : View S X} {hv hw} {s} {p q} {val : X → A}
    (h : ∀ a x y, v.rel a x y ↔ w.rel a x y) :
    Feature.mk X v hv s p val = Feature.mk X w hw s q val := by
  obtain rfl := View.ext h; rfl

namespace Moves

lemma const (F : Feat A) : Moves (fun _ => F) := by
  let R := F.move fun a => (a, a)
  refine ⟨⟨R.X, R.v, R.sep, fun _ => R.s, fun _ => R.hs,
    fun _ _ _ _ => by ring, R.val⟩, funext fun t => Feature.mk_view ?_⟩
  have e (a : Site) : Stops.run t (a, a) = a := by rw [Stops.run]; dsimp; module
  refine fun a x y => ⟨fun h => h (a, a) (e a) a rfl, ?_⟩
  rintro h _ rfl b rfl
  simpa [e] using h

variable {F : ℝ → Feat A} {G : ℝ → Feat B}

lemma map (h : Moves F) (f : A → B) : Moves (fun t => (F t).map f) := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨{ r with val := f ∘ r.val }, rfl⟩

lemma shift (h : Moves F) {c} (hc : Traces c) : Moves (fun t => (F t).shift (c t)) := by
  obtain ⟨r, rfl⟩ := h
  refine ⟨{ r with
    s := fun t x => r.s t x + c t
    hs := fun t => (r.hs t).add (.const _)
    aff := fun x u v t => by linear_combination r.aff x u v t + hc u v t }, rfl⟩

lemma atom {σ : ℝ → Site} (a : Stops) (ha : ∀ t, σ t = a.run t)
    {I : Type} {s : ℝ → I → ℝ} (hs : ∀ i, Traces (s · i)) (val : I → A) :
    Moves (fun t => .atom (σ t) (s t) val) := by
  let R (t) := Feature.atom a (s t) val
  refine ⟨⟨I, (R 0).v, (R 0).sep, s, fun t => (R t).hs, hs, val⟩,
    funext fun t => Feature.mk_view ?_⟩
  refine fun b _ _ => ⟨fun h e => h a ?_ rfl, fun h b' h' e => h ?_⟩
  · rw [← ha, e]
  · rw [ha, ← h', e]

lemma both (h : Moves F) (k : Moves G) (f : A → B → C) :
    Moves (fun t => (F t).both (G t) f) := by
  obtain ⟨r, rfl⟩ := h
  obtain ⟨g, rfl⟩ := k
  let R (t) := (r.spot t).both (g.spot t) f
  refine ⟨⟨_, (R 0).v, (R 0).sep, fun t x => r.s t x.1 + g.s t x.2, fun t => (R t).hs,
    fun x u v t => by linear_combination r.aff x.1 u v t + g.aff x.2 u v t, (R 0).val⟩,
    funext fun t => Feature.mk_view ?_⟩
  exact fun _ _ _ => ⟨fun h => ⟨fun a e => (h a e).1, fun a e => (h a e).2⟩,
    fun h a e => ⟨h.1 a e, h.2 a e⟩⟩

lemma mul [Mul A] (h : Moves F) {G : ℝ → Feat A} (k : Moves G) :
    Moves (fun t => F t * G t) :=
  h.both k (· * ·)

lemma pi {I : Type} [Fintype I] {U : I → Type} {f : ∀ i, ℝ → Feat (U i)}
    (h : ∀ i, Moves (f i)) : Moves (fun t => .pi fun i => f i t) := by
  choose r hr using h
  obtain rfl : f = _ := funext fun i => (hr i).symm
  let R (t) := Feature.pi fun i => (r i).spot t
  refine ⟨⟨_, (R 0).v, (R 0).sep, fun t x => ∑ i, (r i).s t (x i), fun t => (R t).hs,
    ?_, (R 0).val⟩, funext fun t => Feature.mk_view ?_⟩
  · intro x u v t
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (r i).aff (x i) u v t
  · exact fun _ _ _ => ⟨fun h i a e => h a e i, fun h a e i => h i a e⟩

lemma prod {I : Type} [Fintype I] [CommMonoid A] {f : I → ℝ → Feat A}
    (h : ∀ i, Moves (f i)) : Moves (fun t => .prod fun i => f i t) :=
  (pi h).map fun x => ∏ i, x i

lemma chord {K : Type} [Field K] {T : Tariff K} [Quiet T] [SaleAPI]
    (P : Price Site T) {F : ℝ → Feat K} (h : Moves F)
    (u v : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    sale P (F ((1 - t) * u + t * v)) ≤
      ((1 - t : ℝ) : EReal) * sale P (F u) + t * sale P (F v) := by
  obtain ⟨r, rfl⟩ := h
  unfold Track.run
  rw [funext fun a => Stops.aff a u v t]
  exact sale_chord (P := P) (r.spot _) (r.hs u) (r.hs v)
    (sub_nonneg.mpr ht.2) ht.1 (by ring)
    (fun x => r.aff x u v t) (Stops.run u) (Stops.run v)

end Moves

end OAI.NumberTheory.HeckeWeil.Prism
