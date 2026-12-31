module

public import OAI.NumberTheory.Langlands.Concave.ConcaveSame
public import OAI.NumberTheory.Langlands.Concave.MoreauSlope
public import OAI.NumberTheory.Langlands.CenterDefs
import OAI.NumberTheory.Langlands.CAT0Projection
import Mathlib.Tactic.Positivity

/-!
# Maps carrying concave functions

The level comparison is equivalent to envelope comparison at all times.
Equality transports proximal points; in particular this applies to sections
admitting retractions. For projection we characterize level comparison
by invariance under the proximal maps.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Concave

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

/-- A contraction respecting objective levels. -/
structure Carries (f : Concave X) (g : Concave Y) (e : X → Y) : Prop where
  dist_le : ∀ x y, dist (e x) (e y) ≤ dist x y
  mem : ∀ ⦃x⦄, x ∈ f.dom → e x ∈ g.dom
  le : ∀ ⦃x⦄, x ∈ f.dom → f x ≤ g (e x)

variable {f : Concave X} {g : Concave Y} {e : X → Y} {t : ℝ}

lemma Carries.comp {h : Concave Z} {d : Y → Z} (hd : Carries g h d) (he : Carries f g e) :
    Carries f h (d ∘ e) :=
  ⟨fun _ _ ↦ (hd.dist_le ..).trans (he.dist_le ..),
   fun _ hx ↦ hd.mem (he.mem hx), fun _ hx ↦ (he.le hx).trans (hd.le (he.mem hx))⟩

variable [CAT0 X] [CAT0 Y] [CompleteSpace X] [CompleteSpace Y]

omit [CAT0 X] [CompleteSpace X] [CompleteSpace Y] in
lemma Carries.M_le (h : Carries f g e) (ht : 0 < t) (x : X) : f.M t x ≤ g.M t (e x) := by
  apply f.M_le
  intro y hy
  apply le_trans _ (g.le_M ht (e x) (h.mem hy))
  gcongr
  · exact h.le hy
  · exact h.dist_le x y

omit [CompleteSpace X] in
lemma carries_of_M_le (hd : ∀ x y, dist (e x) (e y) ≤ dist x y)
    (h : ∀ t, 0 < t → ∀ x, f.M t x ≤ g.M t (e x)) : Carries f g e := by
  have H (x) (hx : x ∈ f.dom) : e x ∈ g.dom ∧ f x ≤ g (e x) :=
    g.recover fun t ht ↦ (f.le_M_self ht hx).trans (h t ht x)
  exact ⟨hd, fun _ hx ↦ (H _ hx).1, fun _ hx ↦ (H _ hx).2⟩

lemma same_of_M {f' : Concave X} (h : ∀ t, 0 < t → ∀ x, f.M t x = f'.M t x) :
    f.Same f' := by
  rw [same_iff_levels]
  intro x a
  rw [f.recover_iff, f'.recover_iff]
  exact forall_congr' fun t ↦ forall_congr' fun ht ↦ by rw [h t ht x]

lemma Carries.prox_of_ge (h : Carries f g e) (ht : 0 < t) {x : X}
    (he : g.M t (e x) ≤ f.M t x) :
    g.prox t (e x) = e (f.prox t x) := by
  apply g.prox_eq ht _ (h.mem (f.prox_mem ht x))
  apply he.trans
  rw [f.M_eq ht x]
  gcongr
  · exact h.le (f.prox_mem ht x)
  · exact h.dist_le ..

lemma Carries.fixed_prox {d : X → X} (h : Carries f f d) (ht : 0 < t)
    {x : X} (hx : d x = x) : d (f.prox t x) = f.prox t x := by
  rw [← h.prox_of_ge ht (by rw [hx]), hx]

variable {d : Y → X} {x : X}

omit [CompleteSpace X] [CompleteSpace Y] in
lemma Carries.M_round (h : Carries f g e) (hd : Carries g f d) (hx : d (e x) = x)
    (ht : 0 < t) : g.M t (e x) = f.M t x :=
  le_antisymm (by simpa only [hx] using hd.M_le ht (e x)) (h.M_le ht x)

lemma Carries.prox_round (h : Carries f g e) (hd : Carries g f d) (hx : d (e x) = x)
    (ht : 0 < t) : g.prox t (e x) = e (f.prox t x) :=
  h.prox_of_ge ht (h.M_round hd hx ht).le

omit [CAT0 X] [CAT0 Y] [CompleteSpace X] [CompleteSpace Y] in
lemma Carries.slopeLe_round (h : Carries f g e) (hd : Carries g f d) (hx : d (e x) = x)
    {s : ℝ} (hs : f.SlopeLe x s) : g.SlopeLe (e x) s := by
  refine ⟨h.mem hs.mem, hs.nonneg, fun y hy ↦ ?_⟩
  have hle : dist x (d y) ≤ dist (e x) y := by simpa only [hx] using hd.dist_le (e x) y
  exact (sub_le_sub (hd.le hy) (h.le hs.mem)).trans
    ((hs.le (hd.mem hy)).trans (mul_le_mul_of_nonneg_left hle hs.nonneg))

lemma le_of_proj_invariant {s : Set X} {p : X} (hp : IsGeoProj s x p)
    (h : ∀ t, 0 < t → f.prox t p ∈ s) (hx : x ∈ f.dom) :
    p ∈ f.dom ∧ f x ≤ f p := by
  apply f.recover
  intro t ht
  apply le_trans _ (f.gap ht p hx)
  rw [sub_add, le_sub_self_iff, sub_nonpos,
    dist_comm p x, dist_comm (f.prox t p) x]
  gcongr
  exact hp.min (h t ht)

lemma carries_geoProj_iff {s : Set X}
    (hs : GeoConvex s) (hc : IsComplete s) (hne : s.Nonempty) :
    Carries f f (geoProj s) ↔ ∀ t, 0 < t → ∀ x ∈ s, f.prox t x ∈ s := by
  constructor
  · intro h t ht x hx
    rw [← h.fixed_prox ht (geoProj_of_mem hx)]
    exact (hs.isGeoProj hc hne _).mem
  · intro h
    have pr := hs.isGeoProj hc hne
    have H (x) (hx : x ∈ f.dom) :=
      le_of_proj_invariant (pr x) (fun t ht ↦ h t ht _ (pr x).mem) hx
    exact ⟨fun x y ↦ (pr x).dist_le (pr y), fun _ hx ↦ (H _ hx).1, fun _ hx ↦ (H _ hx).2⟩

end OAI.NumberTheory.Langlands.Concave
