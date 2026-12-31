module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JV

/-! # Tests sufficient for the line-jet laws

We give ring-level tests for line jets. In particular, the degree estimates
are tested just on rectangle inputs and phrased in terms of unary and binary
operations on the same ambient object (no changes of aperture).
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

universe u v

variable {A : Type} [CommRing A]

namespace LineTest

variable {S : Type u} [Ring S] (X Y : ℝ → S)

/-- Low total-degree estimate on rectangles, as equations. -/
def Below (f : S) (r : ℝ) : Prop :=
  ∀ s t u v, s+t+r ≤ u+v →
    (1 - Y v) * ((1 - X u) * (f * (X s * Y t))) = 0

/-- High total-degree estimate on rectangles. -/
def Above (f : S) : Prop :=
  ∀ s t u v, u+v ≤ s+t →
    Y v * (X u * (f * ((1 - X s) * (1 - Y t)))) = 0

end LineTest

open LineTest

/-- Sufficient tests in the operator ring.
Here X, Y are unary readings, H the line readings, L, M the apertures. -/
structure LineTest {S : Type u} [Ring S]
    (X Y H : A → ℝ → S) (L M : ℝ) : Prop where
  nest (a s t) : H a s * H a t = H a (min s t)
  low (a s) : X 0 s * H a s = H a s
  section_low (a s) : H a s * X 0 s = X 0 s
  below (a s) : Below (X 0) (Y 0) (H a s) 0
  above (s) : Above (X 0) (Y 0) (H 0 s)
  drop (a b s t) : Below (X 0) (Y 0) (H b t * (1 - H a s)) (-s + t)
  contact (a b s t u) : t+u ≤ s →
    X a t * (Y b u * ((1 - H (a-b) s) * Y 0 (M-L))) = 0
  reciprocal (a b s t u) : t+u ≤ s →
    Y b u * (H (a-b) t * ((1 - X a s) * Y 0 (M-L))) = 0

namespace LineTest

section Ring

variable {S : Type u} [Ring S] {X Y H : A → ℝ → S} {L M : ℝ}

theorem map {T : Type v} [Ring T] (h : LineTest X Y H L M) (f : S →+* T) :
    LineTest (fun a t => f (X a t)) (fun a t => f (Y a t))
      (fun a t => f (H a t)) L M where
  nest _ _ _ := by rw [← map_mul,h.nest]
  low _ _ := by rw [← map_mul,h.low]
  section_low _ _ := by rw [← map_mul,h.section_low]
  below a b s t u v hd := by
    simpa only [map_mul,map_sub,map_one,map_zero] using congrArg f (h.below a b s t u v hd)
  above b s t u v hd := by
    simpa only [map_mul,map_sub,map_one,map_zero] using congrArg f (h.above b s t u v hd)
  drop a b l k s t u v hd := by
    simpa only [map_mul,map_sub,map_one,map_zero] using congrArg f (h.drop a b l k s t u v hd)
  contact a b s t u hd := by
    simpa only [map_mul,map_sub,map_one,map_zero] using congrArg f (h.contact a b s t u hd)
  reciprocal a b s t u hd := by
    simpa only [map_mul,map_sub,map_one,map_zero] using congrArg f (h.reciprocal a b s t u hd)

theorem of_maps {ι : Type*} {T : ι → Type v} [∀ i, Ring (T i)]
    (f : ∀ i, S →+* T i)
    (hf : ∀ {x y}, (∀ i, f i x = f i y) → x = y)
    (h : ∀ i, LineTest (fun a t => f i (X a t)) (fun a t => f i (Y a t))
      (fun a t => f i (H a t)) L M) :
    LineTest X Y H L M where
  nest a s t := hf fun i => by rw [map_mul]; exact (h i).nest a s t
  low a s := hf fun i => by rw [map_mul]; exact (h i).low a s
  section_low a s := hf fun i => by rw [map_mul]; exact (h i).section_low a s
  below a b s t u v hd := hf fun i => by
    simpa only [map_mul,map_sub,map_one,map_zero] using (h i).below a b s t u v hd
  above b s t u v hd := hf fun i => by
    simpa only [map_mul,map_sub,map_one,map_zero] using (h i).above b s t u v hd
  drop a b l k s t u v hd := hf fun i => by
    simpa only [map_mul,map_sub,map_one,map_zero] using (h i).drop a b l k s t u v hd
  contact a b s t u hd := hf fun i => by
    simpa only [map_mul,map_sub,map_one,map_zero] using (h i).contact a b s t u hd
  reciprocal a b s t u hd := hf fun i => by
    simpa only [map_mul,map_sub,map_one,map_zero] using (h i).reciprocal a b s t u hd

end Ring

open Sweep

variable {R V : Type} [Ring R] [AddCommGroup V] [Module R V]
variable {X Y : Sweep R V} {L M r d : ℝ} {f : Module.End R V} {v : V}

theorem Below.of_rect (hx : Sweeping X L) (hy : Sweeping Y M) (h : X.Compatible Y)
    (act : ∀ s t v, v ∈ X.low s → v ∈ Y.low t → f v ∈ X.below Y (s+t+r)) :
    Below X Y f r := by
  intro s t u v hd
  apply LinearMap.ext
  intro a
  let b := X s (Y t a)
  have hb' : b ∈ Y.low t := (h.atCut s).low (hy.low t a)
  have hb := act s t b (hx.low _ _) hb'
  exact Y.rest_zero.mpr (mem_below.mp hb u v hd)

theorem Above.of_rect (hx : Sweeping X L) (hy : Sweeping Y M) (h : X.Compatible Y)
    (act : ∀ s t v, v ∈ X.high s → v ∈ Y.high t → f v ∈ X.above Y (s+t)) :
    Above X Y f := by
  intro s t u v hd
  apply LinearMap.ext
  intro a
  let b := X.rest s (Y.rest t a)
  have hb' : b ∈ Y.high t := (h.rest s).high (hy.high t a)
  have hb := act s t b (hx.high _ _) hb'
  exact mem_above.mp hb u v hd

theorem Below.act (h : Below X Y f r) (hx : Sweeping X L) (hy : Sweeping Y M)
    (hL : 0 ≤ L) (hxy : X.Compatible Y) (sm : Y.Smooth)
    (hv : v ∈ X.below Y d) : f v ∈ X.below Y (d+r) := by
  apply sm.below_of_rect hy hx hL hxy f r _ hv
  intro s t w hs ht
  rw [mem_below]
  intro i j hd
  rw [← Y.rest_zero, ← mem_low.mp hs, ← mem_low.mp ht]
  exact LinearMap.congr_fun (h s t i j hd) w

theorem Above.act (h : Above X Y f) (hx : Sweeping X L) (hy : Sweeping Y M)
    (hL : 0 ≤ L) (hxy : X.Compatible Y) (sm : Y.Smooth)
    (hv : v ∈ X.above Y d) : f v ∈ X.above Y d := by
  rw [← add_zero d]
  apply sm.above_of_rect hy hx hL hxy f 0 _ hv
  intro s t w hs ht
  rw [mem_above,add_zero]
  intro i j hd
  rw [← X.rest_fix.mpr hs, ← Y.rest_fix.mpr ht]
  exact LinearMap.congr_fun (h s t i j hd) w

variable {p : Pens A R V} {x y : ℕ}

theorem lineJet {H : A → Sweep R V}
    (h : LineTest (fun a => p.read x a) (fun a => p.read y a) (fun a => H a)
      (aperture x) (aperture y))
    (hp : PenLaws p) (hne : x ≠ y) (sm : (p.cut y).Smooth) :
    LineJet p x y H := by
  have hx := hp.sweep x 0
  have hy := hp.sweep y 0
  have hxy := hp.compatible hne 0 0
  have hL := (aperture_pos x).le
  constructor
  · intro c
    refine ⟨?_, ?_, h.nest c⟩
    · intro t ht
      have e := h.low c t
      rw [hx.bot ht,zero_mul] at e
      exact e.symm
    · intro t ht
      have e := h.section_low c t
      rwa [hx.top ht,mul_one] at e
  · intro c t
    apply le_antisymm
    · intro v hv
      rw [← mem_low.mp hv]
      exact LinearMap.congr_fun (h.low c t) v
    · intro v hv
      rw [← mem_low.mp hv]
      exact LinearMap.congr_fun (h.section_low c t) v
  · intro c t v d hd
    rw [← add_zero d]
    exact Below.act (h.below c t) hx hy hL hxy sm hd
  · intro t v d hd
    exact Above.act (h.above t) hx hy hL hxy sm hd
  · intro c s v d c' t hd he
    rw [sub_eq_add_neg,add_assoc]
    have hw : v ∈ (H c).high s := he
    rw [← (H c).rest_fix.mpr hw, ← Module.End.mul_apply]
    exact Below.act (h.drop c c' s t) hx hy hL hxy sm hd
  · intro a b v s t u hy he hd
    have hw : v ∈ (H (a-b)).high s := he
    rw [← (H (a-b)).rest_fix.mpr hw, ← mem_low.mp hy]
    exact LinearMap.congr_fun (h.contact a b s t u hd) v
  · intro a b v s t u hy he hd
    have hw : v ∈ (p.read x a).high s := he
    rw [← (p.read x a).rest_fix.mpr hw, ← mem_low.mp hy]
    exact LinearMap.congr_fun (h.reciprocal a b s t u hd) v

end LineTest

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
