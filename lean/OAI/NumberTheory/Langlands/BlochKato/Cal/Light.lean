module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Press
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Jitter
public import OAI.NumberTheory.Langlands.BlochKato.Family
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Light states and rotor laws
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open EN Lab

variable {G : Geo finiteKit} {D : Family G} {A B : Lab finiteKit}

/-- Simultaneous bounds on size and height. -/
structure Light (D : Family G) (K h : ℝ) (x : State G A) : Prop where
  size : dist x 0 ≤ K
  mem : x ∈ (D A).dom
  height : - D A x ≤ h

structure StockLaw (D : Family G) : Prop extends D.Law, D.Adds where
  split {A B : _} {x : State G (prod A B)} : x ∈ (D _).dom →
    splitProj x ∈ (D _).dom ∧ D _ x ≤ D _ (splitProj x)


variable {K h K' h' : ℝ} {x y : State G A}

lemma Light.weaken (hx : Light D K h x) (a : K ≤ K') (b : h ≤ h') :
    Light D K' h' x := ⟨hx.size.trans a,hx.mem,hx.height.trans b⟩

lemma Light.interp' (hx : Light D K h x) (hy : Light D K' h' y)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    Light D ((1-s)*K + s*K') ((1-s)*h + s*h') (interp x y s) := by
  have hs1 := sub_nonneg.mpr hs'
  refine ⟨(dist_interp_le _ _ _ hs hs').trans (add_le_add
    (mul_le_mul_of_nonneg_left hx.size hs1) (mul_le_mul_of_nonneg_left hy.size hs)),
    (D A).concave.1 hx.mem hy.mem hs hs',?_⟩
  linarith only [(D A).concave.2 hx.mem hy.mem hs hs',mul_le_mul_of_nonneg_left hx.height hs1,
    mul_le_mul_of_nonneg_left hy.height hs]

lemma Light.interp (hx : Light D K h x) (hy : Light D K h y)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    Light D K h (interp x y s) := (hx.interp' hy hs hs').weaken (by linarith) (by linarith)

namespace StockLaw
variable (H : StockLaw D)
include H

lemma light_anchor (A : Lab finiteKit) (t) :
    Light D (dist (anchor G A t) 0) 0 (anchor G A t) :=
  ⟨le_rfl,(H.anchor A t).1,by rw [(H.anchor A t).2, neg_zero]⟩

lemma light_zero (A : Lab finiteKit) : Light D 0 0 (0 : State G A) := by
  simpa using H.light_anchor A 0

lemma light_push (hx : Light D K h x) (e : Gate A B) :
    Light D K h (push e x) where
  size := by rw [← push_zero G e, dist_push]; exact hx.size
  mem := (H.map_push e hx.mem).1
  height := by rw [(H.map_push e hx.mem).2]; exact hx.height

lemma light_tens (hx : Light D K h x) {z : State G B} (hz : Light D K' h' z) :
    Light D (K+K') (h+h') (x ⊗ₑ z) where
  size := by rw [← zero_tens_zero]; exact (dist_tens_le ..).trans (add_le_add hx.size hz.size)
  mem := (H.dom ..).mpr ⟨hx.mem,hz.mem⟩
  height := by rw [H.value hx.mem hz.mem]; linarith only [hx.height,hz.height]

lemma light_proj {z : State G (A.prod B)} (hz : Light D K h z) :
    Light D K h (splitProj z) :=
  ⟨(dist_splitProj_zero_le _).trans hz.size, (H.split hz.mem).1,
    (neg_le_neg (H.split hz.mem).2).trans hz.height⟩

lemma light_unpair {z : State G B} (hx : Light D K h (x ⊗ₑ z)) :
    Light D K h x := by
  obtain ⟨hx₁,hz⟩ := (H.dom ..).mp hx.mem
  refine ⟨(dist_left_le_dist_tens x z 0 0).trans (by rw [zero_tens_zero]; exact hx.size), hx₁,?_⟩
  linarith only [H.nonpos hz, H.value hx₁ hz, hx.height]

lemma light_keep {E F : Type} [Finite E] [Finite F] [Nonempty E] [Nonempty F]
    {z : Node G (E × F)} (hz : Light D K h z) :
    Light D K h (keep z) :=
  H.light_unpair (H.light_proj (A := ofFinite E) (B := ofFinite F) hz)

variable [IsCone G]

lemma light_dilate (hx : Light D K h x) {r} (hr : 0 ≤ r) :
    Light D (r*K) (r*h) (dilate r x) where
  size := by rw [dist_dilate_zero _ hr]; exact mul_le_mul_of_nonneg_left hx.size hr
  mem := (H.map_dilate hx.mem hr).1
  height := by rw [(H.map_dilate hx.mem hr).2, ← mul_neg]; exact mul_le_mul_of_nonneg_left hx.height hr

lemma light_add (hx : Light D K h x) (hy : Light D K' h' y) :
    Light D (K+K') (h+h') (coneAdd x y) :=
  (H.light_dilate (hx.interp' hy (s := 1/2) (by norm_num) (by norm_num)) (r := 2) (by norm_num)).weaken
    (by linarith) (by linarith)

end StockLaw

/-- Rotation system. -/
abbrev Rotor (G : Geo finiteKit) :=
  ∀ (A B : Lab finiteKit), Jitter (State G (prod A B))

structure RotorLaw (D : Family G) (J : Rotor G) : Prop where
  projects {A B : _} (x : State G (prod A B)) : (J A B).Projects x (splitProj x)
  rotate {A B : _} (k) {a b} {x : State G (prod A B)} (hx : Light D a b x) :
    Light D a b ((J A B).j k x)
  comm {A B : _} (e : Gate A A) (f : Gate B B) (k) (x) :
    push (e.prod f) ((J A B).j k x) = (J A B).j k (push (e.prod f) x)

end OAI.NumberTheory.Langlands.BlochKato.Cal
