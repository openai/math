module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Light
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Jitter.JitterTab

/-!
# Mist

Fog calculations for drift and heat using a quantitative average
isometry assumption. The assumption is only for fixed pairs, not
pairs chosen after seeing the fog.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open EN Lab MeasureTheory

variable {G : Geo finiteKit} {A B : Lab finiteKit}

namespace Fog

/-- Amount a pair might wobble in interpolation, in CAT shadows. -/
def wobble (d : Fog G) (x y : State G A) := Real.sqrt (dist x y ^ 2 - d.gap x y ^ 2)

lemma wobble_push (d : Fog G) (e : Gate A B) (x y) :
    d.wobble (push e x) (push e y) = d.wobble x y := by
  rw [wobble, wobble, dist_push, iso]

lemma dist_le (d : Fog G) (x y : State G A) :
    dist x y ≤ d.gap x y + d.wobble x y := by
  have h : 0 ≤ d.wobble x y := Real.sqrt_nonneg _
  have w : dist x y ^ 2 - d.gap x y ^ 2 ≤ d.wobble x y ^ 2 :=
    (Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ (d.nonneg x y) (d.le x y) 2))).symm.le
  nlinarith only [w,d.nonneg x y,h]

/-- CAT-shadow properties of a fog. -/
structure Soft (J : Rotor G) (d : Fog G) : Prop where
  interp {A : Lab finiteKit} (x y z w : State G A) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    d.gap (interp x y s) (interp z w s) ≤
      (1-s)*d.gap x z + s*d.gap y w + (d.wobble x y + d.wobble z w)
  jitter {A B : Lab finiteKit} (k x y) :
    d.gap ((J A B).j k x) ((J A B).j k y) = d.gap x y
  left {A B : Lab finiteKit} (x y : State G A) (z w : State G B) :
    d.gap x y ≤ d.gap (x ⊗ₑ z) (y ⊗ₑ w)
  longitude {A : Lab finiteKit} (x y : State G A) :
    |lon x - lon y| ≤ Real.sqrt (G.rate A) * d.gap x y

def Duo (d w : Fog G) : Prop :=
  ∀ {A : Lab finiteKit} (x y : State G A), w.gap (dilate 2 x) (dilate 2 y) ≤ 2 * d.gap x y

end Fog

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Small mean wobble. -/
structure Mist (D : Family G) (J : Rotor G) (K h ε : ℝ)
    (μ : Measure Ω) (d : Ω → Fog G) : Prop where
  soft (z) : Fog.Soft J (d z)
  low {A : Lab finiteKit} {x y : State G A} (hx : Light D K h x) (hy : Light D K h y) :
    Tab μ (ε^5 / 2) (fun z => (d z).wobble x y)

variable {D : Family G} {J : Rotor G} {K h ε : ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d w : Ω → Fog G}

private lemma Mist.drift_core (m : Mist D J K h ε μ d)
    (H : RotorLaw D J) (he : 0 < ε) (he' : ε ≤ 1) (hb : 4*K ≤ ε⁻¹)
    {x y : State G (prod A B)} (hx : Light D K h x) (hy : Light D K h y) :
    ∃ r, Tab μ (5 * ε) r ∧ ∀ z (e : Gate A A) (f : Gate B B),
      (d z).gap (push e (split x).1) (split y).1 ≤ (d z).gap (push (e.prod f) x) y + r z := by
  let δ (z : Ω) (g : Gate A A × Gate B B) (x y) := (d z).gap (push (g.1.prod g.2) x) y
  refine Exists.imp ?_ (Jitter.project_tab (μ := μ) he he' (Light D K h)
    (fun k _ => H.rotate k) (fun _ _ a b _ => a.interp b) δ
    ?_ ?_ ?_ hx hy (H.projects x) (H.projects y) ?_)
  · rintro r ⟨hr,hδ⟩
    refine ⟨hr,fun z e f => le_trans ?_ (hδ z (e,f))⟩
    unfold δ splitProj
    rw [push_prod]
    exact (m.soft z).left ..
  · intro k z g u v
    unfold δ
    rw [H.comm, (m.soft z).jitter]
  · intro z g t u v w
    unfold δ
    let a := push (G := G) (g.1.prod g.2)
    have k : (d z).gap (a u) (a t) ≤ dist t u := by
      unfold a
      rw [(d z).symm,(d z).iso]
      exact (d z).le t u
    linarith only [k,(d z).triangle (a u) (a t) w,(d z).triangle (a t) v w,(d z).le v w]
  · intro t u v w ht hu hv hw s hs hs'
    refine ⟨_,((m.low ht hv).add (m.low hu hw)).weaken (by linarith),fun z g => ?_⟩
    unfold δ
    rw [push_interp]
    exact ((m.soft z).interp _ _ _ _ s hs hs').trans (by rw [Fog.wobble_push])
  · intro t u ht hu
    linarith only [hb,dist_triangle (splitProj x) 0 t, dist_triangle (splitProj y) 0 u,
      dist_comm 0 t,dist_comm 0 u,
      (dist_splitProj_zero_le x).trans hx.size,(dist_splitProj_zero_le y).trans hy.size,ht.size,hu.size]

variable {X Y Z : Type} [Finite X] [Finite Y] [Finite Z] [Nonempty X] [Nonempty Y] [Nonempty Z]

lemma Mist.drifts (m : Mist D J K h ε μ d)
    (H : RotorLaw D J) (he : 0 < ε) (he' : ε ≤ 1) (hb : 4*K ≤ ε⁻¹)
    {x y : Node G (X × Y)} (hx : Light D K h x) (hy : Light D K h y) :
    ∃ r, Tab μ (5 * ε) r ∧ ∀ z, Drifts (d z) (r z) x y := by
  obtain ⟨r,hr,cmp⟩ := m.drift_core H he he' hb (A := ofFinite X) (B := ofFinite Y) hx hy
  exact ⟨r,hr,fun z e f => cmp z (regate e) (regate f)⟩

variable [IsCone G]

private lemma steam {D W : Fog G} (h : Fog.Soft J D) (hh : Fog.Duo D W)
    (x y t : State G A) (e : Gate A A) (he : push e t = t) :
    W.gap (push e (coneAdd x t)) (coneAdd y t) ≤
      D.gap (push e x) y + 2*(D.wobble x t + D.wobble y t) := by
  rw [push_coneAdd]
  have p := h.interp (push e x) (push e t) y t (1/2) (by norm_num) (by norm_num)
  rw [Fog.wobble_push, show D.gap (push e t) t = 0 by rw [he,D.self]] at p
  refine (hh _ _).trans ?_
  linarith only [p]

lemma Mist.slides {J' : Rotor G} (m : Mist D J' K h ε μ d) (n : Mist D J K h ε μ w)
    (duo : ∀ z, Fog.Duo (d z) (w z))
    (H : RotorLaw D J) (he : 0 < ε) (he' : ε ≤ 1) (hb : 4*K ≤ ε⁻¹)
    {x y : Node G (X × Y × Z)} (hx : Light D K h x) (hy : Light D K h y) {u : ℝ}
    (ht : Light D K h (toast G X Y Z u))
    (hx' : Light D K h (coneAdd x (toast G X Y Z u)))
    (hy' : Light D K h (coneAdd y (toast G X Y Z u))) :
    ∃ r, Tab μ (7 * ε) r ∧ ∀ z, Slides u (d z) (w z) (r z) x y := by
  obtain ⟨r,hr,cmp⟩ := n.drifts H he he' hb hx' hy'
  have k := ((m.low hx ht).add (m.low hy ht)).mul (c := 2) (by norm_num)
  have p : ε^5 ≤ ε := pow_le_of_le_one he.le he' (by decide)
  refine ⟨_,((k.add hr).weaken (by linarith)),fun z => ⟨?_,?_⟩⟩
  · intro g hg
    exact (steam (m.soft z) (duo z) x y _ (regate g) hg).trans <|
      add_le_add le_rfl (le_add_of_nonneg_right (hr.val z))
  · intro e f
    exact (cmp z e f).trans <| add_le_add le_rfl (le_add_of_nonneg_left (k.val z))


end OAI.NumberTheory.Langlands.BlochKato.Cal
