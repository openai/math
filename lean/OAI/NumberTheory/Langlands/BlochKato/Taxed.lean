module

public import OAI.NumberTheory.Langlands.BlochKato.Pin
public import OAI.NumberTheory.Langlands.BlochKato.SR.Blend
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Real.Sqrt

/-!
# Recovery consequences of meter tax
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato

variable {X B : Type} [MetricSpace X] [MetricSpace B]

lemma Restricts.upper [CAT0 X] [CAT0 B] [CompleteSpace B]
    {p : X → B} {f : Concave B} {g : Concave X} {e}
    (h : Restricts p f g e) (x : X) {t} (ht : 0 < t) :
    f.M t (p x) ≤ g.M t x + t*e := by
  obtain ⟨z,hz,hc⟩ := h.cost x ht (f.prox_mem ht (p x))
  rw [f.M_eq ht]
  apply le_trans _ (add_le_add_left (g.le_M ht x hz) _)
  field_simp
  linear_combination 2*hc

namespace SR
open Filter UltraRealization
open scoped Topology

variable {I : Type} {Y Z : I → Type} [∀ i, MetricSpace (Y i)] [∀ i, MetricSpace (Z i)]

/-- Eventual restrictions with a limit cost bound. -/
def Taxed (U : UFrame I) (p : ∀ i, Y i → Z i)
    (f : ∀ i, Concave (Z i)) (g : ∀ i, Concave (Y i)) (e : ℝ) : Prop :=
  ∃ b, Tendsto b U.f (𝓝 e) ∧ ∀ᶠ i in U.f, Restricts (p i) (f i) (g i) (b i)

structure TaxedPair (U : UFrame I) (p : ∀ i, Y i → Z i)
    (F : ∀ i, DegreePair (Z i)) (G : ∀ i, DegreePair (Y i)) (e : ℝ → ℝ → ℝ) : Prop where
  h : Taxed U p (fun i => (F i).h) (fun i => (G i).h) (e 1 0)
  v : Taxed U p (fun i => (F i).v) (fun i => (G i).v) (e 0 1)
  mix {a b} (ha : 0 < a) (hb : 0 < b) :
    Taxed U p (fun i => (F i).mix a b) (fun i => (G i).mix a b) (e a b)

variable {U : UFrame I} {p : ∀ i, Y i → Z i}
    {r : X → ∀ i, Y i} {T : Tracks U r}
    {f : ∀ i, Concave (Z i)} {g : ∀ i, Concave (Y i)} {q : Concave X} {e : ℝ} {c}

namespace Taxed
variable (h : Taxed U p f g e)
include h

lemma hums {x u} (k : T.ur.Lifts q g c u x) :
    Hums U q f c x (fun i => p i (u i)) := by
  obtain ⟨_,_,b⟩ := h
  constructor
  · filter_upwards [b,k.mem] with i hi ki
    exact (hi.dom _).mpr ki
  apply k.tendsto.congr'
  filter_upwards [b,k.mem] with i hi ki
  simp only [hi.val _ ki,value,Tracks.scale,one_pow,one_mul]

variable [CAT0 X] [CompleteSpace X]
  [∀ i, CAT0 (Y i)] [∀ i, CompleteSpace (Y i)] [U.CI]

lemma slope {x s} (hs : q.SlopeLe x s)
    (k : T.ur.Recovers q g c) :
    ∃ u, T.ur.Realizes u x ∧
      ∃ b, Tendsto b U.f (𝓝 (Real.sqrt (s^2 + 2*e))) ∧
        ∀ᶠ i in U.f, (f i).SlopeLe (p i (u i)) (b i) := by
  obtain ⟨u,l,t⟩ := k.exists_lift_slope hs.mem
  obtain ⟨z,hz,tz⟩ := t hs.regular
  obtain ⟨b,hb,t⟩ := h
  have a := tz.max (tendsto_const_nhds (x := s))
  simp only [Tracks.scale,one_mul,max_eq_right hs.ascSlope_le] at a
  refine ⟨_,l.realizes,_, ((a.pow 2).add (hb.const_mul 2)).sqrt, ?_⟩
  filter_upwards [hz,t] with i zi ti
  exact ti.slope_full (zi.mono (le_max_left ..))

lemma sketch [∀ i, CAT0 (Z i)] [∀ i, CompleteSpace (Z i)]
    (k : T.ur.Recovers q g c) :
    Sketch U (fun x i => p i (r x i)) q f c e where
  approx hx := by
    obtain ⟨u,l⟩ := k.exists_lift hx
    refine ⟨_, ?_, h.hums l⟩
    obtain ⟨_,_,b⟩ := h
    apply ((T.realizes ..).mp l.realizes).congr'
    filter_upwards [b] with i hi using (hi.isometry.dist_eq ..).symm
  upper x s ht _ hb := by
    obtain ⟨b,t,hb'⟩ := h
    have d := (k.M x ht).add (t.const_mul s)
    filter_upwards [hb', d.eventually_le_const hb] with i hi di
    simp only [Tracks.rep,Tracks.scale,one_pow,one_mul] at di
    linear_combination di + hi.upper (r x i) ht

end Taxed


lemma TaxedPair.sketch [CAT0 X] [CompleteSpace X] [∀ i, CAT0 (Y i)]
    [∀ i, CompleteSpace (Y i)] [U.CI] [∀ i, CAT0 (Z i)] [∀ i, CompleteSpace (Z i)]
    {F : ∀ i, DegreePair (Z i)} {G : ∀ i, DegreePair (Y i)}
    {D : DegreePair X} {e} {ch cv} (h : TaxedPair U p F G e)
    (k : T.ur.RecoversPair D G ch cv) :
    SketchPair U (fun x i => p i (r x i)) D F ch cv e where
  h := h.h.sketch k.h
  v := h.v.sketch k.v
  mix ha hb := (h.mix ha hb).sketch (k.mix ha hb)

end SR
end OAI.NumberTheory.Langlands.BlochKato
