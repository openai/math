module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Readings
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Lifts
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Scale
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Sound
import OAI.NumberTheory.Langlands.Jensen.TameGaussian
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.LMS.Disintegration.Rel.IntegratedLaw
import OAI.NumberTheory.Langlands.LMS.Sections

/-! # Maximal lifted markings for retaining the primitive Jensen tests -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Pitch

open Arith ProbabilityTheory BLine

local notation "K(" p ")" => Tilt p (Cp p)

section
variable [HaveSun] {p : Nat.Primes} {B : Base} {A : Row B.R.B} {X : Type}

/-- A set of notes sounding together: deterministic Gaussian displacement profile
on evaluations. -/
structure Plays (D : X → X → ℝ) (o : X)
    (x : X → (B.prime p).system A) : Prop where
  zero : x o = 0
  good i : (B.prime p).sections.Good (x i)
  dist_sq i j : dist (x i) (x j) ^ 2 = D i j
  eval i j e : displacement ((B.prime p).sections.rep (x i) e)
    ((B.prime p).sections.rep (x j) e) =
    gaussianReal 0 (D i j).toNNReal

def Played (m : Marking B) (x : X → (B.prime p).system A)
    (S : Study K(p)) (V : Set (BLine K(p))) (u : K(p) → X) : Prop :=
  m.Registers S V (x ∘ u) ∧ Still V (x ∘ u)
end

section
variable [LMS.RevalueAPI.{0}] {B : Base}

def soundDown (m : Marking B) : Marking B :=
  fun p e S V A => {x | S.Domain V → ∀ V' ⊆ V, S.Domain V' →
    Jensen.TameOn V' x ∧ x ∈ m p e S V' A}

lemma sound (m : Marking B) : (soundDown m).Sound :=
  fun _ => {
    tame _ _ _ d _ _ h := (h d _ Set.Subset.rfl d).1
    anti _ _ _ _ d _ s _ _ h _ _ t := h d _ (t.trans s) }

lemma greatest (m : Marking B) (n : Marking B) (hn : n.Sound)
    (h : ∀ p e S V, S.Domain V → n p e S V ≤ m p e S V) :
    n ≤ soundDown m := by
  intro p e S V A x hx d V' sub d'
  have h' := (hn p).anti e d d' sub A hx
  exact ⟨(hn p).tame e d' h', h p e S _ d' A h'⟩

def maxScale (c : PosReal) (a : Marking B) : Marking (B.scale c) :=
  soundDown fun p e' S V D => {y | ∀ e (len : ∀ X, e'.len X = c.val * e.len X),
    ∃ A, ∃ x ∈ Marking.hull a p e S V A, ∃ i : Row.Iso ((B.R.scaleRow c).row A) D,
      ∀ z, pt z ∈ V →
        e'.system.act i (((B.prime p).scales_scale c).resizeEval e e' len (x z)) = y z}

theorem maxScale_spec (c : PosReal) (a : Marking B) :
    Marking.Resizes B c a (maxScale c a) ∧ (maxScale c a).Sound ∧
      ∀ b, Marking.Resizes B c a b → b.Sound → b ≤ maxScale c a := by
  refine ⟨?_, sound _, fun b r h => greatest _ _ h ?_⟩
  · intro p e e' len S V d A x h
    exact (h d V Set.Subset.rfl d).2 e len
  · intro p e S V d A x hx f len
    exact r p len d hx

variable {I : Type} {U : UFrame I} {A : I → Base}
  (r : Base.Relay U A B) (a : ∀ i, Marking (A i))

def maxPlace : Marking B :=
  soundDown fun p e S V _ => {x | ∀ s : (r.prime p).Sample e,
    s.flue.Lift V (fun j => a j.1 p j.2 S V) x}

theorem maxPlace_spec :
    Marking.Lifts r a (maxPlace r a) ∧ (maxPlace r a).Sound ∧
      ∀ b, Marking.Lifts r a b → b.Sound → b ≤ maxPlace r a := by
  refine ⟨?_, sound _, fun b l h => greatest _ _ h ?_⟩
  · intro p e s S V d A' x hx
    exact (hx d V Set.Subset.rfl d).2 s
  · intro p e S V d A' x hx s
    exact l p s d hx

end

section
open Filter

namespace Plays

open Geometry.Langlands

variable [HaveSun] {p : Nat.Primes} {B : Base} {A : Row B.R.B} {X : Type}
  {D : X → X → ℝ} {o : X} {x : X → (B.prime p).system A}
  (h : Plays D o x)

local notation "σ" => Place.sections (B.prime p)

include h

lemma displacement_eq (i j : X) :
    displacement (x i) (x j) = gaussianReal 0 (D i j).toNNReal :=
  ((σ).rel_rep _).integrated_displacement ((σ).rel_rep _) (.of_forall (h.eval i j))

lemma dist_eval (i j : X) (e) : dist ((σ).rep (x i) e) ((σ).rep (x j) e) = dist (x i) (x j) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [BTMetric.dist_eq_d₂, BTMetric.dist_eq_d₂, ← integral_sq_displacement,
    ← integral_sq_displacement, h.eval, h.displacement_eq]

lemma from_zero (j : X) (e) : displacement 0 ((σ).rep (x j) e) =
    gaussianReal 0 (dist (x j) 0 ^ 2).toNNReal := by
  rw [dist_comm, ← h.zero, h.dist_sq]
  simpa [h.zero, LMS.Sections.rep_zero_exact] using h.eval o j e

lemma rank (j : X) (e) : rk ((σ).rep (x j) e) = 0 := by
  have g := integral_displacement 0 ((σ).rep (x j) e)
  rw [h.from_zero, integral_id_gaussianReal, LMS.rk_zero, sub_zero] at g
  exact g.symm

lemma norm_eval (j : X) (e) : dist ((σ).rep (x j) e) 0 = dist (x j) 0 := by
  simpa [h.zero, LMS.Sections.rep_zero_exact] using h.dist_eval j o e

variable {S : Study K(p)} {V : Set (BLine K(p))} (d : S.Domain V) {u : K(p) → X}
  (hb : ∃ M, ∀ z, pt z ∈ V → dist (x (u z)) 0 ≤ M) (hs : Still V (x ∘ u))
include d hb hs

lemma uniform :
    Jensen.UniformTameOn V (fun e z => (σ).rep (x (u z)) e) := by
  apply Jensen.UniformTameOn.of_gaussian
  · intro z hz δ hδ
    exact (hs z hz).mono (fun _ eq e => by
      rw [h.dist_eval]
      exact (dist_eq_zero.mpr eq.symm).trans_lt hδ)
  · rintro b h'
    obtain ⟨M,hM⟩ := hb
    refine ⟨M, ?_⟩
    have ht : Tendsto pt b.cn (nhds b) := tendsto_comap
    filter_upwards [ht.eventually (d.isOpen.eventually_mem h')] with z hz e
    rw [h.norm_eval]
    exact ⟨hM z hz,h.from_zero _ _⟩
lemma played_down {m : Marking B}
    (hm : ∀ V' ⊆ V, S.Domain V' → ∀ e,
      (fun z => (σ).rep (x (u z)) e) ∈ m p e S V' A) :
    Played (soundDown m) x S V u := by
  have mem (e) : (fun z => (σ).rep (x (u z)) e) ∈ soundDown m p e S V A := by
    intro _ W s d'
    refine ⟨⟨?_, ?_⟩, hm W s d' e⟩
    · intro b h'
      obtain ⟨c,hc,M,t⟩ := (h.uniform d hb hs).tail b (s h')
      exact ⟨c,hc,M,t.mono (fun _ g => g e)⟩
    · intro z hz c hc M hM
      exact ((h.uniform d hb hs).small z (s hz) c hc M hM).mono (fun _ g => g e)
  exact ⟨⟨fun z => h.good _, mem,
    ⟨h.uniform d hb hs, fun e => Or.inl (mem e)⟩,
    hb, fun z e => h.from_zero _ e⟩,hs⟩

end Plays

end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Pitch
