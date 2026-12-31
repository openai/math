module

public import OAI.NumberTheory.Langlands.ED.Model
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.EmbeddingAPI
public import OAI.NumberTheory.Langlands.AG.MorphismsBasic
public import OAI.NumberTheory.Langlands.ED.Model.Samples
public import OAI.NumberTheory.Langlands.AG.SpaceRed
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.FpqcTools
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.QC.Line.Framing

/-! # Basic geometry of the curve -/

namespace OAI.NumberTheory.Langlands.ED.Model

open AG Space _root_.CategoryTheory

lemma zarZeros {X : Space K0} [Zariski X] {M : QC X} (s : M.Sec) :
    Zariski s.zeros.space := by
  let e (t : M.Sec) : X ⟶ M.total := QC.totalLift (𝟙 X) t
  suffices IsPullback s.zeros.ι s.zeros.ι (e s) (e 0) from Zariski.of_isPullback this
  refine isPullback_of_app (Space.hom_ext fun A x => ?_) (fun _ _ _ h _ => Subtype.ext h) ?_
  · change Sigma.mk x.val (s.eval x.val) = (⟨x.val, 0⟩ : Σ x : X A, M.obj x)
    rw [show s.eval x.val = 0 from x.property]
  · intro A x y h
    obtain rfl : x = y := congrArg Sigma.fst h
    exact ⟨⟨x, eq_of_heq (Sigma.mk.inj h).2⟩, rfl, rfl⟩

lemma ampleH [EmbeddingAPI] : Ample H := by
  have cl := ClosedImm.of_isIso (𝟙 P)
  have im : Immersion (𝟙 P) := ⟨_, _, 𝟙 P, cl, OpenImm.of_isIso _, Category.comp_id _⟩
  exact (VeryAmple.of_immersion im cl.affine.quasiCompact).relAmple.ample .pt

lemma properP [EmbeddingAPI] : Proper (toPt P) :=
  (ProjMap.of_closedImm (ClosedImm.of_isIso (𝟙 P))).proper

lemma localFinite {A : CommAlgCat.{0} K0} (y : P A) (e : H.Frame y) :
    FiniteMap (pb.snd π (ofPoint y)) := by
  have h : FiniteMap (Spec.map (Double.ι e)) := (finiteMap_spec _).mpr
    ((RingHom.finite_algebraMap (A := A) (B := Double.R e)).mpr inferInstance)
  exact BaseStable.factor FiniteMap (Double.pb e) h (pb.isPullback ..) (𝟙 _) (Category.id_comp _)

lemma of_localFinite [EmbeddingAPI] (Q : MorProp K0) [TargetLocal Q]
    (imp : ∀ {X Y : Space K0} (f : X ⟶ Y), FiniteMap f → Q f) :
    Q π := by
  have := ampleH.isScheme
  have : Zariski C := zarZeros equation
  refine TargetLocal.mk_local (P := Q) (relZariski π) (fun A y => ?_)
  refine (show ZLocal A (fun φ => Nonempty (H.Frame (P.map φ y))) from
    H.locallyNonempty_frames y).mono (fun φ h => imp _ (localFinite _ h.some))

public class Basic : Prop where
  ample : Ample L
  proper : Proper (toPt C)

public lemma basic [EmbeddingAPI] [AmpleAPI] [TargetLocal (k := K0) Affine] : Basic where
  ample := ampleH.pull_affine (of_localFinite _ (fun _ h => h.affine))
  proper := (of_localFinite Proper (fun _ h => h.proper)).comp properP

public instance [Basic] : IsScheme C := Basic.ample.isScheme

open Defines Samples
variable {A : CommAlgCat.{0} K0}

public lemma rep_local (p : C A) :
    ZLocal A (fun φ => ∃ x t y, Rep (C.map φ p) x t y) :=
  ZLocal.mono (P := fun φ => Nonempty (L.Frame (C.map φ p))) (L.locallyNonempty_frames p)
    (fun _ h => ⟨_, _, _, h.some, rfl, rfl, rfl⟩)

public lemma chart_local (p : C A) :
    ZLocal A (fun φ => ∃ i x y, chart i (C.map φ p) x y) := by
  apply (rep_local p).bind
  rintro B φ ⟨x, t, y, h⟩ q
  by_cases ht : t ∉ q.asIdeal
  · exact ⟨t, ht, fun _ ψ hu => by
      simp only [C.map_comp]
      exact ⟨_, _, _, finite_chart (u := hu.unit) (h.map ψ)⟩⟩
  have hx : x ∉ q.asIdeal := by
    intro hx
    obtain ⟨a, b, e⟩ := h.coprime
    exact q.isPrime.one_notMem (e ▸ q.asIdeal.add_mem (q.asIdeal.mul_mem_left a hx)
      (q.asIdeal.mul_mem_left b (not_not.mp ht)))
  exact ⟨x, hx, fun _ ψ hu => by
      simp only [C.map_comp]
      exact ⟨_, _, _, other_chart (u := hu.unit) (h.map ψ)⟩⟩

public lemma reduced : Reduced C := by
  have : IsReduced R := ⟨fun w h => separate Set.infinite_univ true w
    (fun φ _ => (h.map φ.hom).eq_zero)⟩
  intro A p
  rw [mem_red]
  apply (chart_local p).fpqc.mono
  rintro B φ ⟨i, x, y, h⟩
  obtain ⟨ψ, k, _⟩ := Samples.lift i _ x y h
  exact ⟨_, this, Samples.pt i, fun _ => trivial, ψ, k⟩

open PrimeSpectrum

public lemma dense {S : Set (C BaseAlg)} (h : S.Infinite) :
    Dense ((fun x => point x ⊥) '' S) := by
  intro t
  induction t using Space.Pt.inductionField with | point K p =>
  obtain ⟨i, φ, rfl⟩ := Samples.visit p
  set T := closure ((fun x => point x ⊥) '' S)
  have hcl : IsClosed (point (Samples.pt i) ⁻¹' T) :=
    isClosed_closure.preimage (continuous_point _)
  have he : vanishingIdeal (point (Samples.pt i) ⁻¹' T) = ⊥ := by
    apply le_bot_iff.mp
    intro w hw
    apply separate h i w
    intro ψ hψ
    apply (mem_vanishingIdeal _ _).mp hw (primeMap ψ ⊥)
    exact subset_closure ⟨_, hψ, point_map ..⟩
  rw [point_map]
  change primeMap φ ⊥ ∈ point (Samples.pt i) ⁻¹' T
  rw [← hcl.closure_eq, ← zeroLocus_vanishingIdeal_eq_closure, he]
  simp

end OAI.NumberTheory.Langlands.ED.Model
