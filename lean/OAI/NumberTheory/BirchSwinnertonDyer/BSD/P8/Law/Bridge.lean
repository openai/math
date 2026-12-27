module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Ground
public import Mathlib.RepresentationTheory.Semisimple

/-!
# Residual hypotheses
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law

open Common BSDSpec BSDSpec.Abelian BSDSpec.P8.Law BSDSpec.Conductor
open _root_.CategoryTheory CategoryTheory Filter _root_.Function Function Set


open _root_.Representation Representation

variable {F : Type} [Field F] (A : AV F) (p : Nat.Primes)

@[expose] def residual : Representation (ZMod p.val) (GalAbs F) (A.Short p.val) where
  toFun σ := (A.ρₙ p.val σ).toLinearMap
  map_one' := by rw [map_one]; rfl
  map_mul' _ _ := by rw [map_mul]; rfl

abbrev SS := (residual A p).IsSemisimpleRepresentation

@[expose] def Centralizes (d : Module.End (ZMod p.val) (A.Short p.val)) : Prop :=
  ∀ σ x, d (A.ρₙ p.val σ x) = A.ρₙ p.val σ (d x)

@[expose] def Small : Prop :=
  ∀ d, Centralizes A p d → ∃ c : ZMod p.val, ∀ x, d x = c • x

theorem ss_of_projectors
    (h : ∀ H : Submodule (ZMod p.val) (A.Short p.val),
      (∀ σ x, x ∈ H → A.ρₙ p.val σ x ∈ H) →
        ∃ d, Centralizes A p d ∧ (∀ x, d x ∈ H) ∧ ∀ x ∈ H, d x = x) :
    SS A p := by
  constructor
  intro H
  obtain ⟨d,hd,m,e⟩ := h H.toSubmodule (fun σ _ hx => H.apply_mem_toSubmodule σ hx)
  refine ⟨⟨LinearMap.ker d, ?_⟩, ?_, ?_⟩
  · intro σ x hx
    change d (A.ρₙ p.val σ x) = 0
    rw [hd, LinearMap.mem_ker.mp hx, map_zero]
  · exact fun K h₁ h₂ x hx => (e x (h₁ hx)).symm.trans (h₂ hx)
  · intro K h₁ h₂ x _
    have hy : d (x-d x) = 0 := by rw [map_sub, e _ (m x), sub_self]
    have hz : x-d x+d x ∈ K.toSubmodule := K.toSubmodule.add_mem (h₂ hy) (h₁ (m x))
    rwa [sub_add_cancel] at hz

theorem ss_of_transitive
    (h : ∀ x y : A.Short p.val, x ≠ 0 → y ≠ 0 → ∃ σ, A.ρₙ p.val σ x = y) :
    SS A p := by
  apply ss_of_projectors
  intro H hs
  by_cases e : ∀ x ∈ H, x = 0
  · exact ⟨0, fun _ _ => (map_zero _).symm, fun _ => H.zero_mem, fun x hx => (e x hx).symm⟩
  push Not at e
  obtain ⟨x,m,hx⟩ := e
  refine ⟨1, fun _ _ => rfl, ?_, fun _ _ => rfl⟩
  intro y
  by_cases hy : y = 0
  · exact hy.symm ▸ H.zero_mem
  obtain ⟨σ,rfl⟩ := h x y hx hy
  exact hs σ _ m

variable [CharZero F]

local notation "k" => ZMod p.val
local notation "R" => A.ShortMW p.val
local notation "V" => A.Short p.val

@[expose] def Entwined (d : Module.End k V) (d' : Module.End k R) : Prop :=
  ∀ u ∈ translations p A, ∀ x, u (d' x) = d (u x)

/-- Hypothesis for applying post_full. -/
@[expose] def Thread (w : R →ₗ[k] V) : Prop :=
  ∀ d, Centralizes A p d → ∃ d', Entwined A p d d' ∧ ∀ x, w (d' x) = d (w x)

/-- Hypothesis for applying post_pair. -/
@[expose] def Paired (P : Biext A.toGS A.toGS) (b : symmetricForms p R) : Prop :=
  ∀ d, Centralizes A p d → ∃ d' D D', Centralizes A p D ∧
    Entwined A p d d' ∧ Entwined A p D D' ∧
    (∀ x y, P.eP p.val (d x) y = P.eP p.val x (D y)) ∧
    (∀ x y, b.val (d' x) y = b.val x (D' y))

omit [CharZero F] in
private theorem natural (d : Module.End k V) (c : k) (hc : ∀ x, d x = c • x)
    (w : R →ₗ[k] V) (x : R) :
    w ((c • (1 : Module.End k R)) x) = d (w x) := by
  rw [hc, ← map_smul]
  rfl

variable {A p}

theorem Small.thread (h : Small A p) (w) : Thread A p w := by
  intro d hd
  obtain ⟨c,hc⟩ := h d hd
  exact ⟨_, fun _ _ => natural A p d c hc _, natural A p d c hc w⟩

theorem Small.paired (h : Small A p) (P b) : Paired A p P b := by
  intro d hd
  obtain ⟨c,hc⟩ := h d hd
  have he : Entwined A p d (c • 1) := fun _ _ => natural A p d c hc _
  refine ⟨_, d, _, hd, he, he, fun x y => ?_, fun x y => ?_⟩
  · rw [hc, hc, map_smul, map_smul]
    rfl
  · change b.val (c • x) y = b.val x (c • y)
    rw [map_smul, map_smul]
    rfl

variable (A p)

@[expose] def Lifts : Prop :=
  ∀ d, Centralizes A p d → ∃ u : A.Hom A, u.short p.val = d

theorem entwined_short (u : A.Hom A) :
    Entwined A p (u.short p.val) (Modn.map p.val (u.onPts F)) := by
  rintro _ ⟨σ,rfl⟩
  exact A.translation_hom p.val σ u

@[expose] def respects (w : R →ₗ[k] V) : Prop :=
  ∀ u : A.Hom A, ∀ x, w (Modn.map p.val (u.onPts F) x) = u.short p.val (w x)

theorem respects_of_translation (w) (hw : w ∈ translations p A) :
    respects A p w :=
  fun u => entwined_short A p u w hw

variable {A p}

theorem Lifts.thread (h : Lifts A p) (w) (hw : respects A p w) : Thread A p w := by
  intro d hd
  obtain ⟨u,rfl⟩ := h d hd
  exact ⟨_, entwined_short A p u, hw u⟩

theorem Lifts.paired (h : Lifts A p) (P : Biext A.toGS A.toGS)
    (b : symmetricForms p R)
    (hb : ∀ u : A.Hom A, ∃ v : A.Hom A, P.IsAdjoint P u v ∧
      ∀ x y, b.val (Modn.map _ (u.onPts F) x) y = b.val x (Modn.map _ (v.onPts F) y)) :
    Paired A p P b := by
  intro d hd
  obtain ⟨u,rfl⟩ := h d hd
  obtain ⟨v,had,he⟩ := hb u
  exact ⟨_, _, _, GS.short_ρₙ p.val v, entwined_short A p u, entwined_short A p v,
    had.eP p.val, he⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law
