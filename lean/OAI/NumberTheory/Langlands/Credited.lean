module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Bank
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Salary
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Promotion receipt

Width-to-rank price recall predicate, also converting to the gross billing
API. A terminal price is a function on **all** widths (caller can always
supply a dummy price on widths too small). In this unary application we fix
denominator `P.vol`.

This is a billing predicate for a single pair of wages (not a statement on
the marker augmentation).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BUP

open _root_.CategoryTheory DG Filter _root_.Topology

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)] (K : BUP U C)
  {X : Type*} (image : X → K.cat.Obj)

/-- Recall along a map into the bounded ultraproduct, at multiplier r. -/
structure RecallsAt (r : ℝ) (μ : ∀ i, (C i).Obj → ℂ) (χ : X → ℂ) : Prop where
  reaches (x : X) : ∃ l : K.pre.Obj, Nonempty (K.ob l ≅ image x)
  priced : ∃ ν : K.cat.Obj → ℂ, IsCharge (C := K.cat.triCat) ν ∧
    (∀ l : K.pre.Obj, Tendsto (fun i => μ i (l.1 i)) U.f (𝓝 (ν (K.ob l)))) ∧
    (∀ x, r • ν (image x) = χ x)

variable {K image}
  {r : ℝ} {μ : ∀ i, (C i).Obj → ℂ} {χ : X → ℂ}

namespace RecallsAt

variable (h : K.RecallsAt image r μ χ)
include h

theorem recalls {x} {l} (e : K.ob l ≅ image x) :
    Tendsto (fun i => r • μ i (l.1 i)) U.f (𝓝 (χ x)) := by
  obtain ⟨ν, hc, t, g⟩ := h.priced
  rw [← g, ← hc.iso e]
  exact (t l).const_smul _

theorem bill (x : X) : χ x = r • (K.take μ (image x)) := by
  obtain ⟨ν, hc, t, -⟩ := h.priced
  obtain ⟨c, t⟩ : IsCharge (C := K.cat.triCat) (K.take μ) ∧
      (∀ l : K.pre.Obj, Tendsto (fun i => μ i (l.1 i)) U.f (𝓝 (K.take μ (K.ob l)))) :=
    Classical.epsilon_spec
      (p := fun p => IsCharge (C := K.cat.triCat) p ∧
        (∀ l : K.pre.Obj, Tendsto (fun i => μ i (l.1 i)) U.f (𝓝 (p (K.ob l)))))
      ⟨ν, hc, t⟩
  obtain ⟨l, ⟨e⟩⟩ := h.reaches x
  rw [← c.iso e]
  exact tendsto_nhds_unique (h.recalls e) ((t l).const_smul _)

lemma congr {v} (eq : ∀ᶠ i in U.f, μ i = v i) : K.RecallsAt image r v χ := by
  obtain ⟨ν, hc, t, g⟩ := h.priced
  exact ⟨h.reaches, ν, hc, fun l => (t l).congr' (eq.mono fun _ e => congrFun e _), g⟩

lemma smul (s : ℝ) : K.RecallsAt image r (s • μ) (s • χ) := by
  obtain ⟨ν, hc, t, g⟩ := h.priced
  refine ⟨h.reaches, s • ν, ?_, fun l => (t l).const_smul s, ?_⟩
  · intro _ _ _ t
    simp only [Pi.smul_apply, hc t, smul_add]
  · intro x
    simp only [Pi.smul_apply]
    rw [← g, smul_comm]

lemma add {v y} (hy : K.RecallsAt image r v y) :
    K.RecallsAt image r (μ + v) (χ + y) := by
  obtain ⟨ν, hc, t, g⟩ := h.priced
  obtain ⟨ξ, hc', t', g'⟩ := hy.priced
  refine ⟨h.reaches, ν + ξ, ?_, fun l => (t l).add (t' l), ?_⟩
  · intro _ _ _ t
    simp only [Pi.add_apply, hc t, hc' t]
    exact add_add_add_comm ..
  · intro x
    simp only [Pi.add_apply, smul_add, g, g']

end RecallsAt

lemma RecallsAt.zero (reach : ∀ x : X, ∃ l : K.pre.Obj, Nonempty (K.ob l ≅ image x)) :
    K.RecallsAt image r 0 0 := by
  refine ⟨reach, 0, ?_, fun _ => tendsto_const_nhds, fun _ => smul_zero _⟩
  exact fun _ _ _ _ => (zero_add _).symm

end OAI.NumberTheory.Langlands.BUP

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp

open ArithmeticIntersections Arith Supply Emission Rush _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Wall Filter DG

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  (P : Pulp W) (pol : P.act.Polished) (G : Face) (c : Seal.Mode)

abbrev Posting := ∀ H, (P.window pol G c H).C.Obj → ℂ

variable (b : U.Branch V) (w : J → ℝ) (i : P.SeatPad U)

/-- This price promoted from these (terminal) prices. -/
abbrev Credited (μ : P.Posting pol G c)
    (χ : ((bareDepot W.bg.N.op c).hub (P.seat.years I) G i).C.Obj → ℂ) :=
  (Catalog.family V (fun j => P.window pol G c (w j))).bup.RecallsAt
    (P.direct pol (bareDepot W.bg.N.op c) G b w i).h.obj
    P.vol⁻¹ (fun j => μ (w j)) χ

variable {P pol G c b w i}

omit [Reamp] in
private lemma post (μ : P.Posting pol G c) :
    ∃ t : P.Tariff pol c, t.fee G P.face P.t = μ := by
  classical
  let D := bareDepot W.bg.N.op c
  let Dom := Face × Face × Σ y, Terrain P.l y
  let R (a : Dom) := ∀ H : ℝ, ((P.film pol).terminal D a.1 a.2.1 a.2.2.2 H).C.Obj → ℂ
  let a : Dom := ⟨G, P.face, P.y, P.t⟩
  let f := Pi.single (M := R) a μ
  exact ⟨⟨fun {y} F G t => f ⟨F,G,y,t⟩⟩, Pi.single_eq_same _ _⟩

theorem Credited.salary {μ χ} (h : P.Credited pol G c b w i μ χ) :
    ∃ t : P.Tariff pol c, t.fee G P.face P.t = μ ∧
      χ = P.vol⁻¹ • P.salary pol t G b w i := by
  obtain ⟨t, rfl⟩ := post μ
  exact ⟨t, rfl, funext h.bill⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp
