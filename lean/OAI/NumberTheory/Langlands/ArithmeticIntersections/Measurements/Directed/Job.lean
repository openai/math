module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.EnvelopeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.Control
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.Tensor.Scale
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Jobs in the directed price envelope
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac IsoA
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C]


namespace Envelope

/-- Finite job with ports A,B. -/
structure Job (H : Type) (A B : Ports C) where
  L : Type
  [fin : Finite L]
  F : Format (H × ℝ) L
  s : L → ℝ
  f : L → Mor A.obj B.obj

attribute [instance] Job.fin

variable {H : Type} {p : Price C H} {good : C → Prop}
variable {A B D X Y : Ports C}

namespace Job

variable (x : Job H A B)

abbrev Ok (good : C → Prop) : Prop :=
  Allowed good A B x.F x.s x.f

abbrev val (p : Price C H) :=
  p.val A B x.F x.s x.f

abbrev mask (P : Set x.L) : Job H A B :=
  { x with f := P.indicator x.f }

abbrev tensor (y : Job H X Y) : Job H (A ⊗ₚ X) (B ⊗ₚ Y) where
  L := x.L × y.L
  F := x.F.prod y.F
  s := fun i => x.s i.1 + y.s i.2
  f := fun i => x.f i.1 ⊗ₐ y.f i.2

abbrev seq (y : Job H B D) : Job H A D where
  L := x.L × y.L
  F := x.F.prod y.F
  s := fun i => x.s i.1 + y.s i.2
  f := fun i => x.f i.1 ≫ₐ y.f i.2

abbrev pack (r : Shape) (x : r.pos → Job H A B) : Job H (A.pow r) (B.pow r) where
  L := ∀ i, (x i).L
  F := .pi (fun i => (x i).F)
  s := fun j => ∑ᶠ i, (x i).s (j i)
  f := fun j => batch A B r (fun i => (x i).f (j i))

abbrev pow (r : Shape) := pack r (fun _ => x)

/-- A bound witnessed by box restriction, adding a score floor. -/
def Reaches (p : Price C H) (c : WithBot ℝ) : Prop :=
  ∃ (P : Set x.L) (t : ℝ), x.F.IsBox P ∧
    (∀ i ∈ P, x.f i ≠ 0 → t ≤ x.s i) ∧
    c ≤ (x.mask P).val p + ↑t

/-- A witnessed rate. -/
abbrev rates (p : Price C H) := p.boxRates A B x.F x.s x.f

lemma rates_iff (c : WithBot ℝ) :
    c ∈ x.rates p ↔ ∃ (r : Shape) (_ : Nonempty r.pos),
      (x.pow r).Reaches p.stripped (Nat.card r.pos • c) := by
  simp only [← Tensor.nat_mul_price]
  rfl

variable {x}

lemma mask_ok (hx : x.Ok good) (P) : (x.mask P).Ok good := by
  refine ⟨hx.source, hx.target, hx.scores, fun i => ?_⟩
  change Runs _ _ (P.indicator _ i)
  classical
  rw [Set.indicator_apply]
  split
  · exact hx.runs i
  · exact .zero _ _

variable (x)

lemma mask_tensor (y : Job H X Y) (P Q) :
    (x.tensor y).mask (P ×ˢ Q) = (x.mask P).tensor (y.mask Q) := by
  unfold tensor mask
  simp only
  congr 1
  funext i
  by_cases a : i.1 ∈ P <;> by_cases b : i.2 ∈ Q <;> simp [a, b, Set.indicator]

lemma mask_seq (y : Job H B D) (P Q) :
    (x.seq y).mask (P ×ˢ Q) = (x.mask P).seq (y.mask Q) := by
  unfold seq mask
  simp only
  congr 1
  funext i
  by_cases a : i.1 ∈ P <;> by_cases b : i.2 ∈ Q <;> simp [a, b, Set.indicator]

end Job

variable {x : Job H A B} {y : Job H X Y}

lemma cancel_n {n : ℕ} (hn : 0 < n) {a b : WithBot ℝ} :
    n • a ≤ n • b ↔ a ≤ b := by
  rw [← Tensor.nat_mul_price, ← Tensor.nat_mul_price]
  exact mul_le_mul_iff_right₀ (by exact_mod_cast hn)

/-- Equal value on all masks; preserves windows both ways. -/
structure Mirror (p : Price C H) (x : Job H A B) (y : Job H X Y)
    (e : x.L ≃ y.L) : Prop where
  loc : ∀ z i j, y.F.eqAt z (e i) (e j) ↔ x.F.eqAt z i j
  scores : ∀ i, y.s (e i) = x.s i
  zero : ∀ i, y.f (e i) = 0 ↔ x.f i = 0
  masked : ∀ (P : Set x.L) (Q : Set y.L), (∀ i, e i ∈ Q ↔ i ∈ P) →
    (y.mask Q).val p = (x.mask P).val p

variable {e : x.L ≃ y.L}

lemma Mirror.symm (m : Mirror p x y e) : Mirror p y x e.symm where
  loc := by simp [← m.loc]
  scores := by simp [← m.scores]
  zero := by simp [← m.zero]
  masked P Q h := (m.masked _ _ (by simp [← h])).symm

lemma Mirror.val (m : Mirror p x y e) : y.val p = x.val p := by
  simpa only [Job.val, Job.mask, Set.indicator_univ] using
    m.masked Set.univ Set.univ (fun _ => Iff.rfl)

lemma Mirror.pull (m : Mirror p x y e) {c} (h : y.Reaches p c) : x.Reaches p c := by
  obtain ⟨Q, t, hQ, ht, hc⟩ := h
  refine ⟨e ⁻¹' Q, t, ?_, ?_, ?_⟩
  · intro i hi
    apply hQ
    intro z
    obtain ⟨j,hj,h⟩ := hi z
    exact ⟨_, hj, (m.loc ..).mpr h⟩
  · intro i hi h
    rw [← m.scores]
    exact ht _ hi fun he => h ((m.zero _).mp he)
  · rw [← m.masked (e ⁻¹' Q) Q (fun _ => Iff.rfl)]
    exact hc

end Envelope

open Envelope

namespace Price.BaseRules

variable {H : Type} [Zero H] {p : Price C H} {good : C → Prop}
  {A B X Y : Ports C} {x : Job H A B} {y : Job H X Y} {e : x.L ≃ y.L}

variable (hp : p.BaseRules good)
include hp

lemma mirror (hx : x.Ok good) (loc : ∀ z i j, y.F.eqAt z (e i) (e j) ↔ x.F.eqAt z i j)
    (scores : ∀ i, y.s (e i) = x.s i) {a b}
    (ha : p.Free good x.F X A a) (hb : p.Free good x.F B Y b)
    (entries : ∀ i, y.f (e i) = (a i).hom ≫ₐ x.f i ≫ₐ (b i).hom) :
    Mirror p x y e where
  loc := loc
  scores := scores
  zero i := by
    rw [entries]
    constructor
    · intro h
      simpa using congrArg (fun f => (a i).inv ≫ₐ f ≫ₐ (b i).inv) h
    · intro h
      simp [h]
  masked P Q h := by
    have ok := Job.mask_ok hx P
    refine Eq.trans (hp.equiv (hp.transport_le ok ha hb).1 e loc scores ?_)
      (hp.transport ok ha hb)
    intro i
    by_cases hi : i ∈ P
    · simp [Job.mask, hi, (h _).mpr hi, entries]
    · simp [Job.mask, hi, mt (h _).mp hi]

lemma mirror_via (hx : x.Ok good)
    (hX : X.Good good) (hY : Y.Good good) {a b}
    (ha : Fuses X A a) (hb : Fuses B Y b)
    (loc : ∀ z i j, y.F.eqAt z (e i) (e j) ↔ x.F.eqAt z i j)
    (scores : ∀ i, y.s (e i) = x.s i)
    (entries : ∀ i, y.f (e i) = a.hom ≫ₐ x.f i ≫ₐ b.hom) :
    Mirror p x y e :=
  hp.mirror hx loc scores (hp.free ha hX hx.source) (hp.free hb hx.target hY) entries

lemma mirror_reindex {y : Job H A B} {e : x.L ≃ y.L}
    (hx : x.Ok good)
    (loc : ∀ z i j, y.F.eqAt z (e i) (e j) ↔ x.F.eqAt z i j)
    (scores : ∀ i, y.s (e i) = x.s i)
    (entries : ∀ i, y.f (e i) = x.f i) :
    Mirror p x y e where
  loc := loc
  scores := scores
  zero := by simp [entries]
  masked P Q h := by
    classical
    refine hp.equiv (Job.mask_ok hx P) e loc scores ?_
    intro i
    simp [Job.mask, Set.indicator_apply, h, entries]

lemma tensor_reaches (hx : x.Ok good) (hy : y.Ok good)
    {c d} (hc : x.Reaches p c) (hd : y.Reaches p d) :
    (x.tensor y).Reaches p (c + d) := by
  obtain ⟨P, t, hP, ht, hc⟩ := hc
  obtain ⟨Q, u, hQ, hu, hd⟩ := hd
  refine ⟨P ×ˢ Q, t + u, ?_, ?_, ?_⟩
  · intro i h
    refine ⟨hP _ (fun z => ?_), hQ _ (fun z => ?_)⟩
    · obtain ⟨j,hj,e⟩ := h z
      exact ⟨_, hj.1, e.1⟩
    · obtain ⟨j,hj,e⟩ := h z
      exact ⟨_, hj.2, e.2⟩
  · intro i hi hne
    exact add_le_add (ht _ hi.1 fun hz => hne (by simp [hz]))
      (hu _ hi.2 fun hz => hne (by simp [hz]))
  · rw [Job.mask_tensor, WithBot.coe_add]
    refine (add_le_add hc hd).trans ?_
    rw [add_add_add_comm]
    exact add_le_add (hp.tensor (Job.mask_ok hx P) (Job.mask_ok hy Q)).ge le_rfl

end Price.BaseRules

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
