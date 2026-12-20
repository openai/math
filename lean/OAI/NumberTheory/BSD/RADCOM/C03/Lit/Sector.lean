module
public import Mathlib.Algebra.BigOperators.Expect
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.NF
public import OAI.NumberTheory.RankCircuits.Place

/-! # Absolute values over a rational place -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

/-- Rational place; infinity or a prime. -/
abbrev RP := Option Nat.Primes

/-- Field for embeddings at a rational place. -/
abbrev RFld : RP → Type
  | none => ℂ
  | some p => OAI.NumberTheory.RankCircuits.Cp p

instance : (r : RP) → NormedField (RFld r)
  | none => inferInstanceAs (NormedField ℂ)
  | some p => inferInstanceAs (NormedField (OAI.NumberTheory.RankCircuits.Cp p))

instance (r : RP) : CharZero (RFld r) := by
  cases r with
  | none => exact inferInstanceAs (CharZero ℂ)
  | some p => exact inferInstanceAs (CharZero (OAI.NumberTheory.RankCircuits.Cp p))

instance (r : RP) : IsAlgClosed (RFld r) := by
  cases r with
  | none => exact inferInstanceAs (IsAlgClosed ℂ)
  | some p => exact inferInstanceAs (IsAlgClosed (OAI.NumberTheory.RankCircuits.Cp p))

abbrev Emb (K : Type*) [Field K] (r : RP) := K →+* RFld r

structure AV (K : Type*) [Field K] (r : RP) where
  abs : AbsoluteValue K ℝ
  isEmb : ∃ σ : Emb K r, ∀ x, abs x = ‖σ x‖

abbrev Abs := AV KB
abbrev Sector (F : NF) (r : RP) := AV F r

variable {r : RP} {F G : NF} {K L : Type*} [Field K] [Field L]

def Emb.av (σ : Emb K r) : AV K r where
  abs := (NormedField.toAbsoluteValue _).comp σ.injective
  isEmb := ⟨σ, fun _ => rfl⟩

@[simp] lemma Emb.abs_av (σ : Emb K r) (x : K) : σ.av.abs x = ‖σ x‖ := rfl

namespace AV

lemma abs_injective : Function.Injective (abs (K := K) (r := r)) := by
  rintro ⟨⟩ ⟨⟩ h
  cases h
  rfl

@[ext] lemma ext {v w : AV K r} (h : ∀ x, v.abs x = w.abs x) : v = w :=
  abs_injective (by ext; apply h)

def comp (v : AV L r) (i : K →+* L) : AV K r where
  abs := v.abs.comp i.injective
  isEmb := by obtain ⟨σ,h⟩ := v.isEmb; exact ⟨σ.comp i, fun _ => h _⟩

@[simp] lemma abs_comp (v : AV L r) (i : K →+* L) (x : K) : (v.comp i).abs x = v.abs (i x) := rfl

end AV

lemma Emb.av_surjective : Function.Surjective (av (K := K) (r := r)) := by
  intro v
  obtain ⟨σ,h⟩ := v.isEmb
  exact ⟨σ, AV.ext fun x => (h x).symm⟩

instance [NumberField K] : Fintype (AV K r) := by
  classical exact Fintype.ofSurjective _ Emb.av_surjective

instance [NumberField K] : Nonempty (AV K r) :=
  (inferInstance : Nonempty (Emb K r)).map Emb.av

def Emb.restr (σ : Emb KB r) (F : NF) : Emb F r := σ.comp (algebraMap _ _)

@[simp] lemma Emb.restr_apply (σ : Emb KB r) (x : F) : σ.restr F x = σ x := rfl

lemma Emb.restr_surjective (F : NF) : Function.Surjective (fun σ : Emb KB r => σ.restr F) := by
  intro τ
  let := τ.toAlgebra
  let σ : KB →ₐ[F] RFld r := IsAlgClosed.lift
  exact ⟨σ.toRingHom, RingHom.ext fun x => σ.commutes x⟩

namespace AV

def restr (v : Abs r) (F : NF) : Sector F r := v.comp (algebraMap _ _)

@[simp] lemma abs_restr (v : Abs r) (x : F) : (v.restr F).abs x = v.abs x := rfl

lemma av_restr (σ : Emb KB r) (F : NF) : (σ.restr F).av = σ.av.restr F := rfl

lemma restr_surjective (F : NF) : Function.Surjective (fun v : Abs r => v.restr F) := by
  intro s
  obtain ⟨τ,rfl⟩ := Emb.av_surjective s
  obtain ⟨σ,rfl⟩ := Emb.restr_surjective _ τ
  exact ⟨σ.av, rfl⟩

def lift (s : Sector F r) : Abs r := (restr_surjective _ s).choose

@[simp] lemma restr_lift (s : Sector F r) : s.lift.restr F = s :=
  (restr_surjective _ s).choose_spec

instance : Nonempty (Abs r) := (inferInstance : Nonempty (Sector ⊥ r)).map lift

@[simp] lemma abs_lift (s : Sector F r) (x : F) : s.lift.abs x = s.abs x := by
  rw [← abs_restr, restr_lift]

def down (s : Sector G r) (h : F ≤ G) : Sector F r := s.comp (NF.incl h).toRingHom

@[simp] lemma abs_down (s : Sector G r) (h : F ≤ G) (x : F) :
    (s.down h).abs x = s.abs (NF.incl h x) := rfl

@[simp] lemma down_restr (v : Abs r) (h : F ≤ G) :
    (v.restr G).down h = v.restr F := rfl

lemma down_eq (s : Sector G r) (h : F ≤ G) : s.down h = s.lift.restr F := by
  rw [← down_restr _ h, restr_lift]

lemma restr_mono (h : F ≤ G) {v w : Abs r} (h' : v.restr G = w.restr G) :
    v.restr F = w.restr F := congrArg (fun s => down s h) h'

lemma restr_eq_iff {v w : Abs r} :
    v.restr F = w.restr F ↔ ∀ x ∈ F, v.abs x = w.abs x :=
  ⟨fun h x hx => congrArg (fun s => abs s ⟨x,hx⟩) h, fun h => ext fun x => h _ x.property⟩

variable [NumberField K]

/-- Weight over the rational place. -/
def weight (s : AV K r) : ℝ := Nat.card {σ : Emb K r // σ.av = s} / (Module.finrank ℚ K : ℝ)

lemma weight_lb (s : AV K r) : 1 / (Module.finrank ℚ K : ℝ) ≤ s.weight := by
  unfold weight
  obtain ⟨σ,h⟩ := Emb.av_surjective s
  have : Nonempty {σ : Emb K r // σ.av = s} := ⟨⟨σ,h⟩⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.card_pos) (by positivity)

lemma weight_pos (s : AV K r) : 0 < s.weight := by
  have h : 0 < Module.finrank ℚ K := Module.finrank_pos
  exact lt_of_lt_of_le (by positivity) s.weight_lb

open scoped BigOperators
lemma sum_weight_mul (f : AV K r → ℝ) :
    ∑ s, s.weight * f s = 𝔼 σ : Emb K r, f σ.av := by
  classical
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ,
    show Fintype.card (Emb K r) = _ from NumberField.Embeddings.card _ _,
    ← Fintype.sum_fiberwise' _ f]
  simp only [weight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card, div_mul_eq_mul_div, Finset.sum_div]

lemma sum_weight : ∑ s : AV K r, s.weight = 1 := by
  simpa using sum_weight_mul (fun _ : AV K r => 1)

lemma weight_le_one (s : AV K r) : s.weight ≤ 1 :=
  (Finset.single_le_sum (f := weight) (fun s _ => s.weight_pos.le)
    (Finset.mem_univ s)).trans_eq sum_weight

end AV
end OAI.NumberTheory.BSD.RADCOM
