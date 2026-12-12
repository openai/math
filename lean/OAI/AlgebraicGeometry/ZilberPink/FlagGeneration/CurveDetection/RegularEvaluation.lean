module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Evaluation

/-!
# Evaluable regular functions
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

variable {S T : Hall}

def Has (S : Hall) (f : S.Pt → ℂ) : Prop := ∃ a : S.A, ∀ s, s a = f s

namespace Has

variable {f g : S.Pt → ℂ}

lemma atom (a : S.A) : Has S (fun s => s a) := ⟨_,fun _ => rfl⟩

lemma zero : Has S (fun _ => 0) := ⟨0,fun s => map_zero s⟩

lemma one : Has S (fun _ => 1) := ⟨1,fun s => map_one s⟩

lemma rat (r : ℚ) : Has S (fun _ => r) := ⟨_,fun s => cast_q s r⟩

lemma ofNat (n : ℕ) [n.AtLeastTwo] : Has S (fun _ => ofNat(n)) :=
  ⟨_,fun s => map_ofNat s _⟩

lemma pull (p : Hom T S) (h : Has S f) : Has T (fun t => f (p.pt t)) :=
  h.elim fun a e => ⟨p.ψ a,fun t => e (p.pt t)⟩

lemma pow (h : Has S f) (n : ℕ) : Has S (fun s => f s ^ n) :=
  let ⟨a,e⟩ := h
  ⟨a^n,fun s => by rw [map_pow,e]⟩

lemma add (h : Has S f) (k : Has S g) : Has S (fun s => f s + g s) :=
  let ⟨a,e⟩ := h
  let ⟨b,r⟩ := k
  ⟨a + b,fun s => by rw [map_add,e,r]⟩

lemma sub (h : Has S f) (k : Has S g) : Has S (fun s => f s - g s) :=
  let ⟨a,e⟩ := h
  let ⟨b,r⟩ := k
  ⟨a - b,fun s => by rw [map_sub,e,r]⟩

lemma mul (h : Has S f) (k : Has S g) : Has S (fun s => f s * g s) :=
  let ⟨a,e⟩ := h
  let ⟨b,r⟩ := k
  ⟨a * b,fun s => by rw [map_mul,e,r]⟩

lemma inv (h : Has S f) (h0 : ∀ s, f s ≠ 0) : Has S (fun s => (f s)⁻¹) := by
  obtain ⟨a,e⟩ := h
  have u := (Plain.unit_hall S a).mpr (fun s => by rw [e]; exact h0 s)
  exact ⟨_,fun s => (map_unit_inv s u).trans (by rw [e])⟩

lemma div (h : Has S f) (k : Has S g) (h0 : ∀ s, g s ≠ 0) : Has S (fun s => f s / g s) := by
  simp_rw [div_eq_mul_inv]
  exact h.mul (k.inv h0)

variable {E : IntermediateField ℚ ℂ} {ι : Type}
  (P : Plain E ι) (le : E ≤ S.E) {v : S.Pt → ι → ℂ}

include le

lemma eval (h : ∀ i, Has S (fun s => v s i)) : Has S (fun s => P.eval (v s)) := by
  choose x hx using h
  exact ⟨_,fun s => (P.eval_poly S le x s).trans
    (congrArg P.eval (funext fun i => hx i s))⟩

variable [FiniteDimensional ℚ E] [Finite ι]

lemma exists_hom (h : ∀ i, Has S (fun s => v s i)) (hv : ∀ s, v s ∈ P.good) :
    ∃ p : Hom S P.H, ∀ s, P.coord (p.pt s) = v s := by
  choose x hx using h
  have k : P.Defined S le x :=
    (P.defined_iff ..).mpr fun s => (show s ∘ x = v s from funext (fun i => hx i s)).symm ▸ hv s
  exact ⟨_,fun s => funext fun i => (P.liftHom_coord k s i).trans (hx i s)⟩

omit le in
lemma coord (i : ι) : Has P.H (fun s => P.coord s i) := atom _

end Has

lemma hom_ext {p q : Hom S T} (h : ∀ s, p.pt s = q.pt s) : p = q :=
  Hom.ext (RingHom.ext fun x => hall_ext fun s => congrArg (fun t => t x) (h s))

lemma comp_pt {R : Hall} (p : Hom S T) (q : Hom R S) (s) :
    (p.comp q).pt s = p.pt (q.pt s) := rfl
