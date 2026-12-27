module

public import OAI.NumberTheory.BirchSwinnertonDyer.Semisimple
public import Mathlib.RepresentationTheory.Character
import OAI.NumberTheory.BirchSwinnertonDyer.Nesbitt


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open scoped RepNotation
open Function Module

namespace Representation
open _root_.Representation

variable {k G V W : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

namespace Coeff

variable (ρ : Representation k G V)

/-- `End V` as a representation by action on the codomain. -/
private def columns : Representation k G (End k V) :=
  linHom (trivial k G V) ρ

private lemma columns_ss [Module.Finite k V] (h : ρ.IsSemisimpleRepresentation) :
    (columns ρ).IsSemisimpleRepresentation := by
  let b := Module.finBasis k V
  let f : columns ρ →ᵣ pi (fun _ : Fin (finrank k V) => ρ) :=
    .ofLinearMap (LinearMap.pi fun i => LinearMap.applyₗ (b i)) (fun _ _ => rfl)
  exact (IsSemisimpleRepresentation.pi fun _ => h).of_injective f
    (fun _ _ he => b.ext (congrFun he))

private def A : Subrepresentation (columns ρ) :=
  ⟨Submodule.span k (Set.range ρ), fun g _ hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      exact Submodule.subset_span ⟨g * h, map_mul ρ g h⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul _ _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih⟩

private lemma rho_mem (g : G) : ρ g ∈ (A ρ).toSubmodule :=
  Submodule.subset_span ⟨g, rfl⟩

/-- Matrix coefficient as a function of `g`, pairing against `ρ g`. -/
def T : End k V →ₗ[k] (G → k) where
  toFun x g := LinearMap.trace k V (ρ g * x)
  map_add' _ _ := funext fun _ => by simp [mul_add]
  map_smul' _ _ := funext fun _ => by simp

lemma T_rho (g h : G) : T ρ (ρ g) h = ρ.character (h * g) := by
  rw [character, map_mul]; rfl

private lemma T_act (g h : G) (x : End k V) : T ρ (ρ g * x) h = T ρ x (h * g) := by
  change LinearMap.trace _ _ _ = LinearMap.trace _ _ _
  rw [map_mul ρ, mul_assoc]

variable [Module.Finite k V] [CharZero k]

private lemma faithful (h : ρ.IsSemisimpleRepresentation) (x : End k V)
    (hx : x ∈ (A ρ).toSubmodule) (hx' : T ρ x = 0) : x = 0 := by
  let P : Subrepresentation (columns ρ) :=
    ⟨(A ρ).toSubmodule ⊓ (T ρ).ker, fun g y hy =>
      ⟨(A ρ).apply_mem_toSubmodule g hy.1, funext fun h =>
        (T_act _ _ _ _).trans (congrFun (show T ρ y = 0 from hy.2) _)⟩⟩
  obtain ⟨p, hp⟩ := (columns_ss ρ h).leftInverse P.subtype Subtype.val_injective
  let r := P.subtype.comp p
  have fixed (y) (hy : y ∈ P) : r y = y := congrArg Subtype.val (hp ⟨y, hy⟩)
  have mult (y) (hy : y ∈ (A ρ).toSubmodule) : r y = y * r 1 := by
    change y ∈ Submodule.span k (Set.range ρ) at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, rfl⟩ := hy
      exact Eq.trans (congrArg r (mul_one _).symm) (r.comm g 1)
    | zero => simp
    | add => simp [*, add_mul]
    | smul => simp [*]
  have hm : r 1 ∈ P := (p 1).property
  have hi : IsIdempotentElem (r 1) :=
    (mult _ hm.1).symm.trans (fixed _ hm)
  have ht : LinearMap.trace k V (r 1) = 0 := by
    have : LinearMap.trace k V (ρ 1 * r 1) = 0 :=
      congrFun (show T ρ (r 1) = 0 from hm.2) 1
    simpa using this
  calc
    x = r x := (fixed _ ⟨hx, hx'⟩).symm
    _ = 0 := by rw [mult _ hx, LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hi ht, mul_zero]

omit [CharZero k] in
private lemma finite_recovery {ι : Type*} (F : V →ₗ[k] (ι → k))
    (hF : ∀ x, F x = 0 → x = 0) :
    ∃ (s : Finset ι) (q : (s → k) →ₗ[k] V), ∀ x, q (fun i => F x i) = x := by
  classical
  let f (s : Finset ι) : V →ₗ[k] (s → k) :=
    LinearMap.pi fun i => LinearMap.proj i.1 ∘ₗ F
  obtain ⟨s, _, hs⟩ := (measure (fun s => finrank k (f s).ker)).wf.has_min
    Set.univ Set.univ_nonempty
  have hk : (f s).ker = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => hF x (funext fun i => ?_)
    have e : (f (insert i s)).ker = (f s).ker :=
      Submodule.eq_of_le_of_finrank_le (fun y hy =>
        LinearMap.mem_ker.mpr (funext fun j =>
          congrFun (LinearMap.mem_ker.mp hy) ⟨_, Finset.mem_insert_of_mem j.2⟩))
        (le_of_not_gt (hs _ True.intro))
    rw [← e] at hx
    exact congrFun (LinearMap.mem_ker.mp hx) ⟨i, Finset.mem_insert_self ..⟩
  obtain ⟨q, hq⟩ := LinearMap.exists_leftInverse_of_injective _ hk
  exact ⟨s, q, DFunLike.congr_fun hq⟩

/-- Linear recovery of all matrix entries from finitely many translates
of the character. -/
lemma recover (h : ρ.IsSemisimpleRepresentation) :
    ∃ (s : Finset G) (q : (s → k) →ₗ[k] End k V),
      ∀ g, q (fun i => ρ.character (i * g)) = ρ g := by
  obtain ⟨s, q, hq⟩ := finite_recovery (V := (A ρ).toSubmodule)
    (T ρ ∘ₗ (A ρ).toSubmodule.subtype) (fun x hx => Subtype.ext (faithful ρ h x x.2 hx))
  refine ⟨s, (A ρ).toSubmodule.subtype ∘ₗ q, fun g => ?_⟩
  simp_rw [← T_rho]
  exact congrArg Subtype.val (hq ⟨_, rho_mem ρ g⟩)

/-- If a linear character is in the span of translates of the trace,
the representation contains that line. -/
lemma eigen (h : ρ.IsSemisimpleRepresentation) (χ : G →* k)
    (hχ : (χ : G → k) ∈ Submodule.span k (Set.range fun g x => ρ.character (g * x))) :
    ∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = χ g • v := by
  have mle : Submodule.span k (Set.range fun g x => ρ.character (g * x)) ≤
      (A ρ).toSubmodule.map (T ρ) := Submodule.span_le.mpr (by
    rintro _ ⟨g, rfl⟩
    exact ⟨_, rho_mem ρ g, funext fun x => (T_rho _ _ _).trans (char_mul_comm ..)⟩)
  obtain ⟨y, hy, he⟩ := mle hχ
  have hm (g) : ρ g * y = χ g • y := by
    refine sub_eq_zero.mp (faithful ρ h _ ((A ρ).toSubmodule.sub_mem
      ((A ρ).apply_mem_toSubmodule g hy) ((A ρ).toSubmodule.smul_mem _ hy)) ?_)
    rw [map_sub, map_smul, sub_eq_zero]
    ext x
    rw [Pi.smul_apply, T_act, he, map_mul, smul_eq_mul, mul_comm]
  have : ∃ v, y v ≠ 0 := by
    by_contra! hy
    rw [show y = 0 from LinearMap.ext hy, map_zero] at he
    simpa using congrFun he 1
  obtain ⟨v, hv⟩ := this
  exact ⟨y v, hv, fun g => DFunLike.congr_fun (hm g) v⟩

end Coeff

theorem IsSemisimpleRepresentation.equiv_of_character_eq
    [Module.Finite k V] [Module.Finite k W] [CharZero k]
    {ρ : Representation k G V} {σ : Representation k G W}
    (h₁ : ρ.IsSemisimpleRepresentation) (h₂ : σ.IsSemisimpleRepresentation)
    (h : ρ.character = σ.character) : Nonempty (ρ ≃ᵣ σ) := by
  exact equiv_of_trace_eq (fun g => congrFun h g)

end Representation

end OAI.NumberTheory.BirchSwinnertonDyer
