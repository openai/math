module

public import OAI.NumberTheory.Langlands.FRep.FRepExact
public import OAI.NumberTheory.Langlands.FRep.FRepHom
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Maschke

/-!
# Simple and semisimple representations

Core theory, including Schur's lemma, splitting, sums and Maschke.
-/

@[expose] public section

set_option autoImplicit false

universe u

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k l : Type} {G : Type u} {H : Type*} [Field k] [Field l] [Group G] [Group H]
  (X Y Z : FRep k G)

open Function
open scoped MonoidAlgebra

/-! ### Module dictionary -/

abbrev asModule := X.ρ.asModule

abbrev asL : X.Hom Y ≃ₗ[k] X.asModule →ₗ[k[G]] Y.asModule :=
  Representation.IntertwiningMap.equivLinearMapAsModule _ _

abbrev asSubmodule : X.Subrep ≃o Submodule k[G] X.asModule :=
  Subrepresentation.subrepresentationSubmoduleOrderIso

def asModuleSub (S : X.Subrep) : (X.sub S).asModule ≃ₗ[k[G]] (X.asSubmodule S) :=
  LinearEquiv.ofBijective (((X.sub S).asL X (X.subtype S)).codRestrict
    (X.asSubmodule S) (fun x => x.2)) bijective_id

theorem simple_iff_module : X.Simple ↔ IsSimpleModule k[G] X.asModule :=
  Representation.irreducible_iff_isSimpleModule_asModule X.ρ

theorem semisimple_iff_module : X.Semisimple ↔ IsSemisimpleModule k[G] X.asModule :=
  Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule X.ρ

theorem simple_sub_iff (S : X.Subrep) : (X.sub S).Simple ↔ IsAtom S := by
  rw [simple_iff_module, (X.asModuleSub S).isSimpleModule_iff, isSimpleModule_iff_isAtom,
    X.asSubmodule.isAtom_iff]

theorem semisimple_sub_iff_module (S : X.Subrep) :
    (X.sub S).Semisimple ↔ IsSemisimpleModule k[G] (X.asSubmodule S) :=
  semisimple_iff_module _ |>.trans (X.asModuleSub S).isSemisimpleModule_iff

variable {X Y Z}

theorem Iso.simple : X.Iso Y → (X.Simple ↔ Y.Simple)
  | ⟨e⟩ => (Subrepresentation.congrEquiv e).isSimpleOrder_iff

theorem Iso.semisimple : X.Iso Y → (X.Semisimple ↔ Y.Semisimple)
  | ⟨e⟩ => (Subrepresentation.congrEquiv e).complementedLattice_iff

/-! ### Simplicity -/

variable (X) in
theorem simple_iff : X.Simple ↔ 0 < X.dim ∧ ∀ S : X.Subrep, S = ⊥ ∨ S = ⊤ := by
  rw [Simple, isSimpleOrder_iff]
  have : Nontrivial X.Subrep ↔ 0 < X.dim := by
    have hb : (⊤ : X.Subrep) = ⊥ ↔ X.dim = 0 := by
      rw [← X.dim_sub_eq_zero, X.sub_top.dim]
    exact ⟨fun _ => Nat.pos_of_ne_zero (mt hb.mpr top_ne_bot),
      fun h => ⟨_, _, mt hb.mp h.ne'⟩⟩
  rw [this]

theorem Simple.dim_pos (h : X.Simple) : 0 < X.dim := (X.simple_iff.mp h).1

theorem Simple.nontrivial (h : X.Simple) : Nontrivial X := X.dim_pos_iff.mp h.dim_pos

theorem Simple.eq_bot_or_top (h : X.Simple) (S : X.Subrep) : S = ⊥ ∨ S = ⊤ :=
  (X.simple_iff.mp h).2 S

theorem Simple.semisimple (h : X.Simple) : X.Semisimple := by
  have : IsSimpleOrder X.Subrep := h
  unfold Semisimple
  infer_instance

theorem simple_of_dim_one (h : X.dim = 1) : X.Simple := by
  refine X.simple_iff.mpr ⟨by omega, fun S => ?_⟩
  rw [← X.dim_sub_eq_zero, ← X.dim_sub_eq]
  have := (X.ses_sub_quot S).dim
  omega

@[simp] theorem not_simple_zero : ¬(0 : FRep k G).Simple := by simp [simple_iff]

@[simp] theorem simple_one : (1 : FRep k G).Simple := simple_of_dim_one dim_one

@[simp] theorem simple_line (χ : G →* k) : (line χ).Simple := simple_of_dim_one (dim_line _)

/-! ### Schur -/

namespace Simple

open Langlands

theorem injective (h : X.Simple) {f : X.Hom Y} (hf : f ≠ 0) : Injective f :=
  f.ker_eq_bot.mp ((h.eq_bot_or_top f.ker).resolve_right (mt f.ker_eq_top.mp hf))

theorem surjective (h : Y.Simple) {f : X.Hom Y} (hf : f ≠ 0) : Surjective f :=
  f.range_eq_top.mp ((h.eq_bot_or_top f.range).resolve_left (mt f.range_eq_bot.mp hf))

theorem bijective (h : X.Simple) (h' : Y.Simple) {f : X.Hom Y} (hf : f ≠ 0) : Bijective f :=
  ⟨h.injective hf, h'.surjective hf⟩

theorem iso (h : X.Simple) (h' : Y.Simple) {f : X.Hom Y} (hf : f ≠ 0) : X.Iso Y :=
  ⟨f.ofBijective (h.bijective h' hf)⟩

theorem hom_eq_zero (h : X.Simple) (h' : Y.Simple) (hne : ¬X.Iso Y)
    (f : X.Hom Y) : f = 0 := by
  by_contra hf
  exact hne (h.iso h' hf)

theorem embeds_iff (h : X.Simple) : X.Embeds Y ↔ 0 < X.homDim Y := by
  rw [homDim_pos]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, fun h0 => by
      have := h.nontrivial
      obtain ⟨x, hx⟩ := exists_ne (0 : X)
      exact hx (hf (by rw [h0]; rfl))⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, h.injective hf⟩

theorem homDim_self_pos (h : X.Simple) : 0 < X.homDim X :=
  h.embeds_iff.mp (.refl X)

theorem homDim_pos_iff (h : X.Simple) (h' : Y.Simple) : 0 < X.homDim Y ↔ X.Iso Y :=
  ⟨fun h₁ => let ⟨_, hf⟩ := (homDim_pos X Y).mp h₁; h.iso h' hf,
   fun h₁ => h.embeds_iff.mp h₁.embeds⟩

theorem homDim_zero (h : X.Simple) (h' : Y.Simple) (hne : ¬X.Iso Y) : X.homDim Y = 0 :=
  (homDim_eq_zero X Y).mpr (h.hom_eq_zero h' hne)

variable [IsAlgClosed k]

theorem homDim_self (h : X.Simple) : X.homDim X = 1 :=
  letI : X.ρ.IsIrreducible := h
  Representation.IsIrreducible.finrank_intertwiningMap_self X.ρ

theorem exists_smul (h : X.Simple) (f : X.Hom X) : ∃ a : k, f = a • X.idHom := by
  have : X.ρ.IsIrreducible := h
  obtain ⟨a, ha⟩ :=
    Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2 f
  exact ⟨a, ha.symm⟩

theorem exists_smul_of_commutes (h : X.Simple) (f : X →ₗ[k] X)
    (hf : ∀ g, Commute f (X.ρ g)) : ∃ a : k, f = a • LinearMap.id := by
  obtain ⟨a, ha⟩ := h.exists_smul ⟨f, fun g => (hf g).eq⟩
  exact ⟨a, congrArg (fun t : X.Hom X => t.toLinearMap) ha⟩

theorem dim_of_comm [IsMulCommutative G] (h : X.Simple) : X.dim = 1 :=
  letI : X.ρ.IsIrreducible := h
  Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative X.ρ

end Simple

theorem ρ_of_dim_one (h : X.dim = 1) (g : G) : X.ρ g = X.det g • LinearMap.id := by
  unfold dim at h
  obtain ⟨a, ha, -⟩ := (X.ρ g).existsUnique_eq_smul_id_of_finrank_eq_one h
  change X.ρ g = LinearMap.det (X.ρ g) • LinearMap.id
  rw [ha, LinearMap.det_smul, h, pow_one, LinearMap.det_id, mul_one]

theorem iso_line (h : X.dim = 1) : X.Iso (line X.det) := by
  let e : X ≃ₗ[k] k := .ofFinrankEq _ _ (h.trans (Module.finrank_self k).symm)
  refine ⟨Equiv.mkOf _ _ e fun g x => ?_⟩
  rw [ρ_of_dim_one h]
  exact e.map_smul _ x

@[simp] theorem line_iso_line {χ ψ : G →* k} : (line χ).Iso (line ψ) ↔ χ = ψ :=
  ⟨fun h => by simpa using h.det, fun h => by rw [h]⟩

/-! ### Complete reducibility -/

theorem Semisimple.exists_isCompl (h : X.Semisimple) (S : X.Subrep) :
    ∃ T, IsCompl S T :=
  ComplementedLattice.exists_isCompl (self := h) S

theorem Semisimple.exists_leftInverse (h : Y.Semisimple) (i : X.Hom Y) (hi : Injective i) :
    ∃ r : Y.Hom X, LeftInverse r i := by
  have := Y.semisimple_iff_module.mp h
  obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property (X.asL Y i) hi LinearMap.id
  exact ⟨(Y.asL X).symm r, DFunLike.congr_fun hr⟩

theorem Semisimple.exists_rightInverse (h : Y.Semisimple) (p : Y.Hom X) (hp : Surjective p) :
    ∃ s : X.Hom Y, RightInverse s p := by
  have := Y.semisimple_iff_module.mp h
  obtain ⟨s, hs⟩ := IsSemisimpleModule.lifting_property (Y.asL X p) hp LinearMap.id
  exact ⟨(X.asL Y).symm s, DFunLike.congr_fun hs⟩

variable (X) in
theorem semisimple_iff_retract :
    X.Semisimple ↔ ∀ S : X.Subrep, ∃ r : X.Hom (X.sub S), LeftInverse r (X.subtype S) := by
  refine ⟨fun h S => h.exists_leftInverse _ (X.subtype_injective S), fun h => ⟨fun S => ?_⟩⟩
  obtain ⟨r, hr⟩ := h S
  exact ⟨r.ker, Subrepresentation.isCompl_iff_isCompl.mpr
    (LinearMap.isCompl_of_proj (f := r.toLinearMap) hr)⟩

theorem Semisimple.of_injective (h : Y.Semisimple) (f : X.Hom Y) (hf : Injective f) :
    X.Semisimple := by
  have := Y.semisimple_iff_module.mp h
  exact X.semisimple_iff_module.mpr (IsSemisimpleModule.of_injective (X.asL Y f) hf)

theorem Semisimple.of_surjective (h : X.Semisimple) (f : X.Hom Y) (hf : Surjective f) :
    Y.Semisimple := by
  have := X.semisimple_iff_module.mp h
  exact Y.semisimple_iff_module.mpr (IsSemisimpleModule.of_surjective (X.asL Y f) hf)

theorem Semisimple.sub (h : X.Semisimple) (S : X.Subrep) : (X.sub S).Semisimple :=
  h.of_injective _ (X.subtype_injective S)

theorem Semisimple.quot (h : X.Semisimple) (S : X.Subrep) : (X.quot S).Semisimple :=
  h.of_surjective _ (X.mkQ_surjective S)

theorem Embeds.semisimple : X.Embeds Y → Y.Semisimple → X.Semisimple
  | ⟨i, hi⟩, h => h.of_injective i hi

theorem IsSubquotient.embeds (h : X.IsSubquotient Y) (hy : Y.Semisimple) : X.Embeds Y := by
  obtain ⟨S, p, hp⟩ := h
  obtain ⟨s, hs⟩ := (hy.sub S).exists_rightInverse p hp
  exact Embeds.trans ⟨s, hs.injective⟩ (Y.embeds_sub S)

theorem IsSubquotient.semisimple (h : X.IsSubquotient Y) (hy : Y.Semisimple) : X.Semisimple :=
  (h.embeds hy).semisimple hy

theorem SES.semisimple (h : X.SES Y Z) (hy : Y.Semisimple) : X.Semisimple ∧ Z.Semisimple :=
  ⟨h.embeds.semisimple hy, h.isSubquotient_right.semisimple hy⟩

/-- Split a short exact sequence using a retraction. -/
def ShortExact.splitLeft {i : X.Hom Y} {p : Y.Hom Z} (h : ShortExact i p)
    (r : Y.Hom X) (hr : LeftInverse r i) : Y.Equiv (X.prod Z) :=
  (r.prod' p).ofBijective <| (r.prod' p).bijective_of_injective_of_dim (by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hy₁ : r y = 0 := congrArg Prod.fst hy
    have hy₂ : p y = 0 := congrArg Prod.snd hy
    obtain ⟨x, rfl⟩ := (h.exact y).mp hy₂
    rw [hr x] at hy₁
    rw [hy₁, map_zero]) (h.ses.dim.trans (dim_prod _ _).symm)

theorem SES.split (h : X.SES Y Z) (hy : Y.Semisimple) : Y.Iso (X.prod Z) :=
  let ⟨i, _, e⟩ := h
  let ⟨r, hr⟩ := hy.exists_leftInverse i e.injective
  ⟨e.splitLeft r hr⟩

/-! ### Sums -/

theorem Semisimple.range (h : X.Semisimple) (f : X.Hom Y) : (Y.sub f.range).Semisimple :=
  h.of_surjective _ f.rangeRestrict_surjective

theorem Semisimple.sup {S T : X.Subrep} (hs : (X.sub S).Semisimple)
    (ht : (X.sub T).Semisimple) : (X.sub (S ⊔ T)).Semisimple := by
  rw [semisimple_sub_iff_module] at hs ht ⊢
  rw [OrderIso.map_sup]
  exact IsSemisimpleModule.sup hs ht

theorem Semisimple.sSup {s : Set X.Subrep} (h : ∀ S ∈ s, (X.sub S).Semisimple) :
    (X.sub (sSup s)).Semisimple := by
  rw [semisimple_sub_iff_module, OrderIso.map_sSup]
  exact isSemisimpleModule_biSup_of_isSemisimpleModule_submodule
    (fun S hs => (X.semisimple_sub_iff_module S).mp (h S hs))

theorem Semisimple.iSup {ι : Sort*} {S : ι → X.Subrep} (h : ∀ i, (X.sub (S i)).Semisimple) :
    (X.sub (⨆ i, S i)).Semisimple := by
  rw [← sSup_range]
  apply Semisimple.sSup
  rintro _ ⟨i, rfl⟩
  exact h i

theorem semisimple_of_iSup {ι : Sort*} {S : ι → X.Subrep}
    (h : ∀ i, (X.sub (S i)).Semisimple) (ht : ⨆ i, S i = ⊤) : X.Semisimple := by
  apply X.sub_top.semisimple.mp
  rw [← ht]
  exact Semisimple.iSup h

variable (X Y) in
theorem sup_range_inl_inr : (X.inl Y).range ⊔ (X.inr Y).range = ⊤ :=
  top_unique fun ⟨x, y⟩ _ => Subrepresentation.mem_sup.mpr
    ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, Prod.ext (add_zero x) (zero_add y)⟩

theorem Semisimple.prod (hx : X.Semisimple) (hy : Y.Semisimple) : (X.prod Y).Semisimple := by
  apply (X.prod Y).sub_top.semisimple.mp
  rw [← sup_range_inl_inr]
  exact (hx.range _).sup (hy.range _)

@[simp] theorem semisimple_prod : (X.prod Y).Semisimple ↔ X.Semisimple ∧ Y.Semisimple :=
  ⟨(X.ses_prod Y).semisimple, fun ⟨hx, hy⟩ => hx.prod hy⟩

variable {ι : Type} [Finite ι] (A : ι → FRep k G)

theorem iSup_range_single [DecidableEq ι] : ⨆ i, (single A i).range = ⊤ := by
  let := Fintype.ofFinite ι
  apply top_unique
  intro x _
  rw [← sum_single A x]
  apply (⨆ i, (single A i).range).toSubmodule.sum_mem
  exact fun i _ => (le_iSup (fun j => (single A j).range) i) ⟨_, rfl⟩

variable {A} in
theorem Semisimple.pi (h : ∀ i, (A i).Semisimple) : (pi A).Semisimple := by
  classical
  exact semisimple_of_iSup (fun i => (h i).range (single A i)) (iSup_range_single A)

theorem single_injective [DecidableEq ι] (i : ι) : Injective (single A i) :=
  LeftInverse.injective (g := proj A i) (fun x => by simp)

theorem proj_surjective (i : ι) : Surjective (proj A i) := by
  classical
  exact fun x => ⟨single A i x, by simp⟩

@[simp] theorem semisimple_pi : (pi A).Semisimple ↔ ∀ i, (A i).Semisimple :=
  ⟨fun h i => h.of_surjective _ (proj_surjective A i), Semisimple.pi⟩

theorem Semisimple.copies (h : X.Semisimple) (n : ℕ) : (X.copies n).Semisimple :=
  Semisimple.pi fun _ => h

@[simp] theorem semisimple_one : (1 : FRep k G).Semisimple := simple_one.semisimple

@[simp] theorem semisimple_line (χ : G →* k) : (line χ).Semisimple :=
  (simple_line χ).semisimple

@[simp] theorem semisimple_zero : (0 : FRep k G).Semisimple :=
  ((1 : FRep k G).sub_bot).semisimple.mp (semisimple_one.sub _)

/-! ### Maschke -/

variable (X)

theorem semisimple_of_card_ne_zero [Finite G] (h : (Nat.card G : k) ≠ 0) : X.Semisimple := by
  have : NeZero (Nat.card G : k) := ⟨h⟩
  change X.ρ.IsSemisimpleRepresentation
  infer_instance

theorem semisimple_of_finite [Finite G] [CharZero k] : X.Semisimple :=
  X.semisimple_of_card_ne_zero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')

end OAI.NumberTheory.Langlands.FRep
