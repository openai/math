module

public import OAI.NumberTheory.Langlands.FRep.FRepOp
public import OAI.NumberTheory.Langlands.SubrepLattice

/-!
# Subrepresentations and quotients

Subobjects, quotients, short exact sequences, and the relation of being a subquotient.
-/

@[expose] public section

set_option autoImplicit false

universe u

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open Langlands

variable {k l : Type} {G : Type u} {H : Type*} [Field k] [Field l] [Group G] [Group H]
  (X Y Z : FRep k G)

open Function

/-! ### Maps associated to a subrepresentation -/

variable (S : X.Subrep)

/-- Inclusion. -/
def subtype : (X.sub S).Hom X :=
  Hom.mk' _ _ S.toSubmodule.subtype (fun _ _ => rfl)

@[simp] theorem subtype_apply (x : X.sub S) : X.subtype S x = x.val := rfl

@[simp] theorem range_subtype : (X.subtype S).range = S :=
  Subrepresentation.ext S.toSubmodule.range_subtype

theorem subtype_injective : Injective (X.subtype S) := Subtype.val_injective

theorem ρ_sub (g : G) (x : X.sub S) :
    ((X.sub S).ρ g x).val = X.ρ g x.val := rfl

/-- Quotient map. -/
def mkQ : X.Hom (X.quot S) :=
  Hom.mk' _ _ S.toSubmodule.mkQ (fun _ _ => rfl)

@[simp] theorem ker_mkQ : (X.mkQ S).ker = S :=
  Subrepresentation.ext S.toSubmodule.ker_mkQ

theorem mkQ_surjective : Surjective (X.mkQ S) := S.toSubmodule.mkQ_surjective

@[simp] theorem mkQ_eq_zero {x : X} : X.mkQ S x = 0 ↔ x ∈ S := by
  rw [← (X.mkQ S).mem_ker _ _, ker_mkQ]

theorem ρ_quot (g : G) (x : X) :
    (X.quot S).ρ g (X.mkQ S x) = X.mkQ S (X.ρ g x) := rfl

/-- Inclusion for nested subrepresentations. -/
def inclusion {S T : X.Subrep} (h : S ≤ T) : (X.sub S).Hom (X.sub T) :=
  Hom.mk' _ _ (Submodule.inclusion h) (fun _ _ => rfl)

@[simp] theorem inclusion_val {S T : X.Subrep} (h : S ≤ T) (x : X.sub S) :
    (X.inclusion h x).val = x.val := rfl

theorem inclusion_injective {S T : X.Subrep} (h : S ≤ T) :
    Injective (X.inclusion h) :=
  Submodule.inclusion_injective h

namespace Hom
variable {X Y Z} (f : X.Hom Y) (T : Y.Subrep)

/-- Restrict the codomain. -/
def codRestrict (h : ∀ x, f x ∈ T) : X.Hom (Y.sub T) :=
  mk' _ _ (f.toLinearMap.codRestrict T.toSubmodule h)
    (fun g x => Subtype.ext (f.comm g x))

@[simp] theorem codRestrict_val (h) (x) : (f.codRestrict T h x).val = f x := rfl

/-- Range factorization. -/
def rangeRestrict : X.Hom (Y.sub f.range) :=
  f.codRestrict _ fun x => ⟨x, rfl⟩

@[simp] theorem rangeRestrict_val (x : X) : (f.rangeRestrict x).val = f x := rfl

theorem rangeRestrict_surjective : Surjective f.rangeRestrict := by
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

@[simp] theorem ker_rangeRestrict : f.rangeRestrict.ker = f.ker :=
  SetLike.ext fun _ => Subtype.ext_iff

variable (S : X.Subrep)

/-- Induced map between subrepresentations. -/
def mapSub (S : X.Subrep) (T : Y.Subrep) (h : S ≤ T.comap f) :
    (X.sub S).Hom (Y.sub T) :=
  codRestrict (f.comp (X.subtype S)) T (fun x => h x.2)

@[simp] theorem mapSub_val (S : X.Subrep) (T : Y.Subrep)
    (h : S ≤ T.comap f) (x : X.sub S) :
    (f.mapSub S T h x).val = f x.val := rfl

/-- Factor through a quotient. -/
def liftQ (h : S ≤ f.ker) : (X.quot S).Hom Y :=
  mk' _ _ (S.toSubmodule.liftQ f.toLinearMap h) (by
    intro g x
    obtain ⟨x, rfl⟩ := X.mkQ_surjective S x
    exact f.comm g x)

@[simp] theorem liftQ_mk (h) (x) : f.liftQ S h (X.mkQ S x) = f x := rfl

/-- Induced map between quotients. -/
def mapQ (S : X.Subrep) (T : Y.Subrep) (h : S ≤ T.comap f) :
    (X.quot S).Hom (Y.quot T) :=
  liftQ ((Y.mkQ T).comp f) S (by
    rw [Representation.IntertwiningMap.ker_comp, ker_mkQ]
    exact h)

@[simp] theorem mapQ_mk (S : X.Subrep) (T : Y.Subrep)
    (h : S ≤ T.comap f) (x : X) :
    f.mapQ S T h (X.mkQ S x) = Y.mkQ T (f x) := rfl

/-! ### Isomorphism theorems -/

theorem bijective_of_injective_of_dim (hf : Injective f) (hd : X.dim = Y.dim) :
    Bijective f :=
  ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := f.toLinearMap) hd).mp hf⟩

theorem bijective_of_surjective_of_dim (hf : Surjective f) (hd : X.dim = Y.dim) :
    Bijective f :=
  ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := f.toLinearMap) hd).mpr hf, hf⟩

def equivRange (hf : Injective f) : X.Equiv (Y.sub f.range) :=
  f.rangeRestrict.ofBijective ⟨by
    rw [← f.rangeRestrict.ker_eq_bot, ker_rangeRestrict]
    exact f.ker_eq_bot.mpr hf, f.rangeRestrict_surjective⟩

@[simp] theorem equivRange_val (hf) (x : X) :
    (f.equivRange hf x).val = f x := rfl

def quotEquiv (hk : f.ker = S) (hf : Surjective f) : (X.quot S).Equiv Y :=
  (f.liftQ S hk.ge).ofBijective (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨x, rfl⟩ := X.mkQ_surjective S x
      rw [liftQ_mk] at hx
      rw [mkQ_eq_zero, ← hk]
      exact hx
    · intro y
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨X.mkQ S x, rfl⟩)

@[simp] theorem quotEquiv_mk (hk hf) (x) :
    f.quotEquiv S hk hf (X.mkQ S x) = f x := rfl

def quotKerEquivRange : (X.quot f.ker).Equiv (Y.sub f.range) :=
  f.rangeRestrict.quotEquiv _ f.ker_rangeRestrict f.rangeRestrict_surjective

@[simp] theorem quotKerEquivRange_mk_val (x) :
    (f.quotKerEquivRange (X.mkQ _ x)).val = f x := rfl

theorem mapSub_surjective {S : X.Subrep} {T : Y.Subrep} (h : S.map f = T) :
    Surjective (f.mapSub S T (Subrepresentation.map_le_iff_le_comap.mp h.le)) := by
  rintro ⟨y, hy⟩
  rw [← h] at hy
  obtain ⟨x, hx, rfl⟩ := Subrepresentation.mem_map.mp hy
  exact ⟨⟨x, hx⟩, rfl⟩

end Hom

/-! ### Short exact sequences -/

variable {X Y Z} {i : X.Hom Y} {p : Y.Hom Z}

theorem exact_iff : Exact i p ↔ p.ker = i.range :=
  by rw [SetLike.ext_iff]; rfl

theorem ShortExact.ker (h : ShortExact i p) : p.ker = i.range :=
  exact_iff.mp h.exact

theorem ShortExact.ses (h : ShortExact i p) : X.SES Y Z :=
  ⟨_, _, h⟩

variable (X) in
theorem shortExact_sub_quot (S : X.Subrep) : ShortExact (X.subtype S) (X.mkQ S) :=
  ⟨X.subtype_injective S, X.mkQ_surjective S, exact_iff.mpr (by simp)⟩

variable (X) in
theorem ses_sub_quot (S : X.Subrep) : (X.sub S).SES X (X.quot S) :=
  (X.shortExact_sub_quot S).ses

variable (X Y) in
theorem shortExact_prod : ShortExact (X.inl Y) (X.snd Y) :=
  ⟨fun _ _ h => congrArg Prod.fst h, fun y => ⟨(0, y), rfl⟩,
    exact_iff.mpr (Representation.IntertwiningMap.range_inl ..).symm⟩

variable (X Y) in
theorem ses_prod : X.SES (X.prod Y) Y := (X.shortExact_prod Y).ses

theorem Hom.shortExact_range (i : X.Hom Y) (hi : Injective i) :
    ShortExact i (Y.mkQ i.range) :=
  ⟨hi, Y.mkQ_surjective _, exact_iff.mpr (Y.ker_mkQ _)⟩

theorem Hom.shortExact_ker (p : Y.Hom Z) (hp : Surjective p) :
    ShortExact (Y.subtype p.ker) p :=
  ⟨Y.subtype_injective _, hp, exact_iff.mpr (Y.range_subtype _).symm⟩

theorem Hom.ses_ker_range (f : X.Hom Y) :
    (X.sub f.ker).SES X (Y.sub f.range) := by
  simpa only [ker_rangeRestrict] using
    (f.rangeRestrict.shortExact_ker f.rangeRestrict_surjective).ses

theorem SES.exists_sub : X.SES Y Z →
    ∃ S : Y.Subrep, X.Iso (Y.sub S) ∧ (Y.quot S).Iso Z
  | ⟨i, p, h⟩ => ⟨i.range, (i.equivRange h.injective).iso,
      (p.quotEquiv _ h.ker h.surjective).iso⟩

theorem SES.dim (h : X.SES Y Z) : Y.dim = X.dim + Z.dim := by
  obtain ⟨S, h₁, h₂⟩ := h.exists_sub
  rw [h₁.dim, ← h₂.dim, add_comm]
  exact S.toSubmodule.finrank_quotient_add_finrank.symm

variable (X)
theorem strictMono_dim_sub : StrictMono (fun S => (X.sub S).dim) :=
  fun {S T} h => Submodule.finrank_lt_finrank_of_lt (s := S.toSubmodule)
    (t := T.toSubmodule) h

theorem sub_top : (X.sub ⊤).Iso X :=
  ⟨(X.subtype ⊤).ofBijective ⟨X.subtype_injective _, fun x => ⟨⟨x, True.intro⟩, rfl⟩⟩⟩

theorem quot_bot : (X.quot ⊥).Iso X := by
  symm
  exact ⟨(X.mkQ ⊥).ofBijective ⟨(X.mkQ _).ker_eq_bot.mp (X.ker_mkQ _), X.mkQ_surjective _⟩⟩

@[simp] theorem dim_sub_eq_zero : (X.sub S).dim = 0 ↔ S = ⊥ := by
  rw [Subrepresentation.ext_iff]
  exact Submodule.finrank_eq_zero

@[simp] theorem dim_sub_eq : (X.sub S).dim = X.dim ↔ S = ⊤ := by
  rw [← X.sub_top.dim]
  exact ⟨fun h => by
    by_contra hs
    exact (X.strictMono_dim_sub (lt_top_iff_ne_top.mpr hs)).ne h, fun h => by rw [h]⟩

@[simp] theorem dim_quot_eq_zero : (X.quot S).dim = 0 ↔ S = ⊤ := by
  rw [← dim_sub_eq]
  have := (X.ses_sub_quot S).dim
  omega

@[simp] theorem dim_quot_eq : (X.quot S).dim = X.dim ↔ S = ⊥ := by
  rw [← dim_sub_eq_zero]
  have := (X.ses_sub_quot S).dim
  omega

theorem sub_bot : (X.sub ⊥).Iso 0 := by simp
theorem quot_top : (X.quot ⊤).Iso 0 := by simp

theorem dim_sub_lt {S : X.Subrep} (h : S ≠ ⊤) : (X.sub S).dim < X.dim := by
  rw [← X.sub_top.dim]
  exact X.strictMono_dim_sub (lt_top_iff_ne_top.mpr h)

theorem dim_quot_lt {S : X.Subrep} (h : S ≠ ⊥) : (X.quot S).dim < X.dim := by
  rw [Ne, ← X.dim_sub_eq_zero] at h
  have := (X.ses_sub_quot S).dim
  omega

variable {X}

theorem ShortExact.zero (h : ShortExact i p) (x : X) : p (i x) = 0 :=
  h.exact.apply_apply_eq_zero x

theorem ShortExact.of_dim (hi : Injective i) (hp : Surjective p) (h0 : ∀ x, p (i x) = 0)
    (hd : Y.dim = X.dim + Z.dim) : ShortExact i p := by
  refine ⟨hi, hp, exact_iff.mpr ?_⟩
  have hle : i.range ≤ p.ker := by rintro _ ⟨x, rfl⟩; exact h0 x
  by_contra hn
  have hlt := Y.strictMono_dim_sub (lt_of_le_of_ne hle (Ne.symm hn))
  have hr := (i.equivRange hi).iso.dim
  have hk := (p.shortExact_ker hp).ses.dim
  change (Y.sub i.range).dim < (Y.sub p.ker).dim at hlt
  omega

theorem SES.congr {X' Y' Z' : FRep k G} (h : X.SES Y Z)
    (e : X.Iso X') (f : Y.Iso Y') (g : Z.Iso Z') : X'.SES Y' Z' := by
  have hd : Y'.dim = X'.dim + Z'.dim := by
    rw [← e.dim, ← f.dim, ← g.dim, h.dim]
  obtain ⟨i, p, h⟩ := h
  obtain ⟨e⟩ := e; obtain ⟨f⟩ := f; obtain ⟨g⟩ := g
  refine ⟨f.toIntertwiningMap.comp (i.comp e.symm.toIntertwiningMap),
    g.toIntertwiningMap.comp (p.comp f.symm.toIntertwiningMap), .of_dim
      (f.injective.comp (h.injective.comp e.symm.injective))
      (g.surjective.comp (h.surjective.comp f.symm.surjective)) ?_ hd⟩
  intro x
  change g (p (f.symm (f (i (e.symm x))))) = 0
  rw [f.symm_apply_apply, h.zero, map_zero]

/-! ### Embeddings -/

theorem SES.embeds : X.SES Y Z → X.Embeds Y
  | ⟨_, _, h⟩ => ⟨_, h.injective⟩

theorem Iso.embeds : X.Iso Y → X.Embeds Y
  | ⟨e⟩ => ⟨e.toIntertwiningMap, e.injective⟩

@[refl, simp] theorem Embeds.refl (X : FRep k G) : X.Embeds X := (Iso.refl X).embeds

variable (X) in
theorem embeds_sub : (X.sub S).Embeds X := (X.ses_sub_quot S).embeds

theorem Embeds.trans : X.Embeds Y → Y.Embeds Z → X.Embeds Z
  | ⟨f, hf⟩, ⟨g, hg⟩ => ⟨g.comp f, hg.comp hf⟩

instance : Trans (@Embeds k G _ _) Embeds Embeds := ⟨Embeds.trans⟩

theorem Embeds.exists_ses : X.Embeds Y → ∃ Z, X.SES Y Z
  | ⟨f, hf⟩ => ⟨_, (f.shortExact_range hf).ses⟩

theorem Embeds.exists_sub : X.Embeds Y → ∃ S, X.Iso (Y.sub S)
  | ⟨f, hf⟩ => ⟨_, (f.equivRange hf).iso⟩

theorem Embeds.iso_of_dim : X.Embeds Y → X.dim = Y.dim → X.Iso Y
  | ⟨f, hf⟩, hd => ⟨f.ofBijective (f.bijective_of_injective_of_dim hf hd)⟩

theorem Embeds.antisymm (h : X.Embeds Y) (h' : Y.Embeds X) : X.Iso Y :=
  h.iso_of_dim (le_antisymm h.dim_le h'.dim_le)

/-! ### Subquotients -/

theorem IsSubquotient.of_surjection (h : Z.Embeds Y) (f : Z.Hom X)
    (hf : Surjective f) : X.IsSubquotient Y := by
  obtain ⟨S, ⟨e⟩⟩ := h.exists_sub
  exact ⟨S, f.comp e.symm.toIntertwiningMap, hf.comp e.symm.surjective⟩

theorem Embeds.isSubquotient (h : X.Embeds Y) : X.IsSubquotient Y :=
  .of_surjection h X.idHom surjective_id

theorem Iso.isSubquotient (h : X.Iso Y) : X.IsSubquotient Y :=
  h.embeds.isSubquotient

@[refl, simp] theorem IsSubquotient.refl (X : FRep k G) : X.IsSubquotient X :=
  (Iso.refl X).isSubquotient

theorem Hom.isSubquotient (f : Y.Hom X) (hf : Surjective f) : X.IsSubquotient Y :=
  .of_surjection (.refl Y) f hf

theorem SES.isSubquotient_left (h : X.SES Y Z) : X.IsSubquotient Y :=
  h.embeds.isSubquotient

theorem SES.isSubquotient_right : X.SES Y Z → Z.IsSubquotient Y
  | ⟨_, p, h⟩ => p.isSubquotient h.surjective

theorem IsSubquotient.trans (h : X.IsSubquotient Y) (h' : Y.IsSubquotient Z) :
    X.IsSubquotient Z := by
  obtain ⟨S, f, hf⟩ := h
  obtain ⟨T, g, hg⟩ := h'
  exact .of_surjection (((Z.sub T).embeds_sub (S.comap g)).trans (Z.embeds_sub T))
    (f.comp (g.mapSub _ S le_rfl))
    (hf.comp (g.mapSub_surjective (S.map_comap_eq_of_surjective hg)))

instance : Trans (@IsSubquotient k G _ _) IsSubquotient IsSubquotient :=
  ⟨IsSubquotient.trans⟩

theorem IsSubquotient.exists_ses : X.IsSubquotient Y →
    ∃ T A B : FRep k G, T.SES Y A ∧ B.SES T X
  | ⟨S, f, hf⟩ => ⟨_, _, _, Y.ses_sub_quot S, (f.shortExact_ker hf).ses⟩

theorem IsSubquotient.dim_le (h : X.IsSubquotient Y) : X.dim ≤ Y.dim := by
  obtain ⟨T, A, B, h₁, h₂⟩ := h.exists_ses
  rw [h₁.dim, h₂.dim]
  omega

theorem IsSubquotient.iso_of_dim (h : X.IsSubquotient Y) (hd : X.dim = Y.dim) :
    X.Iso Y := by
  obtain ⟨S, f, hf⟩ := h
  have hd₁ := (Y.ses_sub_quot S).dim
  have hd₂ := (f.shortExact_ker hf).ses.dim
  have hT : (Y.sub S).Iso X :=
    ⟨f.ofBijective (f.bijective_of_surjective_of_dim hf (by omega))⟩
  exact hT.symm.trans ((Y.embeds_sub S).iso_of_dim (by omega))

theorem IsSubquotient.antisymm (h : X.IsSubquotient Y) (h' : Y.IsSubquotient X) : X.Iso Y :=
  h.iso_of_dim (le_antisymm h.dim_le h'.dim_le)

end OAI.NumberTheory.Langlands.FRep
