module

public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Chains

set_option autoImplicit false

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Witt

open OAI.NumberTheory.RankCircuits

open Length

variable {p : Nat.Primes} {M : Type*} [AddCommGroup M] [Module (Ainf p) M]
  {t : Prop} {L U V : Submodule (Ainf p) M} {a b c : ℝ}
variable {N : Type*} [AddCommGroup N] [Module (Ainf p) N]
  {L' U' : Submodule (Ainf p) N}

lemma Length.Chain.sized (h : Chain t L U a) : Sized L U :=
  ⟨_,h.loose⟩

lemma Length.Chain.len_eq (h : Chain t L U a) : len L U = a :=
  h.sized.len_spec.unique h

lemma Length.Chain.tight (h : Chain True L U a) : Tight L U := ⟨_,h⟩

lemma Tight.len_spec (h : Tight L U) : Chain True L U (len L U) := by
  obtain ⟨a,ha⟩ := h
  rwa [ha.len_eq]

lemma Tight.sized (h : Tight L U) : Sized L U := h.len_spec.sized

namespace Length.Link

lemma sized (l : Link L U L' U') (h : Sized L U) : Sized L' U' :=
  (l.chain h.len_spec).sized

lemma tight (l : Link L U L' U') (h : Tight L U) : Tight L' U' :=
  (l.chain h.len_spec).tight

lemma len_eq (l : Link L U L' U') (h : Sized L U) : len L U = len L' U' :=
  (l.chain h.len_spec).len_eq.symm

lemma len_eq_of_right (l : Link L U L' U') (h : Sized L' U') : len L U = len L' U' :=
  (l.symm.len_eq h).symm

/-- If f maps U onto the target interval modulo L'. -/
@[no_expose] def onto (f : M →ₗ[Ainf p] N)
    (ho : ∀ y : N, ∃ x ∈ U, y - f x ∈ L') :
    Link (U ⊓ L'.comap f) U L' ⊤ :=
  linear f inf_le_left le_top (fun _ _ => trivial)
    (fun x hx => by rw [Submodule.mem_inf, Submodule.mem_comap, and_iff_right hx])
    (fun y _ => ho y)

/-- Comap under surjection. -/
@[no_expose] def comap (f : M →ₗ[Ainf p] N) (hf : Function.Surjective f)
    (L' : Submodule (Ainf p) N) :
    Link (L'.comap f) ⊤ L' ⊤ := by
  rw [← top_inf_eq (L'.comap f)]
  apply onto f
  intro y
  obtain ⟨x,rfl⟩ := hf y
  exact ⟨x,trivial, by simp⟩

@[no_expose] def ker (f : M →ₗ[Ainf p] N) (hf : Function.Surjective f) :
    Link (LinearMap.ker f) ⊤ (⊥ : Submodule (Ainf p) N) ⊤ :=
  comap f hf ⊥

/-- Injective map. -/
@[no_expose] def map (f : M →ₗ[Ainf p] N) (hf : Function.Injective f)
    (hle : L ≤ U) :
    Link L U (L.map f) (U.map f) := by
  refine linear f hle (Submodule.map_mono hle)
    (fun x hx => Submodule.mem_map.mpr ⟨x,hx,rfl⟩) ?_ ?_
  · intro x _
    rw [Submodule.mem_map]
    simp [hf.eq_iff]
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hy
    exact ⟨x,hx, by simp⟩

end Length.Link

lemma len_self (L : Submodule (Ainf p) M) : len L L = 0 :=
  (Chain.refl (tight := False)).len_eq

lemma colength_top : colength (⊤ : Submodule (Ainf p) M) = 0 :=
  len_self _

namespace Sized

lemma le (h : Sized L U) : L ≤ U := h.len_spec.le

lemma refl (L : Submodule (Ainf p) M) : Sized L L := ⟨_,.refl⟩

lemma trans (h : Sized L U) (g : Sized U V) : Sized L V :=
  (h.len_spec.trans g.len_spec).sized

lemma nonneg (h : Sized L U) : 0 ≤ len L U := h.len_spec.nonneg

lemma kills (h : Sized L U) (ha : Attain p a) (hlt : len L U < a) : Kills L U a :=
  h.len_spec.kills ha hlt

lemma lower (h : Sized L U) (hl : L ≤ V) (hu : V ≤ U) : Sized L V := by
  obtain ⟨_,_,g,_⟩ := h.len_spec.loose_cut hl hu
  exact g.sized

lemma upper (h : Sized L U) (hl : L ≤ V) (hu : V ≤ U) : Sized V U := by
  obtain ⟨_,_,_,g,_⟩ := h.len_spec.loose_cut hl hu
  exact g.sized

lemma add (h : Sized L U) (g : Sized U V) :
    len L V = len L U + len U V :=
  (h.len_spec.trans g.len_spec).len_eq

lemma cut (h : Sized L U) (hl : L ≤ V) (hu : V ≤ U) :
    len L U = len L V + len V U :=
  (h.lower hl hu).add (h.upper hl hu)

lemma lower_le (h : Sized L U) (hl : L ≤ V) (hu : V ≤ U) :
    len L V ≤ len L U := by
  rw [h.cut hl hu]
  exact le_add_of_nonneg_right (h.upper hl hu).nonneg

lemma upper_le (h : Sized L U) (hl : L ≤ V) (hu : V ≤ U) :
    len V U ≤ len L U := by
  rw [h.cut hl hu]
  exact le_add_of_nonneg_left (h.lower hl hu).nonneg

lemma pullback (h : Sized L' U') (f : M →ₗ[Ainf p] N)
    (hf : U.map f ≤ U') :
    Sized (U ⊓ L'.comap f) U ∧ len (U ⊓ L'.comap f) U ≤ len L' U' := by
  have hle := sup_le h.le hf
  have h₁ := h.lower le_sup_left hle
  exact ⟨(Link.image f U L').symm.sized h₁, (Link.image f U L').len_eq_of_right h₁ ▸
    h.lower_le le_sup_left hle⟩

/-- If the source interval is a subquotient. -/
lemma embed (h : Sized L' U') (f : M →ₗ[Ainf p] N) (hle : L ≤ U)
    (hf : ∀ ⦃x⦄, x ∈ U → f x ∈ U')
    (hk : ∀ ⦃x⦄, x ∈ U → f x ∈ L' → x ∈ L) :
    Sized L U ∧ len L U ≤ len L' U' := by
  obtain ⟨hs,hb⟩ := h.pullback f (U := U) (Submodule.map_le_iff_le_comap.mpr (fun _ hx => hf hx))
  have hker : U ⊓ L'.comap f ≤ L := fun _ hx => hk hx.1 hx.2
  exact ⟨hs.upper hker hle, (hs.upper_le hker hle).trans hb⟩

lemma inf_mono (h : Sized L U) (V : Submodule (Ainf p) M) :
    Sized (L ⊓ V) (U ⊓ V) ∧ len (L ⊓ V) (U ⊓ V) ≤ len L U :=
  h.embed LinearMap.id (inf_le_inf_right V h.le)
    (fun _ hx => hx.1) (fun _ hx g => ⟨g,hx.2⟩)

lemma sup_mono (h : Sized L U) (V : Submodule (Ainf p) M) :
    Sized (L ⊔ V) (U ⊔ V) ∧ len (L ⊔ V) (U ⊔ V) ≤ len L U := by
  have e : (L ⊔ V) ⊔ U = U ⊔ V := by
    rw [sup_right_comm, sup_eq_right.mpr h.le]
  have hle : L ≤ U ⊓ (L ⊔ V) := le_inf h.le le_sup_left
  have g := h.upper hle inf_le_left
  rw [← e, ← (Link.swap U (L ⊔ V)).len_eq g]
  exact ⟨(Link.swap U (L ⊔ V)).sized g, h.upper_le hle inf_le_left⟩

/-! ### Colength -/

lemma up (h : Sized L ⊤) (hle : L ≤ U) : Sized U ⊤ := h.upper hle le_top

lemma below (h : Sized L ⊤) (hle : L ≤ U) : Sized L U := h.lower hle le_top

lemma colength_nonneg (h : Sized L ⊤) : 0 ≤ colength L := h.nonneg

lemma colength_le (h : Sized L ⊤) (hle : L ≤ U) : colength U ≤ colength L :=
  h.upper_le hle le_top

lemma colength_sub (h : Sized L ⊤) (hle : L ≤ U) :
    colength L - colength U = len L U :=
  sub_eq_iff_eq_add.mpr (h.cut hle le_top)

lemma comap (h : Sized L' ⊤) (f : M →ₗ[Ainf p] N) :
    Sized (L'.comap f) ⊤ := by
  simpa only [top_inf_eq] using (h.pullback f (U := ⊤) le_top).1

lemma comap_le (h : Sized L' ⊤) (f : M →ₗ[Ainf p] N) :
    colength (L'.comap f) ≤ colength L' := by
  unfold colength
  simpa only [top_inf_eq] using (h.pullback f (U := ⊤) le_top).2

lemma inf (h : Sized L ⊤) (g : Sized U ⊤) : Sized (L ⊓ U) ⊤ :=
  ((Link.swap L U).symm.sized (g.below le_sup_left)).trans h

/-- Colength is modular. -/
lemma modular (h : Sized L ⊤) (g : Sized U ⊤) :
    colength (L ⊓ U) + colength (L ⊔ U) = colength L + colength U := by
  rw [sup_comm, add_comm (colength L), ← sub_eq_sub_iff_add_eq_add,
    (h.inf g).colength_sub inf_le_left, g.colength_sub le_sup_left]
  exact (Link.swap L U).len_eq_of_right (g.below le_sup_left)

/-- When U together with kernel maps onto the target interval. -/
lemma comap_len_of_onto (h : Sized L' ⊤) (f : M →ₗ[Ainf p] N)
    (ho : ∀ y : N, ∃ x ∈ U, y - f x ∈ L') :
    len (U ⊓ L'.comap f) U = colength L' :=
  (Link.onto f ho).len_eq_of_right h

lemma comap_eq (h : Sized L' ⊤) (f : M →ₗ[Ainf p] N) (hf : Function.Surjective f) :
    colength (L'.comap f) = colength L' :=
  (Link.comap f hf L').len_eq_of_right h

end Sized

namespace Tight

lemma le (h : Tight L U) : L ≤ U := h.sized.le

lemma refl (L : Submodule (Ainf p) M) : Tight L L := ⟨_,.refl⟩

lemma trans (h : Tight L U) (g : Tight U V) : Tight L V :=
  (h.len_spec.trans g.len_spec).tight

lemma fg_iff (h : Tight L U) : L.FG ↔ U.FG :=
  h.len_spec.fg_iff trivial

lemma cut (h : Tight L U) (hle : V ≤ U) (hfg : V.FG) :
    Tight L (L ⊔ V) ∧ Tight (L ⊔ V) U := by
  obtain ⟨_,_,g,g',_⟩ := h.len_spec.cut hle (fun _ => hfg)
  exact ⟨g.tight,g'.tight⟩

lemma lower (h : Tight L U) (hl : L ≤ V) (hu : V ≤ U) (hfg : V.FG) :
    Tight L V := by
  simpa only [sup_eq_right.mpr hl] using (h.cut hu hfg).1

lemma upper (h : Tight L U) (hl : L ≤ V) (hu : V ≤ U) (hfg : V.FG) :
    Tight V U := by
  simpa only [sup_eq_right.mpr hl] using (h.cut hu hfg).2

lemma pullback (h : Tight L' U') (f : M →ₗ[Ainf p] N)
    (hf : U.map f ≤ U') (hfg : U.FG) :
    Tight (U ⊓ L'.comap f) U :=
  (Link.image f U L').symm.tight (h.cut hf (hfg.map f)).1

variable [Module.Finite (Ainf p) M]

lemma fg (h : Tight L ⊤) : L.FG := h.fg_iff.mpr Module.Finite.fg_top

lemma inf (h : Tight L ⊤) (g : Tight U ⊤) : Tight (L ⊓ U) ⊤ :=
  ((Link.swap L U).symm.tight (g.cut le_top h.fg).1).trans h

lemma sup (h : Tight L ⊤) (g : Tight U ⊤) : Tight (L ⊔ U) ⊤ :=
  (h.cut le_top g.fg).2

lemma comap (h : Tight L' ⊤) (f : M →ₗ[Ainf p] N) :
    Tight (L'.comap f) ⊤ := by
  simpa only [top_inf_eq] using h.pullback f le_top Module.Finite.fg_top

end Tight

/-- Independent kernel intersections; chain-level formulation. -/
lemma Length.Chain.independent
    {ι : Type*} [Fintype ι] {N : ι → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module (Ainf p) (N i)]
    (f : ∀ i, M →ₗ[Ainf p] N i) {L : ∀ i, Submodule (Ainf p) (N i)}
    {a : ι → ℝ}
    (h : ∀ i, Chain t (L i) ⊤ (a i))
    (ho : ∀ i y, ∃ x, y - f i x ∈ L i ∧ ∀ j, j ≠ i → f j x ∈ L j) :
    Chain t (⨅ i, (L i).comap (f i)) ⊤ (∑ i, a i) := by
  classical
  suffices ∀ s : Finset ι, Chain t (⨅ i ∈ s, (L i).comap (f i)) ⊤ (∑ i ∈ s, a i) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iInf_of_empty, iInf_top, Finset.sum_empty]
    exact .refl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.iInf_insert, inf_comm]
    refine Chain.trans ((Link.onto (f i) ?_).symm.chain (h i)) ih
    intro y
    obtain ⟨x,hx,hj⟩ := ho i y
    refine ⟨x, ?_,hx⟩
    simp only [Submodule.mem_iInf, Submodule.mem_comap]
    exact fun j hjs => hj j (by rintro rfl; contradiction)

end OAI.NumberTheory.BSD.RADCOM.Witt
