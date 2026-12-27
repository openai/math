module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.Limits
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Biproduct

/-!
Calculus of kernels, images and exactness for nice modules.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open Function
open scoped Classical

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat FM
universe v u

/-!
Taking kernels and images of maps between nice modules.
-/
section

variable {I J K : Type} {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X Y : C}
variable {U : Type*} [AddCommGroup U] [Module (R C) U]
  {V : Type*} [AddCommGroup V] [Module (R C) V]
  {W : Type*} [AddCommGroup W] [Module (R C) W]
  {T : Type*} [AddCommGroup T] [Module (R C) T]
open LinearMap
open scoped ZeroObject Classical
variable {a b : ℝ} {f : U →ₗ[R C] V} {g : V →ₗ[R C] W}

omit [Length C] in
private lemma trivialEl : Subsingleton (El (0 : C)) := by
  have h := (FM.isZero_iff _).mp (isZero_zero C)
  exact ⟨fun x y => (h x).trans (h y).symm⟩

omit [Length C] in
lemma Nice.of_subsingleton [Subsingleton V] : Nice C V :=
  letI := trivialEl (C := C)
  ⟨(0 : C), ⟨.ofSubsingleton ..⟩⟩

lemma mass_of_subsingleton [Subsingleton V] : mass C V = 0 := by
  let := trivialEl (C := C)
  rw [mass_of_equiv_el (.ofSubsingleton (El (0 : C)) V), len_zero]

lemma Nice.mass_zero (h : Nice C V) : mass C V = 0 ↔ Subsingleton V := by
  refine ⟨fun e => ?_, fun _ => mass_of_subsingleton⟩
  obtain ⟨X, ⟨i⟩⟩ := h
  rw [mass_of_equiv_el i, len_eq_zero, FM.isZero_iff] at e
  exact ⟨fun x y => i.symm.injective ((e _).trans (e _).symm)⟩

omit [Length C] in
lemma Nice.bot : Nice C (⊥ : Submodule (R C) V) := .of_subsingleton

lemma mass_bot : mass C (⊥ : Submodule (R C) V) = 0 :=
  mass_of_subsingleton

lemma Nice.eq_bot {S : Submodule (R C) V} (h : Nice C S) :
    mass C S = 0 ↔ S = ⊥ :=
  ⟨fun e => (Nice.bot.eq_of_le h bot_le (by rw [e, mass_bot])).symm,
    by rintro rfl; exact mass_bot⟩

lemma Nice.rankEq (h : Nice C f.range) : RankEq f (mass C f.range) := ⟨h, rfl⟩

lemma Nice.rankEq_injective (h : Nice C U) (hf : Function.Injective f) :
    RankEq f (mass C U) :=
  ⟨h.equiv (.ofInjective _ hf), (mass_equiv (.ofInjective _ hf)).symm⟩

lemma Nice.rankEq_surjective (h : Nice C V) (hf : Surjective f) :
    RankEq f (mass C V) :=
  let e := LinearEquiv.ofTop _ (range_eq_top.mpr hf)
  ⟨h.equiv e.symm, mass_equiv e⟩

lemma Nice.rankEq_id (h : Nice C V) :
    RankEq (LinearMap.id : V →ₗ[R C] V) (mass C V) :=
  h.rankEq_injective (fun _ _ h => h)

namespace RankEq

lemma zero : RankEq (0 : U →ₗ[R C] V) 0 := by
  constructor
  · rw [range_zero]; exact Nice.bot
  · rw [range_zero, mass_bot]

lemma eq_zero (h : RankEq f a) : a = 0 ↔ f = 0 := by
  rw [← h.eq, h.nice.eq_bot, range_eq_bot]

lemma inj_comp_iff (hg : Function.Injective g) :
    RankEq (g ∘ₗ f) a ↔ RankEq f a :=
  let e := ker_comp_of_ker_eq_bot f (ker_eq_bot.mpr hg)
  ⟨fun h => h.of_ker_eq e, fun h => h.of_ker_eq e.symm⟩

lemma comp_surj_iff (hf : Surjective f) :
    RankEq (g ∘ₗ f) a ↔ RankEq g a :=
  let e := range_comp_of_range_eq_top g (range_eq_top.mpr hf)
  ⟨fun h => h.of_range_eq e, fun h => h.of_range_eq e.symm⟩

lemma inj_comp (h : RankEq f a) (hg : Function.Injective g) :
    RankEq (g ∘ₗ f) a :=
  (inj_comp_iff hg).mpr h

lemma comp_surj (h : RankEq g a) (hf : Surjective f) :
    RankEq (g ∘ₗ f) a :=
  (comp_surj_iff hf).mpr h

lemma square {g : T →ₗ[R C] W} (h : RankEq f a) (i : U →ₗ[R C] T) (j : V →ₗ[R C] W)
    (hi : Surjective i) (hj : Function.Injective j) (e : ∀ x, j (f x) = g (i x)) :
    RankEq g a := by
  apply (comp_surj_iff hi).mp
  rw [← show j ∘ₗ f = g ∘ₗ i from LinearMap.ext e]
  exact h.inj_comp hj

lemma rangeRestrict (h : RankEq f a) : RankEq f.rangeRestrict a :=
  h.of_ker_eq f.ker_rangeRestrict.symm

lemma codRestrict (h : RankEq f a) (S : Submodule (R C) V) (hf : ∀ x, f x ∈ S) :
    RankEq (f.codRestrict S hf) a :=
  (inj_comp_iff S.subtype_injective).mp h

lemma domRestrict_comp (h : RankEq (g ∘ₗ f) a) :
    RankEq (g.domRestrict f.range) a :=
  (comp_surj_iff f.surjective_rangeRestrict).mp h

lemma le_comp_left (h : RankEq (g ∘ₗ f) a) (k : RankEq g b) : a ≤ b :=
  h.le_of_range_le k (range_comp_le_range ..)

lemma le_comp_right (h : RankEq (g ∘ₗ f) a) (k : RankEq f b) : a ≤ b :=
  k.ge_of_ker_le h (ker_le_ker_comp ..)

lemma le_source (h : RankEq f a) (k : Nice C U) : a ≤ mass C U := by
  exact (show RankEq (f ∘ₗ LinearMap.id) a from h).le_comp_right k.rankEq_id

lemma le_target (h : RankEq f a) (k : Nice C V) : a ≤ mass C V := by
  exact (show RankEq (LinearMap.id ∘ₗ f) a from h).le_comp_left k.rankEq_id

lemma eq_source (h : RankEq f a) (k : Nice C U) :
    a = mass C U ↔ Function.Injective f := by
  refine ⟨fun e => ?_, fun hf => h.unique (k.rankEq_injective hf)⟩
  rw [← ker_eq_bot, ← ker_id]
  exact (k.rankEq_id.ker_eq h (by simp) e.ge).symm

lemma eq_target (h : RankEq f a) (k : Nice C V) :
    a = mass C V ↔ Surjective f := by
  refine ⟨fun e => ?_, fun hf => h.unique (k.rankEq_surjective hf)⟩
  rw [← range_eq_top, ← range_id]
  exact h.range_eq k.rankEq_id (by simp) e.ge

end RankEq

lemma rankEq_ap (f : X ⟶ Y) : RankEq (ap f) (rk f) := by
  rw [rk_eq_len_image, ← mass_el]
  apply ((Nice.el _).rankEq_injective (injective_ap (image.ι f))).of_range_eq
  exact Submodule.ext (image_iff f)

/-- Image of a linear map between nice modules. -/
lemma Nice.range (h : Nice C U) (k : Nice C V) (f : U →ₗ[R C] V) :
    Nice C f.range := by
  obtain ⟨_, _, i, j, f₀, e⟩ := h.model k f
  exact ((rankEq_ap f₀).square i.toLinearMap j.toLinearMap i.surjective j.injective e).nice

lemma Nice.exists_rankEq (h : Nice C U) (k : Nice C V) (f : U →ₗ[R C] V) :
    ∃ d, RankEq f d := ⟨_, (h.range k f).rankEq⟩

namespace RankEq

lemma exact_left (h : RankEq g a) (k : Nice C V) (hex : f.range = g.ker) :
    RankEq f (mass C V - a) := by
  obtain ⟨X, Y, i, j, g₀, e⟩ := k.model h.nice g.rangeRestrict
  have r := (rankEq_ap g₀).square i.toLinearMap j.toLinearMap i.surjective j.injective e
  rw [mass_of_equiv_el i, ← r.unique h.rangeRestrict, ← len_kernel]
  have s : RankEq (ap (kernel.ι g₀)) (len (kernel g₀)) := by
    rw [← rk_of_mono (kernel.ι g₀)]
    exact rankEq_ap _
  apply (s.inj_comp (g := i.toLinearMap) i.injective).of_range_eq
  rw [hex, ← g.ker_rangeRestrict]
  apply Submodule.ext
  rintro y
  obtain ⟨x, rfl⟩ := i.surjective y
  rw [mem_ker, ← e, map_eq_zero_iff _ j.injective, kernel_iff]
  exact exists_congr (fun _ => i.injective.eq_iff)

lemma exact_right (h : RankEq f a) (k : Nice C V) (hex : f.range = g.ker) :
    RankEq g (mass C V - a) := by
  obtain ⟨X, Y, i, j, f₀, e⟩ := h.nice.model k f.range.subtype
  have s := (rankEq_ap f₀).square i.toLinearMap j.toLinearMap i.surjective j.injective e
  have q : RankEq f (rk f₀) := s.of_range_eq f.range.range_subtype
  rw [mass_of_equiv_el j, ← q.unique h, ← len_cokernel]
  have t := rankEq_ap (cokernel.π f₀)
  rw [rk_of_epi] at t
  apply (comp_surj_iff (f := j.toLinearMap) j.surjective).mp
  apply t.of_ker_eq
  apply Submodule.ext
  intro y
  rw [mem_ker, cokernel_iff, ker_comp, Submodule.mem_comap, ← hex]
  refine ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, rfl⟩
    change j _ ∈ _
    rw [e]
    exact (i x).prop
  · obtain ⟨x, hx⟩ := i.surjective ⟨_, hy⟩
    exact ⟨x, j.injective (by rw [e, hx]; rfl)⟩

lemma add_exact (h : RankEq f a) (h' : RankEq g b) (k : Nice C V) (hex : f.range = g.ker) :
    a + b = mass C V :=
  eq_sub_iff_add_eq.mp (h.unique (h'.exact_left k hex))

lemma source_injective (h : RankEq f a) (hf : Function.Injective f) :
    Nice C U ∧ mass C U = a :=
  let e := LinearEquiv.ofInjective _ hf
  ⟨h.nice.equiv e.symm, (mass_equiv e).trans h.eq⟩

lemma target_surjective (h : RankEq f a) (hf : Surjective f) :
    Nice C V ∧ mass C V = a :=
  let e := LinearEquiv.ofTop _ (range_eq_top.mpr hf)
  ⟨h.nice.equiv e, (mass_equiv e.symm).trans h.eq⟩

lemma nice_mass_ker (h : RankEq f a) (k : Nice C U) :
    Nice C f.ker ∧ mass C f.ker = mass C U - a :=
  (h.exact_left k f.ker.range_subtype).source_injective f.ker.subtype_injective

lemma nice_ker (h : RankEq f a) (k : Nice C U) : Nice C f.ker :=
  (h.nice_mass_ker k).1

lemma mass_ker (h : RankEq f a) (k : Nice C U) : mass C f.ker = mass C U - a :=
  (h.nice_mass_ker k).2

end RankEq

namespace Nice

lemma ker (h : Nice C U) (k : Nice C V) (f : U →ₗ[R C] V) : Nice C f.ker :=
  (h.range k f).rankEq.nice_ker h

lemma mass_ker_add_mass_range (h : Nice C U) (k : Nice C V) (f : U →ₗ[R C] V) :
    mass C f.ker + mass C f.range = mass C U :=
  eq_sub_iff_add_eq.mp ((h.range k f).rankEq.mass_ker h)

lemma shortExact (hu : Nice C U) (hv : Nice C V) (hw : Nice C W)
    (f : U →ₗ[R C] V) (g : V →ₗ[R C] W)
    (hi : Function.Injective f) (hs : Surjective g) (hex : f.range = g.ker) :
    mass C V = mass C U + mass C W :=
  ((hu.rankEq_injective hi).add_exact (hw.rankEq_surjective hs) hv hex).symm

lemma rankEq_of_ker (h : Nice C U) (hf : Nice C f.ker) :
    RankEq f (mass C U - mass C f.ker) :=
  (hf.rankEq_injective f.ker.subtype_injective).exact_right h f.ker.range_subtype

open scoped QuotientGroup
variable {S : Submodule (R C) V}

lemma rankEq_mkQ (h : Nice C V) (hs : Nice C S) :
    RankEq S.mkQ (mass C V - mass C S) :=
  (hs.rankEq_injective S.subtype_injective).exact_right h (by simp)

lemma quotient (h : Nice C V) (hs : Nice C S) : Nice C (V ⧸ S) :=
  ((h.rankEq_mkQ hs).target_surjective S.mkQ_surjective).1

lemma mass_quotient (h : Nice C V) (hs : Nice C S) :
    mass C (V ⧸ S) = mass C V - mass C S :=
  ((h.rankEq_mkQ hs).target_surjective S.mkQ_surjective).2

end Nice
end

/-!
Rank calculus for linear maps with nice range in series; niceness for maps with
image contained in a nice submodule, whose kernel contains a nice-kernel-test.
Caution: composing a rank-controlled map on only one side needn't have nice range.
-/
section

variable {I J K : Type} {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X Y : C}
variable {U : Type*} [AddCommGroup U] [Module (R C) U]
  {V : Type*} [AddCommGroup V] [Module (R C) V]
  {W : Type*} [AddCommGroup W] [Module (R C) W]
  {T : Type*} [AddCommGroup T] [Module (R C) T]
open LinearMap
open scoped ZeroObject Classical
variable {a b : ℝ} {f : U →ₗ[R C] V} {g : V →ₗ[R C] W}

namespace RankEq

/-! ### Two directions of measuring the image/kernel overlap -/

omit [Length C] in
private lemma exact_overlap :
    (Submodule.inclusion (inf_le_left (a := f.range) (b := g.ker))).range = (g.domRestrict f.range).ker := by
    apply Submodule.ext
    intro x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.prop.2
    · exact fun hx => ⟨⟨x, x.prop, hx⟩, rfl⟩

lemma intersection (h : RankEq f a) (k : RankEq (g ∘ₗ f) b) :
    Nice C (f.range ⊓ g.ker : Submodule (R C) V) ∧
      mass C (f.range ⊓ g.ker : Submodule (R C) V) = a - b := by
  rw [← h.eq]
  exact (k.domRestrict_comp.exact_left h.nice exact_overlap).source_injective
    (Submodule.inclusion_injective _)

lemma comp_intersection (h : RankEq f a)
    (k : Nice C (f.range ⊓ g.ker : Submodule (R C) V)) :
    RankEq (g ∘ₗ f) (a - mass C (f.range ⊓ g.ker : Submodule (R C) V)) := by
  have r := k.rankEq_injective (Submodule.inclusion_injective inf_le_left)
  rw [← h.eq]
  exact (r.exact_right h.nice exact_overlap).comp_surj f.surjective_rangeRestrict

lemma comp_mkQ (h : RankEq f a) {S : Submodule (R C) V}
    (k : Nice C (f.range ⊓ S : Submodule (R C) V)) :
    RankEq (S.mkQ ∘ₗ f) (a - mass C (f.range ⊓ S : Submodule (R C) V)) := by
  have q := h.comp_intersection (g := S.mkQ)
  rw [Submodule.ker_mkQ] at q
  exact q k

lemma quot_range {g : W →ₗ[R C] V} (h : RankEq f a) (k : RankEq g b)
    (hle : f.range ≤ g.range) :
    RankEq (f.range.mkQ ∘ₗ g) (b - a) := by
  have q := k.comp_mkQ (S := f.range)
  rw [inf_eq_right.mpr hle, h.eq] at q
  exact q h.nice

/-! ### Sandwich -/

/-- A map is nice in the sense of its range if its image is contained in a nice
submodule and its kernel contains a nice-range kernel. -/
lemma range_sandwich {g : U →ₗ[R C] W} (h : RankEq f a)
    {S : Submodule (R C) W} (k : Nice C S)
    (hk : f.ker ≤ g.ker) (hr : g.range ≤ S) :
    Nice C g.range := by
  obtain ⟨p, hs, -⟩ := factor hk
  obtain ⟨_, r⟩ := h.nice.exists_rankEq k (Submodule.inclusion hr ∘ₗ p)
  have r' := (inj_comp_iff (Submodule.inclusion_injective hr)).mp r
  exact (r'.target_surjective hs).1

lemma sandwich {g : U →ₗ[R C] W} {p : T →ₗ[R C] W}
    (h : RankEq f a) (k : RankEq p b) (hk : f.ker ≤ g.ker) (hr : g.range ≤ p.range) :
    ∃ d, RankEq g d :=
  ⟨_, (h.range_sandwich k.nice hk hr).rankEq⟩

lemma comp (h : RankEq g b) (k : RankEq f a) :
    ∃ d, RankEq (g ∘ₗ f) d :=
  k.sandwich h (ker_le_ker_comp ..) (range_comp_le_range ..)

lemma sandwich_comp {t : W →ₗ[R C] T} (h : RankEq t a) (k : RankEq f b)
    (g : V →ₗ[R C] W) :
    ∃ d, RankEq (t ∘ₗ g ∘ₗ f) d :=
  k.sandwich h (ker_le_ker_comp f (t ∘ₗ g)) (range_comp_le_range ..)

lemma of_ker {g : U →ₗ[R C] W} (h : RankEq f a) (k : Nice C W) (hk : f.ker ≤ g.ker) :
    ∃ d, RankEq g d :=
  h.sandwich k.rankEq_id hk (by simp)

lemma of_range {g : W →ₗ[R C] V} (h : RankEq f a) (k : Nice C W) (hr : g.range ≤ f.range) :
    ∃ d, RankEq g d :=
  k.rankEq_id.sandwich h (by simp) hr

/-- Idempotent corners (not using idempotence here). -/
lemma corner {p : U →ₗ[R C] U} {q : V →ₗ[R C] V}
    (h : RankEq p a) (k : RankEq q b) (hp : f ∘ₗ p = f) (hq : q ∘ₗ f = f) :
    ∃ d, RankEq f d := by
  apply h.sandwich k
  · rw [← hp]; exact ker_le_ker_comp ..
  · rw [← hq]; exact range_comp_le_range ..

end RankEq

namespace Nice

variable {S P : Submodule (R C) U}

/-- Intersection in a nice ambient module. The ambient niceness is important. -/
lemma inf (h : Nice C U) (hs : Nice C S) (hp : Nice C P) :
    Nice C (S ⊓ P : Submodule (R C) U) := by
  have k := h.rankEq_mkQ hp
  have l := hs.rankEq_injective S.subtype_injective
  obtain ⟨_, r⟩ := k.comp l
  have q := (l.intersection r).1
  rw [Submodule.ker_mkQ, Submodule.range_subtype] at q
  exact q

lemma map (hs : Nice C S) (k : Nice C V) (f : U →ₗ[R C] V) :
    Nice C (S.map f) := by
  have q := hs.range k (f ∘ₗ S.subtype)
  rw [range_comp, Submodule.range_subtype] at q
  exact q

lemma comap (h : Nice C U) (k : Nice C V) (hs : Nice C S) (f : V →ₗ[R C] U) :
    Nice C (S.comap f) := by
  have q := k.ker (h.quotient hs) (S.mkQ ∘ₗ f)
  rw [ker_comp, Submodule.ker_mkQ] at q
  exact q

lemma sup (h : Nice C U) (hs : Nice C S) (hp : Nice C P) :
    Nice C (S ⊔ P : Submodule (R C) U) := by
  have k := h.quotient hp
  have q := k.comap h (hs.map k P.mkQ) P.mkQ
  rw [Submodule.comap_map_eq, Submodule.ker_mkQ] at q
  exact q

lemma mass_map (hs : Nice C S) (k : Nice C V) (f : U →ₗ[R C] V) :
    mass C (S.map f) = mass C S - mass C (S ⊓ f.ker : Submodule (R C) U) := by
  have r := (hs.range k (f ∘ₗ S.subtype)).rankEq
  have q := ((hs.rankEq_injective S.subtype_injective).intersection r).2
  rw [range_comp, Submodule.range_subtype] at q
  rw [q, sub_sub_cancel]

lemma mass_sup (h : Nice C U) (hs : Nice C S) (hp : Nice C P) :
    mass C (S ⊔ P : Submodule (R C) U) =
      mass C S + mass C P - mass C (S ⊓ P : Submodule (R C) U) := by
  have k := h.quotient hp
  have z : P.map P.mkQ = ⊥ := by simp
  have q := (h.sup hs hp).mass_map k P.mkQ
  rw [Submodule.map_sup, z, sup_bot_eq, hs.mass_map k,
    Submodule.ker_mkQ, inf_eq_right.mpr (show P ≤ S ⊔ P from le_sup_right)] at q
  rw [add_sub_right_comm, q, sub_add_cancel]

end Nice
end

/-!
Finite products of nice modules.
-/
section

variable {I J K : Type} {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X Y : C}
variable {U : Type*} [AddCommGroup U] [Module (R C) U]
  {V : Type*} [AddCommGroup V] [Module (R C) V]
  {W : Type*} [AddCommGroup W] [Module (R C) W]
  {T : Type*} [AddCommGroup T] [Module (R C) T]
open LinearMap
open scoped ZeroObject Classical
variable {A : I → Type*} [∀ i, AddCommGroup (A i)] [∀ i, Module (R C) (A i)]
  {B : I → Type*} [∀ i, AddCommGroup (B i)] [∀ i, Module (R C) (B i)]

namespace Nice

private def bip (X Y : C) : El (X ⊞ Y) ≃ₗ[R C] El X × El Y where
  __ := (ap biprod.fst).prod (ap biprod.snd)
  invFun _x := biPair _x.1 _x.2
  left_inv := biPair_eta
  right_inv := fun _ => Prod.ext (ap_fst_biPair ..) (ap_snd_biPair ..)

omit [Length C] in
lemma prod (h : Nice C U) (k : Nice C V) : Nice C (U × V) :=
  let ⟨X, ⟨i⟩⟩ := h
  let ⟨Y, ⟨j⟩⟩ := k
  ⟨_, ⟨(bip X Y).trans (i.prodCongr j)⟩⟩

lemma mass_prod (h : Nice C U) (k : Nice C V) :
    mass C (U × V) = mass C U + mass C V := by
  obtain ⟨X, ⟨i⟩⟩ := h
  obtain ⟨Y, ⟨j⟩⟩ := k
  rw [mass_of_equiv_el i, mass_of_equiv_el j,
    mass_of_equiv_el ((bip X Y).trans (i.prodCongr j)), len_biprod]

omit [Length C] in
lemma pi [Finite I] (h : ∀ i, Nice C (A i)) : Nice C (∀ i, A i) :=
  ⟨_, ⟨(tuple _).symm.trans (.piCongrRight (fun i => (h i).choose_spec.some))⟩⟩

lemma mass_pi [Fintype I] (h : ∀ i, Nice C (A i)) :
    mass C (∀ i, A i) = ∑ i, mass C (A i) := by
  let e i := (h i).choose_spec.some
  rw [mass_of_equiv_el ((tuple _).symm.trans (.piCongrRight e)), len_biproduct]
  exact Finset.sum_congr rfl (fun i _ => (mass_of_equiv_el (e i)).symm)

omit [Length C] in
lemma power (h : Nice C U) (I : Type) [Finite I] : Nice C (I → U) :=
  Nice.pi (fun _ => h)

lemma mass_power (h : Nice C U) (I : Type) [Fintype I] :
    mass C (I → U) = Fintype.card I * mass C U := by
  rw [mass_pi (fun _ : I => h)]
  simp

lemma mass_power' (h : Nice C U) (I : Type) [Finite I] :
    mass C (I → U) = Nat.card I * mass C U := by
  let := Fintype.ofFinite I
  rw [h.mass_power, Nat.card_eq_fintype_card]

end Nice

namespace RankEq

variable {f : U →ₗ[R C] V} {a b : ℝ}

lemma of_factor (h : Nice C W)
    (l : U →ₗ[R C] W) (r : W →ₗ[R C] V) (hl : Surjective l) (hr : Function.Injective r)
    (e : ∀ x, f x = r (l x)) :
    RankEq f (mass C W) := by
  rw [show f = r ∘ₗ l from LinearMap.ext e]
  exact (h.rankEq_surjective hl).inj_comp hr

lemma prodMap {g : W →ₗ[R C] T} (h : RankEq f a) (k : RankEq g b) :
    RankEq (f.prodMap g) (a + b) := by
  rw [← h.eq, ← k.eq, ← h.nice.mass_prod k.nice]
  apply of_factor (h.nice.prod k.nice)
    (f.rangeRestrict.prodMap g.rangeRestrict)
    (f.range.subtype.prodMap g.range.subtype)
  · exact f.surjective_rangeRestrict.prodMap g.surjective_rangeRestrict
  · exact f.range.subtype_injective.prodMap g.range.subtype_injective
  · exact fun _ => rfl

lemma piMap [Fintype I] {f : ∀ i, A i →ₗ[R C] B i} {a : I → ℝ}
    (h : ∀ i, RankEq (f i) (a i)) :
    RankEq (LinearMap.piMap f) (∑ i, a i) := by
  rw [← Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => (h i).eq),
    ← Nice.mass_pi (fun i => (h i).nice)]
  apply of_factor (Nice.pi (fun i => (h i).nice))
    (LinearMap.piMap (fun i => (f i).rangeRestrict))
    (LinearMap.piMap (fun i => (f i).range.subtype))

  · intro y
    choose x hx using fun i => (f i).surjective_rangeRestrict (y i)
    exact ⟨x, funext hx⟩
  · intro x y h
    exact funext (fun i => (f i).range.subtype_injective (congrFun h i))
  · exact fun _ => rfl

/-- Passing through a nice module bounds the rank if the source or target is nice.
Indeed then one of the two factors has nice range. -/
lemma le_factor (h : RankEq f a) (k : Nice C W) (hv : Nice C U ∨ Nice C V)
    (l : U →ₗ[R C] W) (r : W →ₗ[R C] V) (e : ∀ x, f x = r (l x)) :
    a ≤ mass C W := by
  rw [show f = r ∘ₗ l from LinearMap.ext e] at h
  rcases hv with hv | hv
  · obtain ⟨_, q⟩ := hv.exists_rankEq k l
    exact (h.le_comp_right q).trans (q.le_target k)
  · obtain ⟨_, q⟩ := k.exists_rankEq hv r
    exact (h.le_comp_left q).trans (q.le_source k)

lemma le_add {g : U →ₗ[R C] V} {c : ℝ}
    (h : RankEq f a) (k : RankEq g b) (s : RankEq (f + g) c)
    (hv : Nice C U ∨ Nice C V) : c ≤ a + b := by
  rw [← h.eq, ← k.eq, ← h.nice.mass_prod k.nice]
  exact s.le_factor (h.nice.prod k.nice) hv
    (f.rangeRestrict.prod g.rangeRestrict) (f.range.subtype.coprod g.range.subtype)
    (fun _ => rfl)

lemma pi [Fintype I] {f : ∀ i, U →ₗ[R C] B i} {a : I → ℝ}
    (h : ∀ i, RankEq (f i) (a i)) (k : Nice C U) :
    ∃ d, RankEq (LinearMap.pi f) d ∧ d ≤ ∑ i, a i := by
  let p := LinearMap.pi (fun _ : I => (LinearMap.id : U →ₗ[R C] U))
  have t := RankEq.piMap h
  have m : ∃ d, RankEq (LinearMap.piMap f ∘ₗ p) d :=
    t.of_range k (range_comp_le_range ..)
  exact let ⟨_, s⟩ := m; ⟨_, s, s.le_comp_left t⟩

lemma prod {g : U →ₗ[R C] W} (h : RankEq f a) (k : RankEq g b) (l : Nice C U) :
    ∃ d, RankEq (f.prod g) d ∧ d ≤ a + b := by
  let p := (LinearMap.id : U →ₗ[R C] U).prod LinearMap.id
  have t := h.prodMap k
  have m : ∃ d, RankEq (f.prodMap g ∘ₗ p) d := t.of_range l (range_comp_le_range ..)
  exact let ⟨_, s⟩ := m; ⟨_, s, s.le_comp_left t⟩

end RankEq
end

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
