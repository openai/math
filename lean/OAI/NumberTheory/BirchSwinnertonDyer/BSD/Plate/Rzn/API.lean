module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Twist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Sum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Subobject
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Galois
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.GeometricFacts

/-!
# Realizations: API
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Filter Function ExtQ
open scoped Topology

namespace Rzn

variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {W : Type} [AddCommGroup W] [Module ℚ W]
variable {X : Rzn V} {Y : Rzn W}
  {f : V →ₗ[ℚ] W}

theorem tate_eligible (m : ℤ) : (tate m).Eligible := unit_eligible.twist m

namespace Eligible

theorem rationalF (h : X.Eligible) : X.RationalF := by
  induction h with
  | of_geometric hx => exact hx.rationalF
  | piece _ h ih => exact h.rationalF ih
  | prod _ _ ih ih' => exact ih.prod ih'
  | tensor _ _ ih ih' => exact ih.tensor ih'
  | twist _ m ih => exact ih.twist m

theorem of_inj (h : Y.Eligible) (hf : X.Hom Y f) (inj : Injective f) : X.Eligible :=
  h.piece (hf.piece_inj inj)

theorem of_surj (h : X.Eligible) (hf : X.Hom Y f) (surj : Surjective f) : Y.Eligible :=
  h.piece (hf.piece_surj surj)

theorem sub (h : X.Eligible) {p} (hp : X.Stable p) :
    (X.sub p hp).Eligible :=
  h.piece (piece_sub hp)

theorem quot (h : X.Eligible) {p} (hp : X.Stable p) :
    (X.quot p hp).Eligible :=
  h.piece (piece_quot hp)

theorem map (h : X.Eligible) (e : V ≃ₗ[ℚ] W) :
    (X.map e).Eligible :=
  h.of_surj (X.hom_map e) e.surjective

theorem of_subsingleton (X : Rzn V) [Subsingleton V] : X.Eligible :=
  unit_eligible.of_inj Hom.zero (fun _ _ _ => Subsingleton.elim _ _)

/-- Eligible targets detect every nonzero element. -/
theorem of_detect
    (h : ∀ x : V, x ≠ 0 →
      ∃ (A : Obj) (f : V →ₗ[ℚ] A.V), A.X.Eligible ∧ X.Hom A.X f ∧ f x ≠ 0) :
    X.Eligible := by
  have := X.finite
  let S : Set (Submodule ℚ V) :=
    {p | ∃ (A : Obj) (f : V →ₗ[ℚ] A.V), A.X.Eligible ∧ X.Hom A.X f ∧ f.ker = p}
  obtain ⟨p,hp⟩ := WellFoundedLT.exists_minimal inferInstance S
    ⟨_,unit.pack,0,unit_eligible,Hom.zero,rfl⟩
  obtain ⟨A,f,ha,hf,rfl⟩ := hp.1
  apply ha.of_inj hf
  rw [←LinearMap.ker_eq_bot]
  apply bot_unique
  intro x hx
  change x = 0
  by_contra hn
  obtain ⟨B,g,hb,hg,hx'⟩ := h x hn
  have hm : (f.prod g).ker ∈ S := ⟨(A.X.prod B.X).pack,_,ha.prod hb,hf.prod hg,rfl⟩
  have he := hp.eq_of_le hm (fun _ h => congrArg Prod.fst (LinearMap.mem_ker.mp h))
  rw [←he] at hx
  exact hx' (congrArg Prod.snd (LinearMap.mem_ker.mp hx))

/-- Eligible sources span. -/
theorem of_span
    (h : ∀ p : Submodule ℚ V,
      (∀ (A : Obj) (f : A.V →ₗ[ℚ] V), A.X.Eligible → A.X.Hom X f → f.range ≤ p) →
      p = ⊤) :
    X.Eligible := by
  have := X.finite
  let S : Set (Submodule ℚ V) :=
    {p | ∃ (A : Obj) (f : A.V →ₗ[ℚ] V), A.X.Eligible ∧ A.X.Hom X f ∧ f.range = p}
  obtain ⟨p,hp⟩ := WellFoundedGT.exists_maximal inferInstance S
    ⟨_,unit.pack,0,unit_eligible,Hom.zero,rfl⟩
  obtain ⟨A,f,ha,hf,rfl⟩ := hp.1
  apply ha.of_surj hf
  rw [←LinearMap.range_eq_top]
  apply h
  intro B g hb hg
  have hm : f.range ⊔ g.range ∈ S :=
    ⟨(A.X.prod B.X).pack,_,ha.prod hb,hf.coprod hg,LinearMap.range_coprod ..⟩
  exact le_trans le_sup_right (hp.2 hm le_sup_left)

variable {ι : Type} {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℚ (M i)]

theorem pi [Finite ι] {A : ∀ i, Rzn (M i)} (h : ∀ i, (A i).Eligible) :
    (Rzn.pi A).Eligible := by
  apply of_detect
  intro x hx
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! hn
    exact hx (funext hn)
  exact ⟨(A i).pack,_,h i,hom_proj A i,hi⟩

end Eligible

/-- Joint lifting in the de Rham form and filtration. -/
theorem Hom.lift_DF {l} (hf : X.Hom Y f l) (d : X.RationalF) {i y}
    (hd : y ∈ Y.D) (hF : y ∈ Y.F i)
    (hr : y ∈ (f.baseChange ℂ).range) :
    ∃ x ∈ X.D, x ∈ X.F i ∧ f.baseChange ℂ x = y := by
  have h := X.form.comap (X.F i).subtype (X.F i).subtype_injective
    (by rw [Submodule.range_subtype]; exact d i)
  obtain ⟨x,hx,rfl⟩ := hf.lift_F hF hr
  obtain ⟨z,hz,he⟩ := h.lift Y.form (f.baseChange ℂ ∘ₗ (X.F i).subtype)
    (fun _ h => hf.d h) hd ⟨⟨x,hx⟩,rfl⟩
  exact ⟨z,hz,z.2,he⟩

theorem Hom.surj_DF {l} (hf : X.Hom Y f l) (surj : Surjective f)
    (d : X.RationalF) {i y} (hd : y ∈ Y.D) (hF : y ∈ Y.F i) :
    ∃ x ∈ X.D, x ∈ X.F i ∧ f.baseChange ℂ x = y :=
  hf.lift_DF d hd hF ((BC.surjective_bc ℂ).mpr surj y)

/-- Package for systems with full Galois action, real-compatible,
geometrically eligible. -/
structure Global (X : Rzn V) : Prop where
  acts : X.Acts ⊤
  real : X.RealGood
  eligible : X.Eligible

theorem unit_global : unit.Global :=
  ⟨unit_acts,unit_realGood,unit_eligible⟩

theorem tate_global (m : ℤ) : (tate m).Global :=
  ⟨tate_acts m,tate_realGood m,tate_eligible m⟩

namespace Global

theorem rationalF (h : X.Global) : X.RationalF :=
  h.eligible.rationalF

theorem of_inj (h : Y.Global) (hf : X.Hom Y f ⊤) (inj : Injective f) : X.Global :=
  ⟨h.acts.of_inj hf.of_top inj,h.real.of_inj hf inj,h.eligible.of_inj hf.of_top inj⟩

theorem of_surj (h : X.Global) (hf : X.Hom Y f ⊤) (surj : Surjective f) : Y.Global :=
  ⟨h.acts.of_surj hf.of_top surj,h.real.of_surj hf surj,h.eligible.of_surj hf.of_top surj⟩

theorem sub (h : X.Global) {p} (hp : X.Stable p ⊤) :
    (X.sub p hp.of_top).Global :=
  h.of_inj (hp.hom_subtype _) p.subtype_injective

theorem quot (h : X.Global) {p} (hp : X.Stable p ⊤) :
    (X.quot p hp.of_top).Global :=
  h.of_surj (hp.hom_mkQ _) p.mkQ_surjective

theorem map (h : X.Global) (e : V ≃ₗ[ℚ] W) : (X.map e).Global :=
  h.of_surj (X.hom_map e) e.surjective

theorem twist (h : X.Global) (m : ℤ) : (X.twist m).Global :=
  ⟨h.acts.twist m,h.real.twist m,h.eligible.twist m⟩

theorem prod (h : X.Global) (k : Y.Global) : (X.prod Y).Global :=
  ⟨h.acts.prod k.acts,h.real.prod k.real,h.eligible.prod k.eligible⟩

theorem tensor (h : X.Global) (k : Y.Global) : (X.tensor Y).Global :=
  ⟨h.acts.tensor k.acts,h.real.tensor k.real,h.eligible.tensor k.eligible⟩

variable {ι : Type} {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℚ (M i)]

theorem pi [Finite ι] {A : ∀ i, Rzn (M i)} (h : ∀ i, (A i).Global) :
    (Rzn.pi A).Global :=
  ⟨Acts.pi (fun i => (h i).acts),RealGood.pi (fun i => (h i).real),
    Eligible.pi (fun i => (h i).eligible)⟩

end Global

end Rzn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
