module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.AlgForm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MHBridge.MHBridge

/-!
# Realization morphisms, strictness, subobject calculus
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Filter Function ExtQ
open scoped Topology

namespace Rzn

variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {W : Type} [AddCommGroup W] [Module ℚ W]
  {T : Type} [AddCommGroup T] [Module ℚ T]

variable {X : Rzn V} {Y : Rzn W} {Z : Rzn T}
  {l l' : Filter (GalAbs ℚ)}
  {f f' : V →ₗ[ℚ] W} {g : W →ₗ[ℚ] T}

namespace Hom

theorem mono (hf : X.Hom Y f l) (h : l' ≤ l) : X.Hom Y f l' :=
  ⟨hf.d, hf.mh, h hf.gal⟩

theorem of_top (hf : X.Hom Y f ⊤) : X.Hom Y f l := hf.mono le_top

theorem sup (hf : X.Hom Y f l) (hf' : X.Hom Y f l') : X.Hom Y f (l ⊔ l') :=
  ⟨hf.d, hf.mh, eventually_sup.mpr ⟨hf.gal,hf'.gal⟩⟩

theorem gal_all (hf : X.Hom Y f ⊤) (g : GalAbs ℚ) (x) :
    f.baseChange ℚ_[2] (X.ρ g x) = Y.ρ g (f.baseChange ℚ_[2] x) :=
  eventually_top.mp hf.gal g x

theorem id : X.Hom X LinearMap.id l := by
  constructor
  · simp
  · simp; constructor <;> exact fun _ _ h => h
  · simp

theorem zero : X.Hom Y 0 l := by
  constructor
  · simp
  · simp; constructor <;> simp
  · simp

theorem comp (hg : Y.Hom Z g l) (hf : X.Hom Y f l) : X.Hom Z (g ∘ₗ f) l := by
  constructor
  · rw [LinearMap.baseChange_comp]; exact fun _ hx => hg.d (hf.d hx)
  · rw [LinearMap.baseChange_comp]
    exact ⟨fun i _ hx => hg.mh.w i (hf.mh.w i hx),
      fun i _ hx => hg.mh.f i (hf.mh.f i hx),
      fun i _ hx => hg.mh.g i (hf.mh.g i hx)⟩
  · filter_upwards [hf.gal,hg.gal] with _ h k
    simp [LinearMap.baseChange_comp,h,k]

theorem add (hf : X.Hom Y f l) (hf' : X.Hom Y f' l) : X.Hom Y (f + f') l := by
  constructor
  · intro _ hx
    simpa using Y.D.add_mem (hf.d hx) (hf'.d hx)
  · rw [LinearMap.baseChange_add]
    constructor
    · exact fun i _ hx => (Y.H.W i).add_mem (hf.mh.w i hx) (hf'.mh.w i hx)
    · exact fun i _ hx => (Y.H.F i).add_mem (hf.mh.f i hx) (hf'.mh.f i hx)
    · exact fun i _ hx => (Y.H.G i).add_mem (hf.mh.g i hx) (hf'.mh.g i hx)
  · filter_upwards [hf.gal,hf'.gal] with _ h k
    simp [h,k]

theorem smul (hf : X.Hom Y f l) (a : ℚ) : X.Hom Y (a • f) l := by
  constructor
  · rw [LinearMap.baseChange_smul]
    exact fun _ hx => Y.D.smul_of_tower_mem a (hf.d hx)
  · rw [LinearMap.baseChange_smul]
    constructor
    · exact fun i _ hx => (Y.H.W i).smul_of_tower_mem a (hf.mh.w i hx)
    · exact fun i _ hx => (Y.H.F i).smul_of_tower_mem a (hf.mh.f i hx)
    · exact fun i _ hx => (Y.H.G i).smul_of_tower_mem a (hf.mh.g i hx)
  · filter_upwards [hf.gal] with _ h; simp [h]

theorem neg (hf : X.Hom Y f l) : X.Hom Y (-f) l := by simpa using hf.smul (-1)

theorem sub (hf : X.Hom Y f l) (hf' : X.Hom Y f' l) : X.Hom Y (f - f') l := by
  rw [sub_eq_add_neg]; exact hf.add hf'.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → V →ₗ[ℚ] W}
    (hf : ∀ i ∈ s, X.Hom Y (f i) l) : X.Hom Y (∑ i ∈ s, f i) l := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s h ih =>
    rw [Finset.sum_insert h]
    exact (hf i (by simp)).add (ih fun j hj => hf j (by simp [hj]))

theorem strict (hf : X.Hom Y f l) : X.H.Strict Y.H (f.baseChange ℂ) :=
  MHBridge.strict X.good Y.good hf.mh

theorem lift_D (hf : X.Hom Y f l) {y} (hy : y ∈ Y.D)
    (h : y ∈ (f.baseChange ℂ).range) : ∃ x ∈ X.D, f.baseChange ℂ x = y :=
  X.form.lift Y.form _ hf.d hy h

theorem lift_F (hf : X.Hom Y f l) {i y} (hy : y ∈ Y.F i)
    (h : y ∈ (f.baseChange ℂ).range) : ∃ x ∈ X.F i, f.baseChange ℂ x = y := by
  obtain ⟨x,rfl⟩ := h
  exact hf.strict.lifts_f i _ hy

theorem surj_D (hf : X.Hom Y f l) (surj : Surjective f) {y} (hy : y ∈ Y.D) :
    ∃ x ∈ X.D, f.baseChange ℂ x = y :=
  hf.lift_D hy ((BC.surjective_bc ℂ).mpr surj y)

theorem surj_W (hf : X.Hom Y f l) (surj : Surjective f) {i y} (hy : y ∈ Y.H.W i) :
    ∃ x ∈ X.H.W i, f.baseChange ℂ x = y := by
  obtain ⟨x,rfl⟩ := (BC.surjective_bc ℂ).mpr surj y
  exact hf.strict.lifts_w i _ hy

theorem surj_F (hf : X.Hom Y f l) (surj : Surjective f) {i y} (hy : y ∈ Y.F i) :
    ∃ x ∈ X.F i, f.baseChange ℂ x = y := by
  obtain ⟨x,rfl⟩ := (BC.surjective_bc ℂ).mpr surj y
  exact hf.strict.lifts_f i _ hy

theorem surj_G (hf : X.Hom Y f l) (surj : Surjective f) {i y} (hy : y ∈ Y.H.G i) :
    ∃ x ∈ X.H.G i, f.baseChange ℂ x = y := by
  obtain ⟨x,rfl⟩ := (BC.surjective_bc ℂ).mpr surj y
  exact hf.strict.lifts_g i _ hy

theorem mem_D (hf : X.Hom Y f l) (inj : Injective f) (x) :
    f.baseChange ℂ x ∈ Y.D ↔ x ∈ X.D := by
  refine ⟨fun h => ?_, fun h => hf.d h⟩
  obtain ⟨y,hy,he⟩ := hf.lift_D h ⟨_,rfl⟩
  rwa [← (BC.injective_bc ℂ).mpr inj he]

theorem mem_W (hf : X.Hom Y f l) (inj : Injective f) (i x) :
    f.baseChange ℂ x ∈ Y.H.W i ↔ x ∈ X.H.W i := by
  refine ⟨fun h => ?_, fun h => hf.mh.w i h⟩
  obtain ⟨y,hy,he⟩ := hf.strict.lifts_w i x h
  rwa [← (BC.injective_bc ℂ).mpr inj he]

theorem mem_F (hf : X.Hom Y f l) (inj : Injective f) (i x) :
    f.baseChange ℂ x ∈ Y.F i ↔ x ∈ X.F i := by
  refine ⟨fun h => ?_, fun h => hf.mh.f i h⟩
  obtain ⟨y,hy,he⟩ := hf.strict.lifts_f i x h
  rwa [← (BC.injective_bc ℂ).mpr inj he]

theorem mem_G (hf : X.Hom Y f l) (inj : Injective f) (i x) :
    f.baseChange ℂ x ∈ Y.H.G i ↔ x ∈ X.H.G i := by
  refine ⟨fun h => ?_, fun h => hf.mh.g i h⟩
  obtain ⟨y,hy,he⟩ := hf.strict.lifts_g i x h
  rwa [← (BC.injective_bc ℂ).mpr inj he]

theorem cancel_inj (hg : Y.Hom Z g l) (inj : Injective g)
    (hc : X.Hom Z (g ∘ₗ f) l) : X.Hom Y f l := by
  constructor
  · intro _ hx
    rw [← hg.mem_D inj, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    exact hc.d hx
  · have h := hc.mh
    rw [LinearMap.baseChange_comp] at h
    exact ⟨fun i _ hx => (hg.mem_W inj ..).mp (h.w i hx),
      fun i _ hx => (hg.mem_F inj ..).mp (h.f i hx),
      fun i _ hx => (hg.mem_G inj ..).mp (h.g i hx)⟩
  · filter_upwards [hc.gal,hg.gal] with _ h k x
    apply (BC.injective_bc ℚ_[2]).mpr inj
    rw [k]
    rw [LinearMap.baseChange_comp] at h
    exact h x

theorem cancel_surj (hf : X.Hom Y f l) (surj : Surjective f)
    (hc : X.Hom Z (g ∘ₗ f) l) : Y.Hom Z g l := by
  constructor
  · intro _ hy
    obtain ⟨x,hx,rfl⟩ := hf.surj_D surj hy
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    exact hc.d hx
  · have h := hc.mh
    rw [LinearMap.baseChange_comp] at h
    constructor <;> intro i y hy
    · obtain ⟨x,hx,rfl⟩ := hf.surj_W surj hy
      exact h.w i hx
    · obtain ⟨x,hx,rfl⟩ := hf.surj_F surj hy
      exact h.f i hx
    · obtain ⟨x,hx,rfl⟩ := hf.surj_G surj hy
      exact h.g i hx
  · filter_upwards [hc.gal,hf.gal] with _ h k y
    obtain ⟨x,rfl⟩ := (BC.surjective_bc ℚ_[2]).mpr surj y
    rw [← k]; rw [LinearMap.baseChange_comp] at h; exact h x

theorem symm {e : V ≃ₗ[ℚ] W} (he : X.Hom Y e.toLinearMap l) :
    Y.Hom X e.symm.toLinearMap l := by
  apply he.cancel_inj e.injective
  rw [show e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id by ext; simp]
  exact id

end Hom

variable {p p' : Submodule ℚ V} {q : Submodule ℚ W}

theorem stable_bot : X.Stable ⊥ l := by
  constructor
  · rw [Submodule.baseChange_bot]; exact definedOver_bot
  · simp; constructor <;> simp
  · simp

namespace Stable

theorem mono (hp : X.Stable p l) (h : l' ≤ l) : X.Stable p l' :=
  ⟨hp.d, hp.mh, h hp.gal⟩

theorem of_top (hp : X.Stable p ⊤) : X.Stable p l := hp.mono le_top

theorem filter_sup (hp : X.Stable p l) (hp' : X.Stable p l') : X.Stable p (l ⊔ l') :=
  ⟨hp.d, hp.mh, eventually_sup.mpr ⟨hp.gal, hp'.gal⟩⟩

theorem map (hp : X.Stable p l) (hf : X.Hom Y f l) : Y.Stable (p.map f) l := by
  constructor
  · rw [BC.bc_map]; exact X.form.defined_map Y.form _ hf.d hp.d
  · rw [BC.bc_map]; exact MHBridge.stable_map X.good Y.good hf.mh hp.mh
  · filter_upwards [hp.gal,hf.gal] with _ h k
    rw [BC.bc_map]
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_, h hx, k x⟩

theorem comap (hq : Y.Stable q l) (hf : X.Hom Y f l) : X.Stable (q.comap f) l := by
  constructor
  · rw [BC.bc_comap]; exact X.form.defined_comap Y.form _ hf.d hq.d
  · rw [BC.bc_comap]; exact MHBridge.stable_comap X.good Y.good hf.mh hq.mh
  · filter_upwards [hq.gal,hf.gal] with _ h k
    rw [BC.bc_comap]
    intro x hx
    rw [Submodule.mem_comap, k]; exact h hx

theorem inf (hp : X.Stable p l) (hp' : X.Stable p' l) : X.Stable (p ⊓ p') l := by
  constructor
  · rw [BC.bc_inf, X.form.defined_iff]
    exact fun σ _ hx => ⟨X.form.act_mem hp.d σ hx.1, X.form.act_mem hp'.d σ hx.2⟩
  · rw [BC.bc_inf]
    exact ⟨fun a _ hx => ⟨hp.mh.op a hx.1,hp'.mh.op a hx.2⟩,
      fun a _ hx => ⟨hp.mh.swap_op a hx.1,hp'.mh.swap_op a hx.2⟩⟩
  · filter_upwards [hp.gal,hp'.gal] with _ h h'
    rw [BC.bc_inf]
    exact fun _ hx => ⟨h hx.1,h' hx.2⟩

theorem sup (hp : X.Stable p l) (hp' : X.Stable p' l) : X.Stable (p ⊔ p') l := by
  constructor
  · rw [BC.bc_sup, X.form.defined_iff]
    intro σ x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    exact Submodule.mem_sup.mpr
      ⟨_, X.form.act_mem hp.d σ hy, _, X.form.act_mem hp'.d σ hz, (map_add ..).symm⟩
  · rw [BC.bc_sup]
    constructor <;> intro a x hx <;> obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    · exact Submodule.mem_sup.mpr ⟨_,hp.mh.op a hy,_,hp'.mh.op a hz,(map_add ..).symm⟩
    · exact Submodule.mem_sup.mpr ⟨_,hp.mh.swap_op a hy,_,hp'.mh.swap_op a hz,(map_add ..).symm⟩
  · filter_upwards [hp.gal,hp'.gal] with _ h h'
    rw [BC.bc_sup]; intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    exact Submodule.mem_sup.mpr ⟨_, h hy, _, h' hz,(map_add ..).symm⟩

end Stable

theorem Hom.ker (hf : X.Hom Y f l) : X.Stable f.ker l := stable_bot.comap hf

theorem Hom.range (hf : X.Hom Y f l) : Y.Stable f.range l := by
  have ht : X.Stable ⊤ l := by
    constructor
    · rw [Submodule.baseChange_top]; exact X.form.defined_top
    · simp; constructor <;> intros <;> trivial
    · simp
  rw [LinearMap.range_eq_map]
  exact ht.map hf

/-! ## Rationality of filtration -/

theorem RationalF.of_surj (h : X.RationalF) (hf : X.Hom Y f l) (surj : Surjective f) :
    Y.RationalF := by
  intro i
  have he : (X.F i).map (f.baseChange ℂ) = Y.F i := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact hf.mh.f i hx
    · exact fun _ hy => hf.surj_F surj hy
  rw [←he]; exact X.form.defined_map Y.form _ hf.d (h i)

theorem RationalF.of_inj (h : Y.RationalF) (hf : X.Hom Y f l) (inj : Injective f) :
    X.RationalF := by
  intro i
  have he : (Y.F i).comap (f.baseChange ℂ) = X.F i :=
    Submodule.ext (hf.mem_F inj i)
  rw [←he]; exact X.form.defined_comap Y.form _ hf.d (h i)

theorem Piece.rationalF (h : X.Piece Y) (hy : Y.RationalF) : X.RationalF := by
  obtain ⟨_,_,_,hi,hp,ii,sp⟩ := h
  exact (hy.of_inj hi ii).of_surj hp sp

/-! ## Period inheritance -/

theorem Hom.period_of_surj (hf : X.Hom Y f l) (surj : Surjective f) {z}
    (hz : Y.Period z) : X.Period z := by
  obtain ⟨e,y,hy,rfl⟩ := hz
  obtain ⟨x,hx,rfl⟩ := hf.surj_D surj hy
  exact ⟨e ∘ₗ f, x,hx,BC.row_comp ..⟩

theorem Hom.period_of_inj (hf : X.Hom Y f l) (inj : Injective f) {z}
    (hz : X.Period z) : Y.Period z := by
  obtain ⟨e,x,hx,rfl⟩ := hz
  refine ⟨e ∘ₗ f.leftInverse, _, hf.d hx, ?_⟩
  have he : (e ∘ₗ f.leftInverse) ∘ₗ f = e := by
    ext x
    exact congrArg e (LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inj) x)
  rw [← BC.row_comp, he]

theorem Piece.period (h : X.Piece Y) {z} (hz : X.Period z) : Y.Period z := by
  obtain ⟨_,_,_,hi,hp,ii,sp⟩ := h
  exact hi.period_of_inj ii (hp.period_of_surj sp hz)

end Rzn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
