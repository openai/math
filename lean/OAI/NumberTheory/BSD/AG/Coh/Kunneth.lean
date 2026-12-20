module
public import OAI.NumberTheory.BSD.AG.Coh.Terminal
public import OAI.NumberTheory.BSD.AG.Coh.GammaKunneth
import OAI.NumberTheory.BSD.AG.VB.Tensor
import OAI.NumberTheory.BSD.AG.VB.Affine
import OAI.NumberTheory.BSD.AG.Space.Induction
import OAI.NumberTheory.BSD.AG.Coh.Cover
import OAI.NumberTheory.BSD.AG.Coh.ProductBC
import OAI.NumberTheory.BSD.AG.Coh.Sums
import OAI.NumberTheory.BSD.AG.Coh.Action

/-!
# Künneth

The cases we need:
* sections (one side stable sections, or over a field);
* all cohomology, one side clean (or acyclic over a field).

We only use Mayer–Vietoris on one side of a product, reducing to an
affine second factor. There, retract the bundle off a trivial bundle
and reduce to base change for cohomology. In particular we don't
need exterior products in two positive degrees.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.AG.VB

variable {X : Space}

/-- A section as a morphism multiplying on the left. -/
public def tensorBy (E F : VB X) : E.Γ →ₗ[O X] (F ⟶ᵥ E.tensor F) where
  toFun s := .ofAct (fun p ↦ tmul E F p (E.eval p s))
    (fun p _ h ↦ (s.property p).tmul h)
  map_add' s t := Hom.ext fun p ↦ by
    exact map_add (tmul E F p) (E.eval p s) (E.eval p t)
  map_smul' a s := Hom.ext fun p ↦ by
    exact map_smul (tmul E F p) (p.eval a) (E.eval p s)

private theorem tensorBy_fiber (E F : VB X) (s : E.Γ) (p : Point X) :
    (E.tensorBy F s).fiber p = tmul E F p (E.eval p s) := rfl

public theorem tensorBy_apply (E F : VB X) (s : E.Γ) (p : Point X) (v : F.Fiber p) (i j) :
    (E.tensorBy F s).fiber p v (i,j) = E.eval p s i * v j := by rw [tensorBy_fiber]; rfl

public theorem tensorBy_Γ_val (E F : VB X) (s : E.Γ) (t : F.Γ) (i j) :
    ((E.tensorBy F s).Γ t).val (i,j) = s.val i * t.val j := by
  have h : (E.tensorBy F s).Γ t = tmulΓ E F s t := Γ_ext fun p ↦ by
    rw [Hom.eval_Γ, tensorBy_fiber, eval_tmulΓ]
  rw [h]
  rfl

end OAI.NumberTheory.BSD.AG.VB

namespace OAI.NumberTheory.BSD.AG.IsProd
open TensorProduct Function

variable {A : Type} [CommRing A] {X Y T : Space}
  [Over A X] [Over A Y] [Over A T]
  {p : Hom T X} {q : Hom T Y}
  {E : VB X} {F : VB Y}

/-! ## Conditions on first factor to yield Künneth through degree m -/

variable (A) in
private structure Suited (E : VB X) (m : ℕ) : Prop where
  flat : Module.Flat A E.Γ
  bc {B : Type} [CommRing B] {σ : A →+* B} {S : Space} [Over B S] {f : Hom S X}
    (c : f.CartOver σ) : BC (E.ΓpullBase c.overMap)
  van {B : Type} [CommRing B] {σ : A →+* B} {S : Space} [Over B S] {f : Hom S X}
    (c : f.CartOver σ) (i : ℕ) (hi : i+1 ≤ m) : Subsingleton ((E.pull f).H (i+1))

private theorem suited_stable (h : E.StableSections A) : Suited A E 0 where
  flat := by have := h.proj; infer_instance
  bc := h.bc
  van _ _ hi := by omega

private theorem suited_clean (h : E.Clean A) (m : ℕ) : Suited A E m where
  flat := (suited_stable h.toStableSections).flat
  bc := h.bc
  van c i _ := h.acyclic_pull c i

section
variable (K : Type) [Field K] [Over K X] [QCS X]

private theorem suited_field (E : VB X) : Suited K E 0 where
  flat := by infer_instance
  bc := E.bc_Γ_field
  van _ _ hi := by omega

private theorem suited_acyclic (h : E.Acyclic) (m : ℕ) : Suited K E m where
  flat := by infer_instance
  bc := E.bc_Γ_field
  van c i _ := h.pull_field c i

end

/-! ## The action -/

private def action (h : IsProd A p q) (E : VB X) (F : VB Y) :
    VB.Action A E.Γ q F ((E.pull p).tensor (F.pull q)) where
  over := h.right
  map := (((E.pull p).tensorBy (F.pull q)).restrictScalars A).comp (E.ΓpullOver h.left)

private theorem restrict (h : IsProd A p q) (E : VB X) (F : VB Y) (V : Open Y) :
    (h.action E F).restrict V = (h.restrict_right V).action E (F.pull V.incl) := rfl

private theorem natural (h : IsProd A p q) (E : VB X) {F' : VB Y}
    (g : F ⟶ᵥ F') (n) (x : E.Γ ⊗[A] F.H n) :
    (h.action E F').H n ((g.Hbase A n).lTensor E.Γ x) =
      ((E.pull p).id.tensor (g.pull q)).H n ((h.action E F).H n x) := by
  refine VB.Action.natural _ _ _ g _ (fun s ↦ ?_) x
  apply VB.Hom.ext
  intro b
  apply LinearMap.ext
  intro v
  exact VB.Hom.tensor_tmul (p := b) (E.pull p).id (g.pull q)
    ((E.pull p).eval b (E.Γpull p s)) v

private theorem tmul (h : IsProd A p q) (s : E.Γ) (t : F.Γ) (i j) :
    ((h.action E F).Γ (s ⊗ₜ[A] t)).val (i,j) =
      p.val (s.val i) * q.val (t.val j) := by
  rw [VB.Action.Γ_tmul]
  exact (E.pull p).tensorBy_Γ_val (F.pull q) (E.Γpull p s) (F.Γpull q t) i j

/-! ## Affine case -/

variable {m : ℕ}

private theorem unit [Affine Y] (h : IsProd A p q) (he : Suited A E m) :
    (h.action E (0 : Line Y).vb).Good m := by
  let F := (0 : Line Y).vb
  let G := (E.pull p).tensor (F.pull q)
  let a : VB.Action A E.Γ q F G := h.action E F
  let d : VB.FramePerm G (E.pull p) := (E.pull p).tensorUnitPerm
  obtain ⟨B,_,_,_,_,cp,cq,hy,_⟩ := h.cartOver_of_affine
  intro n hn
  change Bijective (a.H n)
  cases n with
  | zero =>
    apply a.bijective_Γ_iff.mp
    obtain ⟨e,heq⟩ := exists_unit_equiv A hy
    apply (he.bc cp).bijective_tensor e d.iso.Γ.toAddEquiv
    intro x b
    apply Subtype.ext
    funext i
    refine (d.hom_Γ _ i).trans ?_
    refine (h.tmul x (e b) i ()).trans ?_
    rw [heq, mul_comm]
    have c : q.val (algebraMap B (O Y) b).val = (algebraMap B (O T) b).val :=
      congrArg (fun r : O T ↦ r.val) (cq b)
    rw [c]
    rfl
  | succ i =>
    have := F.acyclic_affine i
    have := he.van cp i hn
    have : Subsingleton (G.H (i+1)) := (d.iso.H _).injective.subsingleton
    exact ⟨fun _ _ _ ↦ Subsingleton.elim .., fun _ ↦ ⟨0,Subsingleton.elim ..⟩⟩

omit [Over A X] in
private theorem splits_tensor {ι : Type} [Fintype ι] {V : VB X} {W : ι → VB X}
    {f : ∀ i, V ⟶ᵥ W i} {g : ∀ i, W i ⟶ᵥ V} (h : VB.Splits f g) (E : VB X) :
    VB.Splits (fun i ↦ E.id.tensor (f i)) (fun i ↦ E.id.tensor (g i)) := by
  unfold VB.Splits at *
  simp only [VB.Hom.tensor_comp_tensor, ← VB.Hom.tensor_sum, h]
  simp

private theorem aff [Affine Y] (h : IsProd A p q) (he : Suited A E m) (F : VB Y) :
    (h.action E F).Good m := by
  obtain ⟨k,f,g,fg⟩ := F.sum_retract
  have s : VB.Splits f g := fg
  intro n hn
  exact ((s.Hbase A n).lTensor E.Γ).bijective
    ((splits_tensor (s.pull q) (E.pull p)).Hbase A n) _ (fun _ ↦ _)
    (fun i ↦ h.natural E (f i) n) (fun i ↦ h.natural E (g i) n)
    (fun _ ↦ h.unit he n hn)

private theorem good [QCS Y] (h : IsProd A p q) (he : Suited A E m) (F : VB Y) :
    (h.action E F).Good m := by
  have := he.flat
  obtain ⟨k,hk⟩ := QCS.exists_coverNum Y
  induction k generalizing Y T with
  | zero =>
    have : Affine Y := .of_void hk.empty
    exact h.aff he F
  | succ k ih =>
    obtain ⟨U,V,cov,_,_,_,cv,ci⟩ := hk.split
    apply VB.Action.glue _ cov <;> rw [restrict]
    · exact aff _ he _
    · exact ih _ _ cv
    · exact ih _ _ ci

/-! ## Künneth results -/

public section

@[implicit_reducible]
def mapH (h : IsProd A p q) (E : VB X) (F : VB Y) (n : ℕ) :
    E.Γ ⊗[A] F.H n →ₗ[A] ((E.pull p).tensor (F.pull q)).H n :=
  (h.action E F).H n

theorem mapH_tmul (h : IsProd A p q) (n : ℕ) (s : E.Γ) (x : F.H n) :
    h.mapH E F n (s ⊗ₜ[A] x) =
      ((E.pull p).tensorBy (F.pull q) (E.Γpull p s)).H n (F.Hpull q n x) :=
  (h.action E F).H_tmul n s x

theorem bijective_H [QCS Y] (h : IsProd A p q)
    (he : E.Clean A) (F : VB Y) (n : ℕ) : Bijective (h.mapH E F n) :=
  h.good (suited_clean he n) F n le_rfl

theorem acyclic [QCS Y] (h : IsProd A p q)
    (he : E.Clean A) (hf : F.Acyclic) : ((E.pull p).tensor (F.pull q)).Acyclic :=
  fun i ↦ have := hf i; (h.bijective_H he F _).2.subsingleton

@[implicit_reducible]
def mapΓ (h : IsProd A p q) (E : VB X) (F : VB Y) :
    E.Γ ⊗[A] F.Γ →ₗ[A] ((E.pull p).tensor (F.pull q)).Γ :=
  (h.action E F).Γ

theorem mapΓ_tmul (h : IsProd A p q) (s : E.Γ) (t : F.Γ) (i j) :
    (h.mapΓ E F (s ⊗ₜ[A] t)).val (i,j) = p.val (s.val i) * q.val (t.val j) :=
  h.tmul s t i j

theorem bijective_Γ [QCS Y] (h : IsProd A p q)
    (he : E.StableSections A) (F : VB Y) : Bijective (h.mapΓ E F) :=
  (h.action E F).bijective_Γ_iff.mpr (h.good (suited_stable he) F 0 le_rfl)

theorem exists_Γ_equiv [QCS Y] (h : IsProd A p q) (he : E.StableSections A) (F : VB Y) :
    ∃ e : E.Γ ⊗[A] F.Γ ≃ₗ[A] ((E.pull p).tensor (F.pull q)).Γ,
      ∀ u v i j, (e (u ⊗ₜ[A] v)).val (i,j) = p.val (u.val i) * q.val (v.val j) :=
  ⟨.ofBijective _ (h.bijective_Γ he F), h.mapΓ_tmul⟩

section
variable {K : Type} [Field K] [Over K X] [Over K Y] [Over K T] [QCS X] [QCS Y]

theorem bijective_Γ_field (h : IsProd K p q) (E : VB X) (F : VB Y) : Bijective (h.mapΓ E F) :=
  (h.action E F).bijective_Γ_iff.mpr (h.good (suited_field K E) F 0 le_rfl)

theorem bijective_H_field (h : IsProd K p q)
    (he : E.Acyclic) (F : VB Y) (n : ℕ) : Bijective (h.mapH E F n) :=
  h.good (suited_acyclic K he n) F n le_rfl

theorem acyclic_field (h : IsProd K p q)
    (he : E.Acyclic) (hf : F.Acyclic) : ((E.pull p).tensor (F.pull q)).Acyclic :=
  fun i ↦ have := hf i; (h.bijective_H_field he F _).2.subsingleton

end

end

/-! ## Clean propagation -/

private theorem change_exists (X : Space) [Over A X]
    {B : Type} [CommRing B] (σ : A →+* B) :
    ∃ (X' : Space) (_ : Over B X') (f : Hom X' X), f.CartOver σ :=
  ⟨_,_,_,Space.baseChange.cartOver σ X⟩

public theorem stableSections [QCS Y] (h : IsProd A p q)
    (he : E.StableSections A) (hf : F.StableSections A) :
    ((E.pull p).tensor (F.pull q)).StableSections A := by
  obtain ⟨e,heq⟩ := exists_Γ_equiv h he F
  have := he.finite
  have := hf.finite
  have := he.proj
  have := hf.proj
  refine ⟨.equiv e,.of_equiv e,?_⟩
  intro B _ σ U _ t ct
  obtain ⟨X',_,f,cf⟩ := change_exists X σ
  obtain ⟨Y',_,g,cg⟩ := change_exists Y σ
  obtain ⟨p',q',h',ep,eq⟩ := h.bc_exists cf cg ct
  have : QCS Y' := cg.qcs
  obtain ⟨d,hd⟩ : ∃ d : (E.pull f).Γ ⊗[B] (F.pull g).Γ ≃ₗ[B]
      ((E.pull (p.comp t)).tensor (F.pull (q.comp t))).Γ,
      ∀ u v i j, (d (u ⊗ₜ[B] v)).val (i,j) = p'.val (u.val i) * q'.val (v.val j) := by
    rw [ep, eq]
    exact (exists_Γ_equiv h' (he.pull cf) (F.pull g) :)
  apply (he.bc cf).tensor_product (hf.bc cg) e d
  intro u v
  apply Subtype.ext
  funext ⟨i,j⟩
  change t.val _ = _
  rw [hd, heq, map_mul]
  change (p.comp t).val (u.val i) * (q.comp t).val (v.val j) = _
  rw [ep, eq]
  rfl

public theorem clean [QCS Y] (h : IsProd A p q)
    (he : E.Clean A) (hf : F.Clean A) : ((E.pull p).tensor (F.pull q)).Clean A where
  toStableSections := stableSections h he.toStableSections hf.toStableSections
  acyclic_pull := by
    intro B _ σ U _ t ct
    obtain ⟨X',_,f,cf⟩ := change_exists X σ
    obtain ⟨Y',_,g,cg⟩ := change_exists Y σ
    obtain ⟨p',q',h',ep,eq⟩ := h.bc_exists cf cg ct
    have : QCS Y' := cg.qcs
    change ((E.pull (p.comp t)).tensor (F.pull (q.comp t))).Acyclic
    rw [ep, eq]
    exact (acyclic h' (he.pull cf) (hf.acyclic_pull cg) :)

/-! ## Line variant -/

variable {L : Line X} {M : Line Y}

private def src (A : Type) [CommRing A] [Over A X] [Over A Y]
    (L : Line X) (M : Line Y) :
    L.Γ ⊗[A] M.Γ ≃ₗ[A] L.vb.Γ ⊗[A] M.vb.Γ :=
  TensorProduct.congr (L.ΓEquiv.symm.restrictScalars A) (M.ΓEquiv.symm.restrictScalars A)

variable (A) in
private def tgt (L M : Line X) :
    (L.vb.tensor M.vb).Γ ≃ₗ[A] (L + M).Γ :=
  ((VB.lineTensorLine L M).Γ.trans (L+M).ΓEquiv).restrictScalars A

variable (A) in
private theorem tgt_val (L M : Line X) (s) :
    (tgt A L M s).val = s.val ((),()) :=
  (VB.lineTensorLinePerm L M).hom_Γ s ()

@[implicit_reducible] public def mapΓLine (h : IsProd A p q) (L : Line X) (M : Line Y) :
    L.Γ ⊗[A] M.Γ →ₗ[A] (L.pull p + M.pull q).Γ :=
  (tgt A _ _).toLinearMap ∘ₗ h.mapΓ L.vb M.vb ∘ₗ (src A L M).toLinearMap

set_option backward.isDefEq.respectTransparency false in
public theorem mapΓLine_tmul (h : IsProd A p q) (s : L.Γ) (t : M.Γ) :
    (h.mapΓLine L M (s ⊗ₜ[A] t)).val = p.val s.val * q.val t.val := by
  rw [mapΓLine, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, tgt_val, src, TensorProduct.congr_tmul]
  exact h.mapΓ_tmul _ _ _ _

private theorem line_of_vb (h : IsProd A p q) (hb : Bijective (h.mapΓ L.vb M.vb)) :
    Bijective (h.mapΓLine L M) :=
  (tgt A _ _).bijective.comp (hb.comp (src A L M).bijective)

public section

theorem bijective_Γ_line [QCS Y] (h : IsProd A p q)
    (he : L.StableSections A) (M : Line Y) : Bijective (h.mapΓLine L M) :=
  h.line_of_vb (h.bijective_Γ he.vb M.vb)

theorem acyclic_line [QCS Y] (h : IsProd A p q)
    (he : L.Clean A) (hf : M.Acyclic) : (L.pull p + M.pull q).Acyclic :=
  (VB.lineTensorLine (L.pull p) (M.pull q)).acyclic_iff.mp (h.acyclic he.vb hf)

theorem stableSections_line [QCS Y] (h : IsProd A p q)
    (he : L.StableSections A) (hf : M.StableSections A) :
    (L.pull p + M.pull q).StableSections A :=
  (h.stableSections he.vb hf.vb).iso (VB.lineTensorLine (L.pull p) (M.pull q))

theorem clean_line [QCS Y] (h : IsProd A p q)
    (he : L.Clean A) (hf : M.Clean A) : (L.pull p + M.pull q).Clean A :=
  (h.clean he.vb hf.vb).iso (VB.lineTensorLine (L.pull p) (M.pull q))

variable {K : Type} [Field K] [Over K X] [Over K Y] [Over K T] [QCS X] [QCS Y]

theorem bijective_Γ_line_field (h : IsProd K p q) (L : Line X) (M : Line Y) :
    Bijective (h.mapΓLine L M) :=
  h.line_of_vb (h.bijective_Γ_field ..)

theorem acyclic_line_field (h : IsProd K p q)
    (he : L.Acyclic) (hf : M.Acyclic) : (L.pull p + M.pull q).Acyclic := by
  exact (VB.lineTensorLine (L.pull p) (M.pull q)).acyclic_iff.mp
    (h.acyclic_field (E := L.vb) (F := M.vb) he hf)

end
end OAI.NumberTheory.BSD.AG.IsProd

namespace OAI.NumberTheory.BSD.AG

public theorem gammaKunneth : GammaKunneth where
  vb := by
    intro K _ X Y T _ _ _ _ _ p q hp _ hc E F
    have h := hc.isProd hp
    exact ⟨.ofBijective _ (h.bijective_Γ_field E F), h.mapΓ_tmul⟩
  line := by
    intro K _ X Y T _ _ _ _ _ p q hp _ hc L M
    have h := hc.isProd hp
    exact ⟨.ofBijective _ (h.bijective_Γ_line_field L M), h.mapΓLine_tmul⟩

end OAI.NumberTheory.BSD.AG
