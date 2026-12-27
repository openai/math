module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphBasic

/-!
# Cord linear operations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord
open scoped TensorProduct
open ExtQ Function

variable {G H : Mesh} {X Y Z : Cord G}

/-! ## Morphisms -/

theorem hom_id (X : Cord G) : X.Hom X (fun _ => LinearMap.id) where
  comm _ _ := by simp

theorem Hom.comp {g f} (hg : Y.Hom Z g) (hf : X.Hom Y f) :
    X.Hom Z (fun v => g v ∘ₗ f v) where
  comm _ _ := by simp [LinearMap.baseChange_comp, hf.comm, hg.comm]

theorem Hom.congr {f f'} (hf : X.Hom Y f) (eq : ∀ v, f v = f' v) :
    X.Hom Y f' := (funext eq : f = f') ▸ hf

theorem Hom.congr_apply {f f'} (hf : X.Hom Y f) (eq : ∀ v x, f v x = f' v x) :
    X.Hom Y f' := hf.congr fun v => LinearMap.ext (eq v)

theorem Hom.comm_symm {f} (hf : X.Hom Y f) {v w} (e : G.E v w) (x) :
    (f v).baseChange ℂ ((X.fly e).symm x) = (Y.fly e).symm ((f w).baseChange ℂ x) := by
  apply (Y.fly e).injective
  rw [← hf.comm, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem Hom.of_injective {f g} (hg : Y.Hom Z g) (inj : ∀ v, Injective (g v))
    (h : X.Hom Z (fun v => g v ∘ₗ f v)) : X.Hom Y f where
  comm {v w} e x := by
    apply (BC.injective_bc ℂ).mpr (inj w)
    rw [hg.comm]
    simpa [LinearMap.baseChange_comp] using h.comm e x

theorem Hom.of_surjective {f g} (hf : X.Hom Y f) (surj : ∀ v, Surjective (f v))
    (h : X.Hom Z (fun v => g v ∘ₗ f v)) : Y.Hom Z g where
  comm {v w} e x := by
    obtain ⟨x,rfl⟩ := (BC.surjective_bc ℂ).mpr (surj v) x
    rw [← hf.comm]
    simpa [LinearMap.baseChange_comp] using h.comm e x

theorem Over.refl (X : Cord G) : X.Over X (fun _ => .refl _ _) := hom_id _

theorem Over.symm {f} (hf : X.Over Y f) : Y.Over X (fun v => (f v).symm) :=
  hf.of_injective (fun v => (f v).injective)
    ((hom_id Y).congr_apply fun v x => ((f v).apply_symm_apply x).symm)

theorem Over.trans {f g} (hf : X.Over Y f) (hg : Y.Over Z g) :
    X.Over Z (fun v => (f v).trans (g v)) :=
  hg.comp hf

theorem over_map (X : Cord G) {W : G.V → Type} [∀ v, AddCommGroup (W v)] [∀ v, Module ℚ (W v)]
    (u : ∀ v, X v ≃ₗ[ℚ] W v) : X.Over (X.map u) u where
  comm {v w} e x := by
    let U v := (u v).baseChange ℚ ℂ _ _
    change U w (X.fly e x) = U w (X.fly e ((U v).symm (U v x)))
    rw [LinearEquiv.symm_apply_apply]

theorem Hom.restrict {f} (hf : X.Hom Y f) (m : H.Map G) :
    (X.restrict m).Hom (Y.restrict m) (fun v => f (m.vert v)) where
  comm e := hf.comm (m.edge e)

/-- Morphisms as subspace. -/
def homSub (X Y : Cord G) := (X.delta Y).ker

theorem mem_homSub {f} : f ∈ X.homSub Y ↔ X.Hom Y f :=
  LinearMap.mem_ker.trans (delta_eq_zero ..)

theorem hom_zero (X Y : Cord G) : X.Hom Y 0 :=
  mem_homSub.mp (X.homSub Y).zero_mem

theorem Hom.add {f g} (hf : X.Hom Y f) (hg : X.Hom Y g) :
    X.Hom Y (f + g) :=
  mem_homSub.mp ((X.homSub Y).add_mem (mem_homSub.mpr hf) (mem_homSub.mpr hg))

theorem Hom.sub {f g} (hf : X.Hom Y f) (hg : X.Hom Y g) :
    X.Hom Y (f - g) :=
  mem_homSub.mp ((X.homSub Y).sub_mem (mem_homSub.mpr hf) (mem_homSub.mpr hg))

theorem Hom.neg {f} (hf : X.Hom Y f) :
    X.Hom Y (-f) :=
  mem_homSub.mp ((X.homSub Y).neg_mem (mem_homSub.mpr hf))

theorem Hom.smul {f} (hf : X.Hom Y f) (a : ℚ) :
    X.Hom Y (a • f) :=
  mem_homSub.mp ((X.homSub Y).smul_mem _ (mem_homSub.mpr hf))

theorem hom_sum {ι : Type*} {s : Finset ι} {f : ι → ∀ v, X v →ₗ[ℚ] Y v}
    (hf : ∀ i ∈ s, X.Hom Y (f i)) :
    X.Hom Y (∑ i ∈ s, f i) :=
  mem_homSub.mp ((X.homSub Y).sum_mem fun i hi => mem_homSub.mpr (hf i hi))

theorem hom_sum_apply {ι : Type*} {s : Finset ι} {f : ι → ∀ v, X v →ₗ[ℚ] Y v}
    (hf : ∀ i ∈ s, X.Hom Y (f i)) :
    X.Hom Y (fun v => ∑ i ∈ s, f i v) :=
  (hom_sum hf).congr fun _ => Finset.sum_apply ..

theorem hom_const (G : Mesh) {A B : Type}
    [AddCommGroup A] [AddCommGroup B] [Module ℚ A] [Module ℚ B]
    [Module.Finite ℚ A] [Module.Finite ℚ B] (f : A →ₗ[ℚ] B) :
    (const G A).Hom (const G B) (fun _ => f) where
  comm _ _ := rfl

/-! ## Twist -/

theorem twist_fly (X : Cord G) (n) {v w} (e : G.E v w) (x) :
    (X.twist n).fly e x = ((G.wave e : ℂ)^n) • X.fly e x := by
  rw [← Units.val_zpow_eq_zpow_val]
  rfl

theorem Hom.twist {f} (hf : X.Hom Y f) (n) : (X.twist n).Hom (Y.twist n) f where
  comm _ _ := by
    erw [twist_fly, twist_fly, map_smul, hf.comm]
    rfl

theorem Over.twist {f} (hf : X.Over Y f) (n) : (X.twist n).Over (Y.twist n) f :=
  Hom.twist hf n

theorem over_twist_zero (X : Cord G) :
    (X.twist 0).Over X (fun _ => .refl _ _) where
  comm _ _ := by
    simp [twist_fly]
    rfl

theorem over_twist_twist (X : Cord G) (m n r) (h : m + n = r) :
    ((X.twist m).twist n).Over (X.twist r) (fun _ => .refl _ _) where
  comm _ _ := by
    simp [twist_fly, ← h, zpow_add₀, smul_smul, mul_comm]
    rfl

theorem Over.twist_cancel (X : Cord G) (m n) (h : m + n = 0) :
    ((X.twist m).twist n).Over X (fun _ => .refl _ _) :=
  (over_twist_twist X m n 0 h).trans (over_twist_zero X)

theorem Hom.untwist {f n} (hf : (X.twist n).Hom (Y.twist n) f) : X.Hom Y f :=
  let h (X : Cord G) := Over.twist_cancel X n (-n) (add_neg_cancel _)
  (h Y).comp ((hf.twist _).comp (h X).symm)

theorem Hom.slide {m n} {f : ∀ v, X v →ₗ[ℚ] Y v} (hf : (X.twist m).Hom (Y.twist n) f)
    (a b : ℤ) (h : b - a = n - m) :
    (X.twist a).Hom (Y.twist b) f :=
  (over_twist_twist Y n (a - m) b (by omega)).comp
    ((hf.twist _).comp (over_twist_twist X m _ a (by omega)).symm)

/-- Retwist a weight n morphism. -/
theorem Hom.raise {n} {f : ∀ v, X v →ₗ[ℚ] Y v} (hf : X.Hom (Y.twist n) f)
    (a b) (h : n + a = b) : (X.twist a).Hom (Y.twist b) f :=
  (over_twist_twist Y _ _ _ h).comp (hf.twist a)

theorem Hom.lower {m n} {f : ∀ v, X v →ₗ[ℚ] Y v}
    (hf : (X.twist m).Hom (Y.twist n) f)
    (b) (h : b + m = n) : X.Hom (Y.twist b) f :=
  (hf.slide 0 b (by omega)).comp (over_twist_zero X).symm

theorem over_restrict_twist (X : Cord G) (m : H.Map G) (n) :
    ((X.twist n).restrict m).Over ((X.restrict m).twist n) (fun _ => .refl _ _) where
  comm e x := by
    simp [restrict, twist_fly, m.wave]
    rfl

/-! ## Invariant vectors -/

theorem fixed_const (G : Mesh) {A : Type} [AddCommGroup A] [Module ℚ A]
    [Module.Finite ℚ A] (x : A) :
    (const G A).Fixed (fun _ => x) := ⟨fun _ => rfl⟩

theorem Hom.fixed {f} (hf : X.Hom Y f) {x} (hx : X.Fixed x) :
    Y.Fixed (fun v => f v (x v)) where
  eq _ := by rw [← baseChange_emb, ← hf.comm, hx.eq, baseChange_emb]

theorem Hom.fixed_iff {f} (hf : X.Hom Y f) (inj : ∀ v, Injective (f v)) (x) :
    Y.Fixed (fun v => f v (x v)) ↔ X.Fixed x :=
  ⟨fun h => ⟨fun {_ w} e => (BC.injective_bc ℂ).mpr (inj w) (by
    rw [hf.comm, baseChange_emb, baseChange_emb, h.eq])⟩, hf.fixed⟩

theorem hom_of_emb {f} (h : ∀ {v w} (e : G.E v w) (x),
    (f w).baseChange ℂ (X.fly e (emb ℂ x)) = Y.fly e (emb ℂ (f v x))) :
    X.Hom Y f where
  comm e x := by induction x using induction_emb <;> simp [*]

theorem hom_from_const {A : Type} [AddCommGroup A] [Module ℚ A] [Module.Finite ℚ A]
    {f : ∀ v, A →ₗ[ℚ] X v} (h : ∀ a, X.Fixed (fun v => f v a)) :
    (const G A).Hom X f :=
  hom_of_emb fun e x => (baseChange_emb ℂ _ x).trans ((h x).eq e).symm

def fixedSub (X : Cord G) : Submodule ℚ (∀ v, X v) where
  carrier := { x | X.Fixed x }
  zero_mem' := ⟨fun _ => by simp⟩
  add_mem' := fun {x y} (hx : X.Fixed x) (hy : X.Fixed y) =>
    ⟨fun _ => by simp [hx.eq, hy.eq]⟩
  smul_mem' := fun a {x} (hx : X.Fixed x) =>
    ⟨fun _ => by simp [hx.eq, map_rat_smul]⟩

theorem fixed_zero (X : Cord G) : X.Fixed 0 := X.fixedSub.zero_mem

theorem Fixed.add {x y} (hx : X.Fixed x) (hy : X.Fixed y) : X.Fixed (x + y) :=
  X.fixedSub.add_mem hx hy

theorem Fixed.smul {x} (hx : X.Fixed x) (a : ℚ) : X.Fixed (a • x) :=
  X.fixedSub.smul_mem a hx

theorem Fixed.hom {x} (hx : X.Fixed x) :
    (unit G).Hom X (fun v => LinearMap.toSpanSingleton ℚ _ (x v)) :=
  hom_from_const (fun a => hx.smul a)

theorem Fixed.restrict {x} (hx : X.Fixed x) (m : H.Map G) :
    (X.restrict m).Fixed (fun v => x (m.vert v)) :=
  ⟨fun e => hx.eq (m.edge e)⟩

/-! ## Products -/

theorem Hom.after {g} (hg : Y.Hom Z g) {f : ∀ v, X v →ₗ[ℚ] Y v}
    (h : X.Hom Z (fun v => g v ∘ₗ f v))
    {v w} (e : G.E v w) (x) :
    (g w).baseChange ℂ ((f w).baseChange ℂ (X.fly e x)) =
      (g w).baseChange ℂ (Y.fly e ((f v).baseChange ℂ x)) := by
  rw [hg.comm]
  simpa [LinearMap.baseChange_comp] using h.comm e x

theorem hom_fst (X Y : Cord G) :
    (X.prod Y).Hom X (fun _ => LinearMap.fst ..) where
  comm e x := by simp [prod, ← BC.fst_prodRight]

theorem hom_snd (X Y : Cord G) :
    (X.prod Y).Hom Y (fun _ => LinearMap.snd ..) where
  comm e x := by simp [prod, ← BC.snd_prodRight]

theorem hom_into_prod {f : ∀ v, X v →ₗ[ℚ] Y v × Z v}
    (hf : X.Hom Y (fun v => LinearMap.fst _ _ _ ∘ₗ f v))
    (hg : X.Hom Z (fun v => LinearMap.snd _ _ _ ∘ₗ f v)) :
    X.Hom (Y.prod Z) f where
  comm {v w} e x := by
    apply (TensorProduct.prodRight ℚ ℂ ℂ _ _).injective
    apply Prod.ext
    · rw [BC.fst_prodRight, BC.fst_prodRight]
      exact (hom_fst Y Z).after hf e x
    · rw [BC.snd_prodRight, BC.snd_prodRight]
      exact (hom_snd Y Z).after hg e x

theorem Hom.prod {f g} (hf : X.Hom Y f) (hg : X.Hom Z g) :
    X.Hom (Y.prod Z) (fun v => (f v).prod (g v)) := by
  apply hom_into_prod
  · exact hf
  · exact hg

theorem Hom.coprod {f g} (hf : X.Hom Z f) (hg : Y.Hom Z g) :
    (X.prod Y).Hom Z (fun v => (f v).coprod (g v)) :=
  (hf.comp (hom_fst X Y)).add (hg.comp (hom_snd X Y))

theorem hom_inl (X Y : Cord G) :
    X.Hom (X.prod Y) (fun _ => LinearMap.inl ..) :=
  (hom_id X).prod (hom_zero _ _)

theorem hom_inr (X Y : Cord G) :
    Y.Hom (X.prod Y) (fun _ => LinearMap.inr ..) :=
  (hom_zero _ _).prod (hom_id Y)

section
variable {ι : Type} [Finite ι] (W : ι → Cord G)

theorem hom_proj (i) : (pi W).Hom (W i) (fun _ => LinearMap.proj i) where
  comm e x := by simp [pi, ← BC.pi_apply]

theorem hom_into_pi {f : ∀ v, X v →ₗ[ℚ] ∀ i, W i v}
    (hf : ∀ i, X.Hom (W i) (fun v => LinearMap.proj i ∘ₗ f v)) :
    X.Hom (pi W) f where
  comm e x := BC.proj_ext (fun i => (hom_proj W i).after (hf i) e x)

theorem hom_pi {f : ∀ i v, X v →ₗ[ℚ] W i v} (hf : ∀ i, X.Hom (W i) (f i)) :
    X.Hom (pi W) (fun v => LinearMap.pi (fun i => f i v)) := by
  apply hom_into_pi
  exact hf

theorem hom_single [DecidableEq ι] (i) :
    (W i).Hom (pi W) (fun v => LinearMap.single ℚ (fun j => W j v) i) := by
  apply hom_into_pi
  intro j
  by_cases h : j = i
  · subst j
    exact (hom_id _).congr_apply fun _ x => by simp
  · exact (hom_zero _ _).congr_apply fun _ x => by simp [Pi.single_eq_of_ne h]

theorem hom_from_pi [DecidableEq ι] {f : ∀ v, (∀ i, W i v) →ₗ[ℚ] X v}
    (hf : ∀ i, (W i).Hom X (fun v => f v ∘ₗ LinearMap.single ℚ (fun j => W j v) i)) :
    (pi W).Hom X f := by
  let := Fintype.ofFinite ι
  apply (hom_sum_apply (s := Finset.univ) (fun i _ => (hf i).comp (hom_proj W i))).congr_apply
  intro v x
  change (∀ i, W i v) at x
  simp [← map_sum]
  exact congrArg (f v) (Finset.univ_sum_single x)

end

theorem hom_from_prod {f : ∀ v, X v × Y v →ₗ[ℚ] Z v}
    (hf : X.Hom Z (fun v => f v ∘ₗ LinearMap.inl _ _ _))
    (hg : Y.Hom Z (fun v => f v ∘ₗ LinearMap.inr _ _ _)) :
    (X.prod Y).Hom Z f := (hf.coprod hg).congr fun v => by ext; simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord
