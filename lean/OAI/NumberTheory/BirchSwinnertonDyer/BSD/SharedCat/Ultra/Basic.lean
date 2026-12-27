module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Inclusion

/-!
# Rank ultralimits: bounded families

Parallels `Ultra.Raw` for the finite-length construction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Filter
open scoped ENNReal Topology

universe w v u

variable {I : Type w} {C : I → Type u}
variable [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)]
variable (U : Ultra C)

variable (X Y Z : U.UL)

lemma Q_map (X Y : U.Bdd) (f : X ⟶ Y) :
    U.Q.map f = U.arrow _ _ f.hom := rfl

lemma arrow_def (f : ∀ i, X.rep i ⟶ Y.rep i) :
    U.arrow X Y f = U.Q.map (show X.family ⟶ Y.family from ⟨f⟩) := rfl

@[simp] lemma arrow_id : U.arrow X X (fun i => 𝟙 (X.rep i)) = 𝟙 X :=
  U.Q.map_id X.family

@[reassoc] lemma arrow_comp_arrow (f : ∀ i, X.rep i ⟶ Y.rep i)
    (g : ∀ i, Y.rep i ⟶ Z.rep i) :
    U.arrow X Y f ≫ U.arrow Y Z g = U.arrow X Z (fun i => f i ≫ g i) :=
  (U.Q.map_comp (show X.family ⟶ Y.family from ⟨f⟩)
    (show Y.family ⟶ Z.family from ⟨g⟩)).symm

@[simp] lemma arrow_zero : U.arrow X Y (fun _ => 0) = 0 :=
  U.Q.map_zero X.family Y.family

lemma arrow_add (f g : ∀ i, X.rep i ⟶ Y.rep i) :
    U.arrow X Y (fun i => f i + g i) = U.arrow X Y f + U.arrow X Y g :=
  U.Q.map_add

/-- Arrow assembly is additive. -/
def arrowAdd : (∀ i, X.rep i ⟶ Y.rep i) →+ (X ⟶ Y) where
  toFun := U.arrow X Y
  map_zero' := U.arrow_zero X Y
  map_add' := U.arrow_add X Y

lemma arrow_sub (f g : ∀ i, X.rep i ⟶ Y.rep i) :
    U.arrow X Y (fun i => f i - g i) = U.arrow X Y f - U.arrow X Y g :=
  map_sub (U.arrowAdd X Y) f g

lemma arrow_neg (f : ∀ i, X.rep i ⟶ Y.rep i) :
    U.arrow X Y (fun i => -f i) = -U.arrow X Y f :=
  map_neg (U.arrowAdd X Y) f

lemma arrow_nsmul (n : ℕ) (f : ∀ i, X.rep i ⟶ Y.rep i) :
    U.arrow X Y (fun i => n • f i) = n • U.arrow X Y f :=
  map_nsmul (U.arrowAdd X Y) n f

lemma arrow_zsmul (n : ℤ) (f : ∀ i, X.rep i ⟶ Y.rep i) :
    U.arrow X Y (fun i => n • f i) = n • U.arrow X Y f :=
  map_zsmul (U.arrowAdd X Y) n f

lemma arrow_sum {J : Type*} (s : Finset J) (f : J → ∀ i, X.rep i ⟶ Y.rep i) :
    U.arrow X Y (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, U.arrow X Y (f j) := by
  have h : (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, f j :=
    funext fun i => (Finset.sum_apply ..).symm
  rw [h]
  exact map_sum (U.arrowAdd X Y) f s

/-! ### Cuts -/

open Subobject

lemma cut_evalPi (S : Subobject X.family) :
    U.cut X S.ambient.evalPi = S.fmap U.Q := by
  rw [cut_def, pi_evalPi]
  rw [← ambientOrderIso_apply, OrderIso.symm_apply_apply]

lemma cut_surjective : Function.Surjective (U.cut X) := by
  intro S
  obtain ⟨T, h⟩ := U.Q_subobjectSurjective X.family S
  exact ⟨T.ambient.evalPi, (U.cut_evalPi X T).trans h⟩

@[simp] lemma cut_top : U.cut X (fun _ => ⊤) = ⊤ := by
  apply fmap_injective U.incl
  rw [fmap_top, fmap_incl_cut]
  exact U.rawCut_top (U.incl.obj X)

@[simp] lemma cut_bot : U.cut X (fun _ => ⊥) = ⊥ := by
  apply fmap_injective U.incl
  rw [fmap_bot, fmap_incl_cut]
  exact U.rawCut_bot (U.incl.obj X)

lemma cut_sup (S T : ∀ i, Subobject (X.rep i)) :
    U.cut X (fun i => S i ⊔ T i) = U.cut X S ⊔ U.cut X T := by
  apply fmap_injective U.incl
  rw [fmap_sup, fmap_incl_cut, fmap_incl_cut, fmap_incl_cut]
  exact U.rawCut_sup (U.incl.obj X) S T

lemma cut_inf (S T : ∀ i, Subobject (X.rep i)) :
    U.cut X (fun i => S i ⊓ T i) = U.cut X S ⊓ U.cut X T := by
  apply fmap_injective U.incl
  rw [fmap_inf, fmap_incl_cut, fmap_incl_cut, fmap_incl_cut]
  exact U.rawCut_inf (U.incl.obj X) S T

lemma cut_image (f : ∀ i, X.rep i ⟶ Y.rep i) :
    U.cut Y (fun i => imageSubobject (f i)) = imageSubobject (U.arrow X Y f) := by
  apply fmap_injective U.incl
  rw [fmap_image, incl_map_arrow, fmap_incl_cut]
  exact U.rawCut_image (U.incl.obj X) (U.incl.obj Y) f

lemma cut_kernel (f : ∀ i, X.rep i ⟶ Y.rep i) :
    U.cut X (fun i => kernelSubobject (f i)) = kernelSubobject (U.arrow X Y f) := by
  apply fmap_injective U.incl
  rw [fmap_kernel, fmap_incl_cut]
  simpa only [incl_map_arrow] using U.rawCut_kernel (U.incl.obj X) (U.incl.obj Y) f

lemma cut_push (f : ∀ i, X.rep i ⟶ Y.rep i) (S : ∀ i, Subobject (X.rep i)) :
    U.cut Y (fun i => (S i).push (f i)) =
      (U.cut X S).push (U.arrow X Y f) := by
  apply fmap_injective U.incl
  rw [fmap_push, incl_map_arrow, fmap_incl_cut, fmap_incl_cut]
  exact U.rawCut_push (U.incl.obj X) (U.incl.obj Y) f S

lemma cut_pull (f : ∀ i, X.rep i ⟶ Y.rep i) (S : ∀ i, Subobject (Y.rep i)) :
    U.cut X (fun i => (S i).pull (f i)) =
      (U.cut Y S).pull (U.arrow X Y f) := by
  apply fmap_injective U.incl
  rw [fmap_pull, incl_map_arrow, fmap_incl_cut, fmap_incl_cut]
  exact U.rawCut_pull (U.incl.obj X) (U.incl.obj Y) f S

/-- A bounded lattice hom. -/
def cutHom : BoundedLatticeHom (∀ i, Subobject (X.rep i)) (Subobject X) where
  toFun := U.cut X
  map_top' := U.cut_top X
  map_bot' := U.cut_bot X
  map_sup' := U.cut_sup X
  map_inf' := U.cut_inf X

lemma cut_finset_sup {J : Type*} (s : Finset J) (S : J → ∀ i, Subobject (X.rep i)) :
    U.cut X (fun i => s.sup fun j => S j i) = s.sup fun j => U.cut X (S j) := by
  have e : (fun i => s.sup fun j => S j i) = s.sup S :=
    funext fun i => (Finset.sup_apply ..).symm
  rw [e]
  exact map_finset_sup (U.cutHom X) s S

lemma cut_finset_inf {J : Type*} (s : Finset J) (S : J → ∀ i, Subobject (X.rep i)) :
    U.cut X (fun i => s.inf fun j => S j i) = s.inf fun j => U.cut X (S j) := by
  have e : (fun i => s.inf fun j => S j i) = s.inf S :=
    funext fun i => (Finset.inf_apply ..).symm
  rw [e]
  exact map_finset_inf (U.cutHom X) s S

/-! ### Length convergence -/

lemma tendsto_size (S : ∀ i, Subobject (X.rep i)) :
    Tendsto (fun i => (U.L i).size (S i)) U.u (𝓝 (ENNReal.ofReal (size (U.cut X S)))) := by
  rw [← U.esize_fmap_incl, fmap_incl_cut]
  exact U.tendsto_esize (U.incl.obj X) S

lemma tendsto_rk (f : ∀ i, X.rep i ⟶ Y.rep i) :
    Tendsto (fun i => (U.L i).rk (f i)) U.u (𝓝 (ENNReal.ofReal (rk (U.arrow X Y f)))) := by
  rw [← U.erk_incl, incl_map_arrow]
  exact U.tendsto_erk (U.incl.obj X) (U.incl.obj Y) f

lemma tendsto_dirDist (S T : ∀ i, Subobject (X.rep i)) :
    Tendsto (fun i => (U.L i).defect (S i) (T i)) U.u
      (𝓝 (ENNReal.ofReal (dirDist (U.cut X S) (U.cut X T)))) := by
  rw [← U.edefect_fmap_incl, fmap_incl_cut, fmap_incl_cut]
  exact U.tendsto_edefect (U.incl.obj X) S T

lemma tendsto_dist (S T : ∀ i, Subobject (X.rep i)) :
    Tendsto (fun i => (U.L i).defect (S i) (T i) + (U.L i).defect (T i) (S i)) U.u
      (𝓝 (ENNReal.ofReal (dist (U.cut X S) (U.cut X T)))) := by
  rw [dist_eq_dirDist_add, ENNReal.ofReal_add (dirDist_nonneg ..) (dirDist_nonneg ..)]
  exact (U.tendsto_dirDist X S T).add (U.tendsto_dirDist X T S)

lemma isZero_iff :
    IsZero X ↔ Tendsto (fun i => U.L i (X.rep i)) U.u (𝓝 0) := by
  rw [IsZero.iff_id_eq_zero, ← U.incl.map_eq_zero_iff, U.incl.map_id, ← IsZero.iff_id_eq_zero]
  exact U.raw_isZero_iff (U.incl.obj X)

lemma cut_le_iff (S T : ∀ i, Subobject (X.rep i)) :
    U.cut X S ≤ U.cut X T ↔
      Tendsto (fun i => (U.L i).defect (S i) (T i)) U.u (𝓝 0) := by
  rw [← fmap_le_fmap_iff U.incl, fmap_incl_cut, fmap_incl_cut]
  exact U.rawCut_le_iff (U.incl.obj X) S T

lemma arrow_eq_zero_iff (f : ∀ i, X.rep i ⟶ Y.rep i) :
    U.arrow X Y f = 0 ↔ Tendsto (fun i => (U.L i).rk (f i)) U.u (𝓝 0) := by
  rw [← U.incl.map_eq_zero_iff, incl_map_arrow]
  exact U.rawArrow_eq_zero_iff (U.incl.obj X) (U.incl.obj Y) f

/-! ### Recognition criteria -/

lemma arrow_eq_iff (f g : ∀ i, X.rep i ⟶ Y.rep i) :
    U.arrow X Y f = U.arrow X Y g ↔
      Tendsto (fun i => (U.L i).rk (f i - g i)) U.u (𝓝 0) := by
  rw [← sub_eq_zero, ← arrow_sub, arrow_eq_zero_iff]

lemma cut_eq_iff (S T : ∀ i, Subobject (X.rep i)) :
    U.cut X S = U.cut X T ↔
      Tendsto (fun i => (U.L i).defect (S i) (T i)) U.u (𝓝 0) ∧
      Tendsto (fun i => (U.L i).defect (T i) (S i)) U.u (𝓝 0) := by
  rw [le_antisymm_iff, cut_le_iff, cut_le_iff]

lemma cut_eq_bot_iff (S : ∀ i, Subobject (X.rep i)) :
    U.cut X S = ⊥ ↔ Tendsto (fun i => (U.L i).size (S i)) U.u (𝓝 0) := by
  rw [← le_bot_iff, ← U.cut_bot X, cut_le_iff]
  simp only [Len.defect_bot]

lemma cut_eq_top_iff (S : ∀ i, Subobject (X.rep i)) :
    U.cut X S = ⊤ ↔ Tendsto (fun i => U.L i (S i).quot) U.u (𝓝 0) := by
  rw [← top_le_iff, ← U.cut_top X, cut_le_iff]
  simp only [Len.defect_top_left]

lemma mono_arrow_iff (f : ∀ i, X.rep i ⟶ Y.rep i) :
    Mono (U.arrow X Y f) ↔ Tendsto (fun i => U.L i (kernel (f i))) U.u (𝓝 0) := by
  rw [← kernel_eq_bot_iff, ← cut_kernel, cut_eq_bot_iff]
  simp only [Len.size_kernelSubobject]

lemma epi_arrow_iff (f : ∀ i, X.rep i ⟶ Y.rep i) :
    Epi (U.arrow X Y f) ↔ Tendsto (fun i => U.L i (cokernel (f i))) U.u (𝓝 0) := by
  rw [← image_eq_top_iff, ← cut_image, ← top_le_iff, ← U.cut_top Y, cut_le_iff]
  simp only [Len.defect_top_image]

lemma isIso_arrow_iff (f : ∀ i, X.rep i ⟶ Y.rep i) :
    IsIso (U.arrow X Y f) ↔
      Tendsto (fun i => U.L i (kernel (f i))) U.u (𝓝 0) ∧
      Tendsto (fun i => U.L i (cokernel (f i))) U.u (𝓝 0) := by
  rw [isIso_iff_mono_and_epi, mono_arrow_iff, epi_arrow_iff]

/-! ### Eventual relations -/

lemma isZero (h : ∀ᶠ i in U.u, IsZero (X.rep i)) : IsZero X :=
  (U.isZero_iff X).mpr <|
    tendsto_const_nhds.congr' (h.mono fun i hi => ((U.L i).len_of_isZero hi).symm)

lemma cut_le {S T : ∀ i, Subobject (X.rep i)}
    (h : ∀ᶠ i in U.u, S i ≤ T i) : U.cut X S ≤ U.cut X T :=
  (U.cut_le_iff X S T).mpr <|
    tendsto_const_nhds.congr' (h.mono fun i hi => ((U.L i).defect_of_le hi).symm)

lemma cut_mono : Monotone (U.cut X) :=
  fun _ _ h => U.cut_le X (Eventually.of_forall h)

lemma cut_congr {S T : ∀ i, Subobject (X.rep i)}
    (h : ∀ᶠ i in U.u, S i = T i) : U.cut X S = U.cut X T :=
  le_antisymm (U.cut_le X (h.mono fun _ hi => hi.le))
    (U.cut_le X (h.mono fun _ hi => hi.ge))

lemma arrow_congr {f g : ∀ i, X.rep i ⟶ Y.rep i}
    (h : ∀ᶠ i in U.u, f i = g i) : U.arrow X Y f = U.arrow X Y g := by
  rw [arrow_eq_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with i hi
  rw [hi, sub_self, Len.rk_zero]

lemma arrow_eq_zero {f : ∀ i, X.rep i ⟶ Y.rep i} (h : ∀ᶠ i in U.u, f i = 0) :
    U.arrow X Y f = 0 :=
  (U.arrow_congr X Y (g := fun _ => 0) h).trans (U.arrow_zero X Y)

lemma mono_arrow {f : ∀ i, X.rep i ⟶ Y.rep i} (h : ∀ᶠ i in U.u, Mono (f i)) :
    Mono (U.arrow X Y f) := by
  rw [← kernel_eq_bot_iff, ← cut_kernel, ← U.cut_bot X]
  exact U.cut_congr X (h.mono fun _ hi => kernel_eq_bot_iff.mpr hi)

lemma epi_arrow {f : ∀ i, X.rep i ⟶ Y.rep i} (h : ∀ᶠ i in U.u, Epi (f i)) :
    Epi (U.arrow X Y f) := by
  rw [← image_eq_top_iff, ← cut_image, ← U.cut_top Y]
  exact U.cut_congr Y (h.mono fun _ hi => image_eq_top_iff.mpr hi)

lemma isIso_arrow {f : ∀ i, X.rep i ⟶ Y.rep i} (h : ∀ᶠ i in U.u, IsIso (f i)) :
    IsIso (U.arrow X Y f) :=
  (isIso_iff_mono_and_epi _).mpr
    ⟨U.mono_arrow X Y (by filter_upwards [h]; intros; infer_instance),
     U.epi_arrow X Y (by filter_upwards [h]; intros; infer_instance)⟩

instance (f : ∀ i, X.rep i ⟶ Y.rep i) [h : ∀ i, Mono (f i)] :
    Mono (U.arrow X Y f) :=
  U.mono_arrow X Y (Eventually.of_forall h)

instance (f : ∀ i, X.rep i ⟶ Y.rep i) [h : ∀ i, Epi (f i)] :
    Epi (U.arrow X Y f) :=
  U.epi_arrow X Y (Eventually.of_forall h)

instance (f : ∀ i, X.rep i ⟶ Y.rep i) [h : ∀ i, IsIso (f i)] :
    IsIso (U.arrow X Y f) :=
  U.isIso_arrow X Y (Eventually.of_forall h)

lemma cut_mk (f : ∀ i, X.rep i ⟶ Y.rep i) [∀ i, Mono (f i)] :
    U.cut Y (fun i => Subobject.mk (f i)) = Subobject.mk (U.arrow X Y f) := by
  simpa only [imageSubobject_mono] using U.cut_image X Y f

lemma disjoint_cut {S T : ∀ i, Subobject (X.rep i)} (h : ∀ᶠ i in U.u, Disjoint (S i) (T i)) :
    Disjoint (U.cut X S) (U.cut X T) := by
  rw [_root_.disjoint_iff, ← cut_inf, ← U.cut_bot X]
  exact U.cut_congr X (h.mono fun _ hi => hi.eq_bot)

lemma codisjoint_cut {S T : ∀ i, Subobject (X.rep i)}
    (h : ∀ᶠ i in U.u, Codisjoint (S i) (T i)) :
    Codisjoint (U.cut X S) (U.cut X T) := by
  rw [codisjoint_iff, ← cut_sup, ← U.cut_top X]
  exact U.cut_congr X (h.mono fun _ hi => hi.eq_top)

lemma isCompl_cut {S T : ∀ i, Subobject (X.rep i)}
    (h : ∀ᶠ i in U.u, IsCompl (S i) (T i)) :
    IsCompl (U.cut X S) (U.cut X T) :=
  ⟨U.disjoint_cut X (h.mono fun _ hi => hi.disjoint),
    U.codisjoint_cut X (h.mono fun _ hi => hi.codisjoint)⟩

/-! ### Isomorphisms -/

/-- Assembly of isomorphisms. -/
@[simps]
def iso (e : ∀ i, X.rep i ≅ Y.rep i) : X ≅ Y where
  hom := U.arrow X Y fun i => (e i).hom
  inv := U.arrow Y X fun i => (e i).inv
  hom_inv_id := by rw [arrow_comp_arrow]; simp
  inv_hom_id := by rw [arrow_comp_arrow]; simp

/-- Assembly of a partial family. -/
def arrowOn {p : I → Prop} (_h : ∀ᶠ i in U.u, p i)
    (f : ∀ i, p i → (X.rep i ⟶ Y.rep i)) : X ⟶ Y := by
  classical
  exact U.arrow X Y fun i => if hi : p i then f i hi else 0

section
variable {p : I → Prop} (h : ∀ᶠ i in U.u, p i)

lemma arrowOn_exists (f : ∀ i, p i → (X.rep i ⟶ Y.rep i)) :
    ∃ g : ∀ i, X.rep i ⟶ Y.rep i,
      U.arrowOn X Y h f = U.arrow X Y g ∧ ∀ i hi, f i hi = g i := by
  unfold arrowOn
  exact ⟨_, rfl, fun i hi => (_root_.dite_eq_left hi).symm⟩

lemma arrowOn_eq {f : ∀ i, p i → (X.rep i ⟶ Y.rep i)} {g : ∀ i, X.rep i ⟶ Y.rep i}
    (hg : ∀ᶠ i in U.u, ∀ hi, f i hi = g i) :
    U.arrowOn X Y h f = U.arrow X Y g := by
  obtain ⟨_, e, k⟩ := U.arrowOn_exists X Y h f
  exact e.trans (U.arrow_congr X Y
    ((h.and hg).mono fun i hi => (k i hi.1).symm.trans (hi.2 hi.1)))

lemma isIso_arrowOn {f : ∀ i, p i → (X.rep i ⟶ Y.rep i)}
    (hf : ∀ᶠ i in U.u, ∀ hi, IsIso (f i hi)) :
    IsIso (U.arrowOn X Y h f) := by
  obtain ⟨_, e, k⟩ := U.arrowOn_exists X Y h f
  rw [e]
  apply U.isIso_arrow X Y
  filter_upwards [h, hf] with i hi kf
  rw [← k i hi]
  exact kf hi

lemma arrowOn_comp_arrowOn
    (f : ∀ i, p i → (X.rep i ⟶ Y.rep i)) (g : ∀ i, p i → (Y.rep i ⟶ Z.rep i)) :
    U.arrowOn X Y h f ≫ U.arrowOn Y Z h g =
      U.arrowOn X Z h (fun i hi => f i hi ≫ g i hi) := by
  obtain ⟨_, e, k⟩ := U.arrowOn_exists X Y h f
  obtain ⟨_, d, l⟩ := U.arrowOn_exists Y Z h g
  rw [e, d, arrow_comp_arrow]
  exact (U.arrowOn_eq X Z h (Eventually.of_forall fun i hi => by rw [k, l])).symm

@[simp] lemma arrowOn_id :
    U.arrowOn X X h (fun _ _ => 𝟙 _) = 𝟙 X := by
  rw [← U.arrow_id X]
  exact U.arrowOn_eq X X h (Eventually.of_forall fun _ _ => rfl)

/-- Assembly of a partial family of isomorphisms. -/
@[simps]
def isoOn (e : ∀ i, p i → (X.rep i ≅ Y.rep i)) : X ≅ Y where
  hom := U.arrowOn X Y h fun i hi => (e i hi).hom
  inv := U.arrowOn Y X h fun i hi => (e i hi).inv
  hom_inv_id := by rw [arrowOn_comp_arrowOn]; simp
  inv_hom_id := by rw [arrowOn_comp_arrowOn]; simp

end

lemma nonempty_iso (h : ∀ᶠ i in U.u, Nonempty (X.rep i ≅ Y.rep i)) :
    Nonempty (X ≅ Y) :=
  ⟨U.isoOn X Y h fun _ hi => Classical.choice hi⟩

/-- Identification along eventual equality of representatives. -/
def identify (h : ∀ᶠ i in U.u, X.rep i = Y.rep i) : X ≅ Y :=
  U.isoOn X Y h fun _ hi => eqToIso hi

lemma arrow_eqToHom (h : X = Y) :
    U.arrow X Y (fun _ => eqToHom (by cases h; rfl)) = eqToHom h := by
  subst h
  exact U.arrow_id X

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra
