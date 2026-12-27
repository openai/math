module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Etale.Etale
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# An injective presentation of H¹
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Abelian.Etale

open CategoryTheory Limits AlgebraicGeometry
open BSDSpec.Abelian.Etale

variable {A B : Sh} {X Y Z : Scheme.{0}} {m n : ℕ}

abbrev Sec (A : Sh) (X : Scheme.{0}) : Type 1 := A.obj.obj (.op X)

def res (f : X ⟶ Y) : Sec A Y →+ Sec A X := (A.obj.map f.op).hom
def send (f : A ⟶ B) : Sec A X →+ Sec B X := (f.hom.app (.op X)).hom

lemma res_comp (f : X ⟶ Y) (g : Y ⟶ Z) (s : Sec A Z) :
    res (f ≫ g) s = res f (res g s) :=
  ConcreteCategory.congr_hom (A.obj.map_comp g.op f.op) s

lemma res_id (s : Sec A X) : res (𝟙 X) s = s :=
  ConcreteCategory.congr_hom (A.obj.map_id (.op X)) s

lemma send_comp {C : Sh} (f : A ⟶ B) (g : B ⟶ C) (s : Sec A X) :
    send (f ≫ g) s = send g (send f s) := rfl

lemma send_res (f : A ⟶ B) (g : X ⟶ Y) (s : Sec A Y) :
    send f (res g s) = res g (send f s) :=
  ConcreteCategory.congr_hom (f.hom.naturality g.op) s

open CategoryTheory.Abelian

abbrev buildFree := (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
  presheafToSheaf J Ab.{1}

abbrev underlying := sheafToPresheaf J Ab.{1} ⋙
  (Functor.whiskeringRight _ _ _).obj (forget Ab.{1})

def freeAdj : buildFree ⊣ underlying :=
  (AddCommGrpCat.adj.whiskerRight _).comp (sheafificationAdjunction J _)

def sections : (free.obj X ⟶ A) ≃ Sec A X :=
  (freeAdj.homEquiv (uliftYoneda.obj X) A).trans uliftYonedaEquiv

lemma sections_pre (f : X ⟶ Y) (g : free.obj Y ⟶ A) :
    sections (free.map f ≫ g) = res f (sections g) :=
  (congrArg uliftYonedaEquiv
    (freeAdj.homEquiv_naturality_left (uliftYoneda.map f) g)).trans
    (uliftYonedaEquiv_naturality _ f.op).symm

lemma sections_post (f : free.obj X ⟶ A) (g : A ⟶ B) :
    sections (f ≫ g) = send g (sections f) :=
  (congrArg uliftYonedaEquiv
    (freeAdj.homEquiv_naturality_right (X := uliftYoneda.obj X) f g)).trans (uliftYonedaEquiv_comp ..)

lemma sections_add (f g : free.obj X ⟶ A) :
    sections (f + g) = sections f + sections g := by
  have k (f : free.obj X ⟶ A) : sections f = send f (sections (𝟙 _)) := by
    rw [← sections_post,Category.id_comp]
  rw [k,k f,k g]; rfl

def sectionsAdd : (free.obj X ⟶ A) ≃+ Sec A X :=
  { sections with map_add' := sections_add }

def asExt : Sec A X ≃+ Ext.{1} (free.obj X) A 0 :=
  sectionsAdd.symm.trans Ext.addEquiv₀.symm

lemma asExt_sections (g : free.obj X ⟶ A) : asExt (sections g) = Ext.mk₀ g := by
  change Ext.addEquiv₀.symm (sections.symm _) = _
  rw [Equiv.symm_apply_apply]
  rfl

lemma asExt_res (f : X ⟶ Y) (s : Sec A Y) :
    asExt (res f s) = (Ext.mk₀ (free.map f)).comp (asExt s) rfl := by
  obtain ⟨g,rfl⟩ := sections.surjective s
  rw [← sections_pre,asExt_sections,asExt_sections,Ext.mk₀_comp_mk₀]

lemma asExt_send (f : A ⟶ B) (s : Sec A X) :
    asExt (send f s) = (asExt s).comp (Ext.mk₀ f) rfl := by
  obtain ⟨g,rfl⟩ := sections.surjective s
  rw [← sections_post,asExt_sections,asExt_sections,Ext.mk₀_comp_mk₀]

opaque envelope (m : ℕ) : Σ I : Sh, { f : coeff m ⟶ I // Mono f ∧ Injective I } :=
  ⟨_,Injective.ι (coeff m),inferInstance,inferInstance⟩

def I (m : ℕ) := (envelope m).1
def inc (m : ℕ) : coeff m ⟶ I m := (envelope m).2.1

instance (m) : Mono (inc m) := (envelope m).2.2.1
instance (m) : Injective (I m) := (envelope m).2.2.2

abbrev Q (m : ℕ) := cokernel (inc m)
abbrev proj (m : ℕ) := cokernel.π (inc m)

abbrev row (m : ℕ) := ShortComplex.cokernelSequence (inc m)

lemma row_short (m) : (row m).ShortExact where
  exact := ShortComplex.cokernelSequence_exact _
  mono_f := inferInstanceAs (Mono (inc m))

def ι : Sec (coeff m) X →+ Sec (I m) X := send (inc m)
def π : Sec (I m) X →+ Sec (Q m) X := send (proj m)
def δ : Sec (Q m) X →+ FinH X m :=
  ((row_short m).extClass.postcomp _ (zero_add 1)).comp asExt.toAddMonoidHom

lemma ι_res (f : X ⟶ Y) (s : Sec (coeff m) Y) : ι (res f s) = res f (ι s) :=
  send_res (inc m) f s

lemma π_res (f : X ⟶ Y) (s : Sec (I m) Y) : π (res f s) = res f (π s) :=
  send_res (proj m) f s

lemma δ_eq (s : Sec (Q m) X) :
    δ s = (asExt s).comp (row_short m).extClass rfl := rfl

lemma δ_res (f : X ⟶ Y) (s : Sec (Q m) Y) : δ (res f s) = pre m f (δ s) := by
  rw [δ_eq,δ_eq,asExt_res]
  exact Ext.comp_assoc _ _ _ _ (zero_add 1) rfl

abbrev atX (X : Scheme.{0}) :=
  sheafToPresheaf J Ab.{1} ⋙ (evaluation _ _).obj (.op X)

lemma ι_inj : Function.Injective (ι (m := m) (X := X)) :=
  (AddCommGrpCat.mono_iff_injective ((atX X).map (inc m))).mp inferInstance

lemma π_zero (s : Sec (I m) X) : π s = 0 ↔ ∃ t, ι t = s := by
  constructor
  · exact (ShortComplex.ab_exact_iff _).mp
      ((row_short m).exact.map_of_mono_of_preservesKernel (atX X)
        (row_short m).mono_f inferInstance) s
  · rintro ⟨t,rfl⟩
    rw [π,ι, ← send_comp,cokernel.condition]; rfl

lemma δ_surj : Function.Surjective (δ (m := m) (X := X)) := by
  intro x
  obtain ⟨a,ha⟩ := Ext.covariant_sequence_exact₁ _ (row_short m) x
    ((Ext.subsingleton_of_injective.{1} (free.obj X) (I m) 0).elim _ _) (zero_add 1)
  obtain ⟨s,rfl⟩ := asExt.surjective a
  exact ⟨s,ha⟩

lemma δ_zero (s : Sec (Q m) X) : δ s = 0 ↔ ∃ t, π t = s := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := Ext.covariant_sequence_exact₃ _ (row_short m) (asExt s) (zero_add 1) h
    obtain ⟨t,rfl⟩ := asExt.surjective a
    exact ⟨t,asExt.injective ((asExt_send (proj m) _).trans ha)⟩
  · rintro ⟨t,rfl⟩
    rw [δ_eq,π,asExt_send,Ext.comp_assoc _ _ _ _ (zero_add 1) rfl]
    erw [(row_short m).comp_extClass, Ext.comp_zero]

def through (h : m ∣ n) : I n ⟶ I m := Injective.factorThru (red h ≫ inc m) (inc n)

lemma through_inc (h : m ∣ n) : inc n ≫ through h = red h ≫ inc m :=
  Injective.comp_factorThru _ _

def switchQ (h : m ∣ n) : Q n ⟶ Q m :=
  cokernel.map _ _ _ _ (through_inc h)

lemma switchQ_proj (h : m ∣ n) : proj n ≫ switchQ h = through h ≫ proj m :=
  by simp [switchQ, proj]

lemma through_ι (h : m ∣ n) (s : Sec (coeff n) X) :
    send (through h) (ι s) = ι (send (red h) s) := by
  rw [ι,← send_comp,through_inc]; rfl

lemma through_π (h : m ∣ n) (s : Sec (I n) X) :
    π (send (through h) s) = send (switchQ h) (π s) := by
  rw [π,← send_comp,← switchQ_proj]; rfl

lemma δ_switch (h : m ∣ n) (s : Sec (Q n) X) :
    δ (send (switchQ h) s) = reduce h (δ s) := by
  let f : row n ⟶ row m :=
    ShortComplex.homMk _ _ _ (through_inc h).symm (switchQ_proj h).symm
  rw [δ_eq,δ_eq,asExt_send]
  erw [Ext.comp_assoc _ _ _ _ (zero_add 1) rfl,
    ← (row_short n).extClass_naturality (row_short m) f]
  exact (Ext.comp_assoc _ _ _ _ (add_zero 1) rfl).symm

/-! ### Integrating differences in injective coefficients -/

abbrev Coassign (A : Sh) (X : Scheme.{0}) : Type 1 :=
  (T : Scheme.{0}) → (T ⟶ X) → Sec A T

def coind (A : Sh) : (Scheme.{0})ᵒᵖ ⥤ Ab.{1} where
  obj X := .of (Coassign A X.unop)
  map f := AddCommGrpCat.ofHom (.mk' (fun a T x => a T (x ≫ f.unop)) (fun _ _ => rfl))
  map_id _ := by
    ext a T x; change a T (x ≫ 𝟙 _) = a T x; rw [Category.comp_id]
  map_comp f g := by
    ext a T x; exact congrArg (a T) (Category.assoc x g.unop f.unop).symm

def record (A : Sh) : A.obj ⟶ coind A where
  app _ := AddCommGrpCat.ofHom
    (.mk' (fun s _ x => res x s)
      (fun _ _ => funext fun _ => funext fun _ => map_add _ _ _))
  naturality _ _ f := by
    ext s; funext T x; exact (res_comp x f.unop s).symm

instance (A : Sh) : Mono (record A) := by
  have : ∀ X, Mono ((record A).app X) := by
    intro X
    refine (AddCommGrpCat.mono_iff_injective _).mpr fun s t h => ?_
    have e : res (𝟙 X.unop) s = res (𝟙 _) t := congrFun (congrFun h _) (𝟙 _)
    rwa [res_id,res_id] at e
  exact NatTrans.mono_of_mono_app _

lemma integrate [Injective A] (a : Coassign A X) :
    ∃ s : Sec A X, ∀ (slope : X ⟶ X) (c : Sec A X),
      (∀ T (x : T ⟶ X), a T (x ≫ slope) - a T x = res x c) →
        res slope s - s = c := by
  have : Injective A.obj :=
    (sheafificationAdjunction J Ab.{1}).map_injective A inferInstance
  let k := Injective.factorThru (𝟙 A.obj) (record A)
  refine ⟨k.app (.op X) a,fun slope c h => ?_⟩
  have d : res slope (k.app (.op X) a) = k.app (.op X) ((coind A).map slope.op a) :=
    (ConcreteCategory.congr_hom (k.naturality slope.op) a).symm
  rw [d]
  change (coind A).obj (.op X) at a
  have g : (coind A).map slope.op a - a = (record A).app (.op X) c := funext fun T => funext (h T)
  erw [← map_sub (k.app (.op X)).hom,g]
  have e : record A ≫ k = 𝟙 A.obj := Injective.comp_factorThru _ _
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e _) c

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Abelian.Etale
