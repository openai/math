module

public import OAI.NumberTheory.Langlands.AG.Arrow
public import OAI.NumberTheory.Langlands.AG.WP.Pullback
public import OAI.NumberTheory.Langlands.AG.WPCone

/-! # Cartesian arrows -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.WP.Arrow

variable {k : Type} [CommRing k] {X Y Z : Space k} {I : Type}
  {E : I → QC X} {F : I → QC Y} {G : I → QC Z}
  {f : X ⟶ Y} {g : Y ⟶ Z} {A B : CommAlgCat.{0} k}

variable (w : Weights I) (m : Arrow f E F) (n : Arrow g F G)
  {x : X A}

/-- Purely linear arrow. -/
def linear {a : ∀ i, (QC.pull f).obj (F i) ⟶ E i} (h : ∀ i, QC.Surjective (a i)) :
    Arrow f E F where
  part i := QC.prodHom (𝟙 (QC.unit X)) (a i)
  surj i A x := by
    rintro ⟨c,b⟩
    obtain ⟨b,rfl⟩ := h i x b
    exact ⟨(c,b),rfl⟩
  fixes i A x c := congrArg (Prod.mk c) (QC.Hom.app_zero ..)

def base (f : X ⟶ Y) (F : I → QC Y) : Arrow f (pulled f F) F where
  part i := 𝟙 (block (pulled f F i))
  surj _ _ _ := Function.surjective_id
  fixes _ _ _ _ := rfl

def vertical : Arrow (𝟙 _) E (pulled f F) :=
  ⟨m.part,m.surj,m.fixes⟩

lemma vertical_comp : m.vertical.comp (base f F) = m := rfl

def inverse {F : I → QC X} (m : Arrow (𝟙 _) E F) (h : ∀ i, IsIso (m.part i)) :
    Arrow (𝟙 _) F E where
  part i := show block (E i) ⟶ (QC.pull (𝟙 X)).obj (block (F i)) from inv (m.part i)
  surj i := QC.Surjective.of_isIso (inv (m.part i))
  fixes i A x c := by
    have a := congrArg (·.app x (c,0)) (IsIso.hom_inv_id (m.part i))
    erw [QC.comp_app,m.fixes] at a
    exact a

lemma comp_inverse {F : I → QC X} (m : Arrow (𝟙 _) E F) (h : ∀ i, IsIso (m.part i)) :
    m.comp (m.inverse h) = refl E :=
  Arrow.ext (funext fun i => IsIso.inv_hom_id (m.part i))

lemma inverse_comp {F : I → QC X} (m : Arrow (𝟙 _) E F) (h : ∀ i, IsIso (m.part i)) :
    (m.inverse h).comp m = refl F :=
  Arrow.ext (funext fun i => IsIso.hom_inv_id (m.part i))

section
variable [Finite I]

lemma isIso {F : I → QC X} (m : Arrow (𝟙 _) E F) (h : ∀ i, IsIso (m.part i)) :
    IsIso (m.map w) :=
  ⟨(m.inverse h).map w,
   (m.map_comp w _).symm.trans
     ((congrArg (fun t : Arrow (𝟙 _) E E => t.map w) (m.comp_inverse h)).trans (map_refl w)),
   ((m.inverse h).map_comp w _).symm.trans
     ((congrArg (fun t : Arrow (𝟙 _) F F => t.map w) (m.inverse_comp h)).trans (map_refl w))⟩

lemma base_coeff (a) : ((base f F).coeff w).app x a = a :=
  coeff_refl (E := pulled f F) (x := x) w a

lemma base_ambient : (base f F).ambient w = ambBase w f F := by
  apply Space.hom_ext
  intro A p
  suffices (((base f F).ambient w).app p).pt = p.pt from
    congrArg (Grass.Point.mk (f.app p.base)) this
  apply QuotientPoint.ext
  rw [ambient_ker]
  ext a
  change ((base f F).coeff w).app _ a ∈ p.pt.kernel ↔ _
  rw [base_coeff]; rfl

lemma base_map : (base f F).map w = pullback w f F :=
  Space.hom_ext fun _ p => Subtype.ext (congrArg (·.app p.val) (base_ambient w))

lemma vertical_map : m.vertical.map w ≫ pullback w f F = m.map w := by
  rw [← base_map, ← map_comp]
  rfl

lemma isPullback (h : ∀ i, IsIso (m.part i)) :
    IsPullback (m.map w) (π w E) (π w F) f := by
  have := m.vertical.isIso w h
  have s : IsPullback (m.vertical.map w) (π w E) (π w (pulled f F)) (𝟙 _) :=
    .of_horiz_isIso ⟨rfl⟩
  rw [← vertical_map]
  exact s.paste_horiz (WP.isPullback w f F)
end

lemma vec_v (z : Vec E x) (i a) :
    (m.vec w z).v i a = z.coord w i ((m.part i).app x (0,a)) := rfl

lemma vec_comp (z : Vec E x) : (m.comp n).vec w z = n.vec w (m.vec w z) :=
  Vec.ext rfl (funext fun i => LinearMap.ext fun a =>
    m.coord w z i ((n.part i).app (f.app x) (0,a)))

lemma coord_inr (z : Vec E x) (i a) :
    z.coord w i (0,a) = z.v i a := by
  change z.u ^ w.b i * 0 + z.v i a = _
  rw [mul_zero,zero_add]

lemma vec_refl (z : Vec E x) : (refl E).vec w z = z :=
  Vec.ext rfl (funext fun i => LinearMap.ext fun a => coord_inr w z i a)

lemma linear_vec {a : ∀ i, (QC.pull f).obj (F i) ⟶ E i}
    (h : ∀ i, QC.Surjective (a i)) (z : Vec E x) (i b) :
    ((linear h).vec w z).v i b = z.v i ((a i).app x b) :=
  coord_inr w z i _

lemma base_vec (z : Vec (pulled f F) x) : (base f F).vec w z = vecBase f F x z :=
  Vec.ext rfl (funext fun i => LinearMap.ext fun a => coord_inr w z i a)

lemma vec_scale (z : Vec E x) (s) :
    m.vec w (z.scale w s) = (m.vec w z).scale w s :=
  Vec.ext rfl (funext fun i => LinearMap.ext fun a =>
    z.scale_coord w i s ((m.part i).app x (0,a)))

lemma map_vec {y : X B} (φ : A ⟶ B) (h : X.map φ x = y) (z : Vec E x) :
    (m.vec w z).map φ (by rw [← f.naturality,h]) = m.vec w (z.map φ h) := by
  refine (Vec.map_eq_iff ..).mpr ⟨rfl,fun i a => ?_⟩
  rw [vec_v, vec_v]
  have eq := (m.part i).naturality φ h (0,a)
  rw [← Vec.map_coord w φ h z i ((m.part i).app x (0,a)), ← eq]
  congr 2
  exact Prod.ext (map_zero φ.hom).symm rfl

def coneMap : cone E ⟶ cone F where
  app p := ⟨_,m.vec w p.2⟩
  naturality φ p :=
    Eq.symm ((cone_map_eq_iff ..).mpr
      ⟨(f.naturality φ p.1).symm,m.map_vec w φ rfl p.2⟩)

lemma coneMap_coneProj : m.coneMap w ≫ coneProj F = coneProj E ≫ f := rfl

lemma coneMap_comp : (m.comp n).coneMap w = m.coneMap w ≫ n.coneMap w :=
  Space.hom_ext fun _ p => congrArg (Sigma.mk _) (m.vec_comp w n p.2)

lemma coneMap_refl : (refl E).coneMap w = 𝟙 _ :=
  Space.hom_ext fun _ p => congrArg (Sigma.mk _) (vec_refl w p.2)

variable [Finite I]

def puncturedMap : (punctured w E).space ⟶ (punctured w F).space :=
  (punctured w E).restrict _ (m.coneMap w) (m.regular w)

lemma quotient_map :
    quotient w E ≫ m.map w = m.puncturedMap w ≫ quotient w F :=
  Space.hom_ext fun _ p => m.map_pt w p.property

private lemma incl_qsumHom {M N : I → QC X} (f : ∀ i, M i ⟶ N i) (t) (a) :
    (QC.qsumHom f).app x ((QC.incl M t).app x a) =
      (QC.incl N t).app x ((f t).app x a) := by
  classical
  rw [QC.incl_app,QC.incl_app]
  funext s
  rw [QC.qsumHom_app]
  by_cases h : s = t
  · subst s
    rw [Pi.single_eq_same,Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, QC.Hom.app_zero]

lemma coeff_part (t : w.Word) (a) :
    (m.coeff w).app x ((WP.part w F t).app (f.app x) a) =
      (WP.part w E t).app x ((QC.wordHom m.part t.val).app x a) :=
  incl_qsumHom (x := x) (fun s : w.Word => QC.wordHom m.part s.val) t a

lemma coeff_U (a) :
    (m.coeff w).app x ((U w F).app (f.app x) a) = (U w E).app x a :=
  m.coeff_part w w.empty a

lemma lineIso_boundary :
    ((boundary w F).pull (m.map w)).map (m.lineIso w).hom = boundary w E := by
  apply QC.Sec.ext
  intro A p
  exact (m.lineIso_q w p _).trans
    (congrArg ((q w E).app p) (m.coeff_U w (x := (π w E).app p) 1))

/-- Linear on a block. -/
def IsLinear (i : I) (a : (QC.pull f).obj (F i) ⟶ E i) : Prop :=
  ∀ {A} (x : X A) b, (m.part i).app x (0,b) = (0,a.app x b)

section
variable {a : ∀ i, (QC.pull f).obj (F i) ⟶ E i}

omit [Finite I] in
lemma isLinear_linear (h : ∀ i, QC.Surjective (a i)) (i) :
    (linear h).IsLinear i (a i) := fun _ _ => rfl

omit [Finite I] in
private lemma linear_word (h : ∀ i, m.IsLinear i (a i)) (l) (b) :
    (QC.wordHom m.part l).app x
        ((QC.wordHom (fun i => QC.inr (QC.unit Y) (F i)) l).app (f.app x) b) =
      (QC.wordHom (fun i => QC.inr (QC.unit X) (E i)) l).app x
        ((QC.wordHom a l).app x b) := by
  have e :
      (WordTensor.map (fun i => (m.part i).appL x) l).comp
        (WordTensor.map (fun i => (QC.inr (QC.unit Y) (F i)).appL (f.app x)) l) =
      (WordTensor.map (fun i => (QC.inr (QC.unit X) (E i)).appL x) l).comp
        (WordTensor.map (fun i => (a i).appL x) l) := by
    erw [← WordTensor.map_comp,← WordTensor.map_comp]
    exact congrArg (fun p => WordTensor.map p l)
      (funext fun i => LinearMap.ext fun b => h i x b)
  exact LinearMap.congr_fun e b

lemma coeff_mono (h : ∀ i, m.IsLinear i (a i)) (i b) :
    (m.coeff w).app x ((mono w i).app (f.app x) b) =
      (mono w i).app x ((QC.wordHom a (w.power i).val).app x b) := by
  rw [mono,mono,QC.comp_app,QC.comp_app,coeff_part]
  exact congrArg ((WP.part w E _).app x) (m.linear_word h _ b)

lemma lineIso_edge (h : ∀ i, m.IsLinear i (a i)) (p : space w E A) (i b) :
    (m.lineIso w).hom.app p ((edge w F i).app ((m.map w).app p) b) =
      (edge w E i).app p ((QC.wordHom a (w.power i).val).app ((π w E).app p) b) :=
  (m.lineIso_q w p _).trans (congrArg ((q w E).app p)
    (m.coeff_mono w h (x := (π w E).app p) i b))

end
end OAI.NumberTheory.Langlands.AG.WP.Arrow
