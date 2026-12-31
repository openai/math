module

public import OAI.NumberTheory.Langlands.AG.WP.Vec
public import OAI.NumberTheory.Langlands.AG.Grass.Lift

/-! # Affine block maps -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG

namespace Grass
open QC
variable {k : Type} [CommRing k] {X Y Z : Space k}
  {E : QC X} {F : QC Y} {G : QC Z}
  {A : CommAlgCat.{0} k}
  (r : ℕ) (f : X ⟶ Y) (g : Y ⟶ Z)
  {m : (pull f).obj F ⟶ E} {n : (pull g).obj G ⟶ F}
  (hm : Surjective m) (hn : Surjective n)

/-- Precomposition, with change of base. -/
def over (hm : Surjective m) : Grass E r ⟶ Grass F r :=
  lift (π E r ≫ f) _ (hasRank_Q _ _)
    ((QC.pull (π E r)).map m ≫ q E r)
    ((hm.pull _).comp (surjective_q E r))

lemma over_ker (p : Grass E r A) :
    ((over r f hm).app p).pt.kernel = p.pt.kernel.comap (m.appL p.base) := by
  ext a
  change (q _ _).app p (m.app p.base a) = 0 ↔ _ ∈ p.pt.kernel
  rw [← ker_q]; rfl

lemma over_comp {l : (pull (f ≫ g)).obj G ⟶ E} (hl : Surjective l)
    (h : l = (pull f).map n ≫ m) :
    over r (f ≫ g) hl = over r f hm ≫ over r g hn := by
  apply Space.hom_ext
  intro A p
  suffices ((over r (f ≫ g) hl).app p).pt =
      ((over r g hn).app ((over r f hm).app p)).pt from
    congrArg (Point.mk (g.app (f.app p.base))) this
  apply QuotientPoint.ext
  rw [over_ker,over_ker,over_ker]
  subst l
  rfl

lemma over_id {l : (pull (𝟙 X)).obj E ⟶ E} (hl : Surjective l)
    (h : l = 𝟙 E) :
    over r (𝟙 X) hl = 𝟙 _ := by
  subst l
  exact lift_pull (𝟙 (Grass E r))

end Grass
namespace QC

variable {k : Type} [CommRing k] {X : Space k} {I : Type}
  {E F : I → QC X}

lemma Surjective.qsumHom [Finite I] {g : ∀ i, E i ⟶ F i} (h : ∀ i, Surjective (g i)) :
    Surjective (qsumHom g) := by
  intro A x y
  choose v hv using fun i => h i x (y i)
  exact ⟨v, funext hv⟩

lemma Surjective.wordHom {g : ∀ i, E i ⟶ F i} (h : ∀ i, Surjective (g i)) (l) :
    Surjective (wordHom g l) := by
  intro A x
  induction l with
  | nil => exact Function.surjective_id
  | cons i l ih =>
    intro t
    induction t using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ =>
      obtain ⟨a,rfl⟩ := h₁
      obtain ⟨b,rfl⟩ := h₂
      exact ⟨a+b, Hom.app_add ..⟩
    | tmul a b =>
      obtain ⟨a,rfl⟩ := h i x a
      obtain ⟨b,rfl⟩ := ih b
      exact ⟨TensorProduct.tmul _ a b,rfl⟩

end QC
namespace WP

variable {k : Type} [CommRing k] {X Y Z : Space k} {I : Type}
  {E : I → QC X} {F : I → QC Y} {G : I → QC Z}
  {f : X ⟶ Y} {g : Y ⟶ Z} {A : CommAlgCat.{0} k}

/-- Fiberwise closed embedding with possible translations. -/
@[ext] structure Arrow (f : X ⟶ Y) (E : I → QC X) (F : I → QC Y) where
  part (i : I) : (QC.pull f).obj (block (F i)) ⟶ block (E i)
  surj (i : I) : QC.Surjective (part i)
  fixes (i : I) {A : CommAlgCat.{0} k} (x : X A) (a : A) :
    (part i).app x (a,0) = (a,0)

namespace Arrow

variable (w : Weights I) (m : Arrow f E F) (n : Arrow g F G)

def refl (E : I → QC X) : Arrow (𝟙 _) E E :=
  ⟨fun i => 𝟙 (block (E i)),
    fun _ _ _ => Function.surjective_id, fun _ _ _ _ => rfl⟩

def comp : Arrow (f ≫ g) E G where
  part i := (QC.pull f).map (n.part i) ≫ m.part i
  surj i := ((n.surj i).pull f).comp (m.surj i)
  fixes i _ x a := (congrArg _ (n.fixes i (f.app x) a)).trans (m.fixes ..)

variable {x : X A}

/-- On cones. -/
def vec (z : Vec E x) : Vec F (f.app x) where
  u := z.u
  v i := (z.coord w i).comp (((m.part i).appL x).comp (LinearMap.inr A A _))

lemma coord (z : Vec E x) (i a) :
    z.coord w i ((m.part i).app x a) = (m.vec w z).coord w i a := by
  rcases a with ⟨a,b⟩
  rw [Vec.coord_pair,show (a,b) = (a,0)+(0,b) by simp]
  erw [(m.part i).app_add x (a,0) (0,b),map_add,m.fixes,Vec.coord_pair,map_zero,add_zero]
  rfl

variable [Finite I]

def coeff : (QC.pull f).obj (forms w F) ⟶ forms w E :=
  QC.qsumHom (fun t : w.Word => QC.wordHom m.part t.val)

lemma coeff_surj : QC.Surjective (m.coeff w) :=
  QC.Surjective.qsumHom fun _ => QC.Surjective.wordHom m.surj _

lemma eval (z : Vec E x) (a) :
    z.eval w ((m.coeff w).app x a) = (m.vec w z).eval w a := by
  erw [Vec.eval_apply,Vec.eval_apply]
  refine Finset.sum_congr rfl fun t _ => congrArg₂ (· * ·) rfl ?_
  exact WordTensor.eval_map (fun i => (m.part i).appL x)
    ((m.vec w z).coord w) (z.coord w) (m.coord w z) _ _

lemma regular {z : Vec E x} (hz : z.Regular w) : (m.vec w z).Regular w := by
  intro b
  obtain ⟨a,h⟩ := hz b
  obtain ⟨a,rfl⟩ := m.coeff_surj w x a
  exact ⟨a, (m.eval ..).symm.trans h⟩

def ambient : Ambient w E ⟶ Ambient w F :=
  Grass.over 1 f (m.coeff_surj w)

lemma ambient_ker (p : Ambient w E A) :
    ((m.ambient w).app p).pt.kernel =
      p.pt.kernel.comap ((m.coeff w).appL p.base) :=
  Grass.over_ker 1 f (m.coeff_surj w) p

lemma rep {p : Ambient w E A} {z} (hz : Rep w p z) :
    Rep w ((m.ambient w).app p) (m.vec w z) := by
  refine ⟨m.regular w hz.1, ?_⟩
  ext a
  rw [ambient_ker,← hz.2]
  change (m.vec w z).eval w a = 0 ↔ z.eval w ((m.coeff w).app _ a) = 0
  erw [m.eval]

lemma hasRep {p : Ambient w E A} (h : HasRep w p) :
    HasRep w ((m.ambient w).app p) := by
  obtain ⟨B,φ,hi,z,hz⟩ := h
  refine ⟨B,φ,hi,?_⟩
  rw [← Space.Hom.naturality]
  exact ⟨_,m.rep w hz⟩

def map : space w E ⟶ space w F :=
  (locus w E).restrict _ (m.ambient w) fun hp B _ φ => by
    rw [← Space.Hom.naturality]; exact m.hasRep w (hp B φ)

@[reassoc (attr := simp)]
lemma map_π : m.map w ≫ π w F = π w E ≫ f := rfl

lemma map_pt {z : Vec E x} (hz : z.Regular w) :
    (m.map w).app (z.pt hz) = (m.vec w z).pt (m.regular w hz) :=
  (Vec.pt_of_rep ((m.map w).app (z.pt hz)) (m.vec w z) (m.rep w (p := (z.pt hz).val) (z := z) ⟨hz,rfl⟩)).symm

lemma qsurj : QC.Surjective (q w E) :=
  fun _ p => Grass.surjective_q_app p.val

lemma qker (p : space w E A) : ((q w E).appL p).ker = p.val.pt.kernel :=
  Grass.ker_q p.val

def source : QC (space w E) :=
  (QC.pull (m.map w)).obj ((QC.pull (π w F)).obj (forms w F))

def left : m.source w ⟶ ((line w F).pull (m.map w)).sheaf :=
  (QC.pull (m.map w)).map (q w F)

def right : m.source w ⟶ (line w E).sheaf :=
  (QC.pull (π w E)).map (m.coeff w) ≫ q w E

lemma left_surj : QC.Surjective (m.left w) := (qsurj w).pull _
lemma right_surj : QC.Surjective (m.right w) :=
  ((m.coeff_surj w).pull _).comp (qsurj w)

lemma same_ker (p : space w E A) :
    ((m.left w).appL p).ker = ((m.right w).appL p).ker :=
  qker w ((m.map w).app p)

def lineIso : ((line w F).pull (m.map w)).sheaf ≅ (line w E).sheaf :=
  (m.left_surj w).compare (m.right_surj w) (fun _ => m.same_ker w)

lemma left_lineIso : m.left w ≫ (m.lineIso w).hom = m.right w :=
  QC.Surjective.comp_compare_hom ..

lemma lineIso_q (p : space w E A) (a) :
    (m.lineIso w).hom.app p ((q w F).app ((m.map w).app p) a) =
      (q w E).app p ((m.coeff w).app ((π w E).app p) a) :=
  congrArg (·.app p a) (m.left_lineIso w)

lemma coeff_comp (a) :
    ((m.comp n).coeff w).app x a =
      (m.coeff w).app x ((n.coeff w).app (f.app x) a) := by
  funext t
  exact LinearMap.congr_fun
    (WordTensor.map_comp (fun i => (m.part i).appL x)
      (fun i => (n.part i).appL (f.app x)) t.val) (a t)

lemma coeff_refl (a) :
    ((refl E).coeff w).app x a = a :=
  funext fun t => LinearMap.congr_fun
    (WordTensor.map_id (fun i => ((refl E).part i).appL x) (fun _ _ => rfl) t.val) (a t)

lemma ambient_comp : (m.comp n).ambient w = m.ambient w ≫ n.ambient w :=
  Grass.over_comp 1 f g (m.coeff_surj w) (n.coeff_surj w)
    ((m.comp n).coeff_surj w) (by ext; exact m.coeff_comp w n _)

lemma ambient_refl : (refl E).ambient w = 𝟙 _ :=
  Grass.over_id 1 ((refl E).coeff_surj w) (by ext; exact coeff_refl w _)

lemma map_comp : (m.comp n).map w = m.map w ≫ n.map w :=
  Space.hom_ext fun _ p => Subtype.ext (congrArg (·.app p.val) (m.ambient_comp w n))

lemma map_refl : (refl E).map w = 𝟙 _ :=
  Space.hom_ext fun _ p => Subtype.ext (congrArg (·.app p.val) (ambient_refl w))

end Arrow
end WP
end OAI.NumberTheory.Langlands.AG
