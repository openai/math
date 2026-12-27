module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.BanTower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ComplexCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Growth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.GermCenter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.API


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set

open _root_.CategoryTheory CategoryTheory P3 Vol Ban Depth
open scoped ComplexConjugate

variable {P : Probe} [P.Saturated]

structure Mirror (X : Ban ℂ P) where
  map : X.real ⟶ X.real
  twice : map ≫ map = 𝟙 _
  skew (z : ℂ) : (X.action z).real ≫ map = map ≫ (X.action (conj z)).real
  cost : ocost map 0 = 0

namespace Mirror

variable {X Y Z : Ban ℂ P}

def iso (x : Mirror X) : X.real ≅ X.real :=
  ⟨x.map,x.map,x.twice,x.twice⟩

/-- Two arrows intertwine with reflection. -/
def Links (x : Mirror X) (y : Mirror Y) (f f' : X ⟶ Y) : Prop :=
  f.real ≫ y.map = x.map ≫ f'.real

variable {x : Mirror X} {y : Mirror Y} {z : Mirror Z}
  {f f' : X ⟶ Y} {g g' : Y ⟶ Z}

lemma Links.comp (h : Links x y f f') (k : Links y z g g') :
    Links x z (f ≫ g) (f' ≫ g') := by
  simp only [Links,comp_real]
  rw [Category.assoc,k,←Category.assoc,h,Category.assoc]

lemma Links.csmul (h : Links x y f f') (a : ℂ) :
    Links x y (a • f) (conj a • f') := by
  simp only [Links,real_csmul]
  rw [Category.assoc,y.skew,←Category.assoc,h,Category.assoc]

lemma Links.rsmul (h : Links x y f f') (a : ℝ) :
    Links x y (a • f) (a • f') := by
  simpa using h.csmul a

lemma Links.sum {I : Type*} {F F' : I → (X ⟶ Y)}
    (h : ∀ i, Links x y (F i) (F' i)) (hf : HasSum F f) (hf' : HasSum F' f') :
    Links x y f f' := by
  have one := (hf.map (forgetReal ℂ P).mapAddHom continuous_real).post y.map
  have two := (hf'.map (forgetReal ℂ P).mapAddHom continuous_real).pre x.map
  exact one.unique (two.congr_fun h)

open Det in
lemma Links.det {f f' : X ⟶ X} (h : Links x x f f') (hf : Pivot f) :
    D f = D f' := by
  rw [← D_real, ← D_real f']
  have p : Pivot f.real := by
    simpa [Pivot,Nuclear,← id_real,← sub_real] using hf
  rw [← D_conjugate p x.iso]
  change D (x.iso.inv ≫ f.real ≫ x.map) = _
  rw [h]
  exact congrArg D (Iso.inv_hom_id_assoc x.iso _)


section Complex

variable (A : Ban ℝ P)

def flip : A.complex.real ⟶ A.complex.real :=
  A.re ≫ A.ofRe - A.im ≫ A.ofIm

omit [P.Saturated] in
@[reassoc (attr := simp)]
lemma flip_re : flip A ≫ A.re = A.re := by simp [flip]

omit [P.Saturated] in
@[reassoc (attr := simp)]
lemma flip_im : flip A ≫ A.im = -A.im := by simp [flip]

omit [P.Saturated] in
lemma flip_skew (z : ℂ) :
    (A.complex.action z).real ≫ flip A =
    flip A ≫ (A.complex.action (conj z)).real := by
  apply complex_ext <;> simp [complex_action_re,complex_action_im] <;> abel

def cx : Mirror A.complex where
  map := flip A
  twice := by apply complex_ext <;> simp
  skew := flip_skew A
  cost := by
    rw [ocost_eq_zero_iff_forall,Real.exp_zero]
    intro U v hv
    apply (complex_ball A _).mpr
    intro z hz
    have he :
        (flip A ≫ ((A.complex.action z).real ≫ A.re)).hom v =
        ((A.complex.action (conj z)).real ≫ A.re).hom v := by
      rw [← Category.assoc, ← starRingEnd_self_apply z,
        ← flip_skew, Category.assoc, flip_re]
      simp
    rw [show (A.complex.scalar z ((flip A).hom v)).1 = _ from he]
    exact (complex_ball A _).mp hv _ (by simp [hz])

lemma cx_links {A B : Ban ℝ P} (g : A ⟶ B) :
    Links (cx A) (cx B) g.complex g.complex := by
  change g.complex.real ≫ flip B = flip A ≫ g.complex.real
  apply complex_ext <;> simp

end Complex

section Product

variable {I : Type} {A : I → Ban ℂ P} (u : ∀ i, Mirror (A i))

omit [P.Saturated] in
lemma pi_ext {D : Ban ℝ P} {a b : D ⟶ (bpi A).real}
    (h : ∀ i, a ≫ (bπ A i).real = b ≫ (bπ A i).real) : a = b :=
  Ban.bpi_ext (X:=fun i => (A i).real) (f:=a) (g:=b) h

def piMap : (bpi A).real ⟶ (bpi A).real :=
  bmapPi (fun i => (u i).map) (canMapPi_of_ocost_zero (fun i => (u i).cost))

@[reassoc]
lemma piMap_bπ (i : I) : piMap u ≫ (bπ A i).real = (bπ A i).real ≫ (u i).map := rfl

def product : Mirror (bpi A) where
  map := piMap u
  twice := by
    refine pi_ext (fun i => ?_)
    rw [Category.assoc,piMap_bπ,piMap_bπ_assoc,twice,Category.comp_id,Category.id_comp]
  skew z := by
    refine pi_ext (fun i => ?_)
    rw [Category.assoc,piMap_bπ,action_real_naturality_assoc,skew,
      Category.assoc,action_real_naturality,piMap_bπ_assoc]
  cost := (ocost_bmapPi_eq_zero _).mpr (fun i => (u i).cost)

lemma product_links (i : I) :
    Links (product u) (u i) (bπ A i) (bπ A i) := rfl

end Product

section Tower

variable {A B : DSeq (Ban ℂ P)}
  (u : ∀ i, Mirror (A.obj i)) (v : ∀ j, Mirror (B.obj j))

abbrev tower : Mirror A.tower := product u

lemma proj_links (p) (i : A.ι) :
    Links (tower u) (u i) (A.rProj p i) (A.rProj p i) :=
  (product_links u i).rsmul _

omit [P.Saturated] in
lemma real_ext (p) {D : Ban ℝ P} {a b : D ⟶ A.tower.real}
    (h : ∀ i, a ≫ (A.rProj p i).real = b ≫ (A.rProj p i).real) : a = b := by
  refine pi_ext (A:=A.obj) (a:=a) (b:=b) (fun i => ?_)
  refine smul_right_injective _ (Real.exp_pos (p i)).ne' ?_
  simpa only [DSeq.rProj,smul_real,Linear.comp_smul] using! h i

lemma emit_links {F G : Mat A B} {p q} {f g}
    (hf : Emits F p q f) (hg : Emits G p q g)
    (h : ∀ j i, Links (u i) (v j) (F j i) (G j i)) :
    Links (tower u) (tower v) f g := by
  refine real_ext q (fun j => ?_)
  rw [Category.assoc,← proj_links v q j,←Category.assoc,←comp_real,
      Category.assoc,←comp_real]
  exact Links.sum (fun i => (proj_links u p i).comp (h j i)) (hf j) (hg j)

end Tower

section Entire

variable {A B : EntCat (Ban ℂ P)}
  (u : ∀ i, Mirror (A.seq.base.obj i)) (v : ∀ j, Mirror (B.seq.base.obj j))

/-- Intertwining at the formal depth level. -/
def Linked (F G : A ⟶ B) : Prop :=
  ∀ n j i, Links (u i) (v j) (F.mat.coeff n j i) (G.mat.coeff n j i)

abbrev front (A : EntCat (Ban ℂ P))
    (u : ∀ i, Mirror (A.seq.base.obj i)) := tower (A:=A.seq.base) u

/-- Reflection intertwines realizations evaluated at conjugate points. -/
lemma realized
    {F G : A ⟶ B} (h : Linked u v F G)
    {s t : Speed} {f g : stage A ⟶ stage B}
    (hf : Acts F s t f) (hg : Acts G s t g)
    (w : ℂ) :
    Links (front A u) (front B v)
      ((Entire.eval w).map f) ((Entire.eval (conj w)).map g) := by
  refine Links.sum ?_ (f.isEntire.hasSum_eval w) (g.isEntire.hasSum_eval (conj w))
  intro n
  rw [← map_pow]
  exact (emit_links u v (hf.emits.coeff n) (hg.emits.coeff n) (h n)).csmul _

abbrev cxSeq (A : EntCat (Ban ℝ P)) (i) :
    Mirror (((EntCat.complexify P).obj A).seq.base.obj i) :=
  cx (A.seq.base.obj i)

lemma complexify {A B : EntCat (Ban ℝ P)} (F : A ⟶ B) :
    Linked (cxSeq A) (cxSeq B)
      ((EntCat.complexify P).map F)
      ((EntCat.complexify P).map F) :=
  fun n j i => cx_links (F.mat.coeff n j i)

end Entire
end Mirror
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
