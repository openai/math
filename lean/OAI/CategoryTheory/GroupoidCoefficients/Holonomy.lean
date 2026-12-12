import OAI.CategoryTheory.GroupoidCoefficients.LabelledWords
import OAI.CategoryTheory.GroupoidCoefficients.PathSubstitution
import OAI.RepresentationTheory.JetSplitting

/-!
Splittings of products of groups and extension of assigned edge values to holonomy along paths.
-/

/-! Split groups over G. -/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  BigradedDG
open _root_.CategoryTheory DG
open OAI.Geometry.Skein.EnhancedSewing

variable {P N P' N' : Type} [Group P] [Group N] [Group P'] [Group N']
variable {S : DilationGroup P} {R : DilationGroup N} {S' : DilationGroup P'} {R' : DilationGroup N'}
variable {h h' : PhaseMode} {I J : Type}

abbrev GroupSplitting (h : PhaseMode) (S : DilationGroup P) (R : DilationGroup N) :=
  SemidirectProduct S R (wordCoordinates h)

open OAI.RepresentationTheory.Algebraic.GL2
variable {O O' : CoordinateRing G}

structure GroupMap (B : SemidirectProduct S R O) (B' : SemidirectProduct S' R' O') where
  p : P →* P'
  n : N →* N'
  arrow : S.DilationMap S' p
  inc (y) : p (B.inc y) = B'.inc (n y)
  con (g) : p (B.con g) = B'.con g

namespace GroupMap

variable {B : SemidirectProduct S R O} {B' : SemidirectProduct S' R' O'}

def map (r : GroupMap B B') : B.Map B' :=
  ⟨r.p, r.n, .id _, r.arrow, r.inc, r.con⟩

def id (B : SemidirectProduct S R O) : GroupMap B B :=
  ⟨.id _, .id _, .id S, fun _ => rfl, fun _ => rfl⟩

def scaling (B : SemidirectProduct S R O) (z : ℂ) : GroupMap B B :=
  ⟨S.dilate z, R.dilate z, (SemidirectProduct.Map.dilate B z).arrow,
    (SemidirectProduct.Map.dilate B z).inc, (SemidirectProduct.Map.dilate B z).con⟩

end GroupMap

/-- Reductive model. -/
def frame (h : PhaseMode) : DilationGroup G :=
  DilationGroup.constantDilation (O := wordCoordinates h) (regularCoord _)

def frameGroupSplitting (h : PhaseMode) : GroupSplitting h (frame h) DilationGroup.unit :=
  SemidirectProduct.constantSplit (reductive _)

def GroupMap.base (B : GroupSplitting h S R) : GroupMap B (frameGroupSplitting h) :=
  ⟨B.base, 1, ⟨B.reg_base, B.base_dilate⟩, B.base_inc, B.base_con⟩

def GroupMap.into (B : GroupSplitting h S R) : GroupMap (frameGroupSplitting h) B :=
  ⟨B.con, 1, ⟨B.reg_con, fun t g => (B.dilate_con t g).symm⟩,
    fun _ => (map_one B.con).trans (map_one B.inc).symm, fun _ => rfl⟩

def GroupMap.erase (h : PhaseMode) :
    GroupMap (frameGroupSplitting .bare) (frameGroupSplitting h) where
  p := .id G
  n := .id _
  arrow := ⟨fun _ hf => mem_coord.mpr ⟨(mem_coord.mp hf).1, by simp⟩, fun _ _ => rfl⟩
  inc _ := rfl
  con _ := rfl

/-- Jet model. -/
def jetGroupSplitting : GroupSplitting .lifted GL2Jet.dilationGroup GL2Jet.basedJets :=
  have e : wordCoordinates .lifted = coord True := congrArg coord (eq_true rfl)
  { GL2Jet.split with
    reductive := reductive _
    reg_con := by rw [e]; exact GL2Jet.split.reg_con
    reg_base := by rw [e]; exact GL2Jet.split.reg_base }

def GroupMap.fromJet : GroupMap jetGroupSplitting GL2Jet.split :=
  ⟨.id _, .id _, .id _, fun _ => rfl, fun _ => rfl⟩

def GroupMap.toJet : GroupMap GL2Jet.split jetGroupSplitting :=
  ⟨.id _, .id _, .id _, fun _ => rfl, fun _ => rfl⟩

/-- Power gauge split. -/
abbrev GroupSplitting.productGroup (B : GroupSplitting h S R) (I : Type) :
    SemidirectProduct (productGroup S I) (productGroup R I) (LabelledWord.gaugeGroup h I) :=
  SemidirectProduct.pi (fun _ => B)

variable {B : GroupSplitting h S R} {B' : GroupSplitting h' S' R'}

/-- Change of gauge group and vertices. -/
def GroupMap.mapProduct (r : GroupMap B B') (f : J → I) :
    (B.productGroup I).Map (B'.productGroup J) :=
  SemidirectProduct.Map.pi fun j => r.map.comp (SemidirectProduct.Map.eval _ (f j))

end

end OAI.CategoryTheory.GroupoidCoefficients

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open scoped Classical TensorProduct
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  OAI.RepresentationTheory.Algebraic.GL2 BigradedDG _root_.CategoryTheory DG
  OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.ExoticSphere.AnnularWords

structure Holonomy (A : Type) [Groupoid.{0} A] where
  transport {x y : A} : (x ⟶ y) → G
  id (x) : transport (𝟙 x) = 1
  comp {x y z : A} (f : x ⟶ y) (g : y ⟶ z) : transport (f ≫ g) = transport g * transport f

variable {A B C : Type} [Groupoid.{0} A] [Groupoid.{0} B] [Groupoid.{0} C] {h : PhaseMode}

namespace Holonomy

def pull (l : Holonomy B) (F : A ⥤ B) : Holonomy A :=
  ⟨fun f => l.transport (F.map f),
      fun x => by rw [F.map_id, l.id], fun f g => by rw [F.map_comp, l.comp]⟩

def gauge (l : Holonomy A) (g : A → G) : Holonomy A :=
  ⟨fun {x y} f => g y * l.transport f * (g x)⁻¹,
   fun x => by simp [l.id], fun f p => by simp [l.comp, mul_assoc]⟩

def null (A : Type) [Groupoid.{0} A] : Holonomy A :=
  ⟨fun _ => 1, fun _ => rfl, fun _ _ => (one_mul _).symm⟩

def projectively (l l' : Holonomy A) : Prop :=
  ∀ {x y : A} (p : x ⟶ y), ∃ z : ℂ, (l.transport p).val = z • (l'.transport p).val

def regular (A : Type) [Groupoid.{0} A] : CoordinateRing (Holonomy A) :=
  Algebra.adjoin ℂ {f | ∃ (x y : A) (p : x ⟶ y)
    (i j : BasisIndex), f = fun ρ => (ρ.transport p).val i j}

structure RegularEquivariant (x y : LabelledWord h A) (f : Holonomy A → RepHom x.w y.w) : Prop where
  reg : ∀ i j, (fun ρ => f ρ i j) ∈ Holonomy.regular A
  natural (ρ) (g) : f (ρ.gauge g) * x.gaugeMatrix g = y.gaugeMatrix g * f ρ
  projectiveInvariance : h = .lifted → ∀ ρ σ, projectively ρ σ → f ρ = f σ

theorem ext (l r : Holonomy A) (e : ∀ {x y : A} (f : x ⟶ y), l.transport f = r.transport f) :
    l = r := by
  cases l
  cases r
  congr
  funext x y f
  exact e f

theorem transport_inv (l : Holonomy A) {x y : A} (f : x ⟶ y) :
    l.transport (inv f) = (l.transport f)⁻¹ := by
  apply mul_right_cancel (b := l.transport f)
  rw [← l.comp, IsIso.hom_inv_id, l.id, inv_mul_cancel]

theorem pull_comp (l : Holonomy C) (F : A ⥤ B) (K : B ⥤ C) :
    l.pull (F ⋙ K) = (l.pull K).pull F := rfl

theorem pull_reg (F : A ⥤ B) :
    IsRegular (Holonomy.regular B) (Holonomy.regular A) (fun l => l.pull F) := by
  apply IsRegular.adjoin
  rintro _ ⟨_, _, p, i, j, rfl⟩
  exact Algebra.subset_adjoin ⟨_, _, F.map p, i, j, rfl⟩

theorem projectively.pull {l r : Holonomy B} (e : l.projectively r) (F : A ⥤ B) :
    (l.pull F).projectively (r.pull F) :=
  fun f => e (F.map f)

theorem RegularEquivariant.pull {x y : LabelledWord h A} {f : Holonomy A → RepHom x.w y.w}
    (hf : RegularEquivariant x y f)
    (F : A ⥤ B) :
    RegularEquivariant (x.push F.obj) (y.push F.obj) (fun l => f (l.pull F)) where
  reg i j := pull_reg F (hf.reg i j)
  natural l g := hf.natural (l.pull F) (g ∘ F.obj)
  projectiveInvariance h _ _ e := hf.projectiveInvariance h _ _ (e.pull F)

end Holonomy

namespace Holonomy

theorem reg_transport {x y : A} (f : x ⟶ y) :
    IsRegular (Holonomy.regular A) O (fun l => l.transport f) := by
  apply IsRegular.adjoin
  rintro _ (⟨⟨i,j⟩,rfl⟩|⟨⟨i,j⟩,rfl⟩)
  · exact Algebra.subset_adjoin ⟨_, _, f, i, j, rfl⟩
  · exact Algebra.subset_adjoin ⟨_, _, inv f, i, j, funext (fun l => by rw [l.transport_inv]; rfl)⟩

end Holonomy

namespace PresentedGroupoid

def extendHolonomy (X : PresentedGroupoid) (x : X.E → G) : Holonomy X.V :=
  ⟨X.pathProduct x, X.pathProduct_id x, X.pathProduct_comp x⟩

def edgeValues (X : PresentedGroupoid) (l : Holonomy X.V) : X.E → G :=
  fun e => l.transport (X.edge e)

theorem edgeValues_extendHolonomy (X : PresentedGroupoid) (x : X.E → G) :
    X.edgeValues (X.extendHolonomy x) = x :=
  funext (X.pathProduct_edge x)

theorem pathProduct_edgeValues (X : PresentedGroupoid) (l : Holonomy X.V) {u v : X.V} (f : u ⟶ v) :
    X.pathProduct (X.edgeValues l) f = l.transport f := by
  induction f using X.induction with
  | id => rw [X.pathProduct_id,l.id]
  | edge => rw [X.pathProduct_edge]; rfl
  | comp => rw [X.pathProduct_comp,l.comp]; congr 1
  | inv => rw [X.pathProduct_inv,l.transport_inv]; congr 1

theorem extendHolonomy_edgeValues (X : PresentedGroupoid) (l : Holonomy X.V) :
    X.extendHolonomy (X.edgeValues l) = l :=
  Holonomy.ext _ _ (X.pathProduct_edgeValues l)

abbrev frameSpace (X : PresentedGroupoid) (h : PhaseMode) := X.holonomySpace (frame h)

theorem edgeValues_pull (h : PhaseMode) {X Y : PresentedGroupoid} (l : Holonomy Y.V)
    (F : X.V ⥤ Y.V) :
    X.edgeValues (l.pull F) = pullback (frame h) F (Y.edgeValues l) :=
  funext fun e => (Y.pathProduct_edgeValues l (F.map (X.edge e))).symm

theorem extendHolonomy_act (X : PresentedGroupoid) (h : PhaseMode) (g : X.V → G) (x : X.E → G) :
    X.extendHolonomy ((X.frameSpace h).act g x) = (X.extendHolonomy x).gauge g :=
  Holonomy.ext _ _ (X.pathProduct_act _ _ _)

theorem edgeValues_reg (X : PresentedGroupoid) (h : PhaseMode) :
    IsRegular (Holonomy.regular X.V) (X.frameSpace h).O X.edgeValues :=
  IsRegular.pi fun e _ hf => Holonomy.reg_transport (X.edge e) (mem_coord.mp hf).1

theorem extendHolonomy_reg (X : PresentedGroupoid) :
    IsRegular (CoordinateRing.pi (fun _ : X.E => O)) (Holonomy.regular X.V) X.extendHolonomy := by
  apply IsRegular.adjoin
  rintro _ ⟨_, _, f, i, j, rfl⟩
  exact (X.reg_pathProduct (.constantDilation (O := O) regular) f)
    (Algebra.subset_adjoin (.inl ⟨(i, j), rfl⟩))

private theorem smul_inv (a b : G) {z : ℂ} (e : a.val = z • b.val) :
    (a⁻¹).val = z⁻¹ • (b⁻¹).val := by
  have hn : z ≠ 0 := by
    intro hn
    simp [hn] at e
  calc
    _ = (a⁻¹).val * (a.val * (z⁻¹ • (b⁻¹).val)) := by
      rw [mul_smul_comm]
      rw [e]
      rw [smul_mul_assoc, Units.mul_inv, inv_smul_smul₀ hn, mul_one]
    _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]

theorem projectively_extendHolonomy (X : PresentedGroupoid) (x y : X.E → G)
    (he : ∀ i, ∃ z : ℂ, (x i).val = z • (y i).val) :
    (X.extendHolonomy x).projectively (X.extendHolonomy y) := by
  intro _ _ f
  change ∃ z : ℂ, (X.pathProduct x f).val = z • (X.pathProduct y f).val
  induction f using X.induction with
  | id => exact ⟨1, by simp⟩
  | edge => rw [X.pathProduct_edge,X.pathProduct_edge]; exact he _
  | comp f g ih ih' =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨w, hw⟩ := ih'
    refine ⟨w*z, ?_⟩
    rw [X.pathProduct_comp, X.pathProduct_comp, Units.val_mul, Units.val_mul, hz, hw,
      smul_mul_assoc, mul_smul_comm, mul_smul]
  | inv f ih =>
    obtain ⟨z, hz⟩ := ih
    rw [X.pathProduct_inv, X.pathProduct_inv]
    exact ⟨z⁻¹, smul_inv _ _ hz⟩

theorem edgeValues_projective (X : PresentedGroupoid) {f : (X.E → G) → ℂ}
    (hf : f ∈ (X.frameSpace h).O)
    (hh : h = .lifted) (l r : Holonomy X.V) (hl : l.projectively r) :
    f (X.edgeValues l) = f (X.edgeValues r) := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨⟨i, g⟩, rfl⟩ := hf
    obtain ⟨z, hz⟩ := hl (X.edge i)
    exact (poly_coord_smul.mp (IsPolynomial.scalar.mpr g.property)).2 hh _ _ z hz
  | algebraMap => rfl
  | add _ _ _ _ h k => exact congrArg₂ (· + ·) h k
  | mul _ _ _ _ h k => exact congrArg₂ (· * ·) h k

private theorem projective_pi {I : Type} (h : PhaseMode) (f : (I → G) → ℂ)
    (hf : IsPolynomial (CoordinateRing.pi (fun _ : I => O)) f)
    (hp : h = .lifted → ∀ (x y : I → G),
      (∀ i, ∃ z : ℂ, (x i).val = z • (y i).val) → f x = f y) :
    IsPolynomial (CoordinateRing.pi (fun _ : I => wordCoordinates h)) f := by
  obtain ⟨s, hs⟩ := hf.pi_finite
  induction s using Finset.induction_on generalizing f with
  | empty => exact (IsPolynomial.const (f 1)).congr fun x => hs _ _ (by simp)
  | @insert i s _ ih =>
    let C := CoordinateRing.pi (fun _ : I => O)
    have h₀ : IsPolynomial (O.prod C) (fun p => f (update p.2 i p.1)) := by
      refine hf.comp (IsRegular.pi fun j => ?_)
      by_cases e : j = i
      · simpa [e] using (IsRegular.fst (O := O) (P := C))
      · simpa [e] using (IsRegular.eval _ j).comp (IsRegular.snd (O := O) (P := C))
    have h₁ : IsPolynomial (wordCoordinates h) (fun g x => f (update x i g)) := by
      refine poly_coord_smul.mpr ⟨h₀.curry, fun hh a b z hz => funext (fun x =>
        hp hh _ _ (fun j => ?_))⟩
      by_cases e : j = i
      · exact ⟨z, by simpa [e] using hz⟩
      · exact ⟨1, by simp [e]⟩
    have h₂ (g : G) :
        IsPolynomial (CoordinateRing.pi (fun _ : I => wordCoordinates h))
          (fun x => f (update x i g)) := by
      refine ih _ (h₀.comp ((IsRegular.const g).pair IsRegular.id)) ?_ ?_
      · intro hh x y h
        refine hp hh _ _ (fun j => ?_)
        by_cases e : j = i
        · exact ⟨1, by simp [e]⟩
        · simpa [e] using h j
      · intro x y h
        refine hs _ _ (fun j hj => ?_)
        by_cases e : j = i
        · simp [e]
        · simp [e] at hj
          simp [e, h j hj]
    exact ((h₁.uncurry h₂).comp ((IsRegular.eval _ i).pair IsRegular.id)).congr fun x => by simp

theorem extendHolonomy_projective (X : PresentedGroupoid) (h : PhaseMode) {f : Holonomy X.V → ℂ}
    (hf : f ∈ Holonomy.regular X.V)
    (hp : h = .lifted → ∀ l r, l.projectively r → f l = f r) :
    (fun x => f (X.extendHolonomy x)) ∈ (X.frameSpace h).O :=
  IsPolynomial.scalar.mp <| projective_pi h _ (IsPolynomial.scalar.mpr <| X.extendHolonomy_reg hf)
    (fun hh _ _ e => hp hh _ _ (X.projectively_extendHolonomy _ _ e))

end PresentedGroupoid

theorem Holonomy.regularEquivariant_iff {X : PresentedGroupoid} (x y : LabelledWord h X.V)
    (f : Holonomy X.V → RepHom x.w y.w) :
    RegularEquivariant x y f ↔
      (∀ i j, (fun p => f (X.extendHolonomy p) i j) ∈ (X.frameSpace h).O) ∧
      ∀ g p, f (X.extendHolonomy ((X.frameSpace h).act g p)) * x.gaugeMatrix g = y.gaugeMatrix g *
        f (X.extendHolonomy p) := by
  constructor
  · intro hf
    constructor
    · exact fun i j => X.extendHolonomy_projective h (hf.reg i j)
        (fun hh l r e => by rw [hf.projectiveInvariance hh l r e])
    · intro g p; rw [X.extendHolonomy_act]; exact hf.natural _ _
  · rintro ⟨reg, nat⟩
    constructor
    · intro i j; simpa only [X.extendHolonomy_edgeValues] using X.edgeValues_reg h (reg i j)
    · intro l g; simpa only [X.extendHolonomy_act, X.extendHolonomy_edgeValues] using nat g (X.edgeValues l)
    · intro hh l r e
      exact Matrix.ext (fun i j => by
        simpa only [X.extendHolonomy_edgeValues] using X.edgeValues_projective (reg i j) hh l r e)

end

end OAI.CategoryTheory.GroupoidCoefficients
