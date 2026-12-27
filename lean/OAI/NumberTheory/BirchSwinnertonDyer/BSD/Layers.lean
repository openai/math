module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMBase.SeqDetect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RailBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZoneLimb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMBase.StaticKron
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Precision
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Arch.Vectors

/-!
# The Arch and Rail coefficient layers

Coefficients at actual support, exact or at precision; soft vertical compatibility.

-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log

variable {I J K : Type}

namespace P3.Vol.PMBase
open Proj

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] [Linear ℝ C] [CostLinear ℝ C]
  {W : C} (A : PMBase W I)

/-- Same functor as `fromExact`, with its own head symbol for `Vec.Push`. -/
@[instance_reducible] def soft : A.arch.exact.Cat ⥤ A.Cat :=
  A.fromExact

instance : A.soft.Additive := inferInstanceAs A.fromExact.Additive

def softUnit : Relabel (vunit _) (A.soft.obj (vunit _)) where
  e _ := Equiv.refl _
  natural _ _ _ := map_one (Formal.constRingHom W)

def softVecRep {X : A.arch.exact.Cat} (v : Vec X) : Rep (vunit _) (A.soft.obj X) :=
  A.softUnit.preRep (A.fromExactRep v.hom)

instance : Vec.Push A.soft where
  iso := A.softUnit.iso
  op v := Vec.mk (A.softVecRep v).arrow
  law v := A.softUnit.pre_eq (A.soft.map v.hom)

@[simp] lemma softVecRep_mat {X : A.arch.exact.Cat} (v : Vec X) :
    (A.softVecRep v).mat = staticMF v.hom.mat := rfl


instance : Vec.SpanPush A.soft where
  map := by
    rintro X s ⟨Y,p,g,e,h⟩
    refine ⟨A.soft.obj Y, A.fromExactRep p.arrow, A.soft.map g,?_, ?_⟩
    · exact (A.soft.map_comp g p.arrow).symm.trans (by rw [e,A.soft.map_id])
    intro i x
    obtain ⟨a,ha,σ,h⟩ := h i x
    exact ⟨A.softVecRep (Vec.mk a.arrow), ⟨_,ha,rfl⟩, σ,
      fun k y => congrArg (Formal.constRingHom W) (h k y)⟩

lemma soft_reindex_vec {B : PMBase W J} {r : J → I}
    (ha : Reindex A.arch.exact.ctrl r B.arch.exact.ctrl)
    (hb : Reindex A.ctrl r B.ctrl) {X : A.arch.exact.Cat} (v : Vec X) :
    Vec.push B.soft (Vec.push ha.functor v) = Vec.push hb.functor (Vec.push A.soft v) := rfl

variable {A} {B D : PMBase W I}
  (H : Kronecker A.arch.exact.ctrl B.arch.exact.ctrl D.arch.exact.ctrl)
  (K : Kronecker A.ctrl B.ctrl D.ctrl)

def softKron (X : A.arch.exact.Cat) (Y : B.arch.exact.Cat) :
    Relabel (K.obj (A.soft.obj X) (B.soft.obj Y)) (D.soft.obj (H.obj X Y)) where
  e _ := Equiv.refl _
  natural i x y := map_mul (Formal.constRingHom W) (X.e i x.1 y.1) (Y.e i x.2 y.2)


def softCmp : H.biAdd.Compare K.biAdd A.soft B.soft D.soft where
  app X Y := (softKron H K X Y).iso
  naturality f g :=
    Relabel.square (softKron H K ..) (softKron H K ..)
      (K.mapRep (A.fromExactRep f) (B.fromExactRep g))
      (D.fromExactRep (H.map f g)) fun i x y =>
        map_mul (Formal.constRingHom W) (f.mat i x.1 y.1) (g.mat i x.2 y.2)

lemma softCmp_vec {X : A.arch.exact.Cat} {Y : B.arch.exact.Cat}
    (v : Vec X) (w : Vec Y) :
    (Vec.prod K.biAdd (Vec.push A.soft v) (Vec.push B.soft w)).ap
      ((softCmp H K).app X Y).hom =
    Vec.push D.soft (Vec.prod H.biAdd v w) := by
  have e := Relabel.square (.refl _) (softKron H K X Y)
    (K.unitRelabel.preRep (K.mapRep (A.softVecRep v) (B.softVecRep w)))
    (D.softVecRep (Vec.prod H.biAdd v w))
    (fun i x _ => map_mul (Formal.constRingHom W) (v.hom.mat i x.1 ()) (w.hom.mat i x.2 ()))
  rw [Relabel.refl_hom,Category.id_comp] at e
  exact Vec.ext e


/-! ### Compatibility with static (via matching hard precision). -/

abbrev toHard (A : PMBase W I) : A.arch.exact.Cat ⥤ A.arch.Cat :=
  A.arch.fromExact.functor

lemma soft_eq (A : PMBase W I) : A.soft = A.toHard ⋙ A.static.functor := rfl

variable (h : Kronecker A.arch.ctrl B.arch.ctrl D.arch.ctrl)

lemma softKron_eq (X : A.arch.exact.Cat) (Y : B.arch.exact.Cat) :
    softKron H K X Y =
    (staticKron K h (A.toHard.obj X) (B.toHard.obj Y)).symm := rfl

lemma softCmp_eq (X : A.arch.exact.Cat) (Y : B.arch.exact.Cat) :
    (softCmp H K).app X Y =
    (staticKron K h (A.toHard.obj X) (B.toHard.obj Y)).iso.symm := rfl

variable {X X' : A.arch.exact.Cat} {Y Y' : B.arch.exact.Cat}

lemma staticMap_soft (f : A.soft.obj X ⟶ A.soft.obj X') (g : B.soft.obj Y ⟶ B.soft.obj Y') :
    staticMap K h (X := A.toHard.obj X) (Y := B.toHard.obj Y)
      (X' := A.toHard.obj X') (Y' := B.toHard.obj Y') f g =
    ((softCmp H K).app X Y).inv ≫ K.map f g ≫ ((softCmp H K).app X' Y').hom := rfl

end P3.Vol.PMBase


open P6
variable {C : Context} {s t z : Finset ℝ} {u : I → ℝ} {v : J → ℝ} {r : J → I}

namespace P4.Context

/-- Exact coefficients on a support, over any parameter budget. -/
abbrev exact (C : Context) (s : Finset ℝ) (u : I → ℝ) : Arch C.R.W.arch I where
  u := u
  S _ := (C.RS s).toSubring

abbrev exactCat (C : Context) (s : Finset ℝ) (u : I → ℝ) :=
  (C.exact s u).Cat

lemma exactPass_le (C : Context) (hst : s ⊆ t) (hr : Lin v (u ∘ r)) :
    (C.exact s u).Pass r (C.exact t v) :=
  Arch.pass_of_prec (Budget.basic_linLe_reindex hr).le (fun _ => C.RS_mono hst) (by intro; contradiction)

lemma exactRe (C : Context) (s) (hr : Lin v (u ∘ r)) :
    Reindex (C.exact s u).ctrl r (C.exact s v).ctrl :=
  (C.exactPass_le (s := s) le_rfl hr).reindex

abbrev exactPull (C : Context) (s) (hr : Lin v (u ∘ r)) :
    C.exactCat s u ⥤ C.exactCat s v :=
  (C.exactRe s hr).functor

namespace Zone

lemma exactPair (hz : C.Zone z) (d : SplitZone s t z) (u : I → ℝ) :
    (C.exact z u).Pair (C.exact s u).S (C.exact t u).S :=
  fun _ => ⟨C.RS_mono d.sub_left,C.RS_mono d.sub_right, fun _ a _ b =>
    (hz.mono d.sub_left).RS_comm (hz.mono d.sub_right) d.disjoint a b⟩


lemma exactKron (hz : C.Zone z) (d : SplitZone s t z) (u : I → ℝ) :
    Kronecker (C.exact s u).ctrl (C.exact t u).ctrl (C.exact z u).ctrl :=
  (hz.exactPair d u).kron

abbrev exactTensor (hz : C.Zone z) (d : SplitZone s t z) (u : I → ℝ) :
    BiAdd (C.exactCat s u) (C.exactCat t u) (C.exactCat z u) :=
  (hz.exactKron d u).biAdd

end Zone
end P4.Context

namespace P6.Rail
variable {P : Rail u} {Q : Rail v}

/-- Relax exact coefficients to a Rail. -/
abbrev soft (P : Rail u) (C : Context) (s) :
    C.exactCat s u ⥤ P.Cat C s :=
  (P.pm C s).soft

lemma exact_eq (P : Rail u) (C : Context) (s) :
    (P.pm C s).arch.exact = C.exact s u := rfl

lemma Pass.pull_soft (h : P.Pass Q r) (C : Context) (s) :
    P.soft C s ⋙ h.pull C s = C.exactPull s h.param ⋙ Q.soft C s := rfl

abbrev Pass.softIso (h : P.Pass Q r) (C : Context) (s) :
    P.soft C s ⋙ h.pull C s ≅ C.exactPull s h.param ⋙ Q.soft C s :=
  Iso.refl _

lemma Pass.pull_soft_vec (h : P.Pass Q r) {X : C.exactCat s u} (v : Vec X) :
    Vec.push (h.pull C s) (Vec.push (P.soft C s) v) =
      Vec.push (Q.soft C s) (Vec.push (C.exactPull s h.param) v) := rfl


abbrev softCmp (P : Rail u) (hz : C.Zone z) (d : SplitZone s t z) :
    (hz.exactTensor d u).Compare (P.tensor hz d) (P.soft C s) (P.soft C t) (P.soft C z) :=
  PMBase.softCmp (hz.exactKron d u) (P.kron hz d)

lemma softCmp_vec (P : Rail u) (hz : C.Zone z) (d : SplitZone s t z)
    {X : C.exactCat s u} {Y : C.exactCat t u} (v : Vec X) (w : Vec Y) :
    (Vec.prod (P.tensor hz d) (Vec.push (P.soft C s) v) (Vec.push (P.soft C t) w)).ap
      ((P.softCmp hz d).app X Y).hom =
      Vec.push (P.soft C z) (Vec.prod (hz.exactTensor d u) v w) :=
  PMBase.softCmp_vec (hz.exactKron d u) (P.kron hz d) v w


/-! ### Hard-precision intermediate layer -/

abbrev hard (P : Rail u) (C : Context) (s) := (P.pm C s).arch

abbrev toHard (P : Rail u) (C : Context) (s) :
    C.exactCat s u ⥤ (P.hard C s).Cat :=
  (P.pm C s).toHard

lemma hardKron (P : Rail u) (hz : C.Zone z) (d : SplitZone s t z) :
    Kronecker (P.hard C s).ctrl (P.hard C t).ctrl (P.hard C z).ctrl :=
  (show (P.hard C z).Pair (P.hard C s).S (P.hard C t).S from
    hz.exactPair d u).kron

lemma softCmp_eq (P : Rail u) (hz : C.Zone z) (d : SplitZone s t z)
    (X : C.exactCat s u) (Y : C.exactCat t u) :
    (P.softCmp hz d).app X Y =
    (PMBase.staticKron (P.kron hz d) (P.hardKron hz d)
      ((P.toHard C s).obj X) ((P.toHard C t).obj Y)).iso.symm := rfl

end P6.Rail
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
