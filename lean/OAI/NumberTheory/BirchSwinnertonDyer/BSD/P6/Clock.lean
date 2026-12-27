module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Moment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Certificate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Precision


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Limits SharedCat Log P2 P3.Vol P4 BSD.Bound

namespace P6
open Depth


variable {C : Type*} [Category* C] [Preadditive C] [Linear ℝ C]
  [CostCat C] [CostLinear ℝ C] {W : C}
variable {I : Type*} {b : PBase W I}

namespace PMatrix
variable {x y z : I → RList} {F : PMatrix (End (Formal.of W)) y x}

/-- Translate the parameter `s ↦ s+t`. -/
def shift (t : ℝ) (F : PMatrix (End (Formal.of W)) y x) :
    PMatrix (End (Formal.of W)) y x :=
  .of fun i a d => Formal.center (F i a d) t 1

omit [CostLinear ℝ C] in
lemma shift_const (t : ℝ) (G : PMatrix (End W) y x) :
    shift t G.const = G.const :=
  ext fun _ _ _ => Formal.center_const ..

lemma Decay.shift {d} {a} (hf : F.Decay b a d) (t : ℝ) :
    (shift t F).Decay b a d := by
  obtain ⟨K,hK,ha,h⟩ := hf
  exact ⟨K,hK,ha,h.pm.translate (Poly.const ..)
    ((Poly.const ..).mul ((b.poly_roof.comp _).mono (PCoord.poly_i _))) t⟩

lemma Delay.shift {a} (hf : F.Delay b a) (t : ℝ) : (shift t F).Delay b a :=
  hf.decay.shift t

lemma Good.entry_entire (hf : F.Good b) (i a d) : IsEntire (F i a d) := by
  obtain ⟨_,_,h⟩ := hf.pmBound i
  exact h.entire.entireEntries a d

lemma Good.shift (hf : F.Good b) (t : ℝ) : (shift t F).Good b := by
  obtain ⟨a,ha⟩ := hf.bounded
  exact ⟨hf.source,hf.target,fun i r c => Formal.center_support (b.closed i)
    (hf.entry_entire i r c) (hf.supported i r c) t 1,a,ha.shift t⟩

lemma shift_add {G : PMatrix (End (Formal.of W)) y x}
    (hf : F.Good b) (hg : G.Good b) (t : ℝ) :
    shift t (F + G) = shift t F + shift t G :=
  ext fun i r c => (hf.entry_entire i r c).center_add (hg.entry_entire i r c) t 1

lemma shift_mul {G : PMatrix (End (Formal.of W)) z y}
    (hg : G.Good b) (hf : F.Good b) (t : ℝ) :
    shift t (G * F) = shift t G * shift t F := by
  apply ext; intro i r c
  obtain ⟨_,_,hf⟩ := hf.pmBound i
  obtain ⟨_,_,hg⟩ := hg.pmBound i
  exact congrArg (fun M => Mat.ent M r c) (hf.entire.center_comp hg.entire t 1)
end PMatrix

variable {X Y : PCat b}

namespace PCat
/-- Translate the complex parameter, literally identity on objects. -/
@[instance_reducible] def translate (b : PBase W I) (t : ℝ) : PCat b ⥤ PCat b where
  obj X := X
  map {X Y} f := Hom.of _ (f.good.shift t) (by
    rw [← PMatrix.shift_const t X.e, ← PMatrix.shift_mul f.good X.good_const, f.mat_e]) (by
    rw [← PMatrix.shift_const t Y.e, ← PMatrix.shift_mul Y.good_const f.good, f.e_mat])
  map_id X := Hom.ext (PMatrix.shift_const t X.e)
  map_comp f g := Hom.ext (PMatrix.shift_mul g.good f.good t)

variable (t : ℝ)

instance : (translate b t).Additive where
  map_add {_ _ f g} := Hom.ext (PMatrix.shift_add f.good g.good t)

instance : PreservesDel (translate b t) where
  map_del h := (del_def.mp h).shift t

instance : PreservesForward (translate b t) where
  map_forward h := h.decay.shift t

lemma translate_static {f : X ⟶ Y} (hf : f.Static) : (translate b t).map f = f := by
  apply raw_ext; change PMatrix.shift t f.mat = f.mat
  rw [hf,PMatrix.shift_const]

lemma translate_reindex {J : Type*} {c : PBase W J} {r : J → I}
    (hr : b.CanReindex c r) :
    translate b t ⋙ reindex hr = reindex hr ⋙ translate c t := rfl

private lemma fast_ext {A B : Type*} [Category* A] [Category* B] [Preadditive B] [FDel B]
    {F G : A ⥤ FKar B} (h : ∀ a, (F.obj a).X = (G.obj a).X)
    (k : ∀ {a b} (f : a ⟶ b), (F.map f).f ≫ eqToHom (h b) = eqToHom (h a) ≫ (G.map f).f) :
    F = G := by
  have ob (a : A) : F.obj a = G.obj a := by
    apply FKar.ext (h a)
    simpa only [CategoryTheory.Functor.map_id,FKar.id_f] using k (𝟙 a)
  refine CategoryTheory.Functor.ext ob (fun a b f => FKar.hom_ext ?_)
  rw [FKar.comp_f, FKar.comp_f, FKar.eqToHom_f, FKar.eqToHom_f,
    FKar.Hom.post_assoc, Category.assoc, ← Category.assoc (eqToHom _), ← k f,
    Category.assoc (FKar.Hom.f _), eqToHom_trans, eqToHom_refl, Category.comp_id,
    FKar.Hom.pre]

lemma translate_eval (i : I) :
    translate b t ⋙ evalEntire b i =
      evalEntire b i ⋙ FKar.map (EntCat.center t 1) := by
  refine fast_ext (fun _ => rfl) (fun {A B} f => ?_)
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  apply MatSystem.hom_ext
  apply Eq.trans (b := (f.mat.mat i).center t 1)
  · rfl
  · rfl

end PCat

namespace Precision
open P3.Vol PMBase
variable {p : Precision b}

omit [CostLinear ℝ C] in
lemma translates (p : Precision b) : p.base.Translates := by
  refine ⟨?_,b.poly_roof,b.closed⟩
  change Poly b.u (fun i => if p.bi then b.roof i else 0)
  cases p.bi
  · exact Poly.const ..
  · exact b.poly_roof

lemma Ok.translate {f : X ⟶ Y} (hf : p.Ok f) (t : ℝ) :
    p.Ok ((PCat.translate b t).map f) :=
  fun h => (hf h).map _

lemma shift_cut {f : X ⟶ Y} (hf : p.Ok f) (t : ℝ) (d e : PLevel b.u) :
    p.translates.shift t (p.cut d e f hf) =
      p.cut d e ((PCat.translate b t).map f) (hf.translate t) :=
  p.translates.shift_eq_rep t (p.cutRep d e f hf)
    (p.cutRep d e _ (hf.translate t)) (fun _ _ _ => rfl)

end Precision
end P6
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
