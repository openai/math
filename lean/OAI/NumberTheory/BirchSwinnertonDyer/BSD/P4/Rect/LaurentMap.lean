module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.Laurent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Between
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Strict
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts.PartsMore

/-!
# Laurent for morphisms of frames

We weave at every band and use this as the reduction point for
coherence tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars


open Wide
open SharedCat Category
attribute [local instance_reducible] Tunnel.id
  IP.const PIP.const PIP.ofPro

universe v
variable {p : Cfg} {C D D' : Type*}
  [Category.{v} C] [Category.{v} D] [Category.{v} D']
  [Abelian C] [Abelian D] [Abelian D']
  {X : Raw p C} {Y : Raw p D} {Z : Raw p D'}
  {x : Valid X} {y : Valid Y} {z : Valid Z}

namespace Between
variable (f : Between x y) (v : p.V) (s : p.Plays)

def weave : Band.Weave f.t ((x.bl v).obj s) ((y.bl v).obj s) where
  b k l := f.here (.band s v k l)
  naturality _ _ := f.here_square (Frame.Edge.scroll (le_refl s) v ..)

@[instance_reducible] def lvMap : x.lv v ⋙ f.t.ip ⟶ y.lv v where
  app s := (f.weave v s).laur
  naturality s t u := by
    refine Band.Weave.laur_nat_fits _ _ _ _
      ((x.bl_fits v x.spec u).mono le_sup_left)
      ((y.bl_fits v y.spec u).mono le_sup_right) (fun k l ↦ ?_)
    rw [x.bl_app v x.spec u (Toll.edge_le_edge le_sup_left le_rfl)
        (Toll.edge_le_edge le_sup_left le_rfl),
      y.bl_app v y.spec u (Toll.edge_le_edge le_sup_right le_rfl)
        (Toll.edge_le_edge le_sup_right le_rfl)]
    exact f.here_square (Frame.Edge.scroll u.le v ..)

lemma lvMap_iso (h : f.IsoOn s.val.face) : IsIso ((f.lvMap v).app s) :=
  (f.weave v s).isIso_laur (fun k l ↦ h (.band s v k l) rfl)


def lstep : f.t.ip.obj (x.l.obj s) ⟶ y.l.obj s :=
  ((x.lparts s).map f.t.ip).diag (y.lparts s) fun v ↦ (f.lvMap v).app s

@[reassoc] lemma lstep_π :
    f.lstep s ≫ (y.lparts s).π v =
      f.t.ip.map ((x.lparts s).π v) ≫ (f.lvMap v).app s :=
  Parts.diag_π ..

def lMap : x.l ⋙ f.t.ip ⟶ y.l where
  app := f.lstep
  naturality s t u := by
    refine (y.lparts t).π_ext fun v ↦ ?_
    rw [Functor.comp_map,assoc,lstep_π,← Functor.map_comp_assoc,x.lparts_map_π,
      Functor.map_comp_assoc,assoc (f.lstep _),y.lparts_map_π,lstep_π_assoc]
    exact _ ≫= (f.lvMap v).naturality u

@[reassoc] lemma lMap_π :
    f.lMap.app s ≫ (y.lparts s).π v =
      f.t.ip.map ((x.lparts s).π v) ≫ (f.lvMap v).app s :=
  f.lstep_π ..

@[reassoc] lemma ι_lMap :
    f.t.ip.map ((x.lparts s).ι v) ≫ f.lMap.app s =
      (f.lvMap v).app s ≫ (y.lparts s).ι v :=
  ((x.lparts s).map f.t.ip).ι_diag ..

lemma lMap_iso (h : f.IsoOn s.val.face) : IsIso (f.lMap.app s) := by
  have := fun v ↦ f.lvMap_iso v s h
  exact ((x.lparts s).map f.t.ip).isIso_diag (y.lparts s)
    (fun v ↦ asIso ((f.lvMap v).app s)) (fun v ↦ f.ι_lMap v s)


variable {f} {g : Between y z} {j : Between x z}

lemma Tri.weave_tail (tr : Tri f g j) (k) :
    Arc tr.η.ip ((f.weave v s).tail k) ((g.weave v s).tail k) ((j.weave v s).tail k) := by
  apply Band.tail_ext
  intro l
  exact Arc.post
      (a := ((x.bl v).obj s).tailπ k l)
      (b := ((y.bl v).obj s).tailπ k l)
      (c := ((z.bl v).obj s).tailπ k l)
      (f := (f.weave v s).tail k)
      (g := (g.weave v s).tail k)
      (h := (j.weave v s).tail k)
      (f' := (f.weave v s).bIP k l)
      (g' := (g.weave v s).bIP k l)
      (h' := (j.weave v s).bIP k l)
      (η := tr.η.ip)
      ((f.weave v s).tail_π k l).symm
      ((g.weave v s).tail_π k l).symm
      ((j.weave v s).tail_π k l).symm
      (tr.hereIP (.band s v k l))


lemma Tri.lvMap (tr : Tri f g j) :
    Arc tr.η.ip ((f.lvMap v).app s) ((g.lvMap v).app s) ((j.lvMap v).app s) := by
  refine Band.mapLaur_ext (t := f.t.comp g.t) ((x.bl v).obj s) fun k ↦ ?_
  exact Arc.pre
      (a := ((x.bl v).obj s).tailι k)
      (b := ((y.bl v).obj s).tailι k)
      (c := ((z.bl v).obj s).tailι k)
      (f := (f.weave v s).tail k)
      (g := (g.weave v s).tail k)
      (h := (j.weave v s).tail k)
      (f' := (f.lvMap v).app s)
      (g' := (g.lvMap v).app s)
      (h' := (j.lvMap v).app s)
      (η := tr.η.ip)
      ((f.weave v s).tailι_laur k)
      ((g.weave v s).tailι_laur k)
      ((j.weave v s).tailι_laur k)
      (tr.weave_tail v s k)

lemma Tri.lMap (tr : Tri f g j) :
    Arc tr.η.ip (f.lMap.app s) (g.lMap.app s) (j.lMap.app s) := by
  refine (z.lparts s).π_ext fun v ↦ ?_
  exact Arc.post
      (a := (x.lparts s).π v)
      (b := (y.lparts s).π v)
      (c := (z.lparts s).π v)
      (f := f.lMap.app s)
      (g := g.lMap.app s)
      (h := j.lMap.app s)
      (f' := (f.lvMap v).app s)
      (g' := (g.lvMap v).app s)
      (h' := (j.lvMap v).app s)
      (η := tr.η.ip)
      (f.lMap_π v s).symm
      (g.lMap_π v s).symm
      (j.lMap_π v s).symm
      (tr.lvMap v s)


variable (f)
variable (c : ℝ) (a : PVec p)

@[reassoc] lemma highLv_Map :
    f.t.ip.map (x.highLv s v c a) ≫ (f.lvMap v).app s =
      f.hereIP (.high s c a) ≫ y.highLv s v c a := by
  have h : f.t.ip.map (x.highTail s v c a le_rfl) ≫ (f.weave v s).tail _ =
      f.hereIP (.high s c a) ≫ y.highTail s v c a le_rfl := by
    refine Band.tail_ext _ fun l ↦ ?_
    rw [assoc,Band.Weave.tail_π, ← Functor.map_comp_assoc,
      x.highTail_π,assoc (f.hereIP _),y.highTail_π]
    exact f.hereIP_square (Frame.Edge.expand s c a v _ l le_rfl)
  unfold Valid.highLv
  change _ ≫ (f.weave v s).laur = _
  rw [Functor.map_comp_assoc,Band.Weave.tailι_laur,← assoc,h,assoc]

@[reassoc] lemma highL_Map :
    f.t.ip.map (x.highL s c a) ≫ f.lMap.app s =
      f.hereIP (.high s c a) ≫ y.highL s c a := by
  refine (y.lparts s).π_ext fun v ↦ ?_
  rw [assoc,f.lMap_π,← Functor.map_comp_assoc,x.highL_π,assoc,y.highL_π,f.highLv_Map]

end Between

variable {Y Z : Raw p C} {y : Valid Y} {z : Valid Z}

namespace Valid
variable (x y)

abbrev lvhom (m : X ⟶ Y) (v) : x.lv v ⟶ y.lv v := (x.hom y m).lvMap v
abbrev lhom (m : X ⟶ Y) : x.l ⟶ y.l := (x.hom y m).lMap

end Valid

namespace RawSeq
variable (w : RawSeq x y z)

/-- Tail of a weave along the identity tunnel computes by an exact functor. -/
lemma tail (v s k) :
    IsSES ((w.a.weave v s).tail k) ((w.b.weave v s).tail k) := by
  let map {X Y : Raw p C} (x : Valid X) (y : Valid Y) (m : X ⟶ Y) :
      ((x.bl v).obj s).tailDiagram k ⟶ ((y.bl v).obj s).tailDiagram k := {
    app := fun l ↦ m.app (.band s v k l.unop)
    naturality := fun _ _ _ ↦ m.naturality (Frame.Edge.scroll (le_refl s) v ..)
  }
  have eq {X Y : Raw p C} (x : Valid X) (y : Valid Y) (m : X ⟶ Y) :
      ((x.hom y m).weave v s).tail k = Band.tailLimit.map (map x y m) :=
    Band.eq_tailLimit_map _ (map x y m) fun l ↦
      (((x.hom y m).weave v s).tail_π k l).trans
        (_ ≫= x.hom_hereIP y m (.band s v k l))
  rw [eq,eq]
  exact (show IsSES (map x y w.f) (map y z w.g) from
    .of_app fun l ↦ w.exact (.band s v k l.unop)).map Band.tailLimit

lemma lvMap (v) : IsSES (x.lvhom y w.f v) (y.lvhom z w.g v) :=
  .of_app fun s ↦ IsSES.of_isColimit ((x.bl v).obj s).isColimitLaur
    ((y.bl v).obj s).isColimitLaur ((z.bl v).obj s).isColimitLaur
    (w.a.weave v s).tailsNat (w.b.weave v s).tailsNat
    (fun k ↦ w.tail v s k.unop)
    (fun k ↦ (w.a.weave v s).tailι_laur k.unop)
    (fun k ↦ (w.b.weave v s).tailι_laur k.unop)

lemma lMap : IsSES (x.lhom y w.f) (y.lhom z w.g) :=
  .of_app fun s ↦
    (x.lparts s).isSES_of_π (y.lparts s) (z.lparts s) _ _
      (fun v ↦ (x.lvhom y w.f v).app s) (fun v ↦ (y.lvhom z w.g v).app s)
      (fun v ↦ w.a.lMap_π v s) (fun v ↦ w.b.lMap_π v s)
      (fun v ↦ (w.lvMap v).app s)

end RawSeq

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
