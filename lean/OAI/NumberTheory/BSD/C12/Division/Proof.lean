module

public import OAI.NumberTheory.BSD.C12.Division.API
public import OAI.NumberTheory.BSD.C12.Gram.Spec
public import OAI.NumberTheory.BSD.AG.Grade.API
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.C06.XP.Existence
public import OAI.NumberTheory.BSD.C06.XP.Stage
public import OAI.NumberTheory.BSD.C12.Diag.Spec
public import OAI.NumberTheory.BSD.C06.Decor.Width
public import OAI.NumberTheory.BSD.C06.Lex.Site
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Pos.Setup
public import OAI.NumberTheory.BSD.AG.Curve.Theta
import OAI.NumberTheory.BSD.C12.Division.Source
import OAI.NumberTheory.BSD.C12.Recipe.Category
import OAI.NumberTheory.BSD.C12.Gram.Split
import OAI.NumberTheory.BSD.C08.Recover.Graph
import OAI.NumberTheory.BSD.C12.Amp.Site
import OAI.NumberTheory.BSD.AG.Widths.Add
import OAI.NumberTheory.BSD.C12.Diag.Flat
import OAI.NumberTheory.BSD.C03.Transport.Form
import OAI.NumberTheory.BSD.C03.Form.Prod
import OAI.NumberTheory.BSD.C06.Decor.Strict
import OAI.NumberTheory.BSD.C06.Decor.WidthGrid
import OAI.NumberTheory.BSD.C06.Lex.WidthLinear
import OAI.NumberTheory.BSD.C06.Lex.WidthSite

attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

noncomputable section

namespace OAI.NumberTheory.BSD.C12.Division
open AC ShaFiniteness Stage

section

variable {ι : Type} {u : Ultrafilter ι} {A : ι → AC} {B : AC}
variable [∀ i, (A i).Tensor] [B.Tensor]
variable {P : AC.Transport u A B}
variable {X Y Z : ∀ i, (A i).Bundle} {x y z : B.Bundle}

/-- Transfer strict SES; conclusion easy to use at form level. -/
lemma strict_short
    (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)
    (F : ∀ i, X i ⟶ᵦ Y i) (G : ∀ i, Y i ⟶ᵦ Z i)
    {f : x.fiber ⟶ₒ y.fiber} {g : y.fiber ⟶ₒ z.fiber}
    (hs : ∀ i, (F i).obj.Short (G i).obj)
    (hf : l.fiber.relHom m.fiber (fun i => (F i).fiber) f)
    (hg : m.fiber.relHom n.fiber (fun i => (G i).fiber) g) :
    f.Short g ∧ x.form.IsStrict y.form f ∧ y.form.Projects z.form g := by
  have h := l.rel_map m F
  have k := m.rel_map n G
  rw [hf.unique h.fiber, hg.unique k.fiber]
  have a := h.short k hs
  exact ⟨(l.map m F).short_fiber a,
    ((l.map m F).form_strict_iff).mpr ((l.map m F).isStrict_of_exact a.exact),
    ((m.map n G).form_projects_iff).mpr a.surjective⟩

/-- Pencil variant of `strict_short`. -/
lemma strict_short₂
    (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)
    (F F' : ∀ i, X i ⟶ᵦ Y i) (G G' : ∀ i, Y i ⟶ᵦ Z i)
    {f f' : x.fiber ⟶ₒ y.fiber} {g g' : y.fiber ⟶ₒ z.fiber}
    (hs : ∀ i, ((F i).obj.prod (F' i).obj).Short ((G i).obj.desc (G' i).obj))
    (hf : l.fiber.relHom m.fiber (fun i => (F i).fiber) f)
    (hf' : l.fiber.relHom m.fiber (fun i => (F' i).fiber) f')
    (hg : m.fiber.relHom n.fiber (fun i => (G i).fiber) g)
    (hg' : m.fiber.relHom n.fiber (fun i => (G' i).fiber) g') :
    (f.prod f').Short (g.desc g') ∧
    x.form.IsStrict (y.form.prod y.form) (f.prod f') ∧
    (y.form.prod y.form).Projects z.form (g.desc g') := by
  rw [← y.prod_form y]
  apply strict_short l (m.prod m) n (fun i => (F i).prod (F' i))
    (fun i => G i ∘ᵦ (Y i).fst (Y i) + G' i ∘ᵦ (Y i).snd (Y i))
  · exact hs
  · exact hf.prod hf'
  · exact (hg.comp (m.fiber.rel_fst _)).add (hg'.comp (m.fiber.rel_snd _))

end

open Deck Screen AG C11
open RankCircuits.EC (Geo)

namespace Source

variable {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I}
variable {E : Geo} {a : ℕ} {v : Fin (4*a) → Multi a} {S : Screen.Sum u (fun _ => s)}
variable (R : Source s E v S) (p : Slot a true)
variable {U V : Width}

abbrev X (U) (n) := (R.full p n).gen.eval (wt p.i U n)
abbrev B (z) (U) (n) := (R.F p z n).eval (wt p.i U n)
abbrev rep (U) (n) : s.Rep p.f (R.X p U n) := (R.full p n).rep (.ofTag _)
abbrev b (k : Board I) := (R.full p k.1).b k.2

def action (U V) (f : MarkVal) (n) : R.X p U n ⟶ₒ R.X p V n :=
  (R.full p n).gen.act _ _ (pullM (zoom {p.i} n) f)

def map (z) (U V) (f : MarkVal) (n) : R.B p z U n ⟶ᵦ R.B p z V n :=
  (R.F p z n).act _ _ (pullM (zoom {p.i} n) f)

theorem B_form [DiagramAPI] (z) (U) (n) :
    (R.B p z U n).form = (R.rep p U n).form (z.row n) :=
  (R.full p n).eval_obj_form ..

abbrev stepW (i : Axis) (U : Width) := U + 2 • i.sq

lemma step_mem {i : Axis} (hu : U ∈ rail i) : stepW i U ∈ rail i :=
  (rail_grid i).step hu (Finset.mem_singleton_self i)

lemma map_short [stage.GradeAPI] [EncodeAPI] [MarkAPI] (z) (hu : U ∈ rail p.i) (n) :
    let V := stepW p.i U
    let W := stepW p.i V
    let f := markZ E p.i ^ 2
    let g := markX E p.i
    ((R.map p z U V f n).obj.prod (R.map p z U V g n).obj).Short
      ((R.map p z V W (-g) n).obj.desc (R.map p z V W f n).obj) := by
  dsimp only [map, B, stepW]
  rw [wt_step n (step_mem hu), wt_step n hu, map_neg]
  have good := (R.line p z n).exact.good (wt_good n p.hi U)
  have inc := wt_inc_good n p.hi
  obtain ⟨hf,hg⟩ := zoom_pencil n E p.hi
  exact good.over.short_pencil inc inc hf hg (((markZX_noBase E p.i).pow_left _).pullM _)

/--
For a width-indexed system with action, a limit datum on the grid.
-/
structure Ray (x : Width → S.B.G.Obj) (act : ∀ U V, MarkVal → (x U ⟶ₒ x V)) where
  g {U : Width} : U ∈ rail p.i → S.outer.G.Link (R.X p U) (x U)
  rel {U V : Width} (hu hv) {f} (hf : f ∈ marks E (V - U)) :
    (g hu).relHom (g hv) (R.action p U V f) (act U V f)

namespace Ray

variable {R p} {x : Width → S.B.G.Obj} {act} (l : R.Ray p x act)
variable [stage.GradeAPI]

@[implicit_reducible] def target (hu : U ∈ rail p.i) (z : p.f.Zs (Board I) G) : S.B.Bundle :=
  S.outer.image (R.ui p z U) (S.outer.C.root (S.outer.adm_ui (R.ui p z U))) (l.g hu)

@[implicit_reducible] def link (hu : U ∈ rail p.i) (z) :
    S.outer.Link (R.B p z U) (l.target hu z) :=
  S.outer.imageLink (R.ui p z U) _ _

variable [DiagramAPI]

@[implicit_reducible] def flat (hu : U ∈ rail p.i) :
    S.Link (R.rep p U) (x U) where
  fiber := l.g hu
  out z := (l.target hu z).raw
  has z := by
    refine ⟨S.outer.ofForm _ _ (l.g hu) ?_, rfl⟩
    change S.outer.relForm (l.g hu)
      (fun n => (R.rep p U n).form (z.row n)) (l.target hu z).form
    rw [← funext fun n => R.B_form p z U n]
    exact (l.link hu z).form

lemma valid (hu : U ∈ rail p.i) : (l.flat hu).rep.Valid (R.b p) :=
  (l.flat hu).valid fun n => (R.full p n).rep_valid _

def mark (hu : U ∈ rail p.i) : (S.screen.decor p.f (R.b p)).Mark (x U) :=
  (l.valid hu).mark

lemma mark_form (hu : U ∈ rail p.i) :
    (l.mark hu).form = (l.target hu 1).form := (l.valid hu).form_mark

lemma rep_form (hu : U ∈ rail p.i) (z) :
    (l.mark hu).rep.form z = (l.target hu z).form := (l.valid hu).form_rep_mark z

lemma allows (hu : U ∈ rail p.i) (hv : V ∈ rail p.i) {f} (hf : f ∈ marks E (V - U)) :
    (l.mark hu).Allows (l.mark hv) (act U V f) := by
  apply ((l.valid hu).allows_mark (l.valid hv) _).mpr
  exact (l.flat hu).good (l.flat hv) (fun n => (R.full p n).map_good ..)
    (l.rel hu hv hf)

lemma step [EncodeAPI] [MarkAPI] (hu : U ∈ rail p.i) :
    let V := stepW p.i U
    let W := stepW p.i V
    let f := markZ E p.i ^ 2
    let g := markX E p.i
    let col := (act U V f).prod (act U V g)
    let row := (act V W (-g)).desc (act V W f)
    let y := (l.mark (step_mem hu)).form
    col.Short row ∧ (l.mark hu).form.IsStrict (y.prod y) col ∧
      (y.prod y).Projects (l.mark (step_mem (step_mem hu))).form row := by
  dsimp only
  rw [mark_form, mark_form, mark_form]
  have hv := step_mem hu
  have hw := step_mem hv
  have f := pow_mem_sections (markZ_mem E true p.i) 2
  have g := markX_mem E true p.i
  apply strict_short₂ (l.link hu 1) (l.link hv 1) (l.link hw 1) _ _ _ _
    (R.map_short p 1 hu)
  · exact l.rel hu hv (by rw [stepW, add_sub_cancel_left]; exact f)
  · exact l.rel hu hv (by rw [stepW, add_sub_cancel_left]; exact g)
  · exact l.rel hv hw (by rw [stepW, add_sub_cancel_left]; exact neg_mem g)
  · exact l.rel hv hw (by rw [stepW, add_sub_cancel_left]; exact f)

end Ray

section

variable [stage.GradeAPI] [DiagramAPI]
variable {R p} {F : LexMod (widthChart E {p.i}) S.B.G}
variable (l : R.Ray p F.eval F.act)
variable (d : (S.screen.decor p.f (R.b p)).Lift F)
variable (hd : ∀ U hu, d.eval U = l.mark (U := U) hu)
include hd

lemma trace (z) (hu : U ∈ rail p.i) :
    ((d.view z).eval U).form = (l.target hu z).form := by
  rw [← l.rep_form hu, ← hd]
  exact d.view_obj_form z _

@[implicit_reducible] def traceLink (z) (hu : U ∈ rail p.i) :
    S.outer.Link (R.B p z U) ((d.view z).eval U) :=
  S.outer.ofForm _ _ (l.g hu) (by rw [trace l d hd z hu]; exact (l.link hu z).form)

lemma trace_two (z) (hu : U ∈ rail p.i) (hv : V ∈ rail p.i)
    {U' V' : ℕ → Width} (e : wt p.i U = U') (f : wt p.i V = V') :
    ∃ (l : S.outer.Link (fun n => (R.F p z n).eval (U' n)) ((d.view z).eval U))
      (m : S.outer.Link (fun n => (R.F p z n).eval (V' n)) ((d.view z).eval V)),
      ∀ t ∈ marks E (V - U), l.relHom m
        (fun n => (R.F p z n).act (U' n) (V' n) (pullM (zoom {p.i} n) t))
        ((d.view z).act U V t) := by
  subst U' V'
  refine ⟨traceLink l d hd z hu, traceLink l d hd z hv, fun _ ht => ?_⟩
  exact (AC.Transport.Link.relHom_iff_fiber ..).mpr (l.rel hu hv ht)

lemma tracks_view (h : F.IsLinear S.k.G.toScalars) (z) : R.Tracks p z (d.view z) where
  exact := d.view_exact z
  linear := .of_gen h
  probes := by
    have e : wt p.i 0 = fun _ => 0 := funext fun n => wt_zero n p.i
    have f : wt p.i (4 • p.i.sq) = four p.i := funext fun n => wt_four n p.hi
    simpa only [sub_zero] using trace_two l d hd z (zero_rail p.i) (four_rail p.i) e f

omit hd in
lemma unary_of_ray [EncodeAPI] [MarkAPI] [DecorGridAPI]
    (h : F.IsLinear S.k.G.toScalars) (l : R.Ray p F.eval F.act) :
    ∃ L : S.screen.Full (widthChart E {p.i}) p.f, ∀ z, R.Tracks p z (L.eval z) := by
  have e := AC.Decor.Lift.exists_of_grid F (rail_grid p.i) (fun _ hu _ => rail_back hu)
    (fun _ hu => l.mark hu) (fun _ _ hu hv _ => l.allows hu hv)
    (fun _ hu _ hi => by
      rw [Finset.mem_singleton] at hi
      cases hi
      exact (l.step hu).2)
  obtain ⟨d, hd⟩ := e
  exact ⟨⟨F, _, d⟩, tracks_view l d hd h⟩

end

lemma action_scalar [EncodeAPI] (r : Kalg) (U) (n) :
    R.action p U U (r • 1) n = s.k.G.map (R.X p U n) r := by
  rw [action, map_smul, map_one]
  have hh : (R.full p n).gen.IsLinear s.k.G.toScalars := (R.line p 1 n).linear.gen
  exact hh.act_scalar _ _

lemma linear_of_ray [EncodeAPI] [MarkAPI] [LexCogenAPI] [stage.GradeAPI] [stage.SetupAPI]
    (F : LexMod (widthChart E {p.i}) S.B.G)
    (l : R.Ray p F.eval F.act) :
    F.IsLinear S.k.G.toScalars := by
  apply LexMod.isLinear_of_grid (rail_grid p.i)
  intro U hu r
  have mr : r • 1 ∈ marks E (U - U) := by
    rw [sub_self]
    exact Submodule.smul_mem _ _ (one_mem_sections ..)
  have e := l.rel hu hu mr
  rw [funext (R.action_scalar p r U)] at e
  exact e.unique (S.outer_linear.G.rel_scalar (l.g hu) r)

variable [stage.GradeAPI]

/-- Initial system on all widths: actual limit roots, prior to extension. -/
lemma adm (U) : S.outer.G.adm (R.X p U) :=
  S.outer.adm_fiber (R.ui p 1 U)

@[implicit_reducible]
def x (U) := S.outer.G.obj (R.adm p U)

def root (U) : S.outer.G.Link (R.X p U) (R.x p U) :=
  S.outer.G.root (R.adm p U)

def act (U V : Width) (f : MarkVal) : R.x p U ⟶ₒ R.x p V :=
  (R.root p U).map (R.root p V) (R.action p U V f)

lemma rel_act (U V) (f) :
    (R.root p U).relHom (R.root p V) (R.action p U V f) (R.act p U V f) :=
  (R.root p U).rel_map _ _

def ray : R.Ray p (R.x p) (R.act p) where
  g {U} _ := R.root p U
  rel _ _ _ _ := R.rel_act ..

lemma act_add (U V) (f g) :
    R.act p U V (f + g) = R.act p U V f + R.act p U V g := by
  have e : R.action p U V (f + g) = fun n => R.action p U V f n + R.action p U V g n :=
    funext fun n => by rw [action, map_add, LexMod.act_add]; rfl
  rw [act, e, Stage.Transport.Link.map_add]; rfl

variable [EncodeAPI]

lemma act_one (U) : R.act p U U 1 = (R.x p U).id := by
  have e : R.action p U U 1 = fun n => (R.X p U n).id :=
    funext fun n => by rw [action, map_one, LexMod.act_one]
  rw [act, e, Stage.Transport.Link.map_id]

lemma act_mul [MarkAPI] {W} (hu : U ∈ rail p.i) (hv : V ∈ rail p.i) (hw : W ∈ rail p.i)
    {f g} (hf : f ∈ marks E (V-U)) (hg : g ∈ marks E (W-V)) :
    R.act p U W (g * f) = R.act p V W g ∘ₒ R.act p U V f := by
  apply S.outer.limit.hom_eq (R.rel_act ..) ((R.rel_act ..).comp (R.rel_act ..))
  filter_upwards [eventually_zoom_act p.hi hu hv hf,
    eventually_zoom_act p.hi hv hw hg] with n en dn
  rw [action, map_mul]
  exact LexMod.act_mul _ (wt_good n p.hi U) (wt_good n p.hi V) (wt_good n p.hi W) dn en

variable [MarkAPI] [DiagramAPI] [DecorGridAPI] [LexCogenAPI] [stage.SetupAPI]

lemma unary_of_extension
    (F : LexMod (widthChart E {p.i}) S.B.G)
    (e : ∀ U ∈ rail p.i, R.x p U ≅ₒ F.eval U)
    (nat : ∀ U V hu hv, ∀ f ∈ marks E (V-U),
      F.act U V f ∘ₒ (e U hu).hom = (e V hv).hom ∘ₒ R.act p U V f) :
    ∃ L : S.screen.Full (widthChart E {p.i}) p.f, ∀ z, R.Tracks p z (L.eval z) := by
  have k : Nonempty (R.Ray p F.eval F.act) := by
    refine ⟨⟨fun {U} hu => (R.root p U).relink (e U hu), ?_⟩⟩
    intro U V hu hv f hf
    apply ((R.root p U).rel_relink (e U hu)).hom.of_comp_surjective (e U hu).surjective
    rw [nat U V hu hv f hf]
    exact ((R.root p V).rel_relink (e V hv)).hom.comp (R.rel_act ..)
  obtain ⟨l⟩ := k
  exact unary_of_ray (linear_of_ray R p F l) l

theorem unary [Curve.CoordAPI] [Curve.ThetaAPI] [LexSiteAPI] :
    ∃ L : S.screen.Full (widthChart E {p.i}) p.f, ∀ z, R.Tracks p z (L.eval z) := by
  let T : LexMod.GridData S.B.G := ⟨R.x p, R.act p⟩
  have law : T.Laws E (rail p.i) :=
    ⟨fun _ _ _ _ => R.act_add .., fun _ => R.act_one ..,
      fun hu hv hw ht hs => R.act_mul p hu hv hw hs ht⟩
  obtain ⟨F, ⟨r⟩⟩ := T.realize (rail_grid p.i) law fun W hw i hi => by
    obtain rfl := Finset.mem_singleton.mp hi
    exact LexMod.GridData.StepShort.lex ((R.ray p).step hw).1
  exact unary_of_extension R p F (fun U hu => (r.eval U hu).symm)
    fun _ _ hu hv _ hf => (r.naturality_symm hu hv hf).symm

end Source

end OAI.NumberTheory.BSD.C12.Division

/-! ## Pair comparison

Take a kernel recipe at the divided axes; pull this fixed finite recipe
to sufficiently high factorial levels. The input's approximate pair
degree estimate then computes the mass in the limit since:

* at finite and limit families the recipe computes mass by a kernel price;
* all recipe ingredients are tracked by the ultralimit construction;
* strictness at the limit gives recovery for the kernel, so price passes.

Use degree affinity to recover the mixed pairing.
-/

open Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C12.Recipe
open AC Transport

variable {ι : Type} {v : Ultrafilter ι} {A : ι → AC} {B : AC}
  [∀ i, (A i).Tensor] [B.Tensor] {P : Transport v A B}
  {X X' Y Y' : ∀ i, (A i).Bundle} {x x' y y' : B.Bundle}

lemma rel_congr {l : P.Link X x} {m : P.Link Y y}
    {f f' : ∀ i, X i ⟶ᵦ Y i} {g : x ⟶ᵦ y}
    (h : l.relHom m f g) (e : ∀ i, f' i = f i) : l.relHom m f' g := by
  rw [funext e]
  exact h

lemma rel_inc (l : P.Link X x) (b : Bool) :
    l.relHom (l.prod l) (fun i => inc (X i) b) (inc x b) := by
  cases b
  · exact l.rel_inl l
  · exact l.rel_inr l

lemma rel_pr (l : P.Link X x) (b : Bool) :
    (l.prod l).relHom l (fun i => pr (X i) b) (pr x b) := by
  cases b
  · exact l.rel_fst l
  · exact l.rel_snd l

lemma rel_mat {l : P.Link X x} {m : P.Link Y y}
    {F : ∀ i, Bool → Bool → X i ⟶ᵦ Y i} {f : Bool → Bool → x ⟶ᵦ y}
    (h : ∀ a b, l.relHom m (fun i => F i a b) (f a b)) :
    (l.prod l).relHom (m.prod m) (fun i => mat (F i)) (mat f) := by
  unfold mat
  exact Link.relHom.sum (fun a _ => Link.relHom.sum (fun b _ =>
    (rel_inc m a).comp ((h a b).comp (rel_pr l b))))

lemma rel_stencil {n : ℕ}
    {l : P.Link X x} {l' : P.Link X' x'} {m : P.Link Y y} {m' : P.Link Y' y'}
    {F : ∀ i, Fin n → X i ⟶ᵦ X' i} {f : Fin n → x ⟶ᵦ x'}
    {G : ∀ i, Fin n → Bool → Bool → Y i ⟶ᵦ Y' i}
    {g : Fin n → Bool → Bool → y ⟶ᵦ y'}
    (hf : ∀ k, l.relHom l' (fun i => F i k) (f k))
    (hg : ∀ k a b, m.relHom m' (fun i => G i k a b) (g k a b)) :
    (l.tens (m.prod m)).relHom (l'.tens (m'.prod m'))
      (fun i => stencil (F i) (G i)) (stencil f g) := by
  unfold stencil
  refine Link.relHom.sum fun k _ => ?_
  exact (hf k).obj.tens (rel_mat (F := fun i => G i k) (hg k)).obj

lemma Cert.tendsto_mass {K : ∀ i, (A i).Bundle} {k : B.Bundle}
    {G : ∀ i, X i ⟶ᵦ Y i} {g : x ⟶ᵦ y}
    (h : Cert k g) (l : P.Link X x) (m : P.Link Y y) (hr : l.relHom m G g)
    (hs : ∀ᶠ i in (v : Filter ι), Cert (K i) (G i)) :
    Tendsto (fun i => (K i).mass) v (𝓝 k.mass) := by
  rw [← h.price]
  apply ((l.recGraph_of_rel m hr).ker h.strict).tendsto.congr'
  filter_upwards [hs] with i hi
  rw [ShaFiniteness.Stage.Obj.Hom.corr_ker, hi.price]

end OAI.NumberTheory.BSD.C12.Recipe

namespace OAI.NumberTheory.BSD.C12.Division.Source

open Recipe AC BLex Deck Screen AG C11
open RankCircuits.EC (Geo)

variable {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I}
variable {E : Geo} {a : ℕ} {v : Fin (4*a) → Multi a} {S : Screen.Sum u (fun _ => s)}
variable {R : Source s E v S} {p q : Slot a true}
variable {z : p.f.Zs (Board I) G} {z' : q.f.Zs (Board I) G}
variable {F₁ : BLex (widthChart E {p.i}) S.B} {F₂ : BLex (widthChart E {q.i}) S.B}

variable [stage.GradeAPI] [ScoreAPI]
lemma Tracks.diag (h : R.Tracks p z F₁) :
    F₁.pair p.i.row p.i.row = ‖p.vec v (z.lim S.screen.u)‖^2 := by
  have m := h.mass_four
  rw [h.line.mass_eval (Shape.four_good _), map_nsmul, nsmul_eq_mul,
    Nat.cast_ofNat, ← F₁.pair_self_axis] at m
  exact mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0) m

variable [MarkAPI] [EncodeAPI] [LexCogenAPI] [LexMod.XPAPI] [LexMod.XPStageAPI]

omit [ScoreAPI] in
lemma pair_tendsto (hne : p.i ≠ q.i)
    (h : R.Tracks p z F₁) (k : R.Tracks q z' F₂) :
    let H := F₁.box ({p.i} ∪ {q.i}) F₂
    let H' n := (R.F p z n).box ({plain p.i} ∪ {plain q.i}) (R.F q z' n)
    Tendsto (fun n => ((H' n).rawEval (-(pairShape p.i q.i n).p)).mass) u
      (𝓝 (H.rawEval (-(Shape.standard p.i q.i).p)).mass) := by
  intro H H'
  have hc := p.ci.trans q.ci.symm
  obtain ⟨t, ht⟩ := Shape.standard_tile E hne hc
  have c := cert h.exact h.linear k.exact k.linear (Shape.standard_valid hne hc) ht
  obtain ⟨l, l', a⟩ := h.probes
  obtain ⟨m, m', b⟩ := k.probes
  let T n := t.pull (zoom ({p.i} ∪ {q.i}) n)
  let g n := arrow (R.F p z n) (R.F q z' n) (pairShape p.i q.i n) (T n)
  apply c.tendsto_mass (G := g) (l.tens (m.prod m)) (l'.tens (m'.prod m'))
  · apply rel_stencil (n := t.n)
    · intro j
      exact rel_congr (a _ (ht.x j)) (fun n => congrArg _ (tile_x n p.hi ht j))
    · intro j r c
      exact rel_congr (b _ (ht.y j r c)) (fun n => congrArg _ (tile_y n q.hi ht j r c))
  · filter_upwards [eventually_tile p.hi q.hi hc hne ht] with n hn
    exact cert (R.line p z n).exact (R.line p z n).linear
      (R.line q z' n).exact (R.line q z' n).linear
      (pairShape_valid n (p.hi.trans q.hi.symm) hc hne) hn

open scoped InnerProductSpace

lemma Tracks.cross (hne : p.i ≠ q.i)
    (h : R.Tracks p z F₁) (k : R.Tracks q z' F₂) :
    let H := F₁.box ({p.i} ∪ {q.i}) F₂
    H.pair p.i.row q.i.row = ⟪p.vec v (z.lim S.screen.u), q.vec v (z'.lim S.screen.u)⟫_ℝ := by
  intro H
  have pn := plain_ne (p.hi.trans q.hi.symm) hne
  have e := tendsto_nhds_unique (pair_tendsto hne h k)
    (R.tendsto_pair p z q z' hne fun n => (R.line p z n).box (R.line q z' n) (.of_disjoint (by simpa using pn)))
  have part : FParts₂ {p.i} {q.i} ({p.i} ∪ {q.i}) := .of_disjoint (by simpa using hne)
  have hl := h.line.box k.line part
  have hp := h.line.box_agree_left k.line part
  have hq := h.line.box_agree_right k.line part
  have gp := ((Shape.standard_valid hne (p.ci.trans q.ci.symm)).good_p p.hi q.hi).neg
  rw [← (H.evalIso gp).mass_eq, hl.mass_eval gp, _root_.map_neg, Shape.standard,
    map_nsmul, ← pair_self, norm_add_sq_real] at e
  simp only [_root_.map_add, LinearMap.add_apply, two_smul] at e
  rw [H.pair_comm q.i.row p.i.row, hp.row (Finset.mem_singleton_self _) (Finset.mem_singleton_self _),
    hq.row (Finset.mem_singleton_self _) (Finset.mem_singleton_self _),
    h.diag, k.diag] at e
  linarith only [e]

variable [DiagramAPI] [DecorGridAPI] [stage.SetupAPI]
  [Curve.CoordAPI] [Curve.ThetaAPI] [LexSiteAPI]

theorem all_prim (R : Source s E v S) : Nonempty (S.screen.Prim E v) := by
  choose L h using fun p => R.unary p
  exact ⟨{
    gen := L
    line := fun p z => (h p z).line
    score := fun p z => by rw [← pair_self_axis, (h p z).diag]
    pair := fun p q hne z z' => Tracks.cross hne (h p z) (h q z')
  }⟩

public theorem divisionAPI : DivisionAPI where
  prim {_ _ _ _ _ E _} hw S :=
    all_prim (S := S) {
      hasLines := fun J => Line.Setup.Good.hasLines (stage.setup_good E Kalg true J)
      w := fun n => (hw _ (eps_pos n)).some }

end OAI.NumberTheory.BSD.C12.Division.Source
