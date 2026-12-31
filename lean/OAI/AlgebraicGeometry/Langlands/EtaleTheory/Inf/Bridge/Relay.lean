module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge.Beam
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Concrete
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cech
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CoeffStalk

/-!
# Bridge to proper stalks
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge

open Riemann CategoryTheory

variable {R Ω : Type} [CommRing R] [Field Ω] (x : R →+* Ω)

def coeff (D : Patch x.range) : R →+* D.val :=
  x.codRestrict D.val (fun z ↦ D.property ⟨z,rfl⟩)

abbrev place (D : Patch x.range) := sp (coeff x D)

abbrev pt {r : Subring Ω} (D : Patch r) := sp D.val.subtype

abbrev sub {r : Subring Ω} {D E : Patch r} (h : D ≤ E) :=
  sp (Subring.inclusion (show D.val ≤ E.val from h))

abbrev Model := properSite.Nhd (sp x)

variable (Y : Model x)

/-- Map of a patch to a model. -/
structure Hit (D : Patch x.range) where
  f : spec D.val ⟶ Y.U
  over : f ≫ Y.u = place x D
  under : pt D ≫ f = Y.t

abbrev Listens (s : Cut Ω) := ∀ w : Word s 1, Hit x Y (tile x.range w)

variable {x Y}

def Hit.raise {D E} (a : Hit x Y D) (h : D ≤ E) : Hit x Y E where
  f := sub h ≫ a.f
  over := congrArg (sub h ≫ ·) a.over
  under := a.under

def Listens.next {s t} (L : Listens x Y s) (h : s ≤ t) : Listens x Y t :=
  fun w ↦ (L _).raise (tile_restrict x.range h w)

abbrev label {I : Type 1} {s : Cut Ω} (l : I → Sign s)
    {n} (w : Fin n → I) : Word s n := ⟨fun j ↦ l (w j)⟩

/-- A cover of a later model mapping back to the cube diagram. -/
structure Return {s} (L : Listens x Y s) where
  Z : Model x
  e : Y ⟶ Z
  P : Family Z.U
  cover : P.Cover zariski
  l : P.I → Sign s
  f {n} (w : P.Word n) : P.meet w ⟶ spec (tile x.range (label l w)).val
  over {n} (w : P.Word n) : f w ≫ place x _ = P.base w ≫ Z.u
  face {m n} (w : P.Word n) (α : Δ m n) :
    P.face w α ≫ f _ = f w ≫ sub (tile_take x.range (label l w) α)
  overY (w : P.Word 1) : f w ≫ (L (label l w)).f = P.base w ≫ e.map

variable (x)

/-- Geometric input. -/
structure Reach : Prop where
  unique (Y : Model x) (D) (a b : Hit x Y D) : a.f = b.f
  finds (Y : Model x) : ∃ s, Nonempty (Listens x Y s)
  refine (Y : Model x) {s} (L : Listens x Y s) : Nonempty (Return L)

variable (A : Coeff (spec R))

@[instance_reducible]
def watch : Beam x.range where
  c D := A.val (place x D)
  r h := A.r _ (sub h)
  r_id _ := A.r_id _
  r_r d e := A.r_r _ (sub d) (sub e)

def sprout : A.Ob.Hom (watch x A).Ωlim.total :=
  (watch x A).dk.comp (A.ρ (place x (root x.range)))

variable {x} {s : Cut Ω} (L : Listens x Y s)


def tick {D : Patch x.range} (a : Hit x Y D) :
    (A.val Y.u).Hom ((watch x A).c D) :=
  A.res a.f a.over

lemma tick_raise {D E : Patch x.range} (a : Hit x Y D) (h : D ≤ E) (j z) :
    ((watch x A).r h).f j ((tick A a).f j z) =
      (tick A (a.raise h)).f j z :=
  A.res_res _ (sub h) a.over (w := place x E) rfl j z

lemma tick_both (p : Reach x) {D E F : Patch x.range}
    (a : Hit x Y D) (h : D ≤ F) (b : Hit x Y E) (k : E ≤ F) (j z) :
    ((watch x A).r h).f j ((tick A a).f j z) =
      ((watch x A).r k).f j ((tick A b).f j z) := by
  have eq : a.raise h = b.raise k := by
    have ext (a b : Hit x Y F) : a = b := by
      have e := p.unique Y F a b
      cases a; cases b; cases e; rfl
    exact ext ..
  rw [tick_raise,tick_raise,eq]

def seed : (A.val Y.u).Hom (((watch x A).simplex s).c 1) :=
  Cx.Pi.lift (fun w ↦ tick A (L w))


lemma res_square {X U V W : Spc} {x : X ⟶ spec R} {u : U ⟶ spec R}
    {v : V ⟶ spec R} {w : W ⟶ spec R}
    {f : U ⟶ X} {g : V ⟶ X} {k : W ⟶ U} {l : W ⟶ V}
    (p : f ≫ x = u) (q : k ≫ u = w) (r : g ≫ x = v) (s : l ≫ v = w)
    (e : k ≫ f = l ≫ g) (j z) :
    (A.res k q).f j ((A.res f p).f j z) = (A.res l s).f j ((A.res g r).f j z) := by
  rw [A.res_res,A.res_res,A.res_congr e]

lemma alt_one (C : CoAb) (z : C.X 1)
    (h : ∀ α β : Δ 1 2, C.map α z = C.map β z) :
    C.alt 1 z = 0 := by
  rw [CoAb.alt_apply,Finset.sum_range_succ,Finset.sum_range_one,
    h _ (.δ 1 1)]
  simp [sgn]

lemma d_one (C : CoCx) (j) (z : (C.c 1).X j)
    (h : ∀ α β : Δ 1 2, (C.map α).f j z = (C.map β).f j z) :
    (C.bix.d 0).f j z = 0 :=
  alt_one (C.row j) z h

def via (h : Reach x) :
    Bix.Augment (A.val Y.u) ((watch x A).simplex s).bix where
  map := seed A L
  d j z := d_one _ j _ fun α β ↦ funext fun w ↦
    tick_both A h (L _) (tile_take _ w α) (L _) (tile_take _ w β) j z

def back (r : Return L) : ((watch x A).simplex s).Hom
    ((A.pull r.Z.u).cech r.P) where
  hom _ := Cx.Pi.lift (fun w ↦ (A.res (r.f w) (r.over w)).comp (Cx.Pi.eval (label r.l w)))
  comm α j z := by
    funext w
    exact res_square A (r.over _) rfl rfl (r.over w)
      (r.face w α) j (z ((label r.l w).take α))

lemma next_via (h : Reach x) {t} (g : s ≤ t) (j z) :
    ((watch x A).next g).total.f j ((via A L h).total.f j z) =
      (via A (L.next g) h).total.f j z := by
  rw [Bix.Augment.total_f,CoCx.Hom.total,Bix.Hom.total_single,Bix.Augment.total_f]
  refine congrArg _ (funext fun w ↦ ?_)
  exact tick_raise A (L _) (tile_restrict _ g w) j z

lemma tick_base {D : Patch x.range} (a : Hit x Y D) (j z) :
    (tick A a).f j ((A.ρ Y.u).f j z) =
      ((watch x A).r (show root _ ≤ D from D.property)).f j
        ((A.ρ (place x _)).f j z) :=
  (A.res_ρ _ a.over j z).trans
    (A.res_ρ (sub (show root _ ≤ D from D.property))
      (u := place x _) (v := place x D) rfl j z).symm

def dock (x : R →+* Ω) (A : Coeff (spec R)) (s) :
    A.Ob.Hom ((watch x A).simplex s).total :=
  ((watch x A).simplex s).aug.comp
    (((watch x A).send s).comp (A.ρ (place x _)))

lemma dock_via (h : Reach x) (j z) :
    (via A L h).total.f j ((A.ρ Y.u).f j z) =
      (dock x A s).f j z := by
  rw [dock,Cx.Hom.comp_f,AddMonoidHom.comp_apply,CoCx.aug,
    Bix.Augment.total_f,Bix.Augment.total_f]
  refine congrArg _ (funext fun w ↦ ?_)
  exact tick_base A (L w) j z

lemma sprout_dock (x : R →+* Ω) (A : Coeff (spec R)) (s j z) :
    (sprout x A).f j z =
      ((watch x A).stream.ι s).total.f j ((dock x A s).f j z) :=
  (watch x A).dk_eq s j ((A.ρ (place x _)).f j z)

lemma back_via (h : Reach x) (r : Return L) (j z) :
    (back A L r).total.f j ((via A L h).total.f j z) =
      ((A.pull r.Z.u).aug r.P).f j ((A.res _ r.e.over).f j z) := by
  rw [Bix.Augment.total_f, CoCx.Hom.total, Bix.Hom.total_single,
    Coeff.aug_f]
  refine congrArg _ (funext fun w ↦ ?_)
  exact res_square A (L (label r.l w)).over (r.over w) r.e.over rfl
    (r.overY w) j z

def send (h : Reach x) : (A.val Y.u).Hom (watch x A).Ωlim.total :=
  ((watch x A).stream.ι s).total.comp (via A L h).total

lemma send_H (h : Reach x) (j z) :
    (send A L h).H j z =
      ((watch x A).stream.ι s).total.H j ((via A L h).total.H j z) := by
  rw [send,Cx.Hom.comp_H]
  rfl

lemma send_base (h : Reach x) (j z) :
    (send A L h).H j ((A.ρ Y.u).H j z) = (sprout x A).H j z := by
  induction z using Cx.induction
  exact Cx.cls_congr _ ((congrArg _ (dock_via A L h j _)).trans
    (sprout_dock x A s j _).symm)

lemma germ_base (j z) :
    (A.germ Y).H j ((A.ρ Y.u).H j z) =
      (A.η properSite (sp x)).H j z :=
  ((A.colim properSite (sp x)).H j).w
    (show Site.Nhd.self properSite (sp x) ⟶ Y from ⟨Y.u,rfl,Y.w⟩) z

variable (h : Reach x) (d : A.Descent zariski)
include d

lemma kill_via {j z} (e : (via A L h).total.H j z = 0) :
    (A.germ Y).H j z = 0 := by
  obtain ⟨r⟩ := h.refine Y L
  have ez : (A.res _ r.e.over).H j z = 0 := by
    apply (d r.Z.u r.cover j).1
    rw [← Cx.comm_H (back_via A L h r),e,map_zero,map_zero]
  exact (((A.colim properSite (sp x)).H j).w r.e z).symm.trans
    ((congrArg _ ez).trans (map_zero _))

lemma kill_send {j z} (e : (send A L h).H j z = 0) :
    (A.germ Y).H j z = 0 := by
  rw [send_H] at e
  obtain ⟨t,g,c⟩ := ((watch x A).stream.colim_tot.H j).kill _ e
  apply kill_via A (L.next g.le) h d
  have a :
      ((watch x A).stream.r g).total.comp (via A L h).total = (via A (L.next g.le) h).total := by
    ext; exact next_via ..
  rw [← a,Cx.Hom.comp_H]
  exact c

include h

/-- Bridge to a proper stalk. -/
lemma relay {C : Cx} (f : C.Hom A.Ob)
    (q : ((sprout x A).comp f).QI) :
    ((A.η properSite (sp x)).comp f).QI := by
  intro j
  specialize q j
  rw [Cx.Hom.comp_H] at *
  have c := (A.colim properSite (sp x)).H j
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z e
    apply q.1
    rw [map_zero]
    obtain ⟨Y,g,k⟩ := c.kill (f.H j z)
      (show (A.η properSite (sp x)).H j _ = 0 from e)
    obtain ⟨s,L⟩ := h.finds Y
    have p : (A.ρ Y.u).H j (f.H j z) = 0 := by
      have ge : g.map = Y.u := g.over
      have eq : A.ρ Y.u = A.res g.map g.over := A.res_congr ge.symm (e := rfl)
      rw [eq]; exact k
    rw [AddMonoidHom.comp_apply,← send_base A L.some h,p,map_zero]
  · intro z
    obtain ⟨Y,y,rfl⟩ := c.rep z
    obtain ⟨s,⟨L⟩⟩ := h.finds Y
    obtain ⟨a,eq⟩ := q.2 ((send A L h).H j y)
    refine ⟨a,?_⟩
    rw [AddMonoidHom.comp_apply,← germ_base (Y := Y),← sub_eq_zero,← map_sub]
    exact kill_send A L h d (by rw [map_sub,send_base]; exact sub_eq_zero.mpr eq)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge

