module
public import OAI.NumberTheory.BSD.C03.Strong.Accompanies
public import OAI.NumberTheory.BSD.C03.Strong.Ops
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.BSD.Prob.Law.Limits
import OAI.NumberTheory.BSD.Cat.ExactCriteria

/-!
# Diagonal strong extension

Let `P` be an AC transport from a family of arithmetic categories. Given
strong extensions from a common source to these categories, we obtain
a strong extension into P's target, with accompanying data.

Indeed, the image family of any coherent object X is controlled: take a
bundle resolution; images of a bundle form a UI family as strong extensions
preserve slope laws. Hence we can use the coherent transport to form a
diagonal functor. Generic transport gives a compatible functor on generic
objects, also exact and monoidal. For pressure, we use transport of penalized
slope laws for families of cuts.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter Topology

namespace OAI.NumberTheory.BSD.AC.Transport

variable {ι : Type*} {u : Ultrafilter ι}
variable {A : ι → AC} {E B : AC} [∀ i, (A i).Tensor] [E.Tensor] [B.Tensor]
variable (P : Transport u A B)
variable (f : ∀ i, Strong E (A i))

namespace Diag

variable (u)

theorem ui {X : E.Bundle} {Y : ∀ i, (A i).Bundle} (l : ∀ i, (f i).Link X (Y i)) :
    UI u Y := by
  rw [UI, funext fun i => (l i).law_eq]
  exact tendsto_const_nhds.law_ui

theorem ui_root (X : E.Bundle) : UI u (fun i => (f i).bundle X) :=
  ui u f fun i => (f i).root X

variable {u}

theorem admG (X : E.G.Obj) : P.G.adm (fun i => (f i).G.obj X) :=
  P.admG ⟨X.vol, Eventually.of_forall fun i => ((f i).G.vol_obj X).le⟩

theorem admC (X : E.C.Obj) : P.C.adm (fun i => (f i).C.obj X) := by
  apply P.admC.mpr
  obtain ⟨Y, hY, a, ha⟩ := E.exists_cover X
  exact Controlled.of_short
    (ui_root u f (.mkObj E _ (hY.sub a.ker))) (ui_root u f (.mkObj E Y hY))
    (fun i => (f i).C.map a.ker.incl) (fun i => (f i).C.map a)
    (fun i => (f i).C.map_short ⟨a.ker.incl_injective, a.ker.range_incl, ha⟩)

section
variable {C : AddFun E.C B.C} (c : P.C.Accompanies C (fun i => (f i).C))
variable {G : AddFun E.G B.G} (g : P.G.Accompanies G (fun i => (f i).G))

include c in
theorem exactC : C.Exact := by
  apply AddFun.Exact.of_short
  intro X Y Z a b h
  have H := P.short (c.app X) (c.app Y) (c.app Z)
    (fun i => (f i).C.map a) (fun i => (f i).C.map b) (fun i => (f i).C.map_short h)
  rwa [(c.rel_map a).eq, (c.rel_map b).eq] at H

@[implicit_reducible] def map : Map E B where
  G := G
  C := C
  exactG := g.exact
  exactC := exactC P f c
  sq := P.square.outer c g (fun i => (f i).sq)
  free {X} h := P.free (ui_root u f (.mkObj E X h)) (c.app X)

theorem presDegree : (map P f c g).PresDegree where
  degree_obj X := by
    have h := P.tendsto_degree (c.app X)
    simp only [Map.degree_obj] at h
    exact tendsto_nhds_unique h tendsto_const_nhds

theorem presTilt : (map P f c g).PresTilt := by
  let F := map P f c g
  apply Map.presTilt_of_exists
  intro X t p
  let x := F.bundle X
  let l : F.Link X x := F.root X
  let Y i := (f i).bundle X
  let k : ∀ i, (f i).Link X (Y i) := fun i => (f i).root X
  let b : P.Link Y x :=
    ⟨ui_root u f X, c.app X.obj, g.app X.fiber,
      ((P.square.fits_outer c g (fun i => (f i).sq)).outer_iff_right
        (fun i => (k i).comm) (c.compat_app _) (g.compat_app _)).mp l.comm⟩
  let q (U : X.Cut) i := (k i).fiber.cut U
  have e : (fun U => b.fiber.cut (q U)) = l.fiber.cut :=
    funext fun U => (g.compat_app X.fiber).cut U

  have law : (x.D.penalize (p.push l.fiber.cut)).law = (X.D.penalize p).law := by
    have h := b.tendsto_penalized (p.push q)
    simp only [Penalty.push_push, e] at h
    rw [funext (fun i => (k i).penalize_law p)] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  refine ⟨x, l, ?_⟩
  unfold Degree.pressure
  rw [← (x.closed_D.penalize _).call_law, law, (X.closed_D.penalize p).call_law]

variable [C.Monoidal] [G.Monoidal]

@[implicit_reducible]
def strong (hc : c.IsMonoidal) (hg : g.IsMonoidal) : Strong E B where
  toMap := map P f c g
  monoidal := {
    monoidalC := show C.Monoidal from inferInstance
    monoidalG := show G.Monoidal from inferInstance
    monoidalSq := P.monoidalSquare.outer (H := E.η) (t := c) (b := g)
      (fun i => (f i).sq) hc hg
      fun i => (f i).monoidal_sq
  }
  volG := g.vol P.limit
  presDegree := presDegree P f c g
  presTilt := presTilt P f c g

@[implicit_reducible]
def accompanies (hc : c.IsMonoidal) (hg : g.IsMonoidal) :
    P.Accompanies (strong P f c g hc hg) f where
  G := g
  C := c
  monoidalG := hg
  monoidalC := hc
  fits := P.square.fits_outer _ _ _
  ui l := ui u f l

end
end Diag

/-- Lift termwise strong extensions through transport. -/
@[implicit_reducible] def diag : Strong E B :=
  Diag.strong P f
    (P.C.diagAccompanies _ (Diag.admC P f)) (P.G.diagAccompanies _ (Diag.admG P f))
    (P.C.diag_isMonoidal ..) (P.G.diag_isMonoidal ..)

@[implicit_reducible] def diagAccompanies : P.Accompanies (P.diag f) f :=
  Diag.accompanies P f
    (P.C.diagAccompanies _ (Diag.admC P f)) (P.G.diagAccompanies _ (Diag.admG P f))
    (P.C.diag_isMonoidal ..) (P.G.diag_isMonoidal ..)

section

variable (T : Transport u (fun _ => E) B)

/-- Constant embedding. -/
@[implicit_reducible] def diagId : Strong E B :=
  T.diag fun _ => Strong.id E

@[implicit_reducible] def diagIdAccompanies :
    T.Accompanies T.diagId (fun _ => Strong.id E) :=
  T.diagAccompanies _

end

namespace Accompanies

variable {P f} {F : Strong E B} (d : P.Accompanies F f)
variable {D : AC} [D.Tensor] (H : Strong D E)

/-- Whisker a diagonal identification with another strong map. -/
@[implicit_reducible]
def pre : P.Accompanies (F.comp H) (fun i => (f i).comp H) where
  C := d.C.pre H.C
  G := d.G.pre H.G
  monoidalC := d.monoidalC.pre H.C
  monoidalG := d.monoidalG.pre H.G
  ui l := Diag.ui u _ l
  fits := ⟨fun X => (d.fits.rel (H.C.obj X)).trans (d.G.rel_mapIso (H.sq.app X))⟩

theorem Compat.pre {d : P.Accompanies F f} {H : Strong D E}
    {X : E.Bundle} {Y : ∀ i, (A i).Bundle} {x : B.Bundle} {W : D.Bundle}
    {l : ∀ i, (f i).Link X (Y i)} {r : F.Link X x} {b : P.Link Y x}
    (h : d.Compat l r b) (k : H.Link W X) :
    (d.pre H).Compat (fun i => (l i).comp k) (r.comp k) b :=
  ⟨h.obj.pre k.obj, h.fiber.pre k.fiber⟩

end Accompanies

end OAI.NumberTheory.BSD.AC.Transport
