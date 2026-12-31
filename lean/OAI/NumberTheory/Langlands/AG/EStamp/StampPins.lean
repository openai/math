module

public import OAI.NumberTheory.Langlands.AG.EStamp.StampOps
public import OAI.NumberTheory.Langlands.AG.GD.Cart
public import OAI.NumberTheory.Langlands.Fpqc
import OAI.NumberTheory.Langlands.HasRankExact

/-!
# A patching construction for stamps

We prepare gluing over two opens. Our use case needs compatibility only on
the intersection where the stamps are *units*, so the gluing is automatic.
To use the fpqc descent for stamps, form the groupoid restricted to the
binary disjoint union (presheaf disjoint union). Build the stamp there.
The action between opposite opens now encodes the gluing isomorphism.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.EStamp

open _root_.CategoryTheory Space Function

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
  {A B : CommAlgCat.{0} k}

lemma bijective_off (s : EStamp G) (x : X A)
    (hx : ∀ p, point x p ∉ s.supp) : Bijective (s.e.hom.app x) := by
  have h := (s.ideal.val_eq_top x).mpr (fun p => not_not.mp (hx p))
  have surj : Surjective (s.e.hom.appL x) := by
    intro y
    change y ∈ s.ideal.val x
    rw [h]; trivial
  exact ⟨(s.L.isLine x).injective_of_surjective (f := s.e.hom.appL x) (HasRank.self A) surj, surj⟩

/-- Two stable open patches covering X. -/
structure Pins (G : GD X) where
  u : Bool → Set X.Pt
  stable (i) : G.Stable (u i)
  open' (i) : IsOpen (u i)
  covers (t : X.Pt) : ∃ i, t ∈ u i

namespace Pins


variable (p : Pins G)

@[ext]
structure Dot (A : CommAlgCat.{0} k) where
  i : Bool
  v : X A
  ok : ∀ t, point v t ∈ p.u i

def board : Space k where
  obj := Dot p
  map φ x := ⟨x.i, X.map φ x.v, fun _ => by rw [point_map]; exact x.ok _⟩
  map_id _ := Dot.ext rfl (X.map_id _)
  map_comp _ _ _ := Dot.ext rfl (X.map_comp ..)

def proj : p.board ⟶ X where
  app x := x.v
  naturality _ _ := rfl

lemma surj : FpqcSurj p.proj := by
  have h : ZarJoint (fun i => (X.onSet (p.u i)).ι) := .of_open
    (fun i => openImm_onSet (p.open' i))
    (fun x => by simp_rw [range_ptMap_onSet]; exact p.covers _)
  intro A x
  refine (h.fpqc x).mono ?_
  rintro _ _ ⟨i,y,e⟩
  exact ⟨⟨i,y.1,y.2⟩,e⟩

abbrev g := G.restrict p.proj
abbrev m := G.restrictMap p.proj

def ink (i) : (X.onSet (p.u i)).space ⟶ p.board where
  app x := ⟨i,x.1,x.2⟩
  naturality _ _ := rfl

def jot (i) : GD.Map (G.onSet (p.u i)) p.g (p.ink i) :=
  (G.onSetMap _).lift _ rfl


variable {p} {x y : p.board A} {a : p.g.arr A}

def Overlap (x : p.board A) : Prop :=
  ∀ t i, point x.v t ∈ p.u i

lemma mem_iff (e : p.g.Edge a x y) (t) (i) :
    point x.v t ∈ p.u i ↔ point y.v t ∈ p.u i := by
  have h := p.stable i (point (p.m.arr.app a) t)
  rw [ptMap_point,ptMap_point,(e.push p.m).src,(e.push p.m).tgt] at h
  exact h

lemma Overlap.go (h : Overlap x) (e : p.g.Edge a x y) : Overlap y :=
  fun t i => (mem_iff e t i).mp (h ..)

lemma cross (e : p.g.Edge a x y) (ne : x.i ≠ y.i) : Overlap y := by
  intro t i
  have : i = x.i ∨ i = y.i := by
    cases i <;> cases hx : x.i <;> cases hy : y.i <;> simp_all
  rcases this with h|h <;> subst i
  · exact (mem_iff e ..).mp (x.ok _)
  · exact y.ok _

/-- A stamp is safe for patching if trivial on the intersection. -/
def Safe (p : Pins G) (s : EStamp G) : Prop :=
  Disjoint (p.u false ∩ p.u true) s.supp

lemma Safe.bij {s : EStamp G} (hs : p.Safe s) (h : Overlap x) :
    Bijective (s.e.hom.app x.v) :=
  s.bijective_off _ fun _ hu => Set.disjoint_left.mp hs ⟨h .., h ..⟩ hu


variable (p) (s : Bool → EStamp G)

def slide {v : X A} {w : X B} (φ : A ⟶ B) (e : X.map φ v = w)
    {i j : Bool} (h : i = j) :
    (s i).L.sheaf.val.obj v →ₛₗ[(φ.hom : A →+* B)] (s j).L.sheaf.val.obj w :=
  by subst j; exact (s i).L.sheaf.val.mapL φ e

def sheaf : QC p.board :=
  .mk'
    (fun x => (s x.i).L.sheaf.val.obj x.v)
    (fun φ h => slide s φ (congrArg Dot.v h) (congrArg Dot.i h))
    (fun x m => (s x.i).L.sheaf.val.map_id x.v m)
    (by rintro _ _ _ x _ _ φ ψ rfl rfl m; exact (s x.i).L.sheaf.val.map_map φ ψ rfl rfl m)
    (by rintro _ _ x _ φ rfl; exact (s x.i).L.sheaf.val.isBC φ rfl)

def stampMap : p.sheaf s ⟶ QC.unit p.board :=
  QC.Hom.mk'
    (fun x => (s x.i).e.hom.appL x.v)
    (by rintro _ _ x _ φ rfl m; exact (s x.i).e.hom.naturality φ rfl m)


def slideAct {v w : X A} {a : G.arr A} (e : G.Edge a v w)
    {i j : Bool} (h : i = j) :
    (s i).L.sheaf.val.obj v ≃ₗ[A] (s j).L.sheaf.val.obj w :=
  by subst j; exact (s i).L.sheaf.actEquiv e

variable {p s} (h : ∀ i, p.Safe (s i))

def pass (g : Overlap x) : (p.sheaf s).obj x ≃ₗ[A] A :=
  LinearEquiv.ofBijective ((p.stampMap s).appL x) ((h x.i).bij g)

def slideEdge (e : p.g.Edge a x y) :
    (p.sheaf s).obj x ≃ₗ[A] (p.sheaf s).obj y :=
  if eq : x.i = y.i then slideAct s (e.push p.m) eq
  else (pass h (cross e.inv (Ne.symm eq))).trans (pass h (cross e eq)).symm

set_option backward.isDefEq.respectTransparency.types false in
lemma slide_stamp (e : p.g.Edge a x y) (m) :
    (p.stampMap s).app y (slideEdge h e m) = (p.stampMap s).app x m := by
  unfold slideEdge
  split
  next eq =>
    rcases x with ⟨i,v,-⟩
    rcases y with ⟨j,w,-⟩
    change i = j at eq; subst j
    exact (s i).e.app_act (e.push p.m) m
  next ne =>
    exact (pass h (cross e ne)).apply_symm_apply _


lemma slide_slide {z : p.board A} {b c : p.g.arr A}
    (e : p.g.Edge a x y) (f : p.g.Edge b y z) (k : p.g.Edge c x z)
    (w : p.g.comp a b (e.link f) = c) (m) :
    slideEdge h f (slideEdge h e m) = slideEdge h k m := by
  by_cases hz : Overlap z
  · have hi : Injective ((p.stampMap s).app z) := (pass h hz).injective
    apply hi
    rw [slide_stamp,slide_stamp,slide_stamp]
  have i : x.i = z.i := by by_contra n; exact hz (cross k n)
  have j : y.i = z.i := by by_contra n; exact hz (cross f n)
  erw [slideEdge,dite_eq_left j,slideEdge,dite_eq_left (i.trans j.symm),slideEdge,dite_eq_left i]
  rcases x with ⟨l,_,_⟩
  rcases y with ⟨r,_,_⟩
  rcases z with ⟨t,_,_⟩
  dsimp at i j
  subst l; subst r; subst c
  exact (s t).L.sheaf.act_act _ _ _ (p.m.comp ..).symm m

lemma map_slide (φ : A ⟶ B) (e : p.g.Edge a x y) (m) :
    (p.sheaf s).map φ rfl (slideEdge h e m) =
    slideEdge h (e.map φ) ((p.sheaf s).map φ rfl m) := by
  by_cases i : x.i = y.i
  · have j : (p.board.map φ x).i = (p.board.map φ y).i := i
    erw [slideEdge,dite_eq_left i,slideEdge,dite_eq_left j]
    rcases x with ⟨t,_,_⟩
    rcases y with ⟨r,_,_⟩
    dsimp at i; subst r

    exact (s t).L.sheaf.map_act φ (e.push p.m) ((e.map φ).push p.m)
      rfl rfl rfl m
  · have hi : Injective ((p.stampMap s).app (p.board.map φ y)) :=
      (pass h (cross (e.map φ) i)).injective
    apply hi
    rw [slide_stamp,(p.stampMap s).naturality,(p.stampMap s).naturality,slide_stamp]

def meld : EStamp p.g where
  L := {
    sheaf := {
      val := p.sheaf s
      act e := (slideEdge h e).toLinearMap
      act_bij e := (slideEdge h e).bijective
      act_act e f g := slide_slide h e f g
      map_act φ e _ hx hy w m := by cases hx; cases hy; cases w; exact map_slide h φ e m
    }
    isLine _ x := (s x.i).L.isLine x.v
  }
  e := ⟨p.stampMap s, slide_stamp h⟩

lemma meld_jot (i) : (meld h).pull (p.jot i) = (s i).pull (G.onSetMap (p.u i)) := by
  cases i <;> rfl


/-- Isomorphisms also glue, since any equivariance required across the
two opens is automatic under `Safe`. -/
lemma same_pinned {r s : EStamp G} (hs : p.Safe s)
    (h : ∀ i, (r.pull (G.onSetMap (p.u i))).Same (s.pull (G.onSetMap (p.u i)))) :
    (r.pull p.m).Same (s.pull p.m) := by
  choose e he using h
  let Y (i) := G.onSet (p.u i)
  let q (i) := (EQC.forget (Y i)).mapIso (e i)
  let a : (r.pull p.m).L.sheaf.val ≅ (s.pull p.m).L.sheaf.val := {
    hom := QC.Hom.mk'
      (fun x => (q x.i).hom.appL ⟨x.v,x.ok⟩)
      (by rintro _ _ x _ φ rfl m; exact (q x.i).hom.naturality (x := ⟨x.v,x.ok⟩) φ rfl m)
    inv := QC.Hom.mk'
      (fun x => (q x.i).inv.appL ⟨x.v,x.ok⟩)
      (by rintro _ _ x _ φ rfl m; exact (q x.i).inv.naturality (x := ⟨x.v,x.ok⟩) φ rfl m)
    hom_inv_id := QC.hom_ext (fun _ x m => QC.inv_hom_app (q x.i) ⟨x.v,x.ok⟩ m)
    inv_hom_id := QC.hom_ext (fun _ x m => QC.hom_inv_app (q x.i) ⟨x.v,x.ok⟩ m)
  }
  have key {A} (x : p.board A) m :
      s.e.hom.app x.v (a.hom.app x m) = r.e.hom.app x.v m :=
    congrArg (fun f => f.hom.app ⟨x.v,x.ok⟩ m) (he x.i)

  refine ⟨EQC.mkIso a ?_, EQC.hom_ext (QC.hom_ext (fun _ x m => key x m))⟩
  intro A x y u g m
  by_cases rxy : x.i = y.i
  · rcases x with ⟨i,v,b⟩
    rcases y with ⟨j,w,c⟩
    change i = j at rxy
    subst j
    let ξ : (Y i).arr A := ⟨⟨v,b⟩,⟨w,c⟩,_,g.push p.m⟩
    exact (e i).hom.app_act (a := ξ) ⟨rfl,rfl⟩ m
  · apply (hs.bij (cross g rxy)).injective
    exact ((key y _).trans (r.e.app_act (g.push p.m) m)).trans
      ((key x m).symm.trans (s.e.app_act (g.push p.m) (a.hom.app x m)).symm)

end Pins
end OAI.NumberTheory.Langlands.AG.EStamp
