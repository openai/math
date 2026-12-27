module

public import OAI.NumberTheory.BirchSwinnertonDyer.TransportCore

/-!
# Tuple spaces over a map

Topological pullback API for tuple spaces of the Čech nerve.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Spray

open Plate

variable {X Y X' Y' X'' Y'' : Type}
variable {p : Y → X} {q : Y' → X'} {r : Y'' → X''}
variable {I J K : Type}

/-- A tuple of points of Y over a point of X. -/
@[ext]
structure Arrayed (p : Y → X) (I : Type) where
  x : X
  v : I → Y
  w : ∀ i, p (v i) = x

/-- Čech tuple of length n+1. -/
abbrev Tuple (p : Y → X) (n : ℕ) := Arrayed p (Fin (n+1))

namespace Arrayed

lemma ext_v [Nonempty I] {t u : Arrayed p I} (e : ∀ i, t.v i = u.v i) : t = u := by
  inhabit I
  exact Arrayed.ext (by rw [← t.w default, ← u.w default, e]) (funext e)

/-- Form tuple at specified base from tuple in the fiber. -/
def over (x : X) (v : I → p ⁻¹' {x}) : Arrayed p I :=
  ⟨x, fun i => v i, fun i => (v i).2⟩

@[simp] lemma over_x (x : X) (v : I → p ⁻¹' {x}) : (over x v).x = x := rfl
@[simp] lemma over_v (x : X) (v : I → p ⁻¹' {x}) (i) : (over x v).v i = v i := rfl

variable (t : Arrayed p I)

def fiber (i : I) : p ⁻¹' {t.x} := ⟨t.v i,t.w i⟩

@[simp] lemma coe_fiber (i : I) : (t.fiber i : Y) = t.v i := rfl

@[simp] lemma over_fiber : over t.x t.fiber = t := rfl

@[elab_as_elim]
lemma over_cases {motive : Arrayed p I → Prop} (h : ∀ x v, motive (over x v)) :
    motive t := h t.x t.fiber

/-- Reindex tuple (e.g., take face of simplex). -/
def sub (j : J → I) : Arrayed p J :=
  ⟨t.x,t.v ∘ j,fun _ => t.w _⟩

@[simp] lemma sub_x (j : J → I) : (t.sub j).x = t.x := rfl
@[simp] lemma sub_v (j : J → I) (i) : (t.sub j).v i = t.v (j i) := rfl
@[simp] lemma sub_id : t.sub id = t := rfl

lemma sub_sub (j : J → I) (k : K → J) : (t.sub j).sub k = t.sub (j ∘ k) := rfl

lemma sub_over (x : X) (v : I → p ⁻¹' {x}) (j : J → I) :
    (over x v).sub j = over x (v ∘ j) := rfl

instance [TopologicalSpace X] [TopologicalSpace Y] : TopologicalSpace (Arrayed p I) :=
  TopologicalSpace.induced (fun t => (t.x,t.v)) inferInstance

variable [TopologicalSpace X] [TopologicalSpace Y] {T : Type*} [TopologicalSpace T]

lemma continuous_iff {f : T → Arrayed p I} :
    Continuous f ↔ Continuous (fun z => (f z).x) ∧ ∀ i, Continuous (fun z => (f z).v i) := by
  refine continuous_induced_rng.trans (continuous_prodMk.trans ?_)
  exact and_congr_right fun _ => continuous_pi_iff

lemma continuous_x : Continuous (x (p := p) (I := I)) := (continuous_iff.mp continuous_id).1

lemma continuous_v (i : I) : Continuous (fun t : Arrayed p I => t.v i) :=
  (continuous_iff.mp continuous_id).2 i

lemma continuous_sub (j : J → I) : Continuous (fun t : Arrayed p I => t.sub j) :=
  continuous_iff.mpr ⟨continuous_x,fun _ => continuous_v _⟩

end Arrayed

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
  [TopologicalSpace X''] [TopologicalSpace Y'']

/-- Map of tuple problems: commutative square of projections.
Topology for use on path components later. The verticals needn't be continuous. -/
@[ext]
structure Boxed (p : Y → X) (q : Y' → X') where
  f : X → X'
  g : Y → Y'
  w : ∀ y, q (g y) = f (p y)
  cf : Continuous f
  cg : Continuous g

namespace Boxed

def id (p : Y → X) : Boxed p p where
  f := _root_.id
  g := _root_.id
  w _ := rfl
  cf := continuous_id
  cg := continuous_id

def comp (t : Boxed q r) (s : Boxed p q) : Boxed p r where
  f := t.f ∘ s.f
  g := t.g ∘ s.g
  w _ := (t.w _).trans (congrArg _ (s.w _))
  cf := t.cf.comp s.cf
  cg := t.cg.comp s.cg


variable (s : Boxed p q) (t : Arrayed p I)

def map : Arrayed q I :=
  ⟨s.f t.x,s.g ∘ t.v,fun _ => (s.w _).trans (congrArg _ (t.w _))⟩

@[simp] lemma map_x : (s.map t).x = s.f t.x := rfl
@[simp] lemma map_v (i) : (s.map t).v i = s.g (t.v i) := rfl
@[simp] lemma id_map : (id p).map t = t := rfl
@[simp] lemma comp_map (r' : Boxed q r) : (r'.comp s).map t = r'.map (s.map t) := rfl

lemma map_sub (j : J → I) : s.map (t.sub j) = (s.map t).sub j := rfl

lemma continuous_map : Continuous (s.map (I := I)) :=
  Arrayed.continuous_iff.mpr ⟨s.cf.comp Arrayed.continuous_x,fun _ =>
    s.cg.comp (Arrayed.continuous_v _)⟩

end Boxed

end BSD.P6.Spray

namespace BSD.Plate.TopPB
open P6.Spray
variable {X Y X' Y' : Type} {p : Y → X} {q : Y' → X'} {I J : Type}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']

variable {f : X → X'} {g : Y → Y'} (h : TopPB g p q f)

def box : Boxed p q :=
  ⟨f,g,h.w,h.continuous_bottom,h.continuous_fst⟩

variable (t : Arrayed q I) (x : X) (e : f x = t.x)

/-- Lift tuple to a new point over old base, via Cartesian square. -/
def sprig (h : TopPB g p q f) (t : Arrayed q I) (x : X) (e : f x = t.x) :
    Arrayed p I :=
  ⟨x, fun i => h.lift (t.v i) x ((t.w i).trans e.symm), fun _ => h.lift_snd ..⟩

@[simp] lemma sprig_x : (h.sprig t x e).x = x := rfl
lemma sprig_v (i) : g ((h.sprig t x e).v i) = t.v i := h.lift_fst _ _ ((t.w i).trans e.symm)
lemma map_sprig : h.box.map (h.sprig t x e) = t :=
  Arrayed.ext e (funext (h.sprig_v t x e))
lemma sub_sprig (j : J → I) : (h.sprig t x e).sub j = h.sprig (t.sub j) x e := rfl

/-- Cartesian square induces Cartesian square of tuple spaces. -/
lemma arrayed (I : Type) :
    TopPB (h.box.map (I := I)) Arrayed.x Arrayed.x f where
  continuous_fst := h.box.continuous_map
  continuous_snd := Arrayed.continuous_x
  continuous_right := Arrayed.continuous_x
  continuous_bottom := h.continuous_bottom
  w _ := rfl
  exists_lift t x e := ⟨_,h.map_sprig t x e.symm,rfl⟩
  ext {t t'} ey ex := Arrayed.ext ex (funext fun i =>
    h.ext (congrArg (fun a => a.v i) ey) ((t.w _).trans (ex.trans (t'.w _).symm)))
  continuous hm hx := Arrayed.continuous_iff.mpr ⟨hx,fun i =>
    h.continuous ((Arrayed.continuous_v i).comp hm) (hx.congr fun _ => (Arrayed.w _ _).symm)⟩


lemma arrayed_sub (j : J → I) :
    TopPB (h.box.map (I := I)) (fun t => t.sub j) (fun t => t.sub j) h.box.map :=
  TopPB.of_bot (by exact h.arrayed I) (h.arrayed J) (Arrayed.continuous_sub j) (fun _ => rfl)

lemma sprig_eq {s : Arrayed p I} (hx : s.x = x) (hg : ∀ i, g (s.v i) = t.v i) :
    h.sprig t x e = s :=
  (h.arrayed I).ext ((h.map_sprig ..).trans
    (Arrayed.ext ((congrArg _ hx).trans e) (funext hg)).symm) hx.symm

lemma sprig_map (s : Arrayed p I) :
    h.sprig (h.box.map s) s.x rfl = s :=
  h.sprig_eq _ _ _ rfl (fun _ => rfl)

lemma continuous_sprig {T : Type} [TopologicalSpace T] {x : T → X} {t : T → Arrayed q I}
    (ht : Continuous t) (hx : Continuous x) (e : ∀ z, f (x z) = (t z).x) :
    Continuous (fun z => h.sprig (t z) (x z) (e z)) :=
  (h.arrayed I).continuous (ht.congr fun z => (h.map_sprig _ _ (e z)).symm) hx

end BSD.Plate.TopPB


namespace BSD.P6.Spray.Tuple

variable {X Y : Type} {p : Y → X}

def pt (p : Y → X) (y : Y) : Tuple p 0 :=
  ⟨p y, fun _ => y, fun _ => rfl⟩

@[simp] lemma pt_x (y : Y) : (pt p y).x = p y := rfl
@[simp] lemma pt_v (y : Y) (i) : (pt p y).v i = y := rfl
@[simp] lemma pt_self (t : Tuple p 0) : pt p (t.v 0) = t :=
  Arrayed.ext_v (fun i => congrArg t.v (by fin_cases i; rfl))

def pair (y z : Y) (h : p y = p z) : Tuple p 1 :=
  ⟨p y, ![y,z], by intro i; fin_cases i; exact rfl; exact h.symm⟩

@[simp] lemma pair_x (y z : Y) (h : p y = p z) : (pair y z h).x = p y := rfl
@[simp] lemma pair_v_zero (y z : Y) (h : p y = p z) : (pair y z h).v 0 = y := rfl
@[simp] lemma pair_v_one (y z : Y) (h : p y = p z) : (pair y z h).v 1 = z := rfl

def triple (a b c : Y) (h : p a = p b) (h' : p b = p c) : Tuple p 2 :=
  ⟨p a, ![a,b,c], by intro i; fin_cases i; exact rfl; exact h.symm; exact (h.trans h').symm⟩

@[simp] lemma triple_x (a b c : Y) (h : p a = p b) (h' : p b = p c) :
    (triple a b c h h').x = p a := rfl

@[simp] lemma triple_v_zero (a b c : Y) (h : p a = p b) (h' : p b = p c) :
    (triple a b c h h').v 0 = a := rfl

@[simp] lemma triple_v_one (a b c : Y) (h : p a = p b) (h' : p b = p c) :
    (triple a b c h h').v 1 = b := rfl

@[simp] lemma triple_v_two (a b c : Y) (h : p a = p b) (h' : p b = p c) :
    (triple a b c h h').v 2 = c := rfl

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Arrayed.eq {I : Type} (t : Arrayed p I) (i j : I) :
    p (t.v i) = p (t.v j) :=
  (t.w i).trans (t.w j).symm

@[simp] lemma pair_self (t : Tuple p 1) : pair _ _ (t.eq 0 1) = t :=
  Arrayed.ext_v (by intro i; fin_cases i <;> rfl)

@[simp] lemma triple_self (t : Tuple p 2) : triple _ _ _ (t.eq 0 1) (t.eq 1 2) = t :=
  Arrayed.ext_v (by intro i; fin_cases i <;> rfl)

lemma pair_eq {a b : Y} {h : p a = p b} {t : Tuple p 1} (ha : a = t.v 0) (hb : b = t.v 1) :
    pair _ _ h = t := by
  subst a b; exact pair_self t

lemma triple_eq {a b c : Y} {h : p a = p b} {h' : p b = p c} {t : Tuple p 2}
    (ha : a = t.v 0) (hb : b = t.v 1) (hc : c = t.v 2) :
    triple _ _ _ h h' = t := by
  subst a b c; exact triple_self t

variable [TopologicalSpace X] [TopologicalSpace Y]

lemma continuous_pt (hp : Continuous p) : Continuous (pt p) :=
  Arrayed.continuous_iff.mpr ⟨hp,fun _ => continuous_id⟩

lemma continuous_pair {T : Type*} [TopologicalSpace T] (hp : Continuous p)
    {a b : T → Y} (ha : Continuous a) (hb : Continuous b) (h : ∀ t, p (a t) = p (b t)) :
    Continuous (fun t => pair (a t) (b t) (h t)) :=
  Arrayed.continuous_iff.mpr ⟨hp.comp ha,by intro i; fin_cases i; exact ha; exact hb⟩

lemma continuous_triple {T : Type*} [TopologicalSpace T] (hp : Continuous p)
    {a b c : T → Y} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (h : ∀ t, p (a t) = p (b t)) (h' : ∀ t, p (b t) = p (c t)) :
    Continuous (fun t => triple (a t) (b t) (c t) (h t) (h' t)) :=
  Arrayed.continuous_iff.mpr ⟨hp.comp ha,by intro i; fin_cases i; exact ha; exact hb; exact hc⟩

def ptHomeo (hp : Continuous p) : Y ≃ₜ Tuple p 0 where
  toFun := pt p
  invFun t := t.v 0
  left_inv _ := rfl
  right_inv := pt_self
  continuous_toFun := continuous_pt hp
  continuous_invFun := Arrayed.continuous_v 0

end BSD.P6.Spray.Tuple

end OAI.NumberTheory.BirchSwinnertonDyer
