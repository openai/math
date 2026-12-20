module

public import Mathlib.Algebra.Exact.Basic

/-!
# Elementary long exact sequence

Internal API for the resolution computing cohomology. We use explicit
elements and allow any model for the cohomology groups (not necessarily
quotient types), to keep degree zero definitionally equal to sections.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Function
namespace OAI.NumberTheory.BSD.AG.Godement

universe u

/-- A nonnegative complex with specified cohomology groups. We use a relation
`Rep x h` saying `x` is a cocycle representing `h` to simplify reasoning about
connecting maps in exact sequences of complexes. -/
structure CX where
  C : ℕ → Type u
  [addC : ∀ n, AddCommGroup (C n)]
  d {n} : C n →+ C (n+1)
  H : ℕ → Type u
  [addH : ∀ n, AddCommGroup (H n)]
  Rep {n} : C n → H n → Prop
  cycles {n} (x : C n) : d x = 0 ↔ ∃ h, Rep x h
  lifts {n} (h : H n) : ∃ x, Rep x h
  add {n x y} {a b : H n} : Rep x a → Rep y b → Rep (x+y) (a+b)
  neg {n x} {a : H n} : Rep x a → Rep (-x) (-a)
  uniq {n x} {a b : H n} : Rep x a → Rep x b → a = b
  boundary_zero {x : C 0} : Rep x 0 → x = 0
  boundary {n} {y : C (n+1)} : Rep y 0 ↔ ∃ x, d x = y

namespace CX
attribute [instance] addC addH
variable (A : CX.{u})


theorem closed {n x} {a : A.H n} (h : A.Rep x a) : A.d x = 0 :=
  (A.cycles _).mpr ⟨_,h⟩

theorem sub {n x y} {a b : A.H n} (h : A.Rep x a) (g : A.Rep y b) :
    A.Rep (x-y) (a-b) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact A.add h (A.neg g)

theorem zero {n} : A.Rep (0 : A.C n) 0 := by
  obtain ⟨x,h⟩ := A.lifts (0 : A.H n)
  simpa using A.sub h h

theorem d_rep {n} (x : A.C n) : A.Rep (A.d x) 0 := A.boundary.mpr ⟨x,rfl⟩
theorem dd {n} (x : A.C n) : A.d (A.d x) = 0 := A.closed (A.d_rep _)

structure Map (A B : CX.{u}) where
  c {n} : A.C n →+ B.C n
  comm {n} (x : A.C n) : B.d (c x) = c (A.d x)

variable {A} {B D : CX.{u}}

namespace Map
variable (f : Map A B) (g : Map B D)

theorem rep_zero {n} {x : A.C n} (h : A.Rep x 0) : B.Rep (f.c x) 0 := by
  cases n with
  | zero => rw [A.boundary_zero h, map_zero]; exact B.zero
  | succ n =>
    obtain ⟨y,rfl⟩ := A.boundary.mp h
    rw [← f.comm]
    exact B.d_rep _


theorem exists_h {n} (a : A.H n) : ∃ b : B.H n, ∀ x, A.Rep x a → B.Rep (f.c x) b := by
  obtain ⟨x,h⟩ := A.lifts a
  obtain ⟨b,hb⟩ := (B.cycles (f.c x)).mp (by rw [f.comm, A.closed h, map_zero])
  refine ⟨b, fun y hy => ?_⟩
  have : A.Rep (y-x) 0 := by simpa using A.sub hy h
  simpa using B.add (f.rep_zero this) hb

def h {n} : A.H n →+ B.H n where
  toFun a := (f.exists_h a).choose
  map_zero' := B.uniq ((f.exists_h _).choose_spec _ A.zero) (by rw [map_zero]; exact B.zero)
  map_add' a b := by
    obtain ⟨x,hx⟩ := A.lifts a
    obtain ⟨y,hy⟩ := A.lifts b
    apply B.uniq ((f.exists_h _).choose_spec _ (A.add hx hy))
    rw [map_add]
    exact B.add ((f.exists_h a).choose_spec _ hx) ((f.exists_h b).choose_spec _ hy)

theorem rep {n x} {a : A.H n} (hx : A.Rep x a) : B.Rep (f.c x) (f.h a) :=
  (f.exists_h a).choose_spec x hx

theorem h_congr {n} (f' : Map A B) (hc : ∀ x : A.C n, f.c x = f'.c x) (a : A.H n) :
    f.h a = f'.h a := by
  obtain ⟨x,hx⟩ := A.lifts a
  apply B.uniq (f.rep hx)
  rw [hc]; exact f'.rep hx


theorem h_comp {n} (j : Map A D) (hc : ∀ x : A.C n, g.c (f.c x) = j.c x)
    (a : A.H n) : g.h (f.h a) = j.h a := by
  obtain ⟨x,hx⟩ := A.lifts a
  apply D.uniq (g.rep (f.rep hx))
  rw [hc]; exact j.rep hx

end Map

/-- A short exact sequence on cochains. -/
structure SE (f : Map A B) (g : Map B D) : Prop where
  inj {n} : Injective (@Map.c _ _ f n)
  exact {n} : Exact (@Map.c _ _ f n) g.c
  surj {n} : Surjective (@Map.c _ _ g n)

namespace SE
variable {f : Map A B} {g : Map B D} (s : SE f g)
include s

theorem lift {n z} {a : D.H n} (hz : D.Rep z a) :
    ∃ y x b, g.c y = z ∧ f.c x = B.d y ∧ A.Rep x b := by
  obtain ⟨y,rfl⟩ := s.surj z
  obtain ⟨x,hx⟩ := (s.exact _).mp (g.comm y ▸ D.closed hz)
  obtain ⟨b,hb⟩ := (A.cycles x).mp (by
    apply s.inj
    rw [← f.comm, hx, B.dd, map_zero])
  exact ⟨y,x,b,rfl,hx,hb⟩


theorem adjust {n} {y : B.C n} (hy : D.Rep (g.c y) 0) :
    ∃ x, B.Rep (y - f.c x) 0 := by
  cases n with
  | zero =>
    obtain ⟨x,rfl⟩ := (s.exact _).mp (D.boundary_zero hy)
    exact ⟨x,by rw [sub_self]; exact B.zero⟩
  | succ n =>
    obtain ⟨z,hz⟩ := D.boundary.mp hy
    obtain ⟨w,rfl⟩ := s.surj z
    obtain ⟨x,hx⟩ := (s.exact (y-B.d w)).mp (by
      rw [map_sub, ← g.comm, hz, sub_self])
    exact ⟨x,by rw [hx, sub_sub_cancel]; exact B.d_rep _⟩

theorem link_zero {n} {y : B.C n} {x : A.C (n+1)}
    (hy : D.Rep (g.c y) 0) (hx : f.c x = B.d y) : A.Rep x 0 := by
  obtain ⟨w, hw⟩ := s.adjust hy
  apply A.boundary.mpr
  refine ⟨w, s.inj ?_⟩
  have h := B.closed hw
  rw [map_sub, sub_eq_zero, f.comm] at h
  exact h.symm.trans hx.symm


theorem exists_connect {n} (a : D.H n) : ∃ b : A.H (n+1),
    ∀ y x, D.Rep (g.c y) a → f.c x = B.d y → A.Rep x b := by
  obtain ⟨z,hz⟩ := D.lifts a
  obtain ⟨y,x,b,rfl,hx,hb⟩ := s.lift hz
  refine ⟨b, fun y' x' hz' hx' => ?_⟩
  have hy : D.Rep (g.c (y'-y)) 0 := by simpa using D.sub hz' hz
  have hd : f.c (x'-x) = B.d (y'-y) := by rw [map_sub, map_sub, hx', hx]
  simpa using A.add (s.link_zero hy hd) hb

def connect {n} : D.H n →+ A.H (n+1) where
  toFun a := (s.exists_connect a).choose
  map_zero' := by
    have := (s.exists_connect (0 : D.H n)).choose_spec 0 0
      (by rw [map_zero]; exact D.zero) (by rw [map_zero,map_zero])
    exact A.uniq this A.zero
  map_add' a a' := by
    obtain ⟨z,hz⟩ := D.lifts a
    obtain ⟨z',hz'⟩ := D.lifts a'
    obtain ⟨y,x,b,rfl,hx,-⟩ := s.lift hz
    obtain ⟨y',x',b',rfl,hx',-⟩ := s.lift hz'
    exact A.uniq ((s.exists_connect _).choose_spec (y+y') (x+x')
      (by rw [map_add]; exact D.add hz hz') (by rw [map_add,map_add,hx,hx']))
      (A.add ((s.exists_connect _).choose_spec _ _ hz hx)
        ((s.exists_connect _).choose_spec _ _ hz' hx'))


theorem relate {n y x} {a : D.H n} (hy : D.Rep (g.c y) a)
    (hx : f.c x = B.d y) : A.Rep x (s.connect a) :=
  (s.exists_connect _).choose_spec _ _ hy hx

theorem hinj : Injective (@Map.h _ _ f 0) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨x,hx⟩ := A.lifts a
  have hy := f.rep hx
  rw [ha] at hy
  have := B.boundary_zero hy
  have hx0 : x = 0 := s.inj (this.trans (map_zero _).symm)
  rw [hx0] at hx
  exact A.uniq hx A.zero

theorem exact_f {n} : Exact s.connect (@Map.h _ _ f (n+1)) := by
  intro a
  constructor
  · intro ha
    obtain ⟨x,hx⟩ := A.lifts a
    have hy := f.rep hx
    rw [ha] at hy
    obtain ⟨y,hy⟩ := B.boundary.mp hy
    obtain ⟨b,hb⟩ := (D.cycles (g.c y)).mp (by
      rw [g.comm, hy]
      exact (s.exact _).mpr ⟨x,rfl⟩)
    exact ⟨b,A.uniq (s.relate hb hy.symm) hx⟩
  · rintro ⟨b,rfl⟩
    obtain ⟨z,hz⟩ := D.lifts b
    obtain ⟨y,x,_,rfl,hx,-⟩ := s.lift hz
    apply B.uniq (f.rep (s.relate hz hx))
    rw [hx]; exact B.d_rep _


theorem exact_g {n} : Exact f.h (@Map.h _ _ g n) := by
  intro b
  constructor
  · intro hb
    obtain ⟨y,hy⟩ := B.lifts b
    obtain ⟨x,hx⟩ := s.adjust (y:=y) (by rw [← hb]; exact g.rep hy)
    replace hx : B.Rep (f.c x) b := by simpa using B.sub hy hx
    obtain ⟨a,ha⟩ := (A.cycles x).mp (by
      apply s.inj; rw [map_zero, ← f.comm, B.closed hx])
    exact ⟨a,B.uniq (f.rep ha) hx⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨x,hx⟩ := A.lifts a
    apply D.uniq (g.rep (f.rep hx))
    rw [(s.exact _).mpr ⟨x,rfl⟩]
    exact D.zero

theorem exact_conn {n} : Exact (@Map.h _ _ g n) s.connect := by
  intro a
  constructor
  · intro ha
    obtain ⟨z,hz⟩ := D.lifts a
    obtain ⟨y,x,_,rfl,hx,-⟩ := s.lift hz
    have := s.relate hz hx
    rw [ha] at this
    obtain ⟨t,rfl⟩ := A.boundary.mp this
    obtain ⟨b,hb⟩ := (B.cycles (y-f.c t)).mp (by
      rw [map_sub, f.comm, hx, sub_self])
    refine ⟨b,D.uniq (g.rep hb) ?_⟩
    rw [map_sub, (s.exact _).mpr ⟨t,rfl⟩, sub_zero]; exact hz
  · rintro ⟨b,rfl⟩
    obtain ⟨y,hy⟩ := B.lifts b
    exact A.uniq (s.relate (g.rep hy) (by rw [map_zero, B.closed hy])) A.zero


theorem natural {A' B' D' : CX.{u}} {f' : Map A' B'} {g' : Map B' D'}
    (s' : SE f' g') (e : Map A A') (i : Map B B') (j : Map D D')
    (h₁ : ∀ {n} (x : A.C n), i.c (f.c x) = f'.c (e.c x))
    (h₂ : ∀ {n} (y : B.C n), j.c (g.c y) = g'.c (i.c y))
    {n} (a : D.H n) :
    e.h (s.connect a) = s'.connect (j.h a) := by
  obtain ⟨z,hz⟩ := D.lifts a
  obtain ⟨y,x,_,rfl,hx,-⟩ := s.lift hz
  exact A'.uniq (e.rep (s.relate hz hx)) (s'.relate (h₂ y ▸ j.rep hz)
    (by rw [← h₁, hx, i.comm]))

end SE


def prod (A B : CX.{u}) : CX where
  C n := A.C n × B.C n
  H n := A.H n × B.H n
  d := A.d.prodMap B.d
  Rep x h := A.Rep x.1 h.1 ∧ B.Rep x.2 h.2
  cycles x := by
    constructor
    · intro h
      obtain ⟨a,ha⟩ := (A.cycles _).mp (congrArg Prod.fst h)
      obtain ⟨b,hb⟩ := (B.cycles _).mp (congrArg Prod.snd h)
      exact ⟨(a,b),ha,hb⟩
    · rintro ⟨_,ha,hb⟩
      exact Prod.ext (A.closed ha) (B.closed hb)
  lifts h := by
    obtain ⟨x,hx⟩ := A.lifts h.1
    obtain ⟨y,hy⟩ := B.lifts h.2
    exact ⟨(x,y),hx,hy⟩
  add f g := ⟨A.add f.1 g.1, B.add f.2 g.2⟩
  neg f := ⟨A.neg f.1, B.neg f.2⟩
  uniq f g := Prod.ext (A.uniq f.1 g.1) (B.uniq f.2 g.2)
  boundary_zero f := Prod.ext (A.boundary_zero f.1) (B.boundary_zero f.2)
  boundary := by
    intro n y
    constructor
    · intro f
      obtain ⟨x,hx⟩ := A.boundary.mp f.1
      obtain ⟨y,hy⟩ := B.boundary.mp f.2
      exact ⟨(x,y),Prod.ext hx hy⟩
    · rintro ⟨_,rfl⟩
      exact ⟨A.d_rep _, B.d_rep _⟩


namespace Map

def pair (f : Map A B) (g : Map A D) : Map A (B.prod D) where
  c := f.c.prod g.c
  comm x := Prod.ext (f.comm x) (g.comm x)

theorem pair_h (f : Map A B) (g : Map A D) {n} (a : A.H n) :
    (f.pair g).h a = (f.h a, g.h a) := by
  obtain ⟨x,hx⟩ := A.lifts a
  exact (B.prod D).uniq ((f.pair g).rep hx) ⟨f.rep hx, g.rep hx⟩

def diff (f : Map A D) (g : Map B D) : Map (A.prod B) D where
  c := f.c.comp (AddMonoidHom.fst _ _) - g.c.comp (AddMonoidHom.snd _ _)
  comm x := by
    change D.d (f.c _ - g.c _) = _
    rw [map_sub, f.comm, g.comm]
    rfl

theorem diff_h (f : Map A D) (g : Map B D) {n} (a : (A.prod B).H n) :
    (f.diff g).h a = f.h a.1 - g.h a.2 := by
  obtain ⟨x,hx⟩ := (A.prod B).lifts a
  exact D.uniq ((f.diff g).rep hx) (D.sub (f.rep hx.1) (g.rep hx.2))

def product {D' : CX.{u}} (f : Map A D) (g : Map B D') :
    Map (A.prod B) (D.prod D') where
  c := f.c.prodMap g.c
  comm x := Prod.ext (f.comm x.1) (g.comm x.2)

end Map

end CX
end OAI.NumberTheory.BSD.AG.Godement
