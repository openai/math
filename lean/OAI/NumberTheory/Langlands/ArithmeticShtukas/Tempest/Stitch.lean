module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cabin
public import OAI.NumberTheory.Langlands.TFun.TIso

/-!
# Stitching gusts at varying slots

A `Slot` maps one deck's local wires into another's, over common core
wires. In a roster this can vary, leading to subtlety on offshoots.
Here we chain even with both slots and second-leg slots depending on
the intermediate index.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
open WireSys Filter
open scoped Ac

variable {K L M N : Ac.{0}} [Tensor K] [Tensor L] [Tensor M] [Tensor N]
variable {R S T I J : Type}
  {U : UFrame I} {V : UFrame J}

structure Slot (k : TFun K L) (m : TFun K M) where
  z : TFun L M
  sq : TI (k.seq z) m

variable {k : TFun K L} {m : TFun K M} {n : TFun K N}

namespace Slot

@[instance_reducible]
def thenSlot (x : Slot k m) (y : Slot m n) : Slot k n where
  z := x.z.seq y.z
  sq := (TFun.TIso.assoc ..).symm.trans ((x.sq.post _).trans y.sq)

@[simp] theorem sq_thenSlot (x : Slot k m) (y : Slot m n) (X) :
    ((x.thenSlot y).sq.app X).hom = y.z.map (x.sq.app X).hom ≫ₐ (y.sq.app X).hom :=
  Mor.aid_seq _

end Slot

namespace Gust

section Pull

variable {A : Cabin M R} {B : I → Cabin M S}

@[instance_reducible]
def pull (g : Gust A B) (F : TFun L M) : Gust (A.pull F) (fun i => (B i).pull F) :=
  ⟨⟨g.rel⟩⟩

theorem valid_pull {g : Gust A B} (h : g.Valid U) (F : TFun L M) :
    (g.pull F).Valid U where
  lifts := h.lifts
  top := h.top
  bot := h.bot
  sup := h.sup
  inf := h.inf
  map f := h.map (F.map f)
  pre f := h.pre (F.map f)
  cyl Y _ _ _ hp := h.map (F.mul _ _).hom (h.cyl (F Y) hp)
  rank := h.rank
  close := h.close

theorem guards_pull {g : Gust A B} {r s} (h : g.Guards U r s) (F : TFun L M) :
    (g.pull F).Guards U r s :=
  fun _ => h _

end Pull

section Branch

variable {A : Cabin L R} {B : I → Cabin L S} {C : J → Cabin L T}
    (g : Gust A B) (b : U.Branch V) (f : ∀ i, Gust (B i) C)

@[instance_reducible]
def branch : Gust A C := ⟨g.j.branch b (fun i => (f i).j)⟩

variable {g f} (h : ∀ᶠ i in U.f, (f i).Valid (b.over i))
include h

theorem valid_branch (hg : g.Valid U) : (g.branch b f).Valid V :=
  hg.branch b h

theorem guards_branch {r s t} (hg : g.Guards U r s)
    (hf : ∀ᶠ i in U.f, (f i).Guards (b.over i) (s i) t) :
    (g.branch b f).Guards V r t := by
  intro X p hp
  obtain ⟨q,hq,hq'⟩ := hg p hp
  let P (i) (u : ∀ j, (C j).sys.pred X) := (f i).rel (q i) u ∧
      ∀ᶠ j in (b.over i).f, (C j).Holds (t j) (u j)
  let y i := Classical.epsilon (P i)
  let z j := y (b.base j) j
  have hz : ∀ᶠ i in U.f, P i z := by
    filter_upwards [h,hq',hf] with i hi qi fi
    obtain ⟨ry,hy⟩ : P i (y i) := Classical.epsilon_spec (fi _ qi)
    have e : ∀ᶠ j in (b.over i).f, y i j = z j :=
      (b.back i).mono fun j hj => congrArg (fun a => y a j) hj.symm
    refine ⟨hi.congr ry e,?_⟩
    filter_upwards [hy,e] with j hj ej using ej ▸ hj
  exact ⟨z,Junction.rel_branch b hq (hz.mono fun _ hi => hi.1),
    b.eventually_iff.mpr (hz.mono fun _ hi => hi.2)⟩

end Branch
end Gust

structure Vane (k : TFun K L) (m : TFun K M)
    (A : Cabin L R) (B : I → Cabin M S) where
  slot : I → Slot k m
  gust : Gust A (fun i => (B i).pull (slot i).z)

namespace Vane
variable {A : Cabin L R} {B : I → Cabin M S} {C : J → Cabin N T}
    (g : Vane k m A B)

def Line {X : K} (p : A.sys.pred (k X)) (q : ∀ i, (B i).sys.pred (m X)) : Prop :=
  g.gust.rel p (fun i => (B i).sys.pre ((g.slot i).sq.app X).hom (q i))

def reorder (D : Cabin N T) (t : Slot k n) (x : Slot k m) (y : Slot m n) :
    Gauge (D.pull t.z) ((D.pull y.z).pull x.z) := by
  classical
  exact if h : t = x.thenSlot y then h.symm ▸ Gauge.unpack D x.z y.z
    else ⟨fun _ => ⊥⟩

private theorem reorder_eq (D : Cabin N T) (x : Slot k m) (y : Slot m n) :
    reorder D (x.thenSlot y) x y = Gauge.unpack D x.z y.z := by
  simp [reorder]

variable (b : U.Branch V) (f : ∀ i, Vane m n (B i) C)

@[instance_reducible]
def together (j) := (g.slot (b.base j)).thenSlot ((f (b.base j)).slot j)

def stack (i) : Gust ((B i).pull (g.slot i).z)
    (fun j => (C j).pull (g.together b f j).z) :=
  ((f i).gust.pull _).castWith (.id _)
    (fun _ => reorder _ _ _ _)

@[instance_reducible]
def stitch : Vane k n A C where
  slot := g.together b f
  gust := g.gust.branch b (g.stack b f)

variable {g b f}

private theorem ae_good (i) :
    ∀ᶠ j in (b.over i).f, (reorder (C j) (g.together b f j)
      (g.slot i) ((f i).slot j)).Good := by
  filter_upwards [b.back i] with j e
  rw [together,e,reorder_eq]
  exact Gauge.good_unpack ..

variable (h : ∀ᶠ i in U.f, (f i).gust.Valid (b.over i))
include h

private theorem stack_valid :
    ∀ᶠ i in U.f, (g.stack b f i).Valid (b.over i) :=
  h.mono fun i hi =>
    Gust.valid_castWith (Gust.valid_pull hi _) (Gauge.good_id _) (ae_good i)

theorem valid_stitch (hg : g.gust.Valid U) : (g.stitch b f).gust.Valid V :=
  Gust.valid_branch b (stack_valid h) hg

theorem guards_stitch {r s t} (hg : g.gust.Guards U r s)
    (hf : ∀ᶠ i in U.f, (f i).gust.Guards (b.over i) (s i) t) :
    (g.stitch b f).gust.Guards V r t :=
  Gust.guards_branch b (stack_valid h) hg ((h.and hf).mono fun i hi =>
    Gust.guards_castWith (Gust.valid_pull hi.1 _) (Gauge.good_id _) (ae_good i)
      (Gust.guards_pull hi.2 _))

theorem line_stitch {X : K} {p : A.sys.pred (k X)} {q : ∀ i, (B i).sys.pred (m X)} {z}
    (hp : g.Line p q) (hq : ∀ᶠ i in U.f, (f i).Line (q i) z) :
    (g.stitch b f).Line p z := by
  refine Junction.rel_branch b hp ?_
  filter_upwards [h,hq] with i hi hz
  let u := ((g.slot i).sq.app X).hom
  refine hi.congr (hi.pre u hz) ?_
  filter_upwards [b.back i] with j e
  dsimp only [stitch,together]
  rw [e, reorder_eq, Slot.sq_thenSlot]
  exact ((C j).sys.pre_seq _ _ _).symm

end Vane
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
