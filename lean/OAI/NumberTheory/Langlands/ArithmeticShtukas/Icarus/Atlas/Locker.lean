module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Hang
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Horizon

/-!
# An old year's row of stations. Annual matching of jackets.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open Place Display
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Atlas
open Supply PIT Carrier
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet}
variable {i : I} {s : x.Store i} {T : Tray} {c : Cabin}

abbrev base (x : Atlas F B U V) (i : I) (j : J) : x.b.base (x.focus i j) = i :=
  row.base x.b i j

abbrev room (x : Atlas F B U V) (T : Tray) := (x.g.costumer.ambient T).v

structure Loft (x : Atlas F B U V) (i : I) (T : Tray) where
  names : T.Names
  valid : (x.g.costumer.columns T).Valid T.kit.tokens
  tray : x.old.tray i = T
  coat : (x.old.actor i).Jacket (x.old.recs i) T

structure Rack (n : x.Fleet) (c : Cabin) (i : I) (T : Tray) where
  tray (j : J) : x.b.base j = i → (n c j).tray = T
  sound (j : J) : x.b.base j = i → (n c j).Sound
  key (j : J) : x.b.base j = i → (x.tailor c j).Key x.s
  coat (j : J) : x.b.base j = i → (x.actor c j).Jacket (n c j) T

abbrev Loft.src (l : Loft x i T) := hang l.coat
abbrev Rack.dst (r : Rack n c i T) (j : J) (h) := hang (r.coat j h)
abbrev Rack.tgt (r : Rack n c i T) (j : J) := r.dst _ (x.base i j)

abbrev line (l : Loft x i T) (r : Rack n c i T) :
    x.Span n i (x.room T) c := ⟨l.src,r.tgt⟩

variable {e : Bool} {a : x.Arms c} {θ : x.Wake i e a}
section

variable (hs : Atlas.Open k n s) (l : Loft x i T) (r : Rack n c i T)
variable (h : Tracks k s θ)
include hs h

open Dust

include l r in
lemma cells (u : Cell Badge) (hu : u.Fits T.badges) :
    θ.rel (high (x.old.actor i) (x.old.view i) {x.old.recs i with tray := T} u)
      (fun j => (x.wash e a j).sp
        (high (x.actor c j) (x.weight j) {n c j with tray := T} u)) ∧
    θ.rel (low (x.old.actor i) (x.old.view i) {x.old.recs i with tray := T} u)
      (fun j => (x.wash e a j).sp
        (low (x.actor c j) (x.weight j) {n c j with tray := T} u)) := by
  have haz := hs.tray.trans l.tray
  subst T
  refine hs.imprint.match_markers
    (y := x.actor c) x.weight (n c) (fun j => (x.tailor c j).special (x.weight j))
    (x.wash e a) (b := n c) ?_ (hs.valid c) (hs.plays c) h.valid h.milk u hu
  filter_upwards [x.b.back i] with j hj
  have e0 : ({ n c j with tray := s.r.tray }) = n c j := by rw [← r.tray j hj]
  rw [e0]
  exact imprint_key (r.key j hj) (x.weight j) (r.sound j hj)

section
omit hs h

section
omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit]

private lemma cast_read {K : Ac.{0}} [Tensor K] {X Y : K}
    {S T : WireSys K} (σ : S.Spec T) (e : X = Y) (p : S.pred X) :
    σ.sp (S.pre (castArrow e rfl (aid _)) p) =
      T.pre (castArrow e rfl (aid _)) (σ.sp p) := by
  subst Y
  change σ.sp (S.pre (aid _) p) = T.pre (aid _) (σ.sp p)
  rw [PP.pre_aid, PP.pre_aid]

private lemma tab_read {K : Ac.{0}} [Tensor K] {E : Costumer K}
    {S R : WireSys K} (σ : S.Spec R) {g}
    (p : S.pred (E.collect T g)) :
    σ.sp (S.pre (hang.tab E T g) p) =
      R.pre (hang.tab E T g) (σ.sp p) := by
  unfold hang.tab
  split
  · exact cast_read ..
  · rw [PP.pre_zero, PP.pre_zero]
    exact σ.sp_top

end

private lemma read_pre
    {g}
    {b : (x.old.sys i).pred (x.g.costumer.collect T g)}
    {d : ∀ j, (x.active c j).pred (x.g.costumer.collect T g)}
    (hv : θ.Valid (x.b.over i)) (hb : θ.rel b (fun j => (x.wash e a j).sp (d j)))
    {p : (x.old.sys i).pred (x.room T g)}
    {q : ∀ j, (x.active c (x.focus i j)).pred (x.room T g)}
    (hp : p = (x.old.sys i).pre (hang.tab _ T g) b)
    (hq : ∀ j, q j = (x.active c _).pre (hang.tab _ T g) (d _)) :
    (x.aim θ).rel p (fun j => (x.wash e a _).sp (q j)) := by
  rw [hp]
  have k := Focus.aimed (x.focus i) (hv.pre (hang.tab _ T g) hb)
  refine (Focus.valid _ hv).congr k (Eventually.of_forall fun j => ?_)
  exact ((congrArg _ (hq j)).trans (tab_read (x.wash e a _) _)).symm

end

theorem locker : (line l r).Meet θ := by
  have z := fun g => cells hs l r h _ (hang.fits l.names g)
  have u := hang.hi_lo (x.now i) l.coat l.valid l.tray
  have v := fun j => hang.hi_lo (x := x.actor c _) (x.weight (x.focus i j))
    (r.coat _ (x.base i j)) l.valid (r.tray _ (x.base i j))
  constructor
  · intro g
    exact read_pre h.valid (z g).1 (u g).1 fun j => (v j g).1
  · intro g
    exact read_pre h.valid (z g).2 (u g).2 fun j => (v j g).2

end

/-- The actual endpoint row does *not* need its jacket markers to match. -/
structure LoftEnd (x : Atlas F B U V) (e : Bool) (i : I) (T : Tray) where
  tray (j : J) : x.b.base j = i → (x.pages e j).tray = T
  coat (j : J) : x.b.base j = i →
    ((x.finish e).actor j).Jacket (x.pages e j) T

variable (l : Loft x i T) (r : LoftEnd x e i T)

abbrev LoftEnd.dst (j : J) (h) := hang (r.coat j h)

variable {u w : Atom B.N.op Grade}

def Dispatch (k : x.Voyages) (e : Bool) (i : I) (T : Tray)
    (f : (x.old.rod i).entry u w) (p : (j : J) → ((x.finish e).rod j).peg u)
    (g : (j : J) → ((x.finish e).rod j).entry u w) : Prop :=
  ((k e).twist i).rel (x.old.tag i T u w (aid _) f)
    (fun j => (x.finish e).tag j T u w (p j) (g j))

abbrev Knot (x : Atlas F B U V) (e : Bool) (T : Tray) (j)
    (u w : Atom B.N.op Grade) :=
  Carrier.Pair ((x.finish e).actor j) (x.room T) u w

abbrev LoftEnd.round (j) (h : x.b.base j = i) (p : ((x.finish e).rod j).peg u)
    (g : ((x.finish e).rod j).entry u w) : Knot x e T j u w :=
  ((x.finish e).actor j).pair p ((r.dst j h).echo g)

abbrev Knot.cut (j : J) (p : x.Knot e T j u w) :
    ((x.finish e).sys j).pred (chest (x.room T) u w) :=
  ((x.finish e).actor j).range (x.weight j) p

lemma knot (hv : ((k e).twist i).Valid (x.b.over i)) (h : Tracks k s θ)
    (ha : ∀ j, RX.Endpoint (a j))
    {f : (x.old.rod i).entry u w} {p g} (hd : Dispatch k e i T f p g) :
    (x.aim θ).rel (l.src.flag (x.now i) f)
      (fun j => (x.steam e a _).spec.sp
        (Knot.cut _ (r.round _ (x.base i j) (p _) (g _)))) := by
  have k0 := turn_range (x.now i) (hang.files l.coat l.valid l.tray) (aid _) f
  let u0 := door T (hang.file x.g.costumer T) u w
  change (x.old.sys i).map u0 _ = l.src.flag (x.now i) f at k0
  rw [← k0]
  have k1 := Focus.aimed (x.focus i) (h.follow ha (hv.map u0 hd))
  refine (Focus.valid _ h.valid).congr k1 (Eventually.of_forall fun j => ?_)
  exact congrArg (x.steam e a (x.focus i j)).spec.sp
    (turn_range ((x.finish e).view _)
      (hang.files (r.coat _ (x.base i j)) l.valid (r.tray _ (x.base i j))) (p _) (g _))
end Atlas
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
