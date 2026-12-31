module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Prism
public import OAI.NumberTheory.Langlands.Propagation
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Tower
public import OAI.NumberTheory.Langlands.Wires.Window

/-!
# Reading a display through an eye evaluating in its window

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open Cloud Display Wires
open scoped Ac
open Filter


namespace Glacier

open Depths Win LatticeModifications Coat

section

variable {C : Ac} [Abel C] [Depths C] {w : ℝ} {X : Win C w}

@[implicit_reducible]
def cut (p : Sb X) : Sb (incl X) where
  has := p.has
  isSb := by
    obtain ⟨Y,f,h⟩ := p.isSb
    exact ⟨incl Y, incl.map f,h⟩

@[implicit_reducible]
def place (p : Sb (incl X)) : Sb X where
  has := p.has
  isSb := by
    refine ⟨⟨p.obj,(killed X).sub p⟩, liftMap p.incl, ?_⟩
    intro x
    change x ∈ p ↔ x ∈ p.incl.range
    rw [Sb.range_incl]

lemma sub_cut (p : Sb X) : incl.sub p = cut p :=
  congrArg cut (Sb.range_incl p)

lemma rk_cut [Measured C] (p : Sb X) : rk (cut p) = rk p := by
  change (len C).sb _ = _
  rw [← congrArg cut (Sb.range_incl p)]
  change (len C).rk (incl.map p.incl) = _
  exact (len C).rk_monic p.incl_monic

end

section

variable {C : Ac} [Abel C] [Depths C] {w : ℝ}

structure Tile where
  x : Win C w
  y : C
  eq : incl x = y

namespace Tile

variable (i j k : Tile (C:=C) (w:=w))

@[implicit_reducible]
def sb (p : Sb i.x) : Sb i.y := i.eq ▸ cut p

@[implicit_reducible]
def arr (f : Mor i.x j.x) : Mor i.y j.y := i.eq ▸ j.eq ▸ incl.map f

lemma mono : Monotone i.sb := by
  obtain ⟨_,_,rfl⟩ := i
  exact fun _ _ h => h

lemma bot : i.sb ⊥ = ⊥ := by obtain ⟨_,_,rfl⟩ := i; rfl

lemma top : i.sb ⊤ = ⊤ := by obtain ⟨_,_,rfl⟩ := i; rfl

lemma sb_rk [Measured C] (p) : rk (i.sb p) = rk p := by
  obtain ⟨_,_,rfl⟩ := i; exact rk_cut p

lemma aid : i.arr i (aid _) = aid _ := by obtain ⟨_,_,rfl⟩ := i; rfl

lemma tau [Tau C] (d) : i.arr i (liftMap (tau d _)) = tau d _ := by
  obtain ⟨_,_,rfl⟩ := i; rfl

lemma add (f g) : i.arr j (f+g) = i.arr j f + i.arr j g := by
  obtain ⟨_,_,rfl⟩ := i; obtain ⟨_,_,rfl⟩ := j; rfl

lemma seq (f g) : i.arr k (f ≫ₐ g) = i.arr j f ≫ₐ j.arr k g := by
  obtain ⟨_,_,rfl⟩ := i; obtain ⟨_,_,rfl⟩ := j; obtain ⟨_,_,rfl⟩ := k; rfl

lemma range (f) : (i.arr j f).range = j.sb f.range := by
  obtain ⟨_,_,rfl⟩ := i; obtain ⟨_,_,rfl⟩ := j; rfl

lemma ker (f) : (i.arr j f).ker = i.sb f.ker := by
  obtain ⟨_,_,rfl⟩ := i; obtain ⟨_,_,rfl⟩ := j; rfl

lemma push (f p) : (i.arr j f).push (i.sb p) = j.sb (f.push p) := by
  obtain ⟨_,_,rfl⟩ := i; obtain ⟨_,_,rfl⟩ := j; rfl

end Tile
end

@[implicit_reducible]
def arena (A : Cloud) (d : ℝ) [QLinear A.C] : Heart where
  C := Win A.C d

def clock (A : Cloud) (d c : ℝ) [A.Central] : Scale (Win A.C d) where
  app _ := liftMap (tau c _)
  natural f := (tau_nat c (incl.map f)).symm

variable {A T : Cloud} {b : Bench} {d : ℝ}

structure Spot [QLinear A.C] (e : b.Eye (arena A d)) where
  W : b.N → A.N
  eq (X) : incl (e.eval X) = A.W.eval d (W X)

namespace Spot

variable [QLinear A.C] {e : b.Eye (arena A d)} (p : Spot e)
variable {X Y : b.N}

@[implicit_reducible]
def tile (X : b.N) : Tile (C:=A.C) (w:=d) :=
  ⟨_, _, p.eq X⟩

@[implicit_reducible]
def edge (f : b.Arr X Y) := (p.tile X).arr (p.tile Y) (e.map f)

variable {F} (s : A.Spree T F)

abbrev atV (X) := T.W.panel d (F (p.W X))

@[implicit_reducible]
def wash (X) : Wash (e.eval X) (p.atV (F:=F) X) where
  toFun q := place (s.sp ((p.tile X).sb q))
  monotone _ _ h := s.mono ((p.tile X).mono h)
  map_top := by rw [Tile.top,s.sp_top]; rfl
  map_bot := by rw [Tile.bot,s.sp_bot]; rfl
  scale := s.scale
  scale_nonneg := s.pos.le
  rk_apply q := by
    rw [← rk_cut, ← (p.tile X).sb_rk q]
    exact s.len_sp _

lemma follows {f : Mor (e.eval X) (e.eval Y)} {g}
    (h : s.Rel d ((p.tile X).arr (p.tile Y) f) g) :
    (p.wash s X).Follows (p.wash s Y) f (liftMap g) := by
  intro q
  have k := h.push_le ((p.tile X).sb q)
  rw [Tile.push] at k
  exact k

def sp (f : b.Arr X Y) :=
  Classical.epsilon (s.Rel d (p.edge f))

def Fits (m : Medium b.A) :=
  ∀ ⦃X Y⦄ ⦃f : b.Arr X Y⦄, m.ok f → s.Print d (p.edge f)

lemma unique {f : b.Arr X Y} {g}
    (h : s.Rel d (p.edge f) g) : p.sp s f = g :=
  h.unique (Classical.epsilon_spec ⟨g,h⟩) |>.symm

variable {p s} {m : Medium b.A}

lemma Fits.rel (h : p.Fits s m) {f : b.Arr X Y} (hf : m.ok f) :
    s.Rel d (p.edge f) (p.sp s f) :=
  Classical.epsilon_spec (h hf)

variable [QLinear T.C]

@[implicit_reducible]
def film (h : p.Fits s m) : Coat.Film e m (arena T d) where
  v := p.atV
  wash := p.wash s
  sp f := liftMap (p.sp s f)
  follows hf := p.follows s (h.rel hf)
  add {_ _ f g} hf hg := p.unique s (g:=p.sp s f + p.sp s g) (by
    rw [edge,e.map_add,Tile.add]
    exact (h.rel hf).add (h.rel hg))
  seq {X Y Z f g} hf hg := p.unique s (g:=p.sp s f ≫ₐ p.sp s g) (by
    rw [edge,e.map_seq,(p.tile X).seq (p.tile Y) (p.tile Z) (e.map f) (e.map g)]
    exact (h.rel hf).seq (h.rel hg))
  id X := p.unique s (g:=aid _) (by
    rw [edge,e.map_aid]
    erw [(p.tile X).aid]
    exact s.rel_aid ..)

lemma range (h : p.Fits s m) {f : b.Arr X Y} (hf : m.ok f)
    (hc : s.Covers d (p.edge f)) :
    ((film h).sp f).range = (film h).wash _ (e.map f).range := by
  have r := (h.rel hf).covers_iff_range.mp hc
  rw [edge,Tile.range] at r
  exact congrArg (place (X:= (film h).v Y)) r

lemma ker (h : p.Fits s m) {f : b.Arr X Y} (hf : m.ok f)
    (hc : s.Covers d (p.edge f)) :
    ((film h).sp f).ker = (film h).wash _ (e.map f).ker := by
  have r := (h.rel hf).covers_iff_ker.mp hc
  rw [edge,Tile.ker] at r
  exact congrArg (place (X:= (film h).v X)) r

lemma time [A.Central] [T.Central] (h : p.Fits s m) (hc : s.Scalar) (c X) :
    ((film h).wash X).Follows ((film h).wash X)
      ((clock A d c).app _) ((clock T d c).app _) := by
  have z : s.Rel d ((p.tile X).arr (p.tile X) (liftMap (tau c _))) (tau c _) := by
    rw [Tile.tau]
    exact hc ..
  exact p.follows s z

end Spot

variable [Serre.Available.{0}] [Brew]
variable {I L : Type} {B : Cloud} {D : DiskChart} {V : UFrame L}
variable {S : Slots B D V} {a : Band D} {U : UFrame I}

local notation "Sea" => V.brew fun _ => B
local notation "Low" => U.brew fun _ => B
local notation "Pool" => U.brew fun _ => Sea

variable {K : I → (V.brew fun _ => B).N}

variable [Blend]

variable {R : Rig S a U} [QLinear R.actor.C]
variable {e : b.Eye (arena R.actor d)}
variable {m : Medium b.A}

structure Trust (p : Spot e) (s : Stock e m) : Prop where
  full : s.Full
  print {X Y} {f : b.Arr X Y} : m.ok f → R.Displayed d (p.edge f)
  covers {X Y} {f : b.Arr X Y} : s.paid f → R.Robust d (p.edge f)
  cogenerate {X} (q : Sb (e.eval X)) :
    ∃ f : b.Arr X X, s.paid f ∧ (e.map f).ker = q

namespace Trust
variable {p : Spot e} {s : Stock e m} (v : Trust p s)
variable {F} {j : R.actor.Spree T F}

include v in
lemma fits (h : R.Receives j) : p.Fits j m :=
  fun _ _ _ hf => h.print (v.print hf)

variable [QLinear T.C]

@[implicit_reducible]
def view (v : Trust p s) (h : R.Receives j) :=
  Spot.film (v.fits h)

lemma redeems (h : R.Receives j) : (v.view h).Redeems s :=
  fun _ _ _ hf => Spot.range _ (v.full.ok hf) (h.covers (v.covers hf))

lemma ker (h : R.Receives j) {X Y} {f : b.Arr X Y} (hf : s.paid f) :
    ((v.view h).sp f).ker = (v.view h).wash _ (e.map f).ker :=
  Spot.ker _ (v.full.ok hf) (h.covers (v.covers hf))

end Trust

variable [B.Central] [ExtensionKit.{0,0}] [QLinear (U.brew fun _ => V.brew fun _ => B).C]

structure Camera (p : Spot e) (s : Stock e m) (P : Pod B D) : Prop where
  regular : S.Regular
  holds : R.Holds P
  sees {K : I → (Sea).N} (x : Shot S a U K) : R.Receives (R.slot x)
  trust : Trust p s

namespace Camera

variable {p : Spot e} {s : Stock e m} {P : Pod B D}

@[implicit_reducible]
def book (v : Camera p s P) (c : ℝ) (K : I → (Sea).N) :
    Coat.Book e m (clock R.actor d c) (arena Pool d) where
  Slot := Shot S a U K
  film x := v.trust.view (v.sees x)
  cut _ := clock Pool d c
  follows x := Spot.time _ (v.holds.slot_scalar x) c

variable (v : Camera p s P) (c : ℝ)

lemma generates : (v.book c K).glass.Generates :=
  Book.generates _ v.trust.full (fun x => v.trust.redeems (v.sees x))

lemma cogenerates : (v.book c K).glass.Cogenerates := by
  intro X q
  obtain ⟨f,hf,rfl⟩ := v.trust.cogenerate q
  exact ⟨_, ⟨f,v.trust.full.ok hf,fun _ => rfl⟩,
    fun x => v.trust.ker (v.sees x) hf⟩

variable (x y : Shot S a U K)

lemma scale (X) : ((v.book c K).glass.w x X).scale = x.scale :=
  v.holds.slot_scale x

@[implicit_reducible]
def reduce : (v.book c K).Arr x y :=
  fun X => liftMap (x.reduce y d (p.W X))

@[implicit_reducible]
def increase : (v.book c K).Arr x y :=
  fun X => liftMap (x.increase y d (p.W X))

variable {x y} {z : Shot S a U K}

lemma line (h : x.Cross y d) :
    Book.Line (v.reduce c x y) :=
  fun _ _ _ hf => ((v.holds.respect_cut d x y h).square
    ((v.trust.fits (v.sees x)).rel hf) ((v.trust.fits (v.sees y)).rel hf)).symm

lemma chain (h : x.Adds y z) :
    Book.Chain (v.increase c x y) (v.reduce c y z) where
  left := fun _ _ _ hf => ((v.holds.respect_ins d x y h.left h.lt).square
    ((v.trust.fits (v.sees x)).rel hf) ((v.trust.fits (v.sees y)).rel hf)).symm
  right := v.line c (h.cross d)
  short X :=
    let h := h.short_app v.regular d (p.W X)
    ⟨h.monic,h.exact,h.epic⟩
  scale X := by rw [scale,scale,scale]; exact h.scale v.regular

lemma short (h : x.Adds y z) :
    Book.Exact (Book.thread (v.increase c x y)) (Book.thread (v.reduce c y z)) :=
  (v.chain c h).exact (v.generates c)

lemma via (hc : 0 < c) (hd : c ≤ d)
    (hz : x.z = z.z) (hxy : x.Cross y c) (hyz : y.Cross z c) :
    Book.Via (Book.thread (v.reduce c x z)) y := by
  have hxz := Shot.cross_of_eq hz (fun i => (hyz.le i).trans (hxy.le i)) d
  obtain ⟨l,hx,hy,hz⟩ := Shot.prolong v.regular hc hd hz hxy hyz
  exact Book.via (v.generates c) (v.cogenerates c)
    (v.line c hxz) (v.line c hx) (v.line c hy) (v.line c hz)
    (fun X => Shot.epic v.regular hx.le d (p.W X))
    (fun X => Shot.epic v.regular hy.le d (p.W X))
    (fun X => Shot.near v.regular hd hx.le hxy (p.W X))
    (fun X => Shot.near v.regular hd hy.le hyz (p.W X))
    (fun X => Shot.reduce_reduce v.regular hx.le hxz (p.W X))

end Camera
end Glacier
end OAI.NumberTheory.Langlands.ArithmeticShtukas
