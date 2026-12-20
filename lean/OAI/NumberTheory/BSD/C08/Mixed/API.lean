module

public import OAI.NumberTheory.BSD.C08.Replace.MObj
public import OAI.NumberTheory.BSD.C08.Ext.SyncTensor
public import OAI.NumberTheory.BSD.C08.Ext.LiftCorr
public import OAI.NumberTheory.BSD.C12.Diag.Screen
public import OAI.NumberTheory.BSD.C08.Recover.Graph
public import OAI.NumberTheory.BSD.C08.Ext.Split
public import OAI.NumberTheory.BSD.C12.Diag.Full
public import OAI.NumberTheory.BSD.C12.BLex.BoxDefs
public import OAI.NumberTheory.BSD.C12.BLex.Tensor
public import OAI.NumberTheory.BSD.C12.Gram.Defs
public import OAI.NumberTheory.BSD.AG.Marks.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C08.Mixed

open ShaFiniteness Stage Obj MeasureTheory HeckeWeil.AR

variable {I : Type} {G : PhaseGroup} {pr : Set Nat.Primes}

section
variable {A : AC} [A.Tensor] {V : PlaceEnv A pr}

/-- Old restriction family, box, slot key; width `w` and common shift `c`. -/
structure SlotEnv (I : Type) (R : Rot V G) where
  x : MObj R
  B : Box
  K : SlotKey G
  w : ℝ
  c : I → ℝ

namespace SlotEnv

variable {R : Rot V G} (e : SlotEnv I R)

abbrev bag : A.Bundle := e.x.bag e.B e.K e.w

abbrev wc (i : I) : ℝ := e.w + e.c i

abbrev bagAt (i : I) : A.Bundle := e.x.bag e.B e.K (e.wc i)

abbrev ρ : ℝ := e.x.x.rho

abbrev profile : Profile G := e.K.profile e.B

abbrev μ : Measure (Z G) := (LayerLaw.haar G).project e.profile

end SlotEnv
end

variable {D : Deck G} {V : PlaceEnv D.A pr} {R : Rot V G}
variable (s : D.Screen I) (e : SlotEnv I R)

/-- A comparison tile at a single vertical line width (we use two
such tiles). At reference use a synchronized pose in ambient `C`;
slot pose in ambient `bag(w+c) ⊗ C` is a lift. The step to the
actual Screen bundles uses an extra twist on the reference side
(by shift times frequency). -/
structure Tile (X : ZSeq I G → s.B.Bundle) (X' : s.B.Bundle) where
  C : I → D.A.Bundle
  B : I → Z G → D.A.Bundle
  pose i z : (C i).Pose (B i z)
  sync : D.SyncPose s.rate .ver pose
  B' : I → D.A.Bundle
  pose' i : (e.bagAt i ⊗ᵦ C i).Pose (B' i)
  lift i : e.x.LiftPos e.B e.K (e.wc i) (.refl _) (pose i 1) (pose' i)
  link (z : ZSeq I G) : s.tr.Link (fun i => D.v.tw (e.c i * (z i).freq) (B i (z i))) (X z)
  link' : s.tr.Link B' X'

namespace Tile

variable {s e}
variable {X Y X₁ Y₁ : ZSeq I G → s.B.Bundle} {X' Y' X₁' Y₁' : s.B.Bundle}

abbrev val (t : Tile s e X X') (i : I) (z : Z G) : D.A.Bundle :=
  D.v.tw (e.c i * z.freq) (t.B i z)

/-- Graph witnesses present both reference rotations and slot lifts. -/
def Links (t : Tile s e X X') (u : Tile s e Y Y')
    (f : ∀ z, X z ⟶ᵦ Y z) (f' : X' ⟶ᵦ Y') : Prop :=
  ∃ (F : ∀ i z, (t.B i z).fiber.Corr (u.B i z).fiber)
    (F' : ∀ i, (t.B' i).fiber.Corr (u.B' i).fiber),
    D.SyncCorr s.rate .ver t.pose u.pose F ∧
    (∀ i, e.x.LiftCorr e.B e.K (e.wc i)
      (.refl _) (t.pose i 1) (t.pose' i) (.refl _) (u.pose i 1) (u.pose' i) (F i 1) (F' i)) ∧
    (∀ z, (t.link z).RecGraph (u.link z) (fun i => F i (z i)) (f z)) ∧
    t.link'.RecGraph u.link' F' f'

def relink (t : Tile s e X X') (a : ∀ z, X z ≅ᵦ X₁ z) (a' : X' ≅ᵦ X₁') :
    Tile s e X₁ X₁' :=
  { t with
    link z := (t.link z).relink (a z)
    link' := t.link'.relink a' }

theorem Links.relink {t : Tile s e X X'} {u : Tile s e Y Y'}
    {f : ∀ z, X z ⟶ᵦ Y z} {f' : X' ⟶ᵦ Y'}
    {g : ∀ z, X₁ z ⟶ᵦ Y₁ z} {g' : X₁' ⟶ᵦ Y₁'}
    (hf : t.Links u f f')
    (a : ∀ z, X z ≅ᵦ X₁ z) (a' : X' ≅ᵦ X₁')
    (b : ∀ z, Y z ≅ᵦ Y₁ z) (b' : Y' ≅ᵦ Y₁')
    (h : ∀ z, (b z).hom ∘ᵦ f z = g z ∘ᵦ (a z).hom)
    (h' : b'.hom ∘ᵦ f' = g' ∘ᵦ a'.hom) :
    (t.relink a a').Links (u.relink b b') g g' := by
  obtain ⟨F, F', hs, hl, hr, hr'⟩ := hf
  exact ⟨F, F', hs, hl, fun z => (hr z).relink _ _ (h z), hr'.relink _ _ h'⟩

end Tile
end OAI.NumberTheory.BSD.C08.Mixed

namespace OAI.NumberTheory.BSD

open RankCircuits.EC (Geo)
open AG MeasureTheory

namespace C08.Mixed

/-- Data to compare one score. Fix Screen `s`, slot environment `e`,
vertical coordinate `x`, horizontal `y`. Vertical family `F z` at
reference parameter sequence `z`; `J` at slot. Horizontal diagram
family `H`. `p` the continuous function giving mixed scores at reference. -/
structure Test {I : Type} {G : PhaseGroup} {pr : Set Nat.Primes}
    {D : Deck G} {V : PlaceEnv D.A pr} {R : Rot V G}
    (s : D.Screen I) (e : SlotEnv I R) (E : Geo) (x y : Axis)
    (F : ZSeq I G → BLex (widthChart E {x}) s.B)
    (J : BLex (widthChart E {x}) s.B)
    (H : s.Full (widthChart E {y}) .hor)
    (p : Z G → ℝ) where
  split : D.Split R
  x_div : x.div = true
  y_div : y.div = true
  ne : x ≠ y
  color : x.color = y.color
  pos : 0 < e.bag.rank
  line (z) : (F z).IsLine s.k
  horizontal : (H.eval 1).IsLine s.k
  exact : J.Exact
  linear : J.IsLinear s.k
  rank : (J.eval 0).rank = e.bag.rank
  mass : (J.eval 0).mass = e.bag.mass
  self_ref (z) : (F z).pair x.row x.row = (z.lim s.u).freq
  self_slot : e.bag.rank * J.pair x.row x.row = e.ρ * e.profile.comass
  continuous : Continuous p
  mixed_ref (z) :
    ((F z).box ({x} ∪ {y}) (H.eval 1)).pair x.row y.row = p (z.lim s.u)
  src : Tile s e (fun z => (F z).eval 0) (J.eval 0)
  dst : Tile s e (fun z => (F z).eval (4 • x.sq)) (J.eval (4 • x.sq))
  links (t) (ht : t ∈ marks E (4 • x.sq)) :
    src.Links dst (fun z => (F z).act _ _ t) (J.act _ _ t)

end C08.Mixed

class MixedAPI : Prop where
  mixed {I : Type} {G : PhaseGroup} {pr : Set Nat.Primes}
    {D : Deck G} {V : PlaceEnv D.A pr} {R : Rot V G}
    {s : D.Screen I} {e : C08.Mixed.SlotEnv I R}
    [R.Rich] [s.Orbits .hor] {E x y F J H p}
    (t : C08.Mixed.Test s e E x y F J H p) :
    e.bag.rank * (J.box ({x} ∪ {y}) (H.eval 1)).pair x.row y.row =
      e.ρ * ∫ z, p z ∂e.μ

end OAI.NumberTheory.BSD
