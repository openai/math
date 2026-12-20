module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.ExtLaw
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Probe
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Collage
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Realize
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Bare
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Reached
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Star

/-!
# Deterministic lens

A *shot* on a Desk with specified table, in one wave configuration,
has an arithmetic bundle and (in H) a witness pack. Such realizations
respect Desk sums and reindexings; there is no need for uniqueness.
Shots allow pressure reading, wave-witness extraction, and the special
checkpoint ("star") comparison at V.

Access point: there are unary frames producing shots at two anchors (V
coordinates at `v`, H at `h`, one at a time). This is all we need to
produce simultaneous arithmetic readings for the slot construction.

After this point the wave parameter at V is translated or not; for
the checkpoint we *only* need the untranslated case. All shifts and
actual-width exits are internal to this interface.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag OAI.NumberTheory.HeckeWeil.AR
open scoped Quaternion

namespace Cfg

variable {I : Type} {G : QGroup} {κ : Type*}

/-- A configuration for the V checkpoint: blank or V with no translation. -/
def Stationary (c : Cfg G κ) : Prop := c = 0 ∨ ∃ x, c = .V x 1

open scoped Classical in
/-- Light up the V or H anchor. -/
def flash (v h : I) (c : Cfg G κ) (i : I) : Cfg G κ :=
  if i = (if c.IsH then h else v) then c else 0

end Cfg

/-- Output of a template through table/link; the table mono is f
and the external link y. -/
def Ctx.deliver {s : Kit} {I : Type} [Fintype I] {P : Pins I}
    (c : Ctx P) {J : Sheet} [J.Tensor] {Φ : s.N.Map J} [Φ.PP] [Φ.Sym]
    (e y : Φ.Link) (f : s.N.Arr) (T : Term s P y.src) : J.Cut :=
  (e*y).cut (c.read f T)

variable {κ : Type} [UPTheory] {U : Ultrafilter κ}
    {W V D : Coh} [W.Here] [V.Strict] {G : QGroup}
    {F : W.Strong V} {L : Joint U V D} {ρ : CoreAction W G}
    {s : Kit} {Φ : s.N.Map D.G} [Φ.PP] [Φ.Sym]

/-- Focused lens in one joint system. The external pack assignment is
also required to see exactly the external-image cuts (field `out`). -/
structure Lens (ext : Φ.Link → Pack F L) (M : Rig F L ρ) where
  /-- Shots, indexed by Desk, wave, table link `e`, table mono, bundle
  and pack (ignore pack outside H). -/
  Shot (d : Desk) (q : d.I → Cfg G κ) (e : Φ.Link) (f : s.N.Arr)
    (B : D.C.Ob) (P : Pack F L) : Prop
  /-- V rig shift for a single anchor; depends only on its floor
  coefficient and quaternion. -/
  fee : ℍ → ℍ → κ → ℝ
  exterior : ExtLaw ext
  out (y : Φ.Link) (X) :
    (ext y).Wit X ↔ ∃ T, T ≤ y.src.full ∧ y.cut T = X
  table {d q e f B P} : Shot d q e f B P → d.Table s e.src f
  form {d q e f B P} : Shot d q e f B P → D.Form B e.tgt
  neutral {d q e f B P} : Shot d q e f B P → D.Neutral B
  pack_tgt {d q e f B P} : Shot d q e f B P →
    (∀ i, (q i).IsH) → P.tgt = B
  unary (d : Desk) (hd : d.P.base.PosDef) (v h : d.I) :
    ∃ (e : Φ.Link) (f : s.N.Arr) (r : Realize G F L ℍ),
      r.blank.Same (ext e) ∧
      (r.H 0).Same r.blank ∧ (∀ z, r.V 0 z = r.blank.tgt) ∧
      (∀ x, M.Ready (fee (d.P.floor.mat v v) x) r.blank (r.V x)) ∧
      (∀ c, Shot d (Cfg.flash v h c) e f (r.obj c) (r.pack c))
  retag {d d' : Desk} (w : d.Iso d') {q : d'.I → Cfg G κ} {e f B P} :
    Shot d (fun i => q (w.anc i)) e f B P →
    Shot d' q e (w.retag s ⊚ f) B P
  mul {d₁ d₂ d} (w : Desk.Sum d₁ d₂ d) {q : d.I → Cfg G κ}
      {e₁ f₁ B₁ P₁ e₂ f₂ B₂ P₂} :
    Shot d₁ (fun i => q (w.left.anc i)) e₁ f₁ B₁ P₁ →
    Shot d₂ (fun i => q (w.right.anc i)) e₂ f₂ B₂ P₂ →
    Shot d q (e₁ * e₂) (f₁ * f₂) (B₁ * B₂) (P₁ * P₂)
  pressure {I I' : Type} [Fintype I] [Fintype I'] {P : Pins I} {P' : Pins I'}
      (u : PinEmb P' P) {X : HMat I} (c : Ctx P)
      {q e f B S} (y : Φ.Link) {x : QCol I} :
    Shot c.toDesk q e f B S → c.Weighs X → P.Legal X →
    Cfg.probe U q = (QMat.select c.incl.anc).adj * x →
    Function.Surjective u.pin → QMat.select u.anc * x = 0 →
    ∀ {ι : Type} [Fintype ι] {p : Pens ι (Term s P' y.src)}, p.Nonneg → ∀ t,
      (D.D (B * (ext y).tgt)).P (p.map ((c.restrict u).deliver e y f)) t =
        e.src.rk * s.W (X.select u.anc) (QMat.select u.anc * (X.mat * x)) p t
  price {I I' : Type} [Fintype I] [Fintype I'] {P : Pins I} {P' : Pins I'}
      (u : PinEmb P' P) {X : HMat I} (c : Ctx P)
      {q e f B S} (y : Φ.Link) {x : QCol I} :
    Shot c.toDesk q e f B S → (∀ i, (q i).IsH) →
    c.Weighs X → P.Legal X →
    Cfg.probe U q = (QMat.select c.incl.anc).adj * x →
    Function.Surjective u.pin → QMat.select u.anc * x = 0 →
    ∀ {T : Term s P' y.src} {a : ℝ},
      T.BReached (X.select u.anc) (QMat.select u.anc * (X.mat * x)) a →
      (S * ext y).Price ((c.restrict u).deliver e y f T) (e.src.rk * a)
  star {I : Type} [Fintype I] {P : Pins I} (y : Φ.Link)
      {ι : Type} [Fintype ι] (x : QCol I)
      {a : ℝ} {p : Pens ι (Term s P y.src)} {ℓ t : ℝ} :
    p.Nonneg → 0 ≤ a → 0 < ℓ → ℓ < t →
    ∃ (l : Φ.Link) (Z : Term s P (y.src * l.src)), l.src.rk = ℓ ∧
      ∀ {X : HMat I} (c : Ctx P) {q e f B S},
        Shot c.toDesk q e f B S → c.Weighs X → P.Legal X →
        Cfg.probe U q = (QMat.select c.incl.anc).adj * x →
        (∀ i, (q i).Stationary) → s.M X x = a →
        ∀ T, T ≤ (e.src * y.src).full →
          let δ := D.D (B * (ext y).tgt)
          let p' := p.map (c.deliver e y f)
          δ.P (p'.push ℓ ((e*y).cut T)) t - δ.P (p'.push ℓ ⊥) t =
            len (c.deliver e (y*l) f Z ⊓ (e*y).cut T * l.tgt.full)

end OAI.NumberTheory.BSD.RADCOM.C10
