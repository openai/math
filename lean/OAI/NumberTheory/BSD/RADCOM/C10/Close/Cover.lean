module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Batch
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Platen
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.ExtLaw
public import OAI.NumberTheory.BSD.RADCOM.C10.Close.Runs

/-!
# Final cover: quadrature-free laws

Convenient interface in the proof of `CloseBatches`. Final realization
plus record, with exact length, pressure and price at every stage.
We still need a replay ticket (with no condition on the final price),
this time allowing an arbitrarily small error. Compare `Batch.ticket`.

* Cover is sufficient for the slots conclusion by recovery.
* Covers arise by UL of the batches, all in a common environment.
-/

@[expose] public noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Sheet Diag Cfg OAI.NumberTheory.HeckeWeil.AR
open scoped Quaternion

namespace Close

variable [UPTheory]
  {ι : Type 1} {U : Ultrafilter ι}
  {W V D : Coh} [W.Here] [V.Here] [D.Here]
  {F : W.Strong V} {L : Joint U V D} {G : QGroup}
  {I : Type 1} [Preorder I] {s : Kit} {Ω : Samples}
  {Φ : s.N.Map D.G}

structure Cover (G : QGroup) (p : Portfolio s Ω I) (ext : Φ.Link → Pack F L) where
  M : D.G.Ob
  r : Realize G F L ℍ
  recd : p.Record Φ

namespace Cover
variable {p : Portfolio s Ω I} {ext : Φ.Link → Pack F L}
  (R : Cover G p ext)

section
variable {C : Type} [Fintype C]

abbrev eval (i) (y) := (R.recd.eval i).atWord C y

abbrev δ (c : C → Cfg G ι) (y) := D.D (R.r.letterObj c (ext y))

abbrev pack (c : C → Cfg G ι) (y) := R.r.letterPack c (ext y)

end

def slots : Slots Φ :=
  R.recd.slots R.M fun _ _ y x => R.δ (allH x) y

structure Good [Φ.PP] [Φ.Sym] : Prop where
  extLaw : ExtLaw ext
  port : p.Law
  coherent : R.recd.Coherent R.M
  valid : R.r.Valid R.M
  rk : R.M.rk = 1
  H_zero : (R.r.H 0).Same R.r.blank
  V_zero (z) : R.r.V 0 z = R.r.blank.tgt
  neutral (c : Cfg G ι) : D.Neutral (R.r.obj c)
  len {C : Type} [Fintype C] [Nonempty C] (i) (y) (T) :
    len (R.eval (C := C) i y T) = ((p.prog i).allStage C y.src).ρ 0 T
  pressure {C : Type} [Fintype C] [Nonempty C] (i) (y)
      (c : C → Cfg G ι) {J : Type} [Fintype J]
      {b : Pens J ((p.prog i).Tpl C y.src)} :
    b.Nonneg → ∀ t,
      (R.δ c y).P (b.map (R.eval i y)) t =
        ((p.prog i).allStage C y.src).W 0 (probe U c) b t
  price {C : Type} [Fintype C] [Nonempty C] (i) (y : Φ.Link)
      {x : QCol C} {T d} :
    ((p.prog i).allStage C y.src).Bare 0 T x d →
    (R.pack (allH x) y).Price (R.eval i y T) d
  ticket {C : Type} [Fintype C] [Nonempty C] (i) (y : Φ.Link)
      (x : QCol C) {J : Type} [Fintype J]
      {b : Pens J ((p.prog i).Tpl C y.src)} {t m c ε} :
    b.Nonneg → 0 < m → m < t →
    (R.pack (C := C) 0 y).Wit c → 0 < ε →
    ∃ S, ∃ e : ((p.prog i).allStage C y.src).Ext S,
      ∃ T, dueReplay (R.δ (allH x) y) (R.δ (allV x) y)
        (b.map (R.eval i y)) t m c - ε ≤
        S.payment x (b.map e.lift) t m T

end Cover
end Close

end OAI.NumberTheory.BSD.RADCOM.C10
