module
public import OAI.NumberTheory.BSD.C03.Strong.Accompanies
public import OAI.NumberTheory.BSD.C03.Strong.Place
public import OAI.NumberTheory.BSD.C03.Transport.Place
import OAI.NumberTheory.BSD.C03.Place.Link

/-!
# Place compatibility of diagonals

Twists, reductions *and* specialization pass to the accompanying extension.
No surjectivity requirement.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC.Transport.Accompanies

variable {ι : Type*} {u : Ultrafilter ι}
variable {A : ι → AC} {E B : AC} [∀ i, (A i).Tensor] [E.Tensor] [B.Tensor]
variable {P : Transport u A B}
variable {F : Strong E B} {f : ∀ i, Strong E (A i)}
variable (d : P.Accompanies F f)

section

variable {X : E.C.Obj} {Y : ∀ i, (A i).C.Obj} {x : B.C.Obj}
variable {l : ∀ i, (f i).C.Link X (Y i)} {r : F.C.Link X x} {b : P.T.Link Y x}

/-- Torsion cut transport with compatible links. -/
theorem T_relCut (h : d.C.Compat l r (P.up b))
    {U : X.Cut} {V : ∀ i, (Y i).Cut} {S : x.Cut}
    (hl : ∀ i, (l i).relCut U (V i)) (hr : r.relCut U S) :
    b.relCut V S := by
  let m := d.C.link (fun i => (l i).sub (hl i)) (r.sub hr)
  let n := P.down m fun i => by
    rw [Cut.vol_sub]
    exact le_antisymm ((V i).len_le_vol.trans_eq (b.adm.2 i)) (V i).len_nonneg
  have e : n.relHom b (fun i => (V i).incl) S.incl :=
    P.up_relHom.mp <| (d.C.compat_link _ _).relHom h
      (fun i => (l i).rel_incl (hl i)) (r.rel_incl hr)
  simpa only [Cut.range_incl] using e.range

theorem T_relCut_iff (h : d.C.Compat l r (P.up b))
    {U : X.Cut} {V : ∀ i, (Y i).Cut} {S : x.Cut}
    (hl : ∀ i, (l i).relCut U (V i)) :
    r.relCut U S ↔ b.relCut V S := by
  rw [AddFun.Link.relCut, Stage.Transport.Link.relCut,
    (d.T_relCut h hl (r.rel_cut U)).eq]

theorem T_cut (h : d.C.Compat l r (P.up b)) (U : X.Cut) :
    b.cut (fun i => (l i).cut U) = r.cut U :=
  d.T_relCut h (fun i => (l i).rel_cut U) (r.rel_cut U)

end

section

variable {v : E.BarePlace} {w : ∀ i, (A i).BarePlace} {z : B.BarePlace}
variable (hl : ∀ i, (f i).BarePlaceLink v (w i)) (hb : P.BarePlaceLink w z)

include d hl hb in
theorem barePlaceLink : F.BarePlaceLink v z := by
  refine F.barePlaceLink_of_twist v z ?_ ?_
  · exact tendsto_nhds_unique hb.tendsto_n (tendsto_const_nhds.congr fun i => (hl i).n_eq.symm)
  · intro t X x r
    let l i := (f i).root X
    exact ⟨d.right (fun i => (l i).tw (hl i) t) ((d.link l r).tw hb t),
      (d.compat_link l r).fiber.right_eq⟩

variable {d}
variable {X : E.Bundle} {Y : ∀ i, (A i).Bundle} {x : B.Bundle}
variable {l : ∀ i, (f i).Link X (Y i)} {r : F.Link X x} {b : P.Link Y x}

theorem Compat.tw (h : d.Compat l r b) (t : ℝ) :
    d.Compat (fun i => (l i).tw (hl i) t) (r.tw (d.barePlaceLink hl hb) t) (b.tw hb t) :=
  .of_fiber h.fiber

theorem Compat.red (h : d.Compat l r b) (t : ℝ) :
    d.C.Compat (fun i => (l i).red (hl i) t) (r.red (d.barePlaceLink hl hb) t)
      (P.up (b.red hb t)) := by
  rw [← b.eq_up_red hb t <| h.obj.relHom (d.C.compat_link _ _)
    (fun i => (hl i).proj t _) ((d.barePlaceLink hl hb).proj t _)]
  exact d.C.compat_link _ _

end

include d in
theorem placeLink {v : E.Place} {w : ∀ i, (A i).Place} {z : B.Place}
    (hl : ∀ i, (f i).PlaceLink v (w i)) (hb : P.PlaceLink w z) :
    F.PlaceLink v z where
  toBarePlaceLink := d.barePlaceLink (fun i => (hl i).bare) hb.bare
  spec t {X x} r {U S} h := by
    let l i := (f i).root X
    have k := d.compat_link l r
    exact (d.T_relCut_iff (k.red (fun i => (hl i).bare) hb.bare t)
      (fun i => (hl i).spec t _ ((l i).fiber.rel_cut U))).mpr <|
      hb.spec t _ (k.fiber.relCut (fun i => (l i).fiber.rel_cut U) h)

end OAI.NumberTheory.BSD.AC.Transport.Accompanies
