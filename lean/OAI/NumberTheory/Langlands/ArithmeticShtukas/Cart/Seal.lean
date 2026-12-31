module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Paper

/-! Seal vaults together from matching ink and marker claims. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

open LatticeModifications PIT Supply DG Lab Filter Alps.Florin

variable {σ D ι : Type} [AddCommGroup D] {I J : Type} {M : Machine I} {N : Machine J}

open scoped Ac

namespace Enamel

variable {B : Bench} {B' : I → Bench} {R : Graded B.N Grade}
  {R' : ∀ i, Graded (B' i).N Grade}

/-- Year ink mates at every accessible word. -/
structure Kin (e : Enamel R R') (A : Tokens) (x : Ink σ R)
    (y : ∀ i, Ink σ (R' i)) : Prop where
  aux r : e.Cross (x.aux r) (fun i => (y i).aux r)
  coin a n C : C ⊆ A → C.Plain →
    e.MoverMate (x.coin a n C) (fun i => (y i).coin a n C)

end Enamel

namespace Vault

variable [Finite σ] {p : Pattern σ D}

structure Well (v : Vault p M) (P : Playbill M D ι) (L : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ι) (s : Stencil σ ι) : Prop
    extends Rigged p P v.ink v.allow L s where
  face : P.edict.st.F = p.face
  roles : P.edict.roles = fun _ => Design.roles
  covers : s.Covers L

variable {v : Vault p M} {v' : Vault p N} {P : Playbill M D ι} {Q : Playbill N D ι}
  {L : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ι} {s : Stencil σ ι}

lemma Well.marker (h : v.Well P L s) : v.marker = mark P.edict.st.F v.t := by
  rw [h.face]

lemma Well.opened (h : v.Well P L s) (c : Paper.Full P.edict.st v.t) :
    v.Open P L s where
  covers := h.covers
  ready _ := ⟨h.toRigged, c.slip _ _ h.face h.roles⟩
  full := h.marker.symm ▸ c.full

/-- Wire up the calibrated vaults, with full passes on both sides
or (for inclusions) with the right pass following from the left. -/
lemma Well.wire (h : v.Well P L s) (h' : v'.Well Q L s)
    {B : Bridge M N}
    (c : Paper.Full P.edict.st v.t) (c' : Paper Q.edict.st v'.t)
    {incl : Prop}
    (fit : Pass.Full Q.edict.st (mark Q.edict.st.F v'.t) ∨
      (incl ∧ B.Follows P.edict.st (mark P.edict.st.F v.t) Q.edict.st (mark Q.edict.st.F v'.t)))
    (l : Tendsto B.l B.f P.edict.st.U.f)
    (head : P.edict.head = Q.edict.head)
    (note : ∀ w k, v'.t (B.r w k) = v.t (B.l w))
    (kin : ∀ᶠ w in B.f, (B.enamel w).Kin (P.edict.st.K (B.l w)).tokens
      (v.ink (B.l w)) (fun k => v'.ink (B.r w k))) :
    v.Wire v' B P Q L incl where
  coupled _ seed _ surj pair := {
    ready := ⟨s, h.covers, (h.opened c).ready _, h'.toRigged, c'.slip _ _ h'.face h'.roles⟩
    head := head
    seed := pair
    fit := (h.opened c).full
    fit' := by
      rw [← h.marker, ← h'.marker] at fit
      exact fit.imp_right (fun h => ⟨surj h.1, h.2⟩)
    ink := by
      have tender := h.funds.tender ((h.opened c).ready seed).slip.layout
      filter_upwards [l.eventually tender, kin] with w tender kin
      exact ⟨note w, kin.aux, fun a j => kin.coin _ _ _ (tender a j).legal (tender a j).plain⟩
  }

end Vault

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
