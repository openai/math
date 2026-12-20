module

public import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.FlowDefs
public import OAI.NumberTheory.BSD.RADCOM.C07.PrSlot.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

variable {W D : Coh} {S : GoodSet} {G : QGroup}

/-- Rational cut on a slot which is stable for radix and masks. -/
structure PhaseRF.Stable (F : PhaseRF W S G) (B : Box) (x : ℝ → W.G.Cut) : Prop
    extends (F.fam.slot B).Stable S x where
  mask (w) {m} : MeasurableSet m → (F.proj B w m).map (x w) ≤ x w

namespace Renew
variable [W.Here] [D.Here]

section
variable (S) (t : ℝ) (X Y : D.C.RF)

/-- Local comparison arrow from old to new. -/
def matchArrow (B : Box) (w : ℝ) (p : Nat.Primes) (d : ℝ) : D.C.Arr :=
  (D.place p).shadow d (X.S B w) (Y.S B (w+t)) (D.η.ob (X.S B w)).id

/-- Match two systems of slots generically and locally after a shift in width. -/
structure Match : Prop where
  obj (B w) : D.η.ob (Y.S B (w+t)) = D.η.ob (X.S B w)
  rad (B p u v) : D.η.arr ((Y.slot B).rad p (u+t) (v+t)) = D.η.arr ((X.slot B).rad p u v)
  res (B A w) : D.η.arr (Y.res B A (w+t)) = D.η.arr (X.res B A w)
  spec (B w) : D.SpecIso (fun p : {p : Nat.Primes // p ∈ S} => D.place p.val)
    (X.S B w) (Y.S B (w+t)) (D.η.ob (X.S B w)).id
  cross {p : Nat.Primes} (hp : p ∈ S) {d : ℝ} (hd : 0 ≤ d)
    {B A : Box} (ha : Box.Cross p d B A) (w : ℝ) :
    Y.cross p d B A (w+t) ⊚ matchArrow t X Y B w p d =
    matchArrow t X Y A w p d ⊚ X.cross p d B A w

end

section
variable (i : W.Map D) (J : D.C.Ob) (t : ℝ) (F : PhaseRF W S G) (F' : PhaseRF D S G)

/-- Compare original and renewed. -/
structure Protect : Prop where
  rho : F'.fam.ρ = F.fam.ρ
  matchesSlots : Match S t ((i.c.table F.fam).right J) F'.fam
  obj (B w) : D.η.ob (F'.fam.S B (w+t)) = i.g.ob (W.η.ob (F.fam.S B w)) * D.η.ob J
  proj (B w m) : F'.proj B (w+t) m = i.g.arr (F.proj B w m) * (D.η.ob J).id
  slotKer (B w P) :
    F'.slotKer B (w+t) P = i.g.cut (F.slotKer B w P) * (D.η.ob J).full
  test (P) : F'.Test P ↔ F.Test P
  d_PS {P} (h : F.Test P) (B w) : D.d (F'.PS B P w) = W.d (F.PS B P w)
  transfer (ht : t = 0) {B x} (h : F.Stable B x) (w) :
    D.Reg (F'.fam.S B w) (i.g.cut (x w) * (D.η.ob J).full) ∧
    W.deg (F.fam.S B w) (x w) ≤ D.deg (F'.fam.S B w) (i.g.cut (x w) * (D.η.ob J).full)

/-- A presentation of the new slot at profile `P`, with prescribed generic. -/
structure Layer (B : Box) (P : Profile G) (w : ℝ) (X : D.C.Ob) : Prop where
  bundle : D.Bundle X
  eta : D.η.ob X = i.g.ob (W.η.ob (F.PS B P w)) * D.η.ob J
  quotient : ∃ q, (q :ₒ F'.fam.S B (w+t) ⟶ X) ∧ q.Epi ∧
    q.ker = F'.prKer B P (w+t) ∧
    D.η.arr q = i.g.arr (W.η.arr (F.prExit B P w)) * (D.η.ob J).id
  degree : D.d X = W.d (F.PS B P w) + t * (F.fam.ρ * P.comass)
  box (h : P = B.profile) : X = F'.fam.S B (w+t)

end

/-- Renewal simultaneously for all admissible phase RFs.
Input and output predicates are predicates of readiness (for the respective rotations). -/
structure Event (i : W.Map D) (old : PhaseRF W S G → Prop) (new : PhaseRF D S G → Prop)
    (J : D.C.Ob) (t : ℝ) (renew : PhaseRF W S G → PhaseRF D S G) : Prop where
  neutral : D.Neutral J
  rank : D.r J = 1
  ready {F} : old F → new (renew F)
  protect {F} : old F → Protect i J t F (renew F)
  lift {F₁ F₂} (h₁ : old F₁) (h₂ : old F₂) {f} (hf : F₁.IsHom F₂ f) :
    ∃ g, (renew F₁).IsHom (renew F₂) g ∧
      ∀ B w, D.η.arr (g (.slot B (w+t))) =
        i.g.arr (W.η.arr (f (.slot B w))) * (D.η.ob J).id

end Renew
end OAI.NumberTheory.BSD.RADCOM
