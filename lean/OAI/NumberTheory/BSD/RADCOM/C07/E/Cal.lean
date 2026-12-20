module

public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Calibration
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Valid
public import OAI.NumberTheory.BSD.RADCOM.C07.E.KernelDefs
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Fraction
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Shape

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PhaseV

open Cones Sheet MeasureTheory

section

variable {T : Tower} [T.CoreBridge] {W : Coh} [W.Coords]
  {Ps : GoodSet} [W.RRegular Ps] {G : QGroup} (v : PhaseV T W Ps G)

/-- Pencil profile prefix. -/
def preKer (z : Finset ℕ) (B : Box) (w : ℝ) (f : Profile G) : HMat ℕ → W.G.Cut :=
  v.ker z B w fun A C => (v.phase A).slotKer B w f * (W.η.ob (W.horiz T.E C)).full

/-- Quotient for an event intersected with a profile prefix. -/
abbrev preQ (z : Finset ℕ) (B : Box) (w : ℝ) (p : Pairing T.E.dyadic)
    (e : Event) (f : Profile G) : Pen T W.G :=
  v.eventQOn z B w p e (v.preKer z B w f)

structure PrefixLaw (y z : Finset ℕ) (B : Box) (w : ℝ) (f : Profile G) : Prop where
  flat : (v.slot z B w).gen.FlatCut (v.preKer z B w f)
  dp {A C : HMat ℕ} (ha : A.DP y) (hc : C.DP z) :
    v.preKer z B w f (A+C) =
      (v.phase A).slotKer B w f * (W.η.ob (W.horiz T.E C)).full

structure PrefixEventLaw (y z : Finset ℕ) (c : ℝ) (B : Box) (w : ℝ)
    (p : Pairing T.E.dyadic) (e : Event) (f : Profile G) : Prop where
  flat_sup : (v.eventSlot z B w p e).gen.FlatCut (v.eventKer z B w p e ⊔ v.preKer z B w f)
  flat_inf : (v.eventSlot z B w p e).gen.FlatCut (v.eventKer z B w p e ⊓ v.preKer z B w f)
  rank {A : HMat ℕ} (ha : A.DP (y ∪ z)) (hl : e.Legal B p A) :
    ((v.preQ z B w p e f).obj A).rk =
      (c * ∏ i ∈ y ∪ z, A.diagonal i) *
        ∫ x in f.hypo,
          e.frac (fun i => cap (A.diagonal i) (A.diagonal (p.j i))) (x.1.t,x.2) ∂v.intensity.μ

structure ProfileLaw (y : Finset ℕ) (c : ℝ) : Prop where
  prefixes {z} (room : VMark.Room .E y z) (B : Box) (w) {f : Profile G} (hf : f ≤ B.profile) :
    v.PrefixLaw y z B w f
  anti {z} (room : VMark.Room .E y z) (B : Box) (w) {f g : Profile G}
      (h : f ≤ g) (hg : g ≤ B.profile) {A} (ha : A ∈ (v.slot z B w).dom) :
    v.preKer z B w g A ≤ v.preKer z B w f A
  event {z B} {p : Pairing T.E.dyadic} {e : Event} (room : VMark.Room .E y z)
      (hp : p.Valid y z) (signed : p.Signed) (he : e.Valid B p.s) (w)
      {f : Profile G} (hf : f ≤ B.profile) :
    v.PrefixEventLaw y z c B w p e f
  cross {Y : Tests T W.N} (hY : Y.Good) (cal : v.Calibration Y y c)
      {B i j e l A} (p : CalPair y B i j e l A)
      {f : Profile G} (hf : f ≤ B.profile) (w) :
    (v.preQ {j} B w (.one i j) (.coneConst {i} e l) f).gram Y.g Ob.rk A i j =
      (c * ∏ k ∈ y.erase i, A.diagonal k) •
        ∫ x in f.hypo, Trials.D e l (x.1.t,x.2) • x.1.s ∂v.intensity.μ

end

class ProfileTheory : Prop where
  law {T : Tower} [T.Laws] [T.Levels] [T.Bridge] {W : Coh} [W.Coords] [W.TorComplete]
    {Ps : GoodSet} [W.RRegular Ps] {G : QGroup} {v : PhaseV T W Ps G}
    {y : Finset ℕ} {c K : ℝ} (good : ∀ p ∈ Ps, T.E.Good p)
    (valid : v.Valid y c K) (masks : v.Masks y) :
    v.ProfileLaw y c

end OAI.NumberTheory.BSD.RADCOM.PhaseV
