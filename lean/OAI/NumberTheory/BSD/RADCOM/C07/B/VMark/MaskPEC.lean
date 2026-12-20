module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Mask
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.PEC
public import OAI.NumberTheory.BSD.RADCOM.Cat.ProjectorDefs

/-!
# Pencil event cuts with masks

The mask action gives an idempotent on the generic slot pen, preserving
all events. Thus events intersected with masks give PECs too, with the
corresponding length formulas. This structure also specializes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PhaseV

open Sheet Cones MeasureTheory

section

variable {T : Tower} [T.CoreBridge] {W : Coh} [W.Coords]
  {P : GoodSet} [W.RRegular P] {G} (v : PhaseV T W P G)
  (y z : Finset ℕ) (c : ℝ)

abbrev maskedKer (B : Box) (w : ℝ) (m : Pairing T.E.dyadic) (e : Event) (U : Set (Z G)) :
    HMat ℕ → W.G.Cut :=
  v.eventKer z B w m e ⊔ v.maskKer z B w U

abbrev maskedQ (B : Box) (w : ℝ) (m : Pairing T.E.dyadic) (e : Event) (U : Set (Z G)) :
    Pen T W.G :=
  v.eventQOn z B w m e (v.maskKer z B w U)

structure MaskedCuts (m : Pairing T.E.dyadic) (B : Box) (e : Event)
    (U : Set (Z G)) : Prop where
  pec (w) :
    (v.slot z B w).PEC (e.tail (v.y ∪ z) B m) (v.maskedKer z B w m e U)
  preserve {D : HMat ℕ} : D.PD (y ∪ z) → ∀ w,
    (v.mask z B w U D).map (v.eventKer z B w m e D) ≤ v.eventKer z B w m e D
  ker {D : HMat ℕ} : D.PD (y ∪ z) → ∀ w,
    v.maskedKer z B w m e U D =
      (v.mask z B w U D).comap (v.eventKer z B w m e D)
  stable {S} {D : HMat ℕ} : MeasurableSet S → D.PD (y ∪ z) → ∀ w,
    (v.mask z B w S D).map (v.maskedKer z B w m e U D) ≤ v.maskedKer z B w m e U D
  piece {S} {D : HMat ℕ} : MeasurableSet S → D.PD (y ∪ z) → ∀ w,
    (v.mask z B w S D).comap (v.maskedKer z B w m e U D) =
      v.maskedKer z B w m e (U ∩ S) D
  comap {A} {D : HMat ℕ} : A ≤ B → e.Valid A m.s → D.PD (y ∪ z) → ∀ w,
    (v.gres z B A w D).comap (v.maskedKer z A w m e U D) =
      v.maskedKer z B w m (.inf e (Event.box A)) U D
  rank {D : HMat ℕ} : D.DP (y ∪ z) → ∀ w,
    ((v.maskedQ z B w m e U).obj D).rk =
      (c * ∏ i ∈ y ∪ z, D.diagonal i) *
        ∫ x in (B.profile.piece U).hypo,
          e.frac (fun i => cap (D.diagonal i) (D.diagonal (m.j i))) (x.1.t,x.2) ∂v.intensity.μ
  spec_dp {A C : HMat ℕ} {p : Nat.Primes} {d : ℝ} :
    A.DP y → C.DP z → p ∈ P → 0 ≤ d → ∀ w,
    (v.slot z B w).spec (W.place p) d (v.maskedKer z B w m e U) (A+C) =
      ((v.phase A).loc p d B w U * ((W.place p).red d (W.horiz T.E C)).id).comap
        (((v.loom A C).locNet B w p d).event B m e)

structure MaskLaw : Prop where
  dp {A C : HMat ℕ} {U} : A.DP y → C.DP z → MeasurableSet U → ∀ B w,
    v.mask z B w U (A+C) = v.proj A B w U * (W.η.ob (W.horiz T.E C)).id
  dp_ker {A C : HMat ℕ} {U} : A.DP y → C.DP z → MeasurableSet U → ∀ B w,
    v.maskKer z B w U (A+C) = (v.proj A B w U).ker * (W.η.ob (W.horiz T.E C)).full
  hom {U} : MeasurableSet U → ∀ B w,
    (v.slot z B w).gen.Hom (v.slot z B w).gen (v.mask z B w U)
  proj {D : HMat ℕ} {U} : MeasurableSet U → D.PD (y ∪ z) → ∀ B w,
    (v.mask z B w U D).Proj ((v.slot z B w).gen.obj D)
  compl {D : HMat ℕ} {U} : MeasurableSet U → D.PD (y ∪ z) → ∀ B w,
    v.mask z B w Uᶜ D = ((v.slot z B w).gen.obj D).id - v.mask z B w U D
  inter {D : HMat ℕ} {U S} :
    MeasurableSet U → MeasurableSet S → D.PD (y ∪ z) → ∀ B w,
    v.mask z B w (U ∩ S) D = v.mask z B w U D ⊚ v.mask z B w S D
  flat {U} : MeasurableSet U → ∀ B w,
    (v.slot z B w).gen.FlatCut (v.maskKer z B w U)
  masked {m : Pairing T.E.dyadic} {B} {e : Event} {U} :
    m.Valid y z → m.Signed → e.Valid B m.s → MeasurableSet U →
    v.MaskedCuts y z c m B e U

end

class MaskTheory : Prop where
  law {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] [W.TorComplete] {P : GoodSet} [W.RRegular P]
    {G} {v : PhaseV T W P G} {y z c K}
    (hm : v.Masks y) (hv : v.Valid y c K) (good : ∀ p ∈ P, T.E.Good p)
    (room : VMark.Room .E y z) :
    v.MaskLaw y z c
  spec {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] [W.TorComplete] {P : GoodSet} [W.RRegular P]
    {G} {v : PhaseV T W P G} {y z c K}
    (hm : v.Masks y) (hv : v.Local y c K) (good : ∀ p ∈ P, T.E.Good p)
    (room : VMark.Room .E y z)
    {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d)
    {m : Pairing T.E.dyadic} {B} {e : Event} {U} :
    m.Valid y z → m.Signed → e.Valid B m.s → MeasurableSet U → ∀ w,
      (v.slot z B w).SpecPEC (e.tail (v.y ∪ z) B m)
        (v.maskedKer z B w m e U) (W.place p) d

alias Masks.maskLaw := MaskTheory.law
alias Masks.masked_spec := MaskTheory.spec

end OAI.NumberTheory.BSD.RADCOM.PhaseV
