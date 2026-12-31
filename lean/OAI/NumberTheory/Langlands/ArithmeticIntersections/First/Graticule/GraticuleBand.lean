module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.RealizationInterval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Graticule.GraticuleBox
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.BasisRead
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.OrdinaryModel.Valid.OrdinaryEmit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.SlotWindow
import OAI.NumberTheory.Langlands.EN.ErrorProof
public import OAI.NumberTheory.Langlands.EN.GoodWorld
import OAI.NumberTheory.Langlands.CapMetric
import OAI.NumberTheory.Langlands.EN.Solar

/-! # The same interval theorem, with arbitrary rounding choices -/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Graticule
open Digit Meters OrdFrame EN _root_.NumberField

variable {o : OrdFrame} {p : Nat.Primes} (g : Graticule o.digitScale p)

section
variable {G : Geo o.kit} {M : OrdinaryModel o p G} {r : ℝ} (mh : M.Valid r)
  [Digit.API]
include mh

/-- As in ShowsLattice, now with arbitrary choices. -/
theorem rounded {D : o.replica} [∀ i, PPower p (D.seq i)] {U} (hu : (o.digit p D).valid U)
    (t : ℝ) :
    M.read D (g.move t U) = warm (M.read D U) t := by
  rw [← (mh.emulates D).delta _ hu]
  exact ((mh.emulates D).eq_iff (g.valid hu _) (Scale.Valid.delta hu _)).mpr
    (g.rank_zero hu _)

variable {F : GField} (ι : F →+* Cp p) (m : Axes o) {U : Width o}
  {X : Profile F.G} (v : ℕ → ℕ) {H : ℝ}

/-- Actual digit point unchanged for any valid model. -/
theorem point (hw : U.Pure p) (hx : X.Step) (hh : 0 ≤ H) :
    M.read (vecRep F m U) (g.slotAt ι m U X v H) =
      M.read (vecRep F m U) (slotV ι m U X v H) := by
  have := hw.vec F m
  exact ((mh.emulates (vecRep F m U)).eq_iff
    (g.slotModel ι m U v hw hx hh).valid (slotV_valid _ _ _ _ hx hh)).mpr
    (g.slotZero ι m U v hw hx hh)

/-- The test unchanged with arbitrary choices.

Low on the source suffices: this covers both the kernel test on *all*
local predicates and the aim test without needing, for instance, that in
this model the shot tested is a generic indicator. -/
theorem aim [Control G] (w : Width o) (hw : U.Pure p) (hx : X.Step) (hh : 0 ≤ H)
    {J : Type} [Fintype J] (b : Module.Basis J ℤ (𝓞 F))
    {x : State G (vecLab F m w).lab} (hl : Low (vecLab F m w) (.id _) x 0) :
    Emit _ (readMap F m w U) x (M.read (vecRep F m U) (slotV ι m U X v H)) ↔
      Emit _ (BasisRead.digitsMap b m w U) x (M.read (vecRep F m U) (g.slotAt ι m U X v H)) := by
  have := hw.vec F m
  have hr : RatesOK G o.labScale.nulls :=
    fun _ h => (mh.rate _).trans ((congrArg (r * ·) h).trans (mul_zero _))
  obtain ⟨_,_,cap⟩ := ((mh.emulates (vecRep F m U)).em
    (slotV_valid ι m U v hx hh)).capped
  have small := BasisRead.small b m w U
  rw [g.point mh ι m v hw hx hh]
  exact ⟨fun e => e.of_sub_small hr hl cap.high small (fun _ => rfl),
    fun e => e.of_sub_small hr hl cap.high (small.neg (vecLab F m U)) (fun _ => (neg_sub ..).symm)⟩

end

open Band

variable {F : GField} {ι : Views F} {W : World o.kit (FinPlace F)} {M : Cameras W}
    (ok : Intervals ι M)
    {b : Bin F} {m : Axes o} {w : Width o} {J : Type} [Fintype J]
    (B : Module.Basis J ℤ (𝓞 F)) {x : State W.gen (vecLab F m w).lab}
    [GoodWorld W] [Digit.API]
include ok

/-- Full-kernel test still works. -/
theorem kernel (v : AbovePrime F p) {H : ℝ} (hh : 0 < H)
    {U : Width o} (h : Precision b p H U) (s : Solution ι M b m w x)
    {y : State (W.loc v.1) (vecLab F m w).lab} (hy : InSegment (vecLab F m w) H y) :
    Emit _ (BasisRead.digitsMap B m w U) y
      ((M p v).read (vecRep F m U) (g.slotAt (ι p v) m U b.profile 0 H)) ↔
      Emits (vecLab F m w) y (reduce W x v.1 H) :=
  (g.aim (ok.model p v) _ m 0 w h.1 b.step hh.le B hy.1.low).symm.trans
    ((s.congruences p v H hh U h).kernel hy)

/-- Same candidates for uniqueness. -/
theorem candidate_iff (gs : ∀ p : Nat.Primes, Graticule o.digitScale p) :
    Candidate ι M b m w x ↔
    IsCut (vecLab F m w) x ∧ lon x = m.ρ * b.μ ∧ W.height x < ⊤ ∧
      ∃ p v, ∀ T : ℝ, ∃ H > T, ∃ U, Precision b p H U ∧
        Emit _ (BasisRead.digitsMap B m w U) (reduce W x v.1 H)
          ((M p v).read (vecRep F m U) ((gs p).slotAt (ι p v) m U b.profile 0 H)) := by
  have low (hx : IsCut (vecLab F m w) x) (v) {H : ℝ} (h : 0 ≤ H) :
      Low _ (.id _) (reduce W x v H) 0 := by
    simpa only [mul_zero] using (hx.1.1.low.dilate h).solar (W.sun v)
  constructor <;> rintro ⟨hx,l,f,p,v,e⟩ <;> refine ⟨hx,l,f,p,v,fun T => ?_⟩ <;>
    obtain ⟨H,h,U,k,c⟩ := e (max T 0) <;> obtain ⟨lt,pos⟩ := max_lt_iff.mp h <;>
    have iff := (gs p).aim (ok.model p v) (ι p v) m 0 w k.1 b.step pos.le B (low hx v.1 pos.le)
  · exact ⟨H,lt,U,k,iff.mp c⟩
  · exact ⟨H,lt,U,k,iff.mpr c⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Graticule
