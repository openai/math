module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.GlintStage
public import OAI.NumberTheory.Langlands.JensenMarks
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stand.ScanPrice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Camera.SteadyAtom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp.HarpLens

/-!
# Digit rendering for harp cameras
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]


open Measurements Patchwork Filter Epoch

namespace Stand
variable {p : ℕ} [Fact p.Prime] {N D : Type} {r : Epoch p N}
variable {C : Ac.{0}} [Tensor C] [Rows C] {L : LabelCat C (Shelf D)} [L.Law]
variable {w : Stand L r}

lemma Valid.mild (hw : w.Valid) (A : Row L.cat) {x : r.Clip A.lLab.flat} {v}
    (hx : r.Tame norming x)
    (h : r.Curve norming x r.blank v) (k : r.Curve norming r.blank x v) :
    w.film.price.Mild (fun J => Real.exp (v / (2 * J ^ 2))) (w.scan A x) := by
  intro J hJ
  constructor
  · exact le_of_eq (Q_eq A hJ (by
      rw [hw.scan A hx]
      change (w.slate A x).val _ (w.film.origin A) _ = _
      rw [← blank_origin_right]
      exact hw.curve A h hJ))
  · exact le_of_eq (Q_eq A hJ (by
      rw [hw.scan A hx]
      change (w.film.origin A).val _ (w.slate A x) _ = _
      rw [← blank_origin_left]
      exact hw.curve A k hJ))

end Stand


namespace Harp
open Arith Digit Glint VerticalSystem Glint Reel CameraEye PosModel
open scoped PF.PrimeCentral

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] [Full B.R]
variable {p : Nat.Primes} {N I : Type} [Nontrivial N] [Finite I]
variable {h : Harp B p N} {L : LabelCat B.R.Bs (Meters.Shelf I)} [L.Law]
variable {k : (h.film L).price.Recovery} {cash : h.Bank}
variable [VerticalSystem] [PacketAPI] [PeriodAPI] [Digit.RowAPI]
variable [Literal.Helpers] [ObserveAPI]

lemma renders (good : (h.camera L cash).Good)
    (comp : ∀ s, Compatible (h.r.c s) (cash s)) (valid : (h.stand L).Valid)
    (sc : (h.stand L).Scans k)
    {S : StudyOf p} {V : Region p} (hv : IsOpen V) (hs : V ⊆ S.region)
    (joint : Jensen.On k.S V ((h.camera L cash).atoms k S V))
    (b : Belt I) (f : Wheel) (t : I → ℝ) :
    ((h.stand L).fresco k b f t).Renders S V ((h.camera L cash).atoms k S V) := by
  intro D _ rs cm cd
  obtain ⟨_,hm⟩ := cm
  obtain ⟨_,hd⟩ := cd
  let x := showAt h.r b f t rs
  let A := ((h.stand L).fresco k b f t).row D
  obtain ⟨e,br⟩ := bright h.r b f t rs hd
  have g s := band h.r b f t rs hs hm s (comp s)
  apply joint.markOn
  apply Camera.IsAtom.mem _ hv

  apply Camera.steadyAtom good rfl (fun s z => x (fun _ => z) s)
    (fun s => Stand.rebate (x (fun _ => 0)) s)
    (fun v => (h.stand L).scan A (x v))
  · exact .of_forall fun s => (g s).knows
  · intro z hz
    refine ⟨_,stillShow h.r b f t rs hs hz,.of_forall fun s _ h => congrFun h s⟩
  · intro v
    refine .of_forall fun s => ?_
    have pay : Stand.rebate (x v) s = Stand.rebate (x (fun _ => 0)) s := by
      unfold Stand.rebate x
      rw [pick _ _ _ _ _ v, (g s).cost (v s)]
    have picked : x v s = x (fun _ => v s) s := pick ..
    rw [valid.scan A (br v).1,← pay,← picked]
    rfl
  · exact ⟨_,fun v => valid.mild A (br v).1 (br v).2.1 (br v).2.2⟩
  · exact fun v => sc.rank A (br v).1
  · intro z _
    exact (sc.fresco_show b f t D (stony_iff.mpr (signal_positive rs z))
      (fun i => etch rs (t i) h.r z)).symm

end Harp
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
