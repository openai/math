module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.ExtractionAPI.Extraction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridgeAPI.PlaceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PairTwist
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RecoveryAPI.KraftAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PairAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PFAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.ScrollAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Crew
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Clock.ClockExample
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
import OAI.NumberTheory.Langlands.SeparationScale
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CenterTransport

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

open CategoryTheory.Langlands
open scoped Ac
open Arith Filter

section
variable (A : Arith) [Full A] (r : {x : ℝ // 0 < x})

private def neutral : AF A.N (A.scale r).N where
  obj X := ⟨_, (gentle_current A r).neutral _ (A.neutral_ofN X)⟩
  map f := f
  map_aid _ := rfl
  map_add _ _ := rfl
  map_seq _ _ := rfl

omit [Full A] in
private theorem scales : (neutral A r).Scales 1 where
  exact := AF.Exact.of_seq (show ((neutral A r).seq (A.scale r).nObj).Exact from A.exact_nObj)
    (A.scale r).faithful_nObj
  len_mul _ := (one_mul _).symm
  nonneg := zero_le_one

private theorem striate (s : Striate A) : Striate (A.scale r) := by
  obtain ⟨_, s⟩ := s
  exact ⟨inferInstance, s.map (scales A r)⟩

end

public theorem extract [PairAPI.{0}] [RealizationAPI] [LimitsAPI] [PlaceBridgeAPI]
    [RecoveryAPI] [PairTwistAPI] [GoodModelAPI] [EvalSimplex]
    [∀ R : Arith, ∀ [Full R], SlopeTensor R]
    [∀ R : Arith, ∀ [Full R], SingAPI R.G]
    [∀ R : Arith, ∀ [Full R], LocalSingAPI R]
    [∀ R : Arith, ∀ [Full R], CellAPI R]
    [∀ R : Arith, ∀ [Full R], PFAPI R]
    [∀ R : Arith, ∀ [Full R] [BandAPI R], GenScrollAPI R]
    [∀ R : Arith, ∀ [Full R] [BandAPI R], LocScrollAPI R] :
    ExtractionAPI := by
  intro A _ _ _ W _ price N _ _ op
  obtain ⟨V, hV⟩ := Clock.exists_eventuallyDivisible
  let c := Clock.product V V hV
  obtain ⟨J, j⟩ := price.ribbon
  obtain ⟨_, _, _, l, _, _, _⟩ := LimitsAPI.trim c.U (ebb A c)
  let := Fintype.ofFinite N
  obtain ⟨S, _, _, p, F, ⟨b⟩, r⟩ :=
    nursery j price.many (fun _ => striate A _ price.separation) l
      (Fintype.card_pos (α := N))
  have := PairTwistAPI.rules p
  obtain ⟨s⟩ := dawn b j (fun X Y => X.hn_tensor Y) (fun X Y => X.hn_tensor Y) op (Fintype.equivFin N) r
  let (v : W) (i) : (lock c v.val i).Central := (v.val.scales_scale _).central
  obtain ⟨q⟩ := crew s
  exact ⟨_, _, _, _, q.conditions price.coprime⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
