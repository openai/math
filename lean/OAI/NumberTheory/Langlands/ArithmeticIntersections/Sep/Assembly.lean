module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Pass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Uniform
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HullAPI
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SepAPI
public import OAI.NumberTheory.Langlands.OC.Persistent
public import OAI.NumberTheory.Langlands.OC.BaseAPI
public import OAI.NumberTheory.Langlands.OCGlobal
public import OAI.Probability.Langlands.WeightedSep.API
import OAI.NumberTheory.Langlands.Choices
import OAI.NumberTheory.Langlands.Base.Good
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent

/-!
# Assembly of prescribed arithmetic

We start with a single-field supplier uniform for mesoscopic purposes,
use normal flags & weighted separation to sharpen to full separation,
then exhaust fields while returning to prescribed coordinates. The
ec-extension stage and trimmed limiting stage are traversed as a single
passage: across it persist separation with the same thresholds, ordinary
data in the prescribed formats, and also any passenger property.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open CategoryTheory.Langlands Probability.Langlands

open Arith Separation Filter

section

variable [OC.WireAPI]

theorem scalable {R : Arith} [R.Full] {s : OC.Scale} {F : LField} {d : OC.Data s R}
    (h : d.Good F) : WeightedSep.Scalable R.N := by
  intro r hr
  obtain ⟨A, n, w⟩ := h.all_ranks r hr.le
  exact ⟨tLeft n.inN, tLeft_exact _, fun Y => by rw [← w]; exact len_tObj n.inN Y, hr.le⟩

variable [WeightedSep.Results.{0}]

theorem thresholds {P : ClassPred.{0}} (p : UniformNormal P) :
    ∃ D : ℝ → ℕ, ∀ {R : Arith} [R.Full] [LengthComplete R.N]
      (_ : P R.N) {s : OC.Scale} {F : LField} {d : OC.Data s R},
      d.Good F → R.SeparatesAbove D := by
  choose! D h using fun ε hε => eventually_atTop.mp (WeightedSep.Results.uniform p ε hε)
  exact ⟨D, fun hp _ _ _ hd => separatesAbove_iff.mpr fun ε hε n hn => h ε hε n hn _ hp (scalable hd)⟩

public theorem uniformAPI_of (norm : NormalAPI.{0}) : UniformAPI := by
  obtain ⟨D, h⟩ := thresholds norm.1
  exact ⟨D, fun R _ _ hd _ _ _ good => by
    have := hd.complete
    exact h hd.separating good⟩

end

section

open Cardinal

theorem bound (C : Ac.{0}) : ∃ κ, ∀ Λ ≥ κ, C.SizeLE Λ := by
  refine ⟨max #(C.Obj) #(Σ X Y : C, Mor X Y), fun Λ h =>
    ⟨(le_max_left ..).trans h, fun X Y => le_trans ?_ ((le_max_right ..).trans h)⟩⟩
  refine Cardinal.mk_le_of_injective (f := fun f => ⟨X,Y,f⟩) ?_
  intro f g h
  simpa using h

theorem path [LimitsAPI] [ExistsECAPI] {I : Type} (U : UFrame I) [U.CI]
    (R : I → Arith) [∀ i, (R i).Full] :
    ∃ κ, ∀ Λ ≥ κ, LargeCard Λ → ∃ S, EC S Λ ∧ Nonempty (Passage U R S) := by
  obtain ⟨T, _, _, l, full, trim, -⟩ := LimitsAPI.trim U R
  obtain ⟨κ, c⟩ := bound T.C
  obtain ⟨κ', g⟩ := bound T.G
  refine ⟨max κ κ', fun Λ le large => ?_⟩
  obtain ⟨S, ec, m, hm⟩ := ExistsECAPI.exists_EC T Λ large
    ⟨c _ (le_trans (le_max_left ..) le), g _ (le_trans (le_max_right ..) le)⟩
  have := ec.full
  exact ⟨S, ec, ⟨l.passAlong m hm (reg_of_coherent _)⟩⟩

end

public theorem assemblyAPI_of [OC.WireAPI] [WeightedSep.Results.{0}]
    [LimitsAPI] [ExistsECAPI] [SeparationTransport]
    [OC.Persistent] [OC.BaseAPI] [HaveTiltTrick] (norm : NormalAPI.{0}) :
    AssemblyAPI := by
  rintro Q ⟨P, meso, gain⟩ pass
  obtain ⟨D, dv⟩ := thresholds (norm.2 _ meso)
  refine ⟨D, fun s => ?_⟩
  obtain ⟨t, inj, J, U, ci, F, cofinal, e, he, de⟩ := s.exhaustion LField
  choose L le cplx using fun i => cofinal_complex (F i)
  choose R comp full trim P' Q' store using fun i => gain (L i) t inj
  obtain ⟨κ, step⟩ := path U R
  refine ⟨κ, fun Λ leΛ large => ?_⟩
  obtain ⟨S, ec, ⟨p⟩⟩ := step Λ leΛ large
  have sfull := ec.full
  have strim := ec.trimmed
  have q := pass p Q'
  have sep : S.SeparatesAbove D := p.separatesAbove fun i => by
    obtain ⟨d, good⟩ := store i
    exact dv (P' i) good
  obtain ⟨d, hd⟩ := OC.Persistent.ultra p (fun _ => t) L
    (fun K => (cofinal K).mono fun i h => h.trans (le i)) store
  obtain ⟨d', hd'⟩ := OC.Persistent.reindex (t := s) e he (.of_forall de) hd
  obtain ⟨pr, c, r, -⟩ := OC.BaseAPI.designate hd'
  let B : Base := ⟨S, pr, c⟩
  have ord : B.Ordinary := ⟨s, ⟨r⟩⟩
  have reg := OC.BaseAPI.regular ord
  have := (Base.good reg ec sep ord).valid
  exact ⟨B, (show ∀ C : Base, [C.Valid] → C.R.Ambient by intros; infer_instance) B, ec, sep, reg, ⟨r⟩, q⟩

public theorem exists_prescribed_of [FieldMeso] (api : AssemblyAPI) : ExistsPrescribed := by
  have trivialGain : FieldGain (fun _ => True) := by
    simpa only [FieldGain, true_and] using FieldMeso.exists_pred
  simpa only [ExistsPrescribed, and_true] using api _ trivialGain (by simp [Passenger])

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
