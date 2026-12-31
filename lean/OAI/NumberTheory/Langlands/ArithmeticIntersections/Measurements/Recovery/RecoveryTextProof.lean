module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Recovery.RecoveryText
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridgeAPI.PlaceAPI
import OAI.NumberTheory.Langlands.SeparationScale
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleFull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralFunctor

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Recovery

open Arith

variable {I : Type} {D : Arith}

private theorem separating_scaled [Full D] (h : Separating D.N) (v : Speed) :
    Separating (D.scale v).N := by
  let L : AF D.N (D.scale v).N :=
    { obj := fun X => ((Bundle.scale_neutral v _).mpr (D.neutral_ofN X)).inN
      map := fun f => f
      map_add := fun _ _ => rfl
      map_aid := fun _ => rfl
      map_seq := fun _ _ => rfl }
  have e : L.Exact := AF.Exact.of_seq D.exact_nObj (D.scale v).faithful_nObj
  exact h.map (AF.scales_one_iff.mpr ⟨e, fun _ => rfl⟩)

private theorem valid {J : Ribbon D.B} (h : J.Valid) (v : Speed) : (pulled J v).Valid :=
  ⟨fun x => (Bundle.scale_neutral v _).mpr (h.neutral x), h.rank⟩

variable [PlaceBridgeAPI] [LimitsAPI] [RealizationAPI] [RecoveryAPI]

private theorem plan (c : Clock I)
    {A : I → Arith} [∀ i, Full (A i)]
    {J : (i : I) → Ribbon (A i).B} (valid : ∀ i, (J i).Valid)
    (sep : ∀ i, Separating (A i).N)
    (v : (i : I) → ℕ → (A i).Place)
    (hv : ∀ i, Pairwise fun j k => (v i j).Coprime (v i k))
    (cost : ℕ → ℝ) (pos : ∀ n, 0 < cost n)
    (wt : ∀ i n, (v i n).weight = cost n) :
    Plan c J := by
  constructor
  · obtain ⟨T,L,m,l,h,k,-⟩ := LimitsAPI.trim c.U A
    exact ⟨T,L,h,k,m,⟨l⟩⟩
  intro T L _ _ m l
  refine ⟨RealizationAPI.realize c valid l, ?_⟩
  intro F h r k hk
  choose w hw using fun n => PlaceBridgeAPI.paired l.pass (fun i => v i n) (pos n)
    (tendsto_const_nhds.congr fun i => (wt i n).symm)
  have cop : Pairwise fun i j => (w i).Coprime (w j) :=
    fun i j ne => PlaceBridgeAPI.coprime (hw i).some (hw j).some (.of_forall fun a => hv a ne)
  obtain ⟨S,f,t,m,s,_,_,d⟩ :=
    RecoveryAPI.recover (fun i => ⟨_,sep i⟩) valid w cop l h r k hk
  exact ⟨S,f,t,m,s,d⟩

public theorem recovery_text : RecoveryOfCharges := by
  intro R _ v cop sep D _ m h J hJ I c
  have sep' : Separating D.N :=
    sep.map (AF.scales_one_iff.mpr ⟨h.exact_neutralAF, h.len_neutralAF⟩)
  let w n := m.place (v n)
  have cop' : Pairwise fun i j => (w i).Coprime (w j) :=
    fun _ _ ne => (m.coprime_iff rfl rfl).mpr (cop ne)
  constructor
  · exact plan c (fun _ => hJ) (fun _ => sep') (fun _ => w) (fun _ => cop') _
      (fun n => (w n).weight_pos) (fun _ _ => rfl)
  intro a
  refine plan c (fun _ => valid hJ _) (fun _ => separating_scaled sep' _)
    (fun i n => (w n).scale (a i)) ?_ _ (fun n => (w n).weight_pos) (fun _ _ => rfl)
  intro i j k ne
  exact (((w j).scales_scale _).coprime_iff ((w k).scales_scale _)).mpr (cop' ne)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Recovery
