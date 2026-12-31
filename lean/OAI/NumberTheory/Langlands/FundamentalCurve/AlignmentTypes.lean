module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignmentSpectrum
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveHave
import OAI.NumberTheory.Langlands.UnitaryDualUnit
import OAI.NumberTheory.Langlands.UOpsInduction
import OAI.NumberTheory.Langlands.UOpsOps

/-! Compact types in harmonic space -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

namespace Wave.Realizes

open Analysis.Langlands

variable {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K] [Wave K] [Laws K]
  (H : HilbRep (TimeGroup K)) [Realizes H]

lemma exists_index (ρ : UDual K) :
    ∃ i : (decomp H).Index, i.1.1 = ρ := by
  obtain ⟨t,ht⟩ := MeasureTheory.Measure.nonempty_support (Laws.freq_ne_zero ρ)
  have hp := lt_of_lt_of_le zero_lt_one ((Laws.spectral.bound ρ).lower t ht)
  let p : TimeMode K := (ρ,t)
  change 0 < freq p.1 {p.2} at hp
  rw [freq_eq_mult H] at hp
  let i : (decomp H).Index := ⟨p,0,by exact_mod_cast hp⟩
  exact ⟨i,rfl⟩

lemma exists_emb (ρ : UDual K) :
    ∃ (f : ρ.Space →ₗᵢ[ℂ] H) (t : ℝ), ∀ z x,
      H.ρ z (f x) = f (timeChar t z.1 • ρ.act z.2 x) := by
  obtain ⟨i,rfl⟩ := exists_index H ρ
  let t := i.1.2
  refine ⟨(decomp H).emb i,-t,fun z x => ?_⟩
  rw [← (decomp H).emb_act, TimeMode.act_apply]
  rfl

lemma exists_line :
    ∃ (x : H) (t : ℝ), ‖x‖ = 1 ∧ ∀ z, H.ρ z x = timeChar t z.1 • x := by
  obtain ⟨f,t,h⟩ := exists_emb H 1
  let x : (1 : UDual K).Space :=
    EuclideanSpace.single ⟨0, by simp⟩ 1
  exact ⟨f x, t, by simp [x], fun z => by simp [h]⟩

lemma nontrivial : Nontrivial H := by
  obtain ⟨x,t,h,_⟩ := exists_line H
  exact ⟨x, 0, fun e => by simp [e] at h⟩

lemma detect (X : FRep ℂ K) (h : X.UNITARY) :
    ∃ (I : Type) (_ : Finite I) (f : I → (X →ₗ[ℂ] H)),
      (∀ i k v, f i (X.ρ k v) = H.ρ (1,k) (f i v)) ∧
      ∀ v, (∀ i, f i v = 0) → v = 0 := by
  let D (Y : FRep ℂ K) := ∃ (I : Type) (_ : Finite I) (f : I → (Y →ₗ[ℂ] H)),
      (∀ i k v, f i (Y.ρ k v) = H.ρ (1,k) (f i v)) ∧
      ∀ v, (∀ i, f i v = 0) → v = 0
  have iso {Y Z : FRep ℂ K} (e : Y.Iso Z) : D Z → D Y := by
    rintro ⟨I,hI,f,hf,hin⟩
    obtain ⟨g⟩ := e
    refine ⟨I,hI,fun i => (f i).comp g.toLinearMap, fun i k v => ?_, fun v hv => ?_⟩
    · exact (congrArg (f i) (g.isIntertwining _ _ k v)).trans (hf i k (g v))
    · apply g.injective
      rw [map_zero]
      exact hin _ hv
  apply iso (X.ucl_iso h).symm
  generalize X.ucl h = x
  induction x using URep.Class.induction with
  | zero =>
      have : IsEmpty (Fin (0 : URep.Class K).dim) := by simp
      exact ⟨Empty, inferInstance, fun _ => 0, nofun, fun v _ =>
        (Subsingleton.elim (α := (0 : URep.Class K).Space) v _)⟩
  | step u y ih =>
      obtain ⟨I,hI,f,hf,hin⟩ := ih
      apply iso (u.val.rep_add y)
      obtain ⟨g,t,hg⟩ := exists_emb H u
      refine ⟨Option I, inferInstance, fun i => match i with
        | none => g.toLinearMap.comp (LinearMap.fst ℂ u.Space y.Space)
        | some j => (f j).comp (LinearMap.snd ℂ u.Space y.Space), ?_, ?_⟩
      · rintro (_|j) k v
        · change g (u.act k v.1) = H.ρ _ (g v.1)
          erw [hg]
          simp
        · exact hf j k v.2
      · intro v hv
        exact Prod.ext (g.injective ((hv none).trans (map_zero g).symm)) (hin _ (fun j => hv (some j)))

end Wave.Realizes

open ED

lemma Tower.Level.nontrivial [Division] [HaveHeightSpectrum] [HaveWave]
    {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    (L : T.Level) : Nontrivial L.height :=
  Wave.Realizes.nontrivial L.heightRep

end OAI.NumberTheory.Langlands.FundamentalCurve
