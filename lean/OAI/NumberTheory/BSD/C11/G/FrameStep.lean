module
public import OAI.NumberTheory.BSD.C11.G.ColumnEnergy
public import OAI.NumberTheory.BSD.C11.G.FrameEnergy
public import OAI.NumberTheory.BSD.C11.A.Center.Ready
import OAI.NumberTheory.BSD.C11.G.Calibrate
import OAI.NumberTheory.BSD.C11.A.Center.Initial
import OAI.NumberTheory.BSD.C11.G.Attainment

/-! # Energy inequality in W: assemble the column input -/

noncomputable section
namespace OAI.NumberTheory.BSD.C11.G
open ShaFiniteness Stage Paints Plane Filter Topology

section
variable (β : Set.Ioc (0 : ℝ) 1)
variable (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]

section Pick
variable {C : Stage} [C.Tensor] [C.Full] {ℓ : Type} (P : Pick C ℓ)

/-- The real Euler fee form for the raw word, restricted to the broadcast plane. -/
def gauge (k : ℕ) : (twoInk β).Euler :=
  rebaseEuler ((P.euler (.of _ J) k).asEuler β) (lens J)

lemma gauge_apply (k : ℕ) :
    gauge β J P k (sw β (basis 0)) (sw β (basis 1)) =
      k * (Fintype.card J * P.calib β 0 1 +
        Fintype.card J * ∑ l, P.p l * penalty β (P.g l)) := by
  rw [gauge, sw_basis, sw_basis, rebaseEuler_probe, lens_mulVec, lens_mulVec,
    BSD.Biform.asEuler_probe, P.euler_rankOne]
  congr 1
  rw [← mul_add]
  simp only [Pick.calib, penalty, sub_add_cancel]
  change (∑ _ : J, P.S.e (.one ..) (QHerm.rankOne (P.coord 0)) (QHerm.rankOne (P.coord 1))) = _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable [C.TensorFlat] [C.TensorVol]

lemma gauge_attains (h : P.Good β)
    (s : Sheet (Word.of P.X (Fin 2) J).obj) (flip) :
    Attains ((((P.initial.col (.of _ _ J)).d s).plane β).pp (A flip)) := by
  rw [Pick.initial, Script.rebase_col, QColumn.d_rebase]
  exact attains_plane (h.blue.bonus _ _).ei (h.blue.real_closed _ _) _ _

end Pick

lemma compact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : ℕ → E}
    (h : IsBoundedUnder (· ≤ ·) wFilter (fun n => ‖f n‖)) :
    ∃ x, Tendsto f wFilter (𝓝 x) := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨x, _, hx⟩ :=
    (isCompact_closedBall (0:E) r).ultrafilter_le_nhds' (wFilter.map f)
      (show ∀ᶠ n in wFilter, f n ∈ Metric.closedBall 0 r from
        (show ∀ᶠ n in wFilter, ‖f n‖ ≤ r from hr).mono
          fun _ hx => Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le hx))
  exact ⟨x,hx⟩

variable {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]
variable {R : RawW C}

lemma gauge_limit (k : ℕ)
    (h : IsBoundedUnder (· ≤ ·) wFilter
      (fun n => ‖((R.P n).euler (.of _ J) k).asEuler β‖)) :
    ∃ g, Tendsto (fun n => gauge β J (R.P n) k) wFilter (𝓝 g) := by
  obtain ⟨e, he⟩ := compact h
  exact ⟨_, ((rebaseEulerL β (lens J)).continuous.tendsto e).comp he⟩

variable [∀ n, (C n).TensorFlat] [∀ n, (C n).TensorVol]
variable {B : Stage} [B.Tensor] [B.Full] [B.TensorFlat] [B.TensorVol]
variable {tr : Transport C B} [tr.Exact] [tr.Monoidal] {hu : tr.Ultra wFilter}
variable {β} {a : ℝ} {p : R.Print tr} (hp : p.Limit hu a β)

include hp

lemma station [ReadyAPI] :
    ∃ g, Station hu (Transport.Link.tensor (fun _ : J => p.link))
      (fun n => (p.gr.book n).mur (.of _ _ (Fin 2) J))
      (fun n => (R.P n).initial.col (.of _ _ J))
      (fun n => (p.gr.raw n).col (.of _ _ J))
      (p.raw.col (.of _ _ J)) (fun n => gauge β J (R.P n)) g := by
  have ready := hp.good.ready p.gr hp.grades
  choose g hg using fun k => gauge_limit β J k (ready.euler_bounded (.of _ J) k)
  refine ⟨g, fun n => ?_, fun K _ => ((hp.raw.col_of J).copies K).real, ?_, hg⟩
  · have hs := hp.good.stage n
    exact
      { grade := (hp.grades.raw n).col_zero (.of _ _ _ J)
        old s := ((R.P n).initial_ei hs.blue (.of _ _ J) s).rebase (lens J)
        fresh s := (ready.raw_ei n (.of _ _ J) s).rebase (lens J)
        attains := gauge_attains β J (R.P n) hs
        top := hs.initial_zero (.of _ _ J)
        vol := (Word.of _ (Fin 2) J).obj_vol_one hs.vol }
  · intro K _ flip
    have hx := sw_nonneg β (A_pd flip).nonneg
    simp only [MatrixDegree.pp, QDegree.plane, MatrixDegree.view_rebase _ _ hx]
    exact ready.raw_safe (.of _ p.Y _ J) (.copies _ _ K) _ (monoPush_nonneg _ _ hx)

lemma calibration {k} {g}
    (hg : Tendsto (fun n => gauge β J (R.P n) k) wFilter (𝓝 g))
    {e : ℝ} (he : Tendsto (fun n =>
      Fintype.card J * ∑ l, (R.P n).p l * penalty β ((R.P n).g l))
        wFilter (𝓝 e)) :
    g (sw β (basis 0)) (sw β (basis 1)) = k * e := by
  refine tendsto_nhds_unique (Paints.Biform.tendsto hg tendsto_const_nhds tendsto_const_nhds) ?_
  simp only [gauge_apply]
  have hcal := (hp.good.calib 0 1).const_mul (Fintype.card J : ℝ)
  simpa only [mul_zero, zero_add] using (hcal.add he).const_mul (k : ℝ)

end

public theorem frameEnergy [ColumnEnergy] [ReadyAPI] : FrameEnergy := by
  constructor
  intro C _ _ _ _ B _ _ _ _ tr _ _ hu R p a β hp ht J _ _ _ b r flip seed s mark Ω _ z f score size
  obtain ⟨g, station⟩ := station J hp
  have c := tendsto_penalty_word ht.tagLaw (ht.measurePreserving J)
    (fun _ _ h => (ht.indep J).indepFun h) ht.tendsto_mul β.val
  rw [← calibration J hp (station.euler r) c]
  have : UFree wFilter := ⟨id, tendsto_id.mono_left wFilter_le⟩
  exact ColumnEnergy.balanced station seed s mark score size

end OAI.NumberTheory.BSD.C11.G
