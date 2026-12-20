module

public import OAI.NumberTheory.BSD.C08.Split.RepairGap
import OAI.NumberTheory.BSD.C08.Split.Codec
import OAI.NumberTheory.BSD.C08.Split.ExactCode
import OAI.NumberTheory.BSD.C08.Slot.Diag
import OAI.NumberTheory.BSD.C08.Slot.TransferOps
import OAI.NumberTheory.BSD.Cat.Ultra.LimitMore
import OAI.NumberTheory.BSD.Cat.Xfer

noncomputable section
set_option linter.unusedSectionVars false
namespace OAI.NumberTheory.BSD.C08.Split
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR
variable {C D : Stage} [C.Tensor] [C.Full] [D.Tensor] [D.Full]
variable {L N : ℕ} {K : Type} [Group K] [MetricSpace K] {d : Fin N → K}
variable {T : C.Obj} {t : Target T L K} {ε ξ ζ : ℝ}
variable [C.TensorFlat] [C.TensorVol] [D.TensorFlat] [D.TensorVol]
variable {P : Transport (fun _ : ℕ => C) D} [P.Monoidal] [P.Exact]
variable {u : Ultrafilter ℕ} {X : D.Obj}

open Filter Topology

private theorem coded [C.Rational]
    (hv : ∀ x : ℝ, 0 < x → ∃ Y : C.Obj, Y.vol = x)
    (hζ : 0 < ζ) (g : Gadget t d ε ξ ζ) :
    Nonempty (Coded t d ε ξ ζ) := by
  obtain ⟨U,V,w,hU,hB,hV,h⟩ :=
    Codec.normalized hv g.vol_S ⟨g.B.vol_nonneg,g.vol_B.2⟩ hζ
  exact ⟨⟨g.toKit, U,V,w,hU,hB,hV,h g.vol_A.le _ g.channel_q,h g.vol_B.2 _ g.channel_r⟩⟩

private theorem bounded (hu : P.Ultra u) (A : ℕ → C.Obj) {r : ℝ}
    (h : ∀ i, (A i).vol ≤ r) :
    ∃ a, Nonempty (P.Link A a) :=
  P.has (hu.adm ⟨r, .of_forall (fun i => by simpa using h i)⟩)

private theorem vol_eq (hu : P.Ultra u) {A : ℕ → C.Obj} {a : D.Obj}
    (la : P.Link A a) {r : ℝ} (h : ∀ i, (A i).vol = r) : a.vol = r :=
  tendsto_nhds_unique (hu.tendsto_vol_one la)
    (tendsto_const_nhds.congr' (.of_forall fun i => (h i).symm))

private theorem vol_dense (hu : P.Ultra u)
    (hv : ∀ x : ℝ, 0 < x → ∃ Y : C.Obj, Y.vol = x) :
    ∀ x : ℝ, 0 < x → ∃ Y : D.Obj, Y.vol = x := by
  intro x hx
  obtain ⟨A,hA⟩ := hv x hx
  obtain ⟨a,⟨la⟩⟩ := bounded hu (fun _ => A) (fun _ => le_rfl)
  exact ⟨a, vol_eq hu la (fun _ => hA)⟩

private theorem lim_le (u : Ultrafilter ℕ) {a b : ℕ → ℝ} {x y : ℝ}
    (h : ∀ i, a i ≤ b i)
    (ha : Tendsto a u (𝓝 x)) (hb : Tendsto b u (𝓝 y)) :
    x ≤ y := le_of_tendsto_of_tendsto' ha hb h

private theorem lim_code (hu : P.Ultra u) (lt : P.Link (fun _ => T) X)
    {ζ : ℕ → ℝ} (hz : Tendsto ζ u (𝓝 0))
    (c : ∀ i, Coded t d ε ξ (ζ i)) :
    Nonempty (Coded (t.diag lt) d ε ξ 0) := by
  obtain ⟨A,⟨lA⟩⟩ := bounded hu (fun i => (c i).A) (fun i => (c i).vol_A.le)
  obtain ⟨S,⟨lS⟩⟩ := bounded hu (fun i => (c i).S) (fun i => (c i).vol_S.le)
  obtain ⟨W,⟨lW⟩⟩ := bounded hu (fun i => (c i).W) (fun i => (c i).vol_W.le)
  obtain ⟨B,⟨lB⟩⟩ := bounded hu (fun i => (c i).B) (fun i => (c i).vol_B.2)
  obtain ⟨R,⟨lR⟩⟩ := bounded hu (fun i => (c i).R) (fun i => (c i).vol_R)
  obtain ⟨U,⟨lU⟩⟩ := bounded hu (fun i => (c i).U) (fun i => (c i).vol_U.trans (c i).vol_B.2)
  obtain ⟨V,⟨lV⟩⟩ := bounded hu (fun i => (c i).V) (fun i => (c i).vol_V.le)
  obtain ⟨q,hq⟩ : ∃ q, (lA.tens lS).relHom lB (fun i => (c i).q) q := ⟨_,rfl⟩
  obtain ⟨r,hr⟩ : ∃ r, (lB.tens lS).relHom lR (fun i => (c i).r) r := ⟨_,rfl⟩
  obtain ⟨σ,hσ⟩ : ∃ σ, lR.relHom lR (fun i => (c i).σ) σ := ⟨_,rfl⟩
  obtain ⟨p,hp⟩ : ∃ p, (lS.tens (lt.tens lW)).relHom (lS.tens (lt.tens lW)) (fun i => (c i).p) p := ⟨_,rfl⟩
  obtain ⟨w,hw⟩ : ∃ w, lU.relHom (lS.tens lV) (fun i => (c i).w) w := ⟨_,rfl⟩
  obtain ⟨F,hF⟩ : ∃ F : Fin N → (A ⊗ₒ X).Cut, ∀ k, (lA.tens lt).relCut (fun i => (c i).F k) (F k) :=
    ⟨_,fun _ => rfl⟩
  have vb := hu.tendsto_vol_one lB
  have vu := hu.tendsto_vol_one lU
  refine ⟨{
    A := A, S := S, W := W, B := B, R := R
    q := q, r := r, σ := σ, p := p, F := F
    U := U, V := V, w := w
    vol_A := vol_eq hu lA (fun i => (c i).vol_A)
    vol_S := vol_eq hu lS (fun i => (c i).vol_S)
    vol_W := vol_eq hu lW (fun i => (c i).vol_W)
    vol_B := isClosed_Icc.mem_of_tendsto vb (.of_forall fun i => (c i).vol_B)
    vol_R := lim_le u (fun i => (c i).vol_R) (hu.tendsto_vol_one lR) tendsto_const_nhds
    vol_U := lim_le u (fun i => (c i).vol_U) vu vb
    vol_B_le := lim_le u (fun i => (c i).vol_B_le) vb (vu.add hz)
    vol_V := vol_eq hu lV (fun i => (c i).vol_V)
    exchange := ?_
    predicts := ?_
    recovers := ?_
    ker_q := ?_
    ker_r := ?_
  }⟩
  · refine lim_le u (fun i => (c i).exchange)
      (hu.tendsto_len_one (l := lR) ?_) hz
    unfold exchangeError withTail
    xfer
  · intro k
    refine lim_le u (fun i => (c i).predicts k)
      (hu.tendsto_len_one (l := lB.tens (lt.tens lW)) ?_) (vb.const_mul _)
    unfold feed withTail predSlot
    xfer
  · intro J
    refine lim_le u (fun i => (c i).recovers J)
      (hu.tendsto_gap_one (l := ((lA.tens lt).tens (lA.tens lt)).tens lt) ?_ ?_) tendsto_const_nhds
    · unfold Quad.pair
      have hJ : (lt.tens lt).relCut (fun _ => t.event J) ((t.diag lt).event J) := rfl
      xfer
    · unfold Quad.read Quad.one Quad.two Quad.three Quad.four
      rw [show (t.diag lt).val = t.val from rfl]
      xfer
  · refine lim_le u (fun i => (c i).ker_q)
      (hu.tendsto_len_one (l := lA.tens lU) ?_) (hz.const_mul _)
    unfold feed withTail
    xfer
  · refine lim_le u (fun i => (c i).ker_r)
      (hu.tendsto_len_one (l := lB.tens lU) ?_) (hz.const_mul _)
    unfold feed withTail
    xfer

private theorem Detector.repaired [MeasurableSpace K] [BorelSpace K] {A X : C.Obj} {s : Slot T X}
    (m : Detector t A s d ε) (hA : A.vol = 1) (hX : X.vol = 1) :
    Repaired t ε := by
  let v : Option (Quad N) → K
    | none => 1
    | some i => i.value d
  refine ⟨_, X, atVertex A s, m.diag.label v, by simp [TensorVol.vol_tens, hA, hX], hX, ?_, ?_⟩
  · intro Z _ ι κ t i j k i' j' k' h h' hne
    rw [TestSlots.read, TestSlots.read, m.diag.push_label_slot, m.diag.push_label_slot]
    exact Diag.comm_label _ _ _ _ (m.commute t i j k i' j' k' h h' hne)
  · intro J
    refine (gap_anti_right _ ?_).trans (m.close J)
    rw [m.diag.label_ev _ Metric.isOpen_thickening.measurableSet]
    refine iSup₂_le fun i h => le_iSup₂_of_le (some i) ?_ le_rfl
    obtain ⟨l,hl,hd⟩ := h
    exact Metric.mem_thickening_iff.mpr ⟨_,⟨l,hl,rfl⟩, by rw [dist_comm]; exact hd⟩

public theorem repair_fill [GadgetGap] : RepairGap := by
  constructor
  intro K _ _ _ _ _ _ _ ε hε
  obtain ⟨N,_,hg⟩ := GadgetGap.exists_gadget K (ε/2) (by positivity)
  obtain ⟨ξ,hξ,he⟩ : ∃ ξ : ℝ, 0 < ξ ∧ ε/2 + Fintype.card (Quad N) * (4 * ξ) ≤ ε := by
    refine ⟨(ε/8) / (Fintype.card (Quad N) + 1), by positivity, ?_⟩
    rw [← le_sub_iff_add_le', ← mul_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨δ,hδ,hg⟩ := hg ξ hξ
  refine ⟨δ,hδ, fun L hL => ?_⟩
  obtain ⟨α,hα,hg⟩ := hg L hL
  refine ⟨α,hα, ?_⟩
  intro C D _ _ _ _ _ _ _ _ _ _ _ P _ _ u hu' hu hv T hT X l M hM
  obtain ⟨d,hg⟩ := hg C hv T hT M hM
  let ζ (n : ℕ) : ℝ := 1 / (n+1)
  have hz : Tendsto ζ u (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hu'
  obtain ⟨c⟩ : Nonempty (Coded (M.target.diag l) d (ε/2) ξ 0) := by
    apply lim_code hu l hz
    intro i
    have hi : 0 < ζ i := by dsimp [ζ]; positivity
    exact (coded hv hi (hg _ hi).some).some
  have hx := vol_eq hu l (fun _ => hT)
  obtain ⟨Y,s,hY,⟨m⟩⟩ := c.detector hx hξ.le he hL (vol_dense hu hv)
  exact m.repaired c.vol_A hY

end OAI.NumberTheory.BSD.C08.Split
