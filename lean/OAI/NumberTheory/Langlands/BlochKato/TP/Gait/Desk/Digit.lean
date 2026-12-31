module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Sheets
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Codec
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Slice
public import OAI.NumberTheory.Langlands.BlochKato.TP.Digit
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.QPVolume
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Quarto

/-!
# Prefix across Arch digitization

Singleton port prefixes, replacement intermediate model
(compare LAU and AV).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

open Scale Studio Amp Braid _root_.Filter
open scoped TargetRingTC

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

variable {D : Cadre K} {dye : D.Pigment}
variable (B : Braid D dye) (T : TanShift D.E) (U : Zoom T.target)
variable (I : Batch)

section RowCut

variable (v d w : ℕ → (ℕ →₀ Pole K))

/-- Transfer of projection along a unary split. -/
abbrev rowCut : B.play T U I v →ₗ[U.target.R] B.play T U I d :=
  U.lin fun n => LinearMap.piMap fun _ => B.cut T (v n) (d n) (w n)

def Hinged (b : ℕ → ℝ) : Prop :=
  ∀ᶠ n in uf.f, ∃ i a p, BoxSplit b i a p (v n) (d n) (w n)

variable {B T U I v d w}

lemma Hinged.symm {b : ℕ → ℝ} (s : Hinged v d w b) : Hinged v w d b :=
  s.mono fun _ ⟨_,_,_,t⟩ => ⟨_,_,_,t.symm⟩

private lemma of_uniform {f : ℕ → ℝ} (h : RowQP (fun n (_ : I n) => f n)) : QP' f := by
  obtain ⟨c,hc,k⟩ := h
  refine QP.of_abs_le hc ?_
  ultra [k] with n hn
  exact hn (I.first _)

lemma qp_boxVol {b : ℕ → ℝ} (hb : ∀ i, 0 < b i) (P : Packets K)
    {z : HD I K} (hd : Draw z (fun n _ => rect (d n))) :
    QP' (fun n => boxVol b (d n)) := by
  exact of_uniform ((hd.qp_vol P hb).congr (.of_forall fun n _ =>
    (boxVol_eq (d := rect (d n)) rfl).symm))

/-- Preservation of ice relies only on row cuts' price, hence on
the volume of the **target** box d. -/
lemma rowCut_ice (he : B.Endorsed T) (s : Hinged v d w D.b)
    (hv : QP' (fun n => boxVol D.b (d n))) {r : HR}
    {y : B.play T U I v} (hy : y ∈ U.ice (B.troupe T I v) r) :
    rowCut B T U I v d w y ∈ U.ice (B.troupe T I d) r := by
  let bill n := B.loudness * boxVol D.b (d n)
  let H n := 2 + Nat.card (I n) * bill n
  have hn n : 2 ≤ H n := by
    have : 0 ≤ bill n :=
      mul_nonneg (Nat.cast_nonneg _) (finprod_nonneg fun _ =>
        div_nonneg (le_max_right ..) (D.pos _).le)
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) this)
  have qp : QP' H :=
    QP'.add (qp_std _) (QP'.mul I.troupeBatch.qp (QP'.mul (qp_std _) hv))
  refine U.lin_tray_ice I _ _ (fun n => bill n / H n) _
    (K := fun n => H n ^ B.loudness) (QP.pow qp _) ?_ hy
  filter_upwards [s] with n hn'
  obtain ⟨_,_,_,k⟩ := hn'
  refine ⟨?_, fun _ => he.cut_bound k (hn n)⟩
  rw [← mul_div_assoc, div_le_iff₀ ((by norm_num : (0 : ℝ) < 2).trans_le (hn n)), one_mul]
  exact le_add_of_nonneg_left (by norm_num)

private lemma rep_roundtrip (y : B.play T U I v) (d w : ℕ → (ℕ →₀ Pole K)) :
    ∀ᶠ ω in U.env, ∀ i,
      U.rep (B.ascent T U I d v (rowCut B T U I v d w y)) ω i =
        B.rise T (d (U.idx ω)) _ (B.cut T _ _ (w (U.idx ω)) (U.rep y ω i)) := by
  let f n := LinearMap.piMap (fun _ : I n => B.cut T (v n) (d n) (w n))
  let g n := LinearMap.piMap (fun _ : I n => B.rise T (d n) (v n))
  filter_upwards [U.rep_lin f y, U.rep_lin g (U.lin f y)] with ω hf hg i
  exact congrFun (hg.trans (congrArg _ hf)) i

lemma rowCut_add (he : B.Endorsed T) (s : Hinged v d w D.b)
    (y : B.play T U I v) :
    B.ascent T U I d v (rowCut B T U I v d w y) +
      B.ascent T U I w v (rowCut B T U I v w d y) = y := by
  apply U.ext
  filter_upwards [rep_roundtrip y d w, rep_roundtrip y w d, U.eventually s,
    U.rep_add (B.ascent T U I d v (rowCut B T U I v d w y))
      (B.ascent T U I w v (rowCut B T U I v w d y))] with ω hd hw hs ha
  obtain ⟨_,_,_,s⟩ := hs
  funext i
  rw [ha, Pi.add_apply, hd, hw]
  exact he.cut_add s _

variable [Stabilizers K] [SecondCountableTopology K] [HasContact K]
variable {W : D.Swivel dye} {R : Rates K} {g : (W.aura (T.zoom U)).Shines R}

local notation "stageGrid" => Dust.X (Aura.dust (Cadre.Swivel.aura W (TanShift.zoom T U)) I)

private lemma diff_mem {R D : Type} [Ring R] [PartialOrder D] {F : Fabric R D}
    {a b c} (ha : a ≤ c) (hb : b ≤ c)
    {x : F.W a} {y : F.W b} {z : F.W c}
    (eq : z = F.Wup ha x + F.Wup hb y) :
    (z : F.A) - x ∈ F.W b := by
  rw [eq]
  change (x : F.A) + y - x ∈ F.W b
  rw [add_sub_cancel_left]
  exact y.property

lemma rowCut_digit (he : B.Endorsed T) (k : B.Performing T U W R g)
    (s : Hinged v d w D.b)
    {v' d' w'} (tv : Backdrop T U W I v v') (td : Backdrop T U W I d d')
    (tw : Backdrop T U W I w w') (ld : d' ≤ v') (lw : w' ≤ v')
    {y} (hy : y ∈ U.ice (B.troupe T I v) room) :
    (B.digit T U W R I v v' y : (stageGrid).A) -
      B.digit T U W R I d d' (rowCut B T U I v d w y) ∈ (stageGrid).W w' := by
  let yd := rowCut B T U I v d w y
  let yw := rowCut B T U I v w d y
  have hd : yd ∈ U.ice (B.troupe T I d) room :=
    rowCut_ice he s (qp_boxVol D.pos W.P td.draw) hy
  have hw : yw ∈ U.ice (B.troupe T I w) room :=
    rowCut_ice he s.symm (qp_boxVol D.pos W.P tw.draw) hy
  exact diff_mem ld lw
    ((congrArg (B.digit T U W R I v v') (rowCut_add he s y).symm).trans
      (((k tv).add ((k td).rise_ice tv ld hd) ((k tw).rise_ice tv lw hw)).trans
        (congrArg₂ (· + ·) ((k td).rise tv ld hd) ((k tw).rise tv lw hw))))

end RowCut

variable (d : Desk K)

abbrev padLine (x : ℕ) (p : ℕ → Pole K) : ℕ → (ℕ →₀ Pole K) :=
  fun n => d.pad x (p n)

abbrev chamberLine (x : ℕ) (p q : ℕ → Pole K) : ℕ → (ℕ →₀ Pole K) :=
  fun n => d.chamber x (p n) (q n)

/-- Transfer of the slicer (single copy). -/
abbrev rowSlicer (x : ℕ) (p q : ℕ → Pole K) :
    B.play T U I (d.padLine x q) →ₗ[U.target.R] B.play T U I (d.padLine x p) :=
  rowCut B T U I _ _ (d.chamberLine x p q)

namespace Valid

variable {B T U I d}
variable (h : d.Valid) {u v : HP I K} {p q : ℕ → Pole K}
include h

lemma slice_hinged (e : D.b = d.b) (x : ℕ) (hu : d.Cutout u p)
    (le : p ≤ᶠ[uf.f] q) :
    Hinged (d.padLine x q) (d.padLine x p) (d.chamberLine x p q) D.b :=
  (le.and hu.nice).mono fun _ ⟨l,hp⟩ => ⟨_,_,_,h.slice_split e x hp l⟩

lemma slicer_ice (e : D.b = d.b) (he : B.Endorsed T)
    (P : Packets K) (x : ℕ) (hu : d.Cutout u p)
    (le : p ≤ᶠ[uf.f] q)
    {r : HR} {y} (hy : y ∈ U.ice (B.troupe T I (d.padLine x q)) r) :
    d.rowSlicer B T U I x p q y ∈ U.ice (B.troupe T I (d.padLine x p)) r :=
  rowCut_ice he (h.slice_hinged e x hu le) (qp_boxVol D.pos P (d.draw_Pad x hu.draw)) hy

variable [Stabilizers K] [SecondCountableTopology K] [HasContact K]
variable {W : D.Swivel dye} {R : Rates K} {g : (W.aura (T.zoom U)).Shines R}

/-- The dusty fabric of a shining aura is aligned. -/
lemma framed_dust {A : Aura K} (g : A.Shines R) (e : A.b = d.b) (I : Batch) :
    d.Framed (A.dust I).X :=
  ⟨h, A.P, by rw [← e]; exact (g.boarded I.troupeBatch).X_use.loom.toAligned⟩

local notation "stageGrid" => Dust.X (Aura.dust (Cadre.Swivel.aura W (TanShift.zoom T U)) I)

/-- Digitizing before or after taking prefix. The upper Arch input
must belong to room ice; its prefix then does too
(`slicer_ice`). -/
lemma slicer_digit (e : D.b = d.b) (he : B.Endorsed T) (k : B.Performing T U W R g)
    (x : ℕ) (hu : d.Cutout u p) (hv : d.Cutout v q) (le : u ≤ v)
    {y} (hy : y ∈ U.ice (B.troupe T I (d.padLine x q)) room) :
    ((stageGrid).up ∅ (d.leaf_anti x le)).H 1
      (d.codec stageGrid x v (B.digit T U W R I (d.padLine x q) (d.Pad x v) y)) =
    d.codec stageGrid x u
      (B.digit T U W R I (d.padLine x p) (d.Pad x u) (d.rowSlicer B T U I x p q y)) := by
  apply ((h.framed_dust g e I).codec_lower_iff hu.neat hv.neat le _ _).mpr
  exact rowCut_digit he k (h.slice_hinged e x hu ((hu.le hv).mp le))
    (h.tableau_Pad e x hv.neat.1 hv.draw)
    (h.tableau_Pad e x hu.neat.1 hu.draw)
    (h.tableau_Chamber e x le hu.draw hv.draw)
    (d.Pad_mono x le) (d.Chamber_le x hu.neat.1 _) hy

end Valid
end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
