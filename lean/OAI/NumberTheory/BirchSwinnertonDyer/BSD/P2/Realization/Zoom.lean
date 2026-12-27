module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.WorldLink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MarkerJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Classified
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SensorScale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Narrow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Volume

/-!
# Jet fields and unary calibration

Jet fields are the calibrated fields of the joint package's sensors
given by jet levels. Consequently they restrict correctly along rectangles.
On an axis of any spectator rectangle, the readout (jets as well as
pins) is calibrated, through cylinder sensors, to privacy fields.
The resulting maps to bit tests are `SensorScale`s.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Box SharedCat

variable {R : Realization} {u : Factorial} {J : Joint u} {ι : Type} [Finite ι]

namespace Link

variable (L : R.Link J.W J.j) (k : ι ↪ ℝ)

lemma jetAt_eq (a : ι → Pole) (i : ι) (j t) :
    R.jetAt (window R.ref k a) (k i) j t =
      L.field k a ((J.W.onRect J.j a (i, .inr j)).level t) :=
  (L.jet ..).symm

attribute [local instance 2000] Preorder.smallCategory

include L in
lemma rect_inf_jetAt_window {a b : ι → Pole} (h : a ≤ b) (i : ι) (j t) :
    R.rect (window R.ref k a) ⊓ R.jetAt (window R.ref k b) (k i) j t =
      R.jetAt (window R.ref k a) (k i) j t := by
  let s (a) := (J.W.onRect J.j a (i, .inr j)).level t
  have hs (a) : IsSensor (J.W.onRect J.j a) (s a) := IsSensor.atom _ _ _
  have hc : IsSensor (J.W.onRect J.j b) ((J.W.rect ι).cut h) :=
    (Wire.isGate_rect_cut (fun _ => J.standard.below _) h).isSensor
  have pull : (s b).pull ((J.W.rect ι).incl h) = s a := by
    dsimp only [s]
    rw [Wire.onRect_inr, Wire.onRect_inr, Score.level_cylinder, Score.level_cylinder]
    rw [show (J.W.rect ι).incl h = tensorPi.map (fun i => J.W.incl (h i)) from rfl,
        Subobject.pull_cylinder_mono, J.restricts.pull]
  rw [← L.cut k b h, L.jetAt_eq, ← L.inf k hc (hs b), Sheet.cut_eq_image,
    ← Subobject.push_pull, pull, L.jetAt_eq]
  exact L.push k h (hs a)

end Link

namespace ZoomImpl

theorem rect_inf_jetAt (R : Realization) [R.World] {D E : R.Rect} (h : D ≤ E) (x j s) :
    R.rect D ⊓ R.jetAt E x j s = R.jetAt D x j s := by
  obtain ⟨u,J,_,⟨L⟩⟩ := R.linked
  let S := insert x (D.live ∪ E.live)
  have : Finite S := ((D.finite_live.union E.finite_live).insert x).to_subtype
  let k : S ↪ ℝ := Function.Embedding.subtype _
  let i : S := ⟨x, Set.mem_insert ..⟩
  have hD : window R.ref k (fun z => D z) = D :=
    window_self _ _ fun _ ha => ⟨⟨_, .inr (.inl ha)⟩, rfl⟩
  have hE : window R.ref k (fun z => E z) = E :=
    window_self _ _ fun _ ha => ⟨⟨_, .inr (.inr ha)⟩, rfl⟩
  rw [← hD, ← hE]
  exact L.rect_inf_jetAt_window k (fun z => h z) i j s

end ZoomImpl

/-- Calibration at a single axis. -/
structure Zoom (J : Joint u) (D : R.Rect) (x : ℝ) (p : Pole) where
  field : Subobject (J.W.obj p) → R.B.Privacy
  factor : ℝ
  calibrated : Calibrated (J.W.readout p (J.j p)) R.q field factor
  jet (j t) : field ((J.j p j).level t) = R.jetAt (D.update x p) x j t
  cut {q} (h : q ≤ p) : field (J.W.cut h) = R.rect (D.update x q)

namespace Link

variable (L : R.Link J.W J.j) (D : R.Rect)
include L

lemma zoom_window (k : ι ↪ ℝ) (a : ι → Pole) (i : ι)
    (h : window R.ref k a = D.update (k i) (a i)) :
    Nonempty (Zoom J D (k i) (a i)) := by
  let X := fun i => J.W.obj (a i)
  let S := tensorPi (fun z : {j // j ≠ i} => X z.1)
  refine ⟨{
    field w := L.field k a (Subobject.cylinder X i w)
    factor := _ * len S
    calibrated := (L.calibrated k a).precomp _ (Subobject.cylinder_inf (X := X) i)
      (fun hw => hw.cylinder _ _ _) (len_nonneg _) (fun w => ?_)
    jet j t := by
      rw [← h]
      exact L.jet k a i j t
    cut le := by
      rw [L.cylinder_cut, h, update_idem] }⟩
  rw [mul_comm]; exact size_cylinder _ _

lemma exists_zoom (x : ℝ) (p : Pole) : Nonempty (Zoom J D x p) := by
  let E := D.update x p
  let S := insert x E.live
  have : Finite S := (E.finite_live.insert x).to_subtype
  let k : S ↪ ℝ := Function.Embedding.subtype _
  let i : S := ⟨x, Set.mem_insert ..⟩
  let a := fun z : S => E z
  have w : window R.ref k a = E :=
    window_self _ _ fun _ ha => ⟨⟨_, .inr ha⟩, rfl⟩
  have e : a i = p := D.update_self x p
  rw [← e]
  exact L.zoom_window D k a i (by rw [e]; exact w)

def zoom (x : ℝ) (p : Pole) : Zoom J D x p :=
  (L.exists_zoom D x p).some

end Link

namespace Zoom

variable {D : R.Rect} {x : ℝ} {p : Pole} (z : Zoom J D x p)

lemma top : z.field ⊤ = R.rect (D.update x p) := by
  rw [← z.cut le_rfl, J.W.cut_refl]

lemma le_rect (w) : z.field w ≤ R.rect (D.update x p) :=
  z.top ▸ z.calibrated.mono le_top

/-- Realization of (in particular) sensors by privacy fields
on every positive modulus. -/
@[expose] def test (w : Subobject (J.W.obj p)) : R.BitCuts (D.update x p) :=
  fun m _ => R.bitField m _ (z.field w)

lemma classified (w) : R.Classified (D.update x p) (z.test w) :=
  classified_bitField _ (z.calibrated.le w)

variable (m : ℕ) [NeZero m]

@[expose] def testMap (w) := z.test w m

lemma test_top : z.testMap m ⊤ = ⊤ := by
  rw [testMap, test, top, bitField_rect]

lemma test_jet (j t) :
    z.testMap m ((J.j p j).level t) =
      R.bitField m _ (R.jetAt (D.update x p) x j t) := by
  rw [testMap, test, jet]

lemma test_cut {q} (h : q ≤ p) :
    z.testMap m (J.W.cut h) =
      R.bitField m _ (R.rect (D.update x q)) := by
  rw [testMap, test, cut]

lemma test_size {w} (hw : IsSensor (J.W.readout p (J.j p)) w) :
    size (z.testMap m w) = (z.factor * bits m) * size w := by
  rw [mul_right_comm]
  exact R.size_bitField m (z.le_rect w) (z.calibrated.width hw)

lemma scale {r : ℝ} (hr : 0 ≤ r)
    (h : len ((R.bitTest m).obj (R.rectW.obj (D.update x p))) = r * len (J.W.obj p)) :
    SensorScale (J.W.readout p (J.j p)) (z.testMap m) r where
  nonneg := hr
  top := z.test_top m
  inf hx hy := by
    unfold testMap test
    rw [z.calibrated.inf hx hy, R.bitField_inf _ _ _ (z.calibrated.le _)]
  size_eq {w} hw := by
    rw [z.test_size m hw]
    by_cases e : len (J.W.obj p) = 0
    · have : size w = 0 := le_antisymm ((size_le_len w).trans_eq e) (size_nonneg w)
      rw [this, mul_zero, mul_zero]
    · congr 1
      apply mul_right_cancel₀ e
      rw [← h, ← size_top (J.W.obj p), ← z.test_size m (.top _), z.test_top, size_top]

end Zoom

namespace ZoomImpl

variable (R : Realization) [R.World]

theorem jetAt_anti (D x j) : Antitone (R.jetAt D x j) := by
  obtain ⟨u,J,_,⟨L⟩⟩ := R.linked
  let z := L.zoom D x (D x)
  rw [← D.update_eq_self x]
  intro s t h
  rw [← z.jet, ← z.jet]
  exact z.calibrated.mono ((J.j _ j).antitone h)

theorem jetAt_zero (D x j) : R.jetAt D x j 0 = R.rect D := by
  obtain ⟨u,J,_,⟨L⟩⟩ := R.linked
  let z := L.zoom D x (D x)
  rw [← D.update_eq_self x, ← z.jet, ← z.top]
  have h := J.nonneg (D x) j 0
  rw [Score.level_zero, _root_.ite_eq_left le_rfl] at h
  rw [top_unique h]

end ZoomImpl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
