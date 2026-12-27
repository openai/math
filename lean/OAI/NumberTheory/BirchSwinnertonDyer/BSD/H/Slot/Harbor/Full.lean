module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Land
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Pane.Digit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Glue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.RoomMap
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor

/-!
# Period tests from local slots

Even at inactive thickness, since a digit criterion at active thickness
gives fullness at the original width.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Harbor

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 P2.Count P2.Primary Model
open H2 SharedCat _root_.CategoryTheory CategoryTheory Limits Real

variable {σ : Scale} {F : Level} {A : Plan σ F} {τ : Tariff} (H : Harbor A τ)
  {u w : ℝ}

lemma codim_wirePin (c : Coords σ) {b} (hb : Pin F b) (hw : b.width ≤ w) :
    codim (wirePin F c w b) = cap F c * b.width := by
  rw [codim,size_wirePin c w hb,Primary.len_wire,posPart_of_nonneg (hb.width.trans hw),
    posPart_of_nonneg (sub_nonneg.mpr hw)]
  ring

include H in
lemma codim_gen {X : CountCat σ} (Y : Subobject X) : codim (Y.fmap A.gen.inc) = codim Y := by
  rw [codim,H.lenPres,H.lenPres.size_fmap,codim]

private lemma sector_arch (a : Sector) (z : AbsPlace) (hz : z.IsArch) :
    a.pole (.inl z) = 0 := by
  cases a with
  | whole => simp [Sector.pole,Pole.atBase_inl,(show z.base = _ from hz)]
  | single E v =>
    obtain ⟨v,hv⟩ := hz.res E
    simp [Sector.pole,hv]

variable {s : ℝ}

private lemma pull_wirePin {a : Sector} (c) (hw : u ≤ w) (hp : Pin F (s • a.pole)) :
    (wirePin (σ := σ) F c w (s • a.pole)).pull (widen F c u w) = wirePin F c u (s • a.pole) := by
  classical
  have e : u • Pole.H ⊓ (w • Pole.H - s • a.pole) = u • Pole.H - s • a.pole := by
    ext (z|z)
    · by_cases hz : z.IsArch
      · simp [Pole.H_inl,hz,sector_arch a z hz,hw]
      · simpa [Pole.H_inl,hz] using hp.nn (.inl z)
    · simp [a.isPin_pole z,Pole.H]
  have le := smul_le_smul_of_nonneg_right hw Pole.H_nonneg
  rw [widen,feed,roomMap_one (valH _) (valH _) le]
  exact (pull_roomCut (valH _) (valH _) ((valH _).sub hp.val) le
    (sub_le_self _ hp.nn)).trans (congrArg _ e)

lemma joint_digit {a : Route} (ok : a.tint.Good F) {x t : ℝ} (ht : 0 < t) (lt : t < s)
    (f : Flotilla F a x t) (c) (hw : s * a.target.pole.width ≤ w)
    {v : FPlace F} (hv : InPart v a.sec) {D} (hD : 0 ≤ D) (dur : D ≤ exp x * (s-t)) :
    let Y := ⨅ i, H.eval v D c w (f.box i) f.s
    (wirePin F c w (s • a.target.pole)).fmap (A.loc v D).inc ≤ Y ∧
    codim Y = D * ∑ i, f.s.units c * (f.box i).μ := by
  let u := max w t
  have hs := (ht.trans lt).le
  have hu : w ≤ u := le_max_left ..
  have e : v.p = a.prime := hv.prime
  have act i : (f.box i).Active v.p u := by
    rw [FreqBox.Active,e,f.depth]; exact le_max_right ..
  let P z := (wirePin F c z (s • a.target.pole)).fmap (A.loc v D).inc
  let Y z := ⨅ i, H.eval v D c z (f.box i) f.s
  have le : P u ≤ Y u := by
    refine le_iInf fun i => H.digit_pin hD a ok (fun σ => (f.group σ).mp) hv
      c _ (act i) hs ?_
    rw [FreqBox.digitDur,f.depth]
    exact dur.trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (f.band i ⟨le_rfl,(f.box i).xy⟩).1) (sub_nonneg.mpr lt.le))
  rw [← Pole.width_smul] at hw
  have hp := Pane.target_pin a ok hs
  have hn := hp.width.trans hw
  let g := (A.loc v D).inc.map (widen F c w u)
  have py : (Y u).pull g = Y w :=
    (Subobject.pull_iInf ..).trans (iInf_congr fun _ => H.through_widen v hD c hn hu _ _)
  have pp : (P u).pull g = P w := by
    unfold P g
    rw [← Subobject.fmap_pull,pull_wirePin c hu hp]
  change P w ≤ Y w ∧ codim (Y w) = _
  rw [← pp,← py]
  refine ⟨Subobject.pull_mono g le, (full_enlarge g le ?_).trans ?_⟩
  · rw [pp]
    unfold P
    simp only [← A.red_fmap v hD, A.codim_red v hD, H.codim_gen]
    rw [codim_wirePin c hp hw,codim_wirePin c hp (hw.trans hu)]
  · have sep : Independent v.p Finset.univ f.box (fun _ => f.s) := by
      rw [e]
      exact ⟨⟨x,fun i _ => f.band i⟩, fun _ _ _ _ h => Or.inl (f.apart h)⟩
    simpa using H.joint v hD c (hn.trans hu) _ _ _ sep (fun i _ => act i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Harbor
