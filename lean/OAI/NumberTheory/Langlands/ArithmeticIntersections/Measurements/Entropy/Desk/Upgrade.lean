module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Copy
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reading.ReadingBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Kite
import OAI.ArithmeticGeometry.Langlands.DirectedLengthGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics
import OAI.ArithmeticGeometry.Langlands.TwoGeneratorIdeals

/-!
# Upgrading branch multiplicity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open ArithmeticGeometry.Langlands

open Filter MeasureTheory NumberField Thin
open scoped Topology ENNReal RealInnerProductSpace
open Real (log exp)

set_option autoImplicit false


section Gap

variable [Reading.BranchLaws] {p : ℕ} [Fact p.Prime]
  {K : Type} [Field K] [NumberField K] {X : Type} [Finite X]

lemma branch_difference (σ : K →+* Cp p) (y : X → AinfOrder p K)
    {n m : ℕ} (h : n ≤ m) (d : ℝ) :
    boxOut p ((Reading.branch σ n y).ball d) ((Reading.branch σ m y).ball d) ≤
      ENNReal.ofReal ((m:ℝ)-n) * ENNReal.ofReal d := by
  have := Module.Finite.equiv (Algebra.IsPushout.equiv ℤ (AinfC p) (𝓞 K)
    (AinfOrder p K)).toLinearEquiv
  obtain ⟨r,s,hs⟩ := Module.Finite.exists_fin (R := AinfC p) (M := AinfOrder p K)
  have surj : Function.Surjective (Reading.combine p s) := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hs, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact ⟨Pi.single i 1,by simp [Reading.combine_single]⟩
  let β := AinfOrder.branch p σ 0
  let J (k : ℕ) := (Reading.slice p (β^k) d).restrictScalars (AinfC p)
  refine (boxOut_comap_le (Reading.combine p y) (J n) (J m)).trans ?_
  let f := (LinearMap.mulLeft (AinfC p) (β^n)).comp (Reading.combine p s)
  have src : J n ≤ Submodule.map f ⊤ ⊔ J m := by
    intro z hz
    obtain ⟨e,he,hz⟩ := (Reading.mem_slice p (β^n)).mp hz
    obtain ⟨a,b,rfl⟩ := mem_boxPair.mp hz
    obtain ⟨v,hv⟩ := surj a

    exact Submodule.mem_sup.mpr ⟨_,⟨v,Submodule.mem_top,by simp [f,hv,mul_comm]⟩,_,
      (Reading.mem_slice ..).mpr ⟨e,he,mem_boxPair.mpr ⟨0,b,by simp⟩⟩,rfl⟩
  have tgt : (Reading.branch σ (m-n) s).ball d ≤ (J m).comap f := by
    intro v hv
    apply (Reading.mem_slice p (β^m)).mpr
    obtain ⟨e,he,hv⟩ := (Reading.mem_slice p (β^(m-n))).mp hv
    obtain ⟨a,b,hv⟩ := mem_boxPair.mp hv
    refine ⟨e,he,mem_boxPair.mpr ⟨a,β^n*b,?_⟩⟩
    change _ = β^n * Reading.combine p s v
    rw [← hv, show β^m = β^(m-n)*β^n by rw [← pow_add, Nat.sub_add_cancel h]]
    ring
  refine (boxOut_mono_left src).trans ?_
  rw [boxOut_map]
  refine (boxOut_mono le_rfl tgt).trans ?_
  have k := Reading.valid_branch σ (m-n) s
  rw [← k.ball_top le_rfl]
  simpa [Reading.branch, Nat.cast_sub h] using k.bound 0 d

end Gap

namespace Band
variable (B : Band) (o : Pole) (C : Cone)

def panel := B.patch o (broadView C)
def ink := (B.panel o C).indicator o.v

lemma panel_open : IsOpen (B.panel o C) := by
  have hw : IsOpen (C.wedge o) := by
    rw [show C.wedge o = ⋂ d, {q | ⟪(C.edge d).vec o,q⟫ < 0}
      by ext; simp [C.wedge_iff]]
    exact isOpen_iInter_of_finite (fun _ => isOpen_lt (by fun_prop) continuous_const)
  exact hw.inter (isOpen_Ioo.preimage o.continuous_v)

lemma ink_mass {S : Set Plane} (h : B.panel o C ⊆ S) :
    KeepsTotal S (fun q => ENNReal.ofReal (B.ink o C q)) (C.arch * B.toll) := by
  have m := (B.panel_open o C).measurableSet
  refine ⟨(o.continuous_v.measurable.indicator m).ennreal_ofReal,?_⟩
  rw [show (fun q => ENNReal.ofReal (B.ink o C q)) =
    (B.panel o C).indicator (fun q => ENNReal.ofReal (o.v q)) by
      ext q; by_cases k : q ∈ B.panel o C <;> simp [ink,k],
    lintegral_indicator m,
    Measure.restrict_restrict m,Set.inter_eq_self_of_subset_left h]
  simpa [panel,tollage,broadView] using B.tollage_clears o (broadView C) zero_le_one le_rfl
    (by simpa using B.ha.le)


lemma ink_cheap : Cheap (B.ink o C) := by
  refine ⟨(IsDepth.of_continuous o.continuous_v).indicator (B.panel_open o C),?_⟩
  have h := B.ink_mass o C (Set.subset_univ _)
  have m : Measurable (B.ink o C) :=
    o.continuous_v.measurable.indicator (B.panel_open o C).measurableSet
  refine ⟨(m.max measurable_const).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => posPart_nonneg _)]
  simpa [posPart, ENNReal.ofReal_max] using (lt_of_eq_of_lt h.clears.eq ENNReal.ofReal_lt_top)

end Band

namespace View

variable [VerticalSystem] [SaveAPI] {V : Venue} {L : Type} [Finite L] [Nonempty L]
  {P : Palette} {C : Cone} {o : Pole} {y : L → 𝓞 P.F}
  {w : View V} {s : Raster V L} {N n m : ℕ}

lemma upgrade {B : Band} (tag : w.Tag s P o B.a B.b n y) (nm : n ≤ m) (C : Cone) :
    ∃ t, w.Covers s t (((m:ℝ)-n)*(C.arch*B.toll)) ∧ w.Free t s ∧
      ∀ᵐ q ∂Λ Plane, w.Deep t (w.beam P m) q (B.ink o C q) y := by
  let x := Set.rangeFactorization y
  let f := B.ink o C
  let test : Raster V L := still (chisel P m x Subtype.val f 0)
  have cheap := B.ink_cheap o C
  have more : w.Free (s ⊔ test) s := w.free le_sup_left
  refine ⟨s ⊔ test,Covers.keep ?_,more,
    (chisel_deep_iff (y := Subtype.val) cheap (tag.home.more more).range).mp (w.free le_sup_right)⟩
  have fee := ((B.ink_mass o C (Set.subset_univ _)).mul
    (show 0 ≤ (m:ℝ)-n from sub_nonneg.mpr (by exact_mod_cast nm))).clears
  rw [setLIntegral_univ] at fee
  refine ⟨fee.nonneg, ?_⟩

  unfold test
  rw [chisel_gap, ← fee.eq]
  have hx := tag.home.range.held
  have bill := w.window.colength (a := V.ap) hx
    (fun _ : Unit => (w.beam P m).valid (Subtype.val : Set.range y → _))
    (fun _ => cheap.depth)
    (fun _ => w.window.affordable_of_integrable hx cheap.cheap)
  rw [iSup_const] at bill
  refine bill.trans (lintegral_mono (fun q => ?_))
  dsimp only [Reading.balls]
  rw [iInf_const]
  have d : w.Deep s (w.beam P n) q (f q) y := by
    by_cases h : q ∈ B.panel o C
    · exact tag.deep ⟨h.1.1,h.2⟩ _
    · exact deep_nonpos tag.home (by simp [f,Band.ink,h])
  have e := ((w.spectrum s).le_profile ((w.beam P n).valid (Subtype.val : Set.range y → _))).mp d.bound
  exact (Capacity.le_boxOut _ e _).trans (branch_difference _ _ nm _)

lemma save_discount (typed : w.Typed s o C (info y)) (box : P.Box y N)
    (hn : 0 < N) (dvd : w.p.val^m ∣ N)
    {D a r : ℝ} (hd : 0 ≤ D) (ha : 0 < a) {g}
    (mass : KeepsTotal (slab o.axis a (w.p.val*a)) g r)
    (h : ∀ᵐ q ∂Λ Plane, g q ≠ 0 → q ∈ C.wedge o ∧
      g q ≤ ENNReal.ofReal (D*o.v q) ∧ g q ≤ w.depth s (w.beam P m) y q) :
    w.Covers s (dot (V.ap.site (D • o.axis)) (info y))
      (P.d * log N * (D*C.arch) - m*r) := by
  let f q := ENNReal.ofReal D * pen o (Set.Ioo C.l C.h) o.axis q
  have hf := ((debit_arch o C).mul hd).slab_mass w.p_gt.le ha
  have fe {q} (k : q ∈ C.wedge o) : f q = ENNReal.ofReal (D*o.v q) := by
    rw [ENNReal.ofReal_mul hd]
    exact congrArg (_ * ·) (by rw [pen_on _ k,o.inner_axis])
  have bill : KeepsTotal (slab o.axis a (w.p.val*a)) (fun q => f q - g q)
      (log w.p.val * (D*C.arch)-r) := by
    refine ⟨hf.meas.sub mass.meas,Clears.cancel ?_ mass.clears⟩
    rw [← lintegral_add_right _ mass.meas]
    convert! hf.clears using 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae h] with q hq
    exact tsub_add_cancel_of_le (by
      by_cases z : g q = 0
      · simp [z]
      · rw [fe (hq z).1]; exact (hq z).2.1)
  convert! raw_box (v := D • o.axis) typed.home (axis_ne o) ha hn dvd box hf bill ?_ using 1
  · have := w.p_log.ne'
    field_simp; ring
  filter_upwards [h,typed.trim hd] with q hq k _
  refine ⟨k,?_⟩
  by_cases z : g q = 0
  · rw [z,tsub_zero]; exact k.stylus _
  · rw [fe (hq z).1,real_inner_smul_left,o.inner_axis]
    exact tsub_le_tsub_left (hq z).2.2 _

omit [VerticalSystem] [SaveAPI] in
lemma panel_slab (B : Band) {a b} (ha : a ≤ B.a) (hb : B.b ≤ b) :
    B.panel o C ⊆ slab o.axis a b := by
  intro q h
  change |⟪o.axis,q⟫| ∈ Set.Ioo a b
  rw [o.inner_axis,abs_of_pos h.1.1]
  exact ⟨ha.trans_lt h.2.1,h.2.2.trans_le hb⟩

/-- Two-band exact saving via trial upgrade. -/
lemma save_two (A B : Band) (nm : n ≤ m) (sep : B.b ≤ A.a)
    (shell : A.b ≤ w.p.val * B.a) (typed : w.Typed s o C (info y))
    (box : P.Box y N) (hn : 0 < N) (dvd : w.p.val^m ∣ N)
    (f : w.Tag s P o A.a A.b m y) (g : w.Tag s P o B.a B.b n y) :
    w.Covers s (dot (V.ap.site ((1:ℝ) • o.axis)) (info y))
      (C.arch * (P.d * log N - (m*A.toll + n*B.toll))) := by
  obtain ⟨t,u,k,d⟩ := upgrade (B := B) g nm C
  have ma := A.ink_mass o C (panel_slab _ (B.lt.le.trans sep) shell)
  have mb := B.ink_mass o C (panel_slab _ le_rfl (sep.trans (A.lt.le.trans shell)))
  convert! u.add (save_discount (typed.more k) box hn dvd zero_le_one B.ha
    (ma.add mb) ?_) using 1
  · ring
  filter_upwards [d] with q hq
  by_cases a : q ∈ A.panel o C
  · have b : q ∉ B.panel o C := fun h => a.2.1.not_ge (h.2.2.le.trans sep)
    intro
    simp only [Band.ink,Set.indicator_of_mem a,Set.indicator_of_notMem b,
      ENNReal.ofReal_zero,add_zero,one_mul]
    exact ⟨a.1,le_rfl,((f.more k).deep ⟨a.1.1,a.2⟩ _).bound⟩

  · rw [show A.ink o C q = 0 from Set.indicator_of_notMem a _,
      ENNReal.ofReal_zero,zero_add,one_mul]
    by_cases b : q ∈ B.panel o C
    · exact fun _ => ⟨b.1,by simp [Band.ink,b],hq.bound⟩
    · simp [Band.ink,b]

/-- Saving from finite branch depth on a band. -/
lemma save_plateau (typed : w.Typed s o C (info y)) (box : P.Box y N)
    (hn : 0 < N) (dvd : w.p.val^m ∣ N) (B : Band) (shell : B.b ≤ w.p.val * B.a)
    {D r} (hd : 0 ≤ D) (hr : 0 ≤ r) (hr' : r ≤ D*B.a)
    (h : ∀ q ∈ inside o B.a B.b, w.Deep s (w.beam P m) q r y) :
    w.Covers s (dot (V.ap.site (D • o.axis)) (info y))
      (P.d * log N * (D*C.arch) - m*(r*(C.arch * B.breadth))) := by
  apply save_discount (g := (B.panel o C).indicator (fun _ => ENNReal.ofReal r))
    typed box hn dvd hd B.ha
  · have k := (B.panel_open o C).measurableSet
    refine ⟨measurable_const.indicator k,?_⟩
    rw [lintegral_indicator k,Measure.restrict_restrict k,
      Set.inter_eq_self_of_subset_left (panel_slab B le_rfl shell),setLIntegral_const]
    exact (Clears.ofReal hr).mul (B.patch_mass o (broadView C))

  refine .of_forall fun q => ?_
  by_cases k : q ∈ B.panel o C
  · rw [Set.indicator_of_mem k]
    exact fun _ => ⟨k.1, ENNReal.ofReal_le_ofReal
      (hr'.trans (mul_le_mul_of_nonneg_left k.2.1.le hd)), (h q ⟨k.1.1,k.2⟩).bound⟩
  · simp [k]

end View

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
