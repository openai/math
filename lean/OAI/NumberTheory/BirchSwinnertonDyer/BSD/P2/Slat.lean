module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Lower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Strip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TimeCell.Cell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plateau
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic

/-!
# Open slats
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter Topology

variable {F : Level} {I J : Strip F} {G H : Fence} {p : Profile}

namespace Strip

variable (I : Strip F)

def tip : F.Time := ⟨I.b,I.g⟩

def core : Set F.Time := {x | x.t ∈ Ioo I.a I.b ∧ x.g = I.g}

lemma core_sub : I.core ⊆ I.set := fun _ h => ⟨Ioo_subset_Icc_self h.1,h.2⟩

lemma open_core : IsOpen I.core :=
  (isOpen_Ioo.preimage TimeType.continuous_t).inter
    ((isOpen_discrete {I.g}).preimage TimeType.continuous_g)

def mid : F.Time := ⟨(I.a + I.b)/2,I.g⟩

lemma mid_core (lt : I.a < I.b) : I.mid ∈ I.core :=
  ⟨⟨left_lt_add_div_two.mpr lt, add_div_two_lt_right.mpr lt⟩,rfl⟩

def cell (lt : I.a < I.b) : TimeCell := ⟨F,I.g,I.a,I.b,lt⟩

/-- Open interval indicator profile. -/
def slat : Profile :=
  if lt : I.a < I.b then (I.cell lt).openProfile else 0

lemma regular : I.slat.Regular F := by
  unfold slat
  split
  · next lt =>
      exact ⟨⟨⟨(I.cell lt).openProfile_nonneg, (I.cell lt).compact_openProfile⟩,
        (I.cell lt).lowerSemicontinuous_openProfile⟩, (I.cell lt).bv_openProfile,
        (I.cell lt).atLevel_openProfile⟩
  · exact .zero

open Classical in
lemma slat_apply (z) : I.slat z = if F.resTime z ∈ I.core then 1 else 0 := by
  unfold slat
  split
  · rw [TimeCell.openProfile_apply,TimeCell.interior_set]
    rfl
  · next h =>
      rw [_root_.ite_eq_right (fun hx => h (hx.1.1.trans hx.1.2))]
      rfl

open Classical in
lemma slat_down (x) : I.slat.down F x = if x ∈ I.core then 1 else 0 := by
  simpa only [Profile.down,F.resTime_liftTime] using I.slat_apply (F.liftTime x)

open Classical in
lemma stepped : I.slat.Stepped := by
  obtain ⟨G,sub,_⟩ := Fence.exists_posts zero_lt_one ((finite_singleton I.a).insert I.b)
  refine ⟨G, fun x y co g => ?_⟩
  have e : F.resTime ⟨x,g⟩ ∈ I.core ↔ F.resTime ⟨y,g⟩ ∈ I.core := by
    refine and_congr (and_congr ?_ ?_) Iff.rfl
    · change I.a < x ↔ I.a < y
      rcases co I.a (sub (.inr rfl)) with h|h
      · exact iff_of_false h.1.not_gt h.2.not_gt
      · exact iff_of_true h.1 h.2
    · change x < I.b ↔ y < I.b
      rcases co I.b (sub (.inl rfl)) with h|h
      · exact iff_of_true h.1 h.2
      · exact iff_of_false h.1.not_gt h.2.not_gt
  rw [slat_apply, slat_apply]
  exact if_congr e rfl rfl

def panel (h : ℝ) : Rx := Rx.ofSeam (h • I.slat)

lemma steps_panel {h} (hh : 0 ≤ h) : (I.panel h).Steps F :=
  ⟨.ofSeam (I.regular.smul hh), I.stepped.smul h⟩

open Classical in
lemma panel_down (h : ℝ) (x) :
    (I.panel h).seam.down F x = if x ∈ I.core then h else 0 := by
  simp [panel,slat_down]

@[simp] lemma pins_panel (h : ℝ) : (I.panel h).pins = 0 := rfl

end Strip

namespace Fence

/-- One grid interval at one colour. -/
abbrev Slit (G : Fence) (I : Strip F) := G.Gap I.a I.b

lemma slit {x : F.Time} (hx : x.t ∉ G.posts) :
    ∃ I : Strip F, G.Slit I ∧ x ∈ I.core := by
  obtain ⟨a,b,hg,h⟩ := gap hx
  exact ⟨⟨a,b,x.g,hg.lt.le⟩,hg,h,rfl⟩

lemma Slit.unique (i : G.Slit I) (j : G.Slit J)
    {x} (hi : x ∈ I.core) (hj : x ∈ J.core) : I = J :=
  Strip.ext (i.eq j hi.1 hj.1).1 (i.eq j hi.1 hj.1).2 (hi.2.symm.trans hj.2)

lemma Slit.tip (i : G.Slit I) (j : G.Slit J) (h : I.tip = J.tip) : I = J := by
  have e : I.b = J.b := congrArg TimeType.t h
  exact Strip.ext (i.free_right (e.symm ▸ j)) e (congrArg TimeType.g h)

lemma Cuts.value (h : G.Cuts p) (i : G.Slit I) {x} (hx : x ∈ I.core) :
    p.down F x = p.down F I.mid := by
  rcases x with ⟨t,g⟩
  have : g = I.g := hx.2
  subst g
  exact h.down (i.co hx.1 (I.mid_core i.lt).1) _

lemma lower_closed (hp : p.Lsc) (i : G.Slit I) {x} (hx : x ∈ I.set) :
    (G.lower p).down F I.mid ≤ p.down F x := by
  rcases x with ⟨t,g⟩
  have : g = I.g := hx.2
  subst g
  rw [Profile.down,G.lower_apply hp]
  apply val_le (hp.sliced _)
  change t ∈ G.star I.mid.t
  rw [i.star (I.mid_core i.lt).1]
  exact hx.1

lemma finite_active (G : Fence) (hp : p.Compact) (F : Level) :
    {I : Strip F | G.Slit I ∧ 0 < p.down F I.mid}.Finite := by
  obtain ⟨L,hL⟩ := hp
  obtain ⟨T,hT,hTL⟩ := G.right L
  refine Finite.of_finite_image (f := fun I => (I.b,I.g)) ?_ ?_
  · refine ((G.finite (-L) T).prod (finite_univ (α := F.G))).subset ?_
    rintro _ ⟨I,⟨i,pos⟩,rfl⟩
    have ht : |I.mid.t| ≤ L := hL (F.liftTime I.mid) pos.ne'
    have hx := I.mid_core i.lt
    exact ⟨⟨i.right,(abs_le.mp ht).1.trans hx.1.2.le,
      (i.free T hT).resolve_left
        ((hx.1.1.trans_le (abs_le.mp ht).2).trans hTL).not_ge⟩, mem_univ _⟩
  · intro I hi J hj he
    exact hi.1.tip hj.1 (TimeType.ext (Prod.mk.inj he).1 (Prod.mk.inj he).2)

open MeasureTheory

lemma countable (G : Fence) : G.posts.Countable := by
  apply (countable_iUnion fun n : ℕ => (G.finite (-n) n).countable).mono
  intro t ht
  obtain ⟨n,hn⟩ := exists_nat_gt |t|
  exact mem_iUnion.mpr ⟨n,ht,abs_le.mp hn.le⟩

lemma ae (G : Fence) : ∀ᵐ z : TimeAxis, z.t ∉ G.posts :=
  TimeType.measurePreserving_t.quasiMeasurePreserving.ae
    (show ∀ᵐ t, t ∉ G.posts by simpa [ae_iff] using G.countable.measure_zero volume)

/-- Decompose into finitely many open panels, losing at most
the endpoint values. -/
lemma panels (h : G.Cuts p) (hp : p.Regular F) :
    ∃ (s : Finset (Strip F)) (a : Strip F → ℝ),
      (∀ I ∈ s, G.Slit I ∧ 0 < a I ∧ a I = p.down F I.mid) ∧
      (Rx.ofSeam p).Trim (∑ I ∈ s, I.panel (a I)) := by
  classical
  let s := (G.finite_active hp.compact F).toFinset
  let a (I : Strip F) := p.down F I.mid
  have mem {I} : I ∈ s ↔ G.Slit I ∧ 0 < a I := Finite.mem_toFinset _
  let R := ∑ I ∈ s, I.panel (a I)
  have hR : R.Steps F := Rx.Steps.sum (fun I hi => I.steps_panel (mem.mp hi).2.le)
  have eq (x : F.Time) :
      R.seam.down F x = if x.t ∈ G.posts then 0 else p.down F x := by
    simp only [R, Rx.seam_sum, Profile.down_sum, Strip.panel_down]
    split
    · next hx =>
        exact Finset.sum_eq_zero (fun I hi => _root_.ite_eq_right fun hi' =>
          (mem.mp hi).1.notMem hi'.1 hx)
    · next hx =>
        obtain ⟨I,i,hi⟩ := slit hx
        rw [Finset.sum_eq_single I, _root_.ite_eq_left hi, h.value i hi]
        · intro J hj he
          exact _root_.ite_eq_right fun hj' => he ((mem.mp hj).1.unique i hj' hi)
        · intro he
          rw [_root_.ite_eq_left hi]
          exact le_antisymm (not_lt.mp fun pos => he (mem.mpr ⟨i,pos⟩))
            (hp.nonneg (F.liftTime I.mid))
  have eq' (z : TimeAxis) : R.seam z = if z.t ∈ G.posts then 0 else p z := by
    rw [← hR.level.seam.down_resTime z,eq,hp.atLevel.down_resTime]
    rfl
  have pins : R.pins = (Rx.ofSeam p).pins := by simp [R]
  refine ⟨s,a,fun I hi => ⟨(mem.mp hi).1,(mem.mp hi).2,rfl⟩,
    ⟨fun z => ?_,pins.le⟩,pins,G.ae.mono fun z hz => (eq' z).trans (_root_.ite_eq_right hz)⟩
  exact (eq' z).le.trans (by split; exact hp.nonneg z; exact le_rfl)

end Fence

namespace Rx

variable {P Q A : Rx}

def Soft (F : Level) (P : Rx) : Prop :=
  ∃ f, P.Riser F f ∧ ∀ n, (f n).seam.Smooth ∧
    tsupport (f n).seam ⊆ {z | 0 < P.seam z}

namespace Soft

lemma trivial (h : P.Reg F) (hs : P.seam = 0) : P.Soft F := by
  refine ⟨_, .const h, fun _ => ?_⟩
  rw [hs]
  exact ⟨.zero, (tsupport_zero (α := ℝ) (X := _)).le.trans (empty_subset _)⟩

lemma untrim (h : A.Soft F) (k : P.Trim A) (hp : P.Reg F) : P.Soft F := by
  obtain ⟨f,r,h⟩ := h
  exact ⟨f,r.untrim k hp, fun n =>
    ⟨(h n).1,fun _ hz => lt_of_lt_of_le ((h n).2 hz) (k.le.1 _)⟩⟩

lemma add (h : P.Soft F) (k : Q.Soft F) : (P+Q).Soft F := by
  obtain ⟨f,r,h⟩ := h
  obtain ⟨g,s,k⟩ := k
  refine ⟨_, r.add s, fun n => ⟨(h n).1.add (k n).1, (tsupport_add _ _).trans ?_⟩⟩
  exact union_subset
    (fun z hz => add_pos_of_pos_of_nonneg ((h n).2 hz) (s.limit.reg.nonneg z))
    (fun z hz => add_pos_of_nonneg_of_pos (r.limit.reg.nonneg z) ((k n).2 hz))

private lemma variation (a b c d) : VariationBound (trPlateau a b c d) univ 2 := by
  have v x y : VariationBound (trStep x y) univ 1 := by
    simpa using ((trStep.mono x y).monotoneOn univ).variationBound zero_le_one
      (fun _ _ => trStep.nonneg ..) (fun _ _ => trStep.le_one ..)
  have le x y z : ‖trStep x y z‖ ≤ 1 :=
    (Real.norm_of_nonneg (trStep.nonneg ..)).le.trans (trStep.le_one ..)
  exact ((v a b).mul ((v (-d) (-c)).comp_anti (φ := Neg.neg) (fun _ _ => neg_le_neg))
    zero_le_one zero_le_one (fun _ _ => le ..) (fun _ _ => le ..)).mono (by norm_num)

/-- Approximate each panel by smooth plateaus, with uniform BV by
monotone transitions through height 1. -/
lemma panel (I : Strip F) {h} (hh : 0 < h) : (I.panel h).Soft F := by
  classical
  obtain ⟨e,_,pos,tend⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let p n := (Seam.colPlateau F I.g (I.a+e n) (I.a+2*e n) (I.b-2*e n) (I.b-e n)).toProfile
  have sm n : (p n).Smooth := Seam.smooth _
  have nn n : 0 ≤ p n := Seam.colPlateau_nonneg _ _ _ _ _ _
  let K n : Set TimeAxis :=
    {z | z.t ∈ Icc (I.a+e n) (I.b-e n) ∧ F.res z.g = I.g}
  have closed n : IsClosed (K n) :=
    (isClosed_Icc.preimage TimeType.continuous_t).inter
      (isClosed_eq (F.continuous_res.comp TimeType.continuous_g) continuous_const)
  have supp n : Function.support (p n) ⊆ K n := by
    intro z hz
    obtain ⟨ht,hg⟩ := Seam.colPlateau_support hz
    exact ⟨Ioo_subset_Icc_self ht,hg⟩
  have core n z (hz : z ∈ K n) : F.resTime z ∈ I.core :=
    ⟨⟨(lt_add_of_pos_right _ (pos n)).trans_le hz.1.1, hz.1.2.trans_lt
      (sub_lt_self _ (pos n))⟩,hz.2⟩
  have v n : (p n).HasVariation (2 * Real.exp (I.b/2) * 2) := by
    apply Profile.hasVariation_of_raw (fun z hz => (core n z (supp n hz)).1.2.le)
    intro g
    simp only [p,Seam.colPlateau_apply]
    split
    · exact variation ..
    · exact (VariationBound.const _ _).mono (by norm_num)
  have reg n : (p n).Regular F :=
    ⟨⟨⟨nn n,Seam.colPlateau_compact ..⟩,(sm n).continuous.lowerSemicontinuous⟩,
      (v n).bv,Seam.colPlateau_atLevel ..⟩
  have le n : p n ≤ I.slat := by
    intro z
    by_cases hz : p n z = 0
    · exact hz.le.trans (I.regular.nonneg z)
    have hi := core n z (supp n hz)
    have hg : F.res z.g = I.g := hi.2
    rw [I.slat_apply, _root_.ite_eq_left hi]
    simp only [p,Seam.colPlateau_apply,_root_.ite_eq_left hg]
    exact trPlateau.le_one ..
  have ev z : Tendsto (fun n => p n z) atTop (𝓝 (I.slat z)) := by
    apply tendsto_const_nhds.congr'
    by_cases hz : F.resTime z ∈ I.core
    · change z.t ∈ Ioo _ _ ∧ F.res z.g = I.g at hz
      have tend' : Tendsto (fun n => 2*e n) atTop (𝓝 0) := by
        simpa using tend.const_mul 2
      filter_upwards [tend'.eventually (ge_mem_nhds (sub_pos.mpr hz.1.1)),
        tend'.eventually (ge_mem_nhds (sub_pos.mpr hz.1.2))] with n hn hn'
      rw [I.slat_apply, _root_.ite_eq_left (show F.resTime z ∈ I.core from hz)]
      simp only [p,Seam.colPlateau_apply,_root_.ite_eq_left hz.2]
      exact (trPlateau.one (by linarith [pos n]) (by linarith [pos n])
        ⟨le_sub_iff_add_le'.mp hn, le_sub_comm.mp hn'⟩).symm
    · exact .of_forall fun n => le_antisymm (by
        rw [I.slat_apply, _root_.ite_eq_right hz]; exact nn n z) (le n z)
  refine ⟨fun n => ofSeam (h • p n),
    ⟨(I.steps_panel hh.le).toReg,
      fun n => .ofSeam ((reg n).smul hh.le),
      fun n => ⟨smul_le_smul_of_nonneg_left (le n) hh.le, le_rfl⟩,
      fun n => rfl,
      ⟨_,fun n => (v n).smul h⟩,
      .of_forall fun z => (ev z).const_mul h⟩,
    fun n => ⟨(sm n).smul h, ?_⟩⟩
  refine (closure_minimal (fun z hz => supp n ?_) (closed n)).trans ?_
  · exact right_ne_zero_of_mul hz
  · intro z hz
    change 0 < h * I.slat z
    rw [I.slat_apply,_root_.ite_eq_left (core n z hz),mul_one]
    exact hh

end Soft

lemma Steps.soft (h : P.Steps F) : P.Soft F := by
  obtain ⟨G,cuts⟩ := h.stepped
  obtain ⟨s,a,mem,trim⟩ := Fence.panels cuts h.reg
  have panels : Soft F (∑ I ∈ s, I.panel (a I)) :=
    Finset.sum_induction _ _ (fun _ _ => Soft.add) (.trivial .zero rfl)
      (fun I hi => Soft.panel I (mem I hi).2.1)
  rw [← P.decomp]
  exact (panels.untrim trim (.ofSeam h.reg)).add
    (.trivial (h.toReg.reseam .zero) rfl)

end Rx

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
