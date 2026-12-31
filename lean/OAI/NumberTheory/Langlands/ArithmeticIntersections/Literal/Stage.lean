module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Recognition
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Soundstage
import OAI.NumberTheory.Langlands.BLine.BoxBasic
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Soundstage production
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open Filter Topology

open Reel BLine Panel

variable {p : ℕ} [Fact p.Prime]
variable {S : StudyOf p} {A : S.Star}
variable {b : Box (Ground p)} {x : Ground p} {K : Set (Ground p)}
variable {α : Type} {color : Ground p → α}

structure Rig (A : S.Star) (b : Box (Ground p)) (x : Ground p) (K : Set (Ground p))
    (color : Ground p → α) where
  V : Vision A
  pin : Pin p
  small : ‖pin.a‖ < 1/2
  H : Set (Ground p)
  T : Set (Ground p)
  center : x ∈ V.scan.spots
  center_mem : pt x ∈ interior b.set
  sub : b.set ⊆ A.dom.set
  kin : K ⊆ pt ⁻¹' A.dom.set
  outside : H ⊆ V.scan.spots
  collar : ∃ W, IsOpen W ∧ (↑A.dom.bd : Region p) ⊆ W ∧ V.scan.spots ∩ pt ⁻¹' W ⊆ H
  sep {v w} : v ∈ H → pt w ∈ interior b.set → 1/2 ≤ dist (V.focus w) (V.focus v)
  inside : T ⊆ V.scan.spots ∩ pt ⁻¹' (interior b.set)
  cover : K ⊆ closure T
  patch {w} : w ∈ T → ∀ y ∈ interior A.dom.set,
    (∀ᶠ z in 𝓝 y, ∀ v, pt v = z → 1/2 ≤ dist (V.focus v) (V.focus w)) ∨
    (∀ᶠ z in 𝓝 y, ∀ v, pt v = z → v ∉ insert x H ∧ color v = color w)

lemma rig_exists (hb : A.Covers b)
    (hx : pt x ∈ interior b.set)
    (hK : IsCompact K) (hsub : K ⊆ pt ⁻¹' (interior b.set))
    (avoid : x ∉ K) (hc : ∀ z ∈ K, ∀ᶠ w in 𝓝 z, color w = color z) :
    Nonempty (Rig A b x K color) := by
  have sub := hb.1.trans interior_subset
  have kin : K ⊆ pt ⁻¹' A.dom.set := fun _ h => sub (interior_subset (hsub h))
  let zone (c : α) := {v | pt v ∈ interior b.set ∧ v ≠ x ∧ color v = c}
  have hz : K ⊆ ⋃ c, interior (zone c) := by
    intro z hz
    have hne : z ≠ x := fun h => avoid (h ▸ hz)
    apply Set.mem_iUnion.mpr
    refine ⟨color z,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [continuous_pt.continuousAt (isOpen_interior.mem_nhds (hsub hz)),
      eventually_ne_nhds hne,hc z hz] with v hv hne hv' using ⟨hv,hne,hv'⟩
  obtain ⟨δ,hδ,locality⟩ := lebesgue_number_lemma_of_metric hK (fun _ => isOpen_interior) hz
  have hc' : IsCompact {v : SheetDom A | v.val ∈ K} := by
    rw [IsEmbedding.subtypeVal.isCompact_iff]
    convert hK using 1
    exact Set.Subset.antisymm (by rintro _ ⟨_,h,rfl⟩; exact h)
      (fun v hv => ⟨⟨v,kin hv⟩,hv,rfl⟩)
  have hc'' := Vision.compact hc' (R := fun t y => dist y t < δ/2)
    (fun v _ => ⟨_,Metric.ball_mem_nhds v (half_pos hδ),
      fun _ ht _ hy => (dist_triangle_max _ v.val _).trans_lt
        (max_lt hy ((dist_comm ..).trans_lt ht))⟩)
  obtain ⟨W,hW,hsep⟩ := Vision.collar b.isCompact hb.1
  have xa := sub (interior_subset hx)
  obtain ⟨_,⟨V,e,hxg⟩,hsep,hclose⟩ := ((Vision.exists_good (A := A) ⟨x,xa⟩).and (hsep.and hc'')).exists
  let H := V.scan.spots ∩ pt ⁻¹' (interior W)
  have sep {v w} (hv : v ∈ H) (hw : pt w ∈ interior b.set) :
      1/2 ≤ dist (V.focus w) (V.focus v) := by
    rw [V.focus_eq hv.1.1,V.focus_eq (sub (interior_subset hw))]
    apply le_of_lt
    apply hsep V e _ _ (interior_subset hw)
    exact interior_subset hv.2
  have close {t v} (ht : t ∈ K) (hv : pt v ∈ A.dom.set) (h : dist (V.focus v) (V.focus t) ≤ 1/2) :
      dist v t < δ/2 := by
    rw [V.focus_eq hv,V.focus_eq (kin ht)] at h
    exact hclose V e ⟨t,kin ht⟩ ht _ h
  let T := V.scan.spots ∩ {w | ∃ t ∈ K, dist (V.focus w) (V.focus t) ≤ 1/2}
  obtain ⟨pin,small⟩ := pin_small p (show (0:ℝ) < 1/2 by norm_num)
  rw [← V.focus_eq] at hxg
  refine ⟨V,pin,small,H,T,⟨xa,hxg⟩,hx,sub,kin,Set.inter_subset_left,
    ⟨_,isOpen_interior,subset_interior_iff_mem_nhdsSet.mpr hW,Set.Subset.rfl⟩,sep,?_,?_,?_⟩
  · rintro w ⟨hw,t,ht,h⟩
    obtain ⟨_,hi⟩ := locality t ht
    exact ⟨hw,(interior_subset (hi ((close ht hw.1 h).trans (half_lt_self hδ)))).1⟩
  · intro t ht
    refine mem_closure_iff_nhds.mpr fun U hU => ?_
    obtain ⟨w,⟨hw,hc⟩,hs⟩ := mem_closure_iff_nhds.mp (V.scan.closure_spots (kin ht)) _
      (inter_mem hU ((V.scan.continuousAt_focus (kin ht)) (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ)<1/2))))
    exact ⟨w,hw,hs,t,ht,(Metric.mem_ball.mp hc).le⟩
  · rintro w ⟨hw,t,ht,h⟩ y hy
    rcases lt_or_ge (y t) δ with near|far
    · right
      obtain ⟨_,hi⟩ := locality t ht
      have wz := interior_subset (hi ((close ht hw.1 h).trans (half_lt_self hδ)))
      filter_upwards [((continuous_eval t).tendsto y).eventually (gt_mem_nhds near)] with z hz v rfl
      have vz := interior_subset (hi (show dist v t < δ from hz))
      refine ⟨?_,vz.2.2.trans wz.2.2.symm⟩
      rintro (e|hv)
      · exact vz.2.1 e
      · have := sep hv vz.1; norm_num at this
    · left
      filter_upwards [mem_interior_iff_mem_nhds.mp hy,
        ((continuous_eval t).tendsto y).eventually (lt_mem_nhds ((half_lt_self hδ).trans_le far))]
        with z hz hd v rfl
      exact le_of_not_gt fun hn => hd.not_ge
        (close ht hz ((dist_triangle_max ..).trans (max_le hn.le h))).le

namespace Rig

variable (R : Rig A b x K color) {n : ℕ}

abbrev o := R.V.focus x

open Classical in
def source (v : Ground p) (k : ℕ) (j : Fin k) : Pt R.V.P → Cp p :=
  if v = x then R.pin.center R.o k j.rev
    else R.pin.outer R.o (R.V.focus v) k j.rev

def budget : ℝ := Real.log (4*R.pin.R*R.pin.R)

def stage : Soundstage p where
  spots := R.V.scan.spots
  exterior := R.H
  terminals := R.T
  cost := R.budget
  read v w k := Matrix.of fun (i j : Fin k) =>
    R.pin.jet (R.V.focus w) R.o.z k (R.source v k j) i

lemma nonneg : 0 ≤ R.budget :=
  Real.log_nonneg (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) R.pin.R_ge) R.pin.R_ge)

lemma fields : ∀ᶠ E in stages p, R.pin.FieldOK R.V.P E ∧ Over E R.o :=
  (R.pin.fieldOK _).and (stages_over R.center.2)

lemma read_id : R.stage.read x x = .id _ := by
  classical
  obtain ⟨_,he,ho⟩ := R.fields.exists
  funext k i j
  rw [Ink.id,Matrix.one_apply]
  change Fin k at i j
  change R.pin.jet R.o R.o.z k (R.source x k j) i = _
  rw [source,ite_eq_left rfl,Pin.jet_center_source he ho j.rev.isLt i.isLt]
  have : k - 1 - j.rev.val = j.val := by rw [Fin.val_rev]; omega
  simp only [this,Fin.val_inj]

lemma read_zero {v} (hv : v ∈ R.H) : R.stage.read v x = 0 := by
  classical
  obtain ⟨_,he,ho⟩ := R.fields.exists
  have hd := R.sep hv R.center_mem
  rw [dist_comm] at hd
  have hn : v ≠ x := by rintro rfl; norm_num at hd
  funext k i j
  change Fin k at i j
  change R.pin.jet R.o R.o.z k (R.source v k j) i = 0
  rw [source,ite_eq_right hn,Pin.outer_zero he.toBaseField ho R.small hd i.isLt]

lemma read_pickup {v w} (hd : 1/2 ≤ dist (R.V.focus v) (R.V.focus w)) (k : ℕ) (i j : Fin k) :
    R.stage.read v w k i j =
      R.pin.jet (R.V.focus v) R.o.z k (R.pin.pickup R.o (R.V.focus w) k i) j.rev := by
  obtain ⟨_,he,ho⟩ := R.fields.exists
  change R.pin.jet (R.V.focus w) R.o.z k (R.source v k j) i = _
  unfold source
  split
  · subst v
    exact Pin.center_pickup he.toBaseField ho R.small hd j.rev.isLt i
  · exact Pin.outer_pickup he.toBaseField ho R.small hd ..

def concert (f : Fin n → ∀ k, Fin k → Pt R.V.P → Cp p) (row : ∀ k, Fin k → Fin k) :
    Scan.Concert R.V.scan (copies n) .short where
  score k := {
    n := k
    c := R.o.z
    col := fun i => f i.1 k i.2
    row := fun i => row k i
    weight := fun _ => 1
    M := 2/(1/2) * R.pin.R^k
    W := 1 }

def zone (v : Fin n → Ground p) (s : Set (Fin n)) : Set (Pt R.V.P) :=
  {w | ∀ i ∈ s, 1/2 ≤ dist w (R.V.focus (v i))}

lemma ok (f : Fin n → ∀ k, Fin k → Pt R.V.P → Cp p) (row : ∀ k, Fin k → Fin k)
    (v : Fin n → Ground p) (s : Set (Fin n)) (U : Region p)
    (sub : U ⊆ A.dom.set)
    (hz : ∀ t, pt t ∈ U → R.V.focus t ∈ R.zone v s)
    (hf : ∀ i, ∀ᶠ E in stages p, ∀ k j,
      Control (R.zone v s) (2/(1/2)*R.pin.R^k) E (f i k j)) :
    (R.concert f row).OK R.pin (R.zone v s) R.budget U := by
  refine ⟨R.nonneg,sub,hz _,?_,?_,?_⟩
  · intro t ht t' hd i hi
    erw [dist_comm]
    exact guard_far R.small _ ((dist_comm ..).ge.trans' (ht i hi)) hd
  · filter_upwards [eventually_all.mpr hf,R.fields] with E hf he k
    exact ⟨R.o.norm_z,he.2.1,fun _ => norm_one.le,fun _ => E.one_mem, fun _ => hf ..⟩
  · have hp := R.pin.R_pos
    filter_upwards [eventually_ge_atTop 1] with k hk
    change 2/(1/2)*R.pin.R^k*R.pin.R^k*1 ≤ _
    rw [budget,mul_one,mul_comm (Real.log _),Real.exp_nat_mul,Real.exp_log (by positivity),mul_pow,mul_pow]
    have : 2/(1/(2:ℝ)) ≤ 4^k := (by norm_num : 2/(1/(2:ℝ)) ≤ 4).trans
      (le_self_pow₀ (by norm_num) (by omega))
    gcongr

lemma audition (w : Fin n → Ground p) (hw : ∀ i, w i ∈ R.stage.terminals)
    (y : BLine (Ground p)) (hy : y ∈ interior A.dom.set) :
    ∃ U F, IsOpen U ∧ y ∈ U ∧ U ⊆ interior A.dom.set ∧ R.stage.Audition S U x color w F := by
  classical
  let s : Set (Fin n) := {i | ∀ᶠ z in 𝓝 y, ∀ v, pt v = z →
    1/2 ≤ dist (R.V.focus v) (R.V.focus (w i))}
  have hs : ∀ᶠ z in 𝓝 y, ∀ i v, pt v = z →
      (i ∈ s → 1/2 ≤ dist (R.V.focus v) (R.V.focus (w i))) ∧
      ((v ∈ R.stage.Poles x ∨ color v ≠ color (w i)) → i ∈ s) := by
    apply eventually_all.mpr
    intro i
    by_cases h : i ∈ s
    · change ∀ᶠ z in 𝓝 y, _ at h
      filter_upwards [h] with z hz v hv using ⟨fun _ => hz v hv,fun _ => h⟩
    · filter_upwards [(R.patch (hw i) y hy).resolve_left h] with z hz v hv
      exact ⟨fun hi => (h hi).elim,fun he =>
        (he.elim (hz v hv).1 (fun hn => hn (hz v hv).2)).elim⟩
  obtain ⟨U,hU,op,yU⟩ := mem_nhds_iff.mp (inter_mem (isOpen_interior.mem_nhds hy) hs)
  have sub : U ⊆ interior A.dom.set := fun _ hz => (hU hz).1
  let f i k (j : Fin k) := if i ∈ s then R.pin.pickup R.o (R.V.focus (w i)) k j else fun _ => 0
  let L := R.concert f (fun _ => Fin.rev)
  have hok : L.OK R.pin (R.zone w s) R.budget U := by
    refine R.ok _ _ _ _ _ (sub.trans interior_subset)
      (fun t ht i => ((hU ht).2 i t rfl).1) ?_
    intro i
    filter_upwards [R.fields,stages_over (R.inside (hw i)).1.2] with E he ht k j
    unfold f
    split
    · rename_i hi
      exact (Pin.pickup_control he.1 he.2 R.small ht ..).mono (fun _ hz => hz i hi) le_rfl
    · refine Control.const E.zero_mem ?_
      have := R.pin.R_pos
      rw [norm_zero]
      positivity
  refine ⟨U,_,op,yU,sub,⟨hok.good_t,le_rfl,fun hv hu => ⟨hok.valid hu,hv.2⟩⟩,?_⟩
  intro v _ hu i he
  have hi := ((hU hu).2 i v rfl).2 he
  funext k a j
  change Fin k at a j
  change R.pin.jet (R.V.focus v) R.o.z k (f i k a) j.rev * 1 = _
  rw [R.read_pickup (hok.valid hu i hi),mul_one]
  simp only [f,ite_eq_left hi]

lemma good : R.stage.Good A b x K color where
  spots_subset := fun _ hv => A.dom.pt_mem_interior hv.1
  dense := fun _ hv => R.V.scan.closure_spots (interior_subset hv)
  center := R.center
  exterior_subset := R.outside
  collar := R.collar
  terminals_subset := R.inside
  cover := R.cover
  nonneg := R.nonneg
  center_id := R.read_id
  center_zero _ := R.read_zero
  audition := R.audition
  perform c ε he := by
    obtain ⟨t,ht⟩ := rate p R.budget (-c) he
    simp only [neg_neg] at ht
    have pos := mul_pos R.pin.pos t.pos
    refine ⟨_, (fun w => {z | dist (R.V.focus z) (R.V.focus w) ≤ ‖R.pin.a‖ * ‖t.a‖}),pos,
      fun w hw => (R.V.scan.continuousAt_focus (R.kin hw)) (Metric.closedBall_mem_nhds _ pos),?_⟩
    intro n v hv
    let s := {i | v i ∈ R.H}
    let L := R.concert (fun i => R.source (v i)) (fun _ => id)
    have hok : L.OK R.pin (R.zone v s) R.budget (interior b.set) := by
      refine R.ok _ _ _ _ _ (interior_subset.trans R.sub) (fun w hw _ hi => R.sep hi hw) ?_
      intro i
      by_cases eq : v i = x
      · filter_upwards [R.fields] with E he k j
        rw [source,ite_eq_left eq]
        exact (Pin.center_control he.1 he.2 j.rev.isLt).mono (Set.subset_univ _)
          (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg R.pin.R_pos.le k))
      · have hi : v i ∈ R.H := (Set.mem_insert_iff.mp (hv i)).resolve_left eq
        filter_upwards [R.fields,stages_over (R.outside hi).2] with E he hv k j
        rw [source,ite_eq_right eq]
        exact (Pin.outer_control he.1 he.2 R.small hv ..).mono (fun _ hz => hz i hi) le_rfl
    refine ⟨_,⟨⟨hok.good,le_rfl,fun hv hu => ⟨hok.valid hu,hv.2⟩⟩,?_⟩,
      (hok.thin t he ht).1,fun _ _ _ hz => hz⟩
    intro w _ _ i
    funext k a j
    exact mul_one _

end Rig

/-- Analytic input for the short-jet section construction. -/
@[instance] theorem haveSoundstage : SoundstageAPI where
  obtain_stage _ _ hb _ hx _ hK sub avoid _ _ hc := by
    obtain ⟨R⟩ := rig_exists hb hx hK sub avoid hc
    exact ⟨_,R.good⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal
