module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mesh.Fork
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# A volume bound by subdivision

Used to rule out losses at polyhedral boundaries. If a cost on
boxes is bounded by scaled volume, subadditive on binary splits,
and zero off each of countably many zones, the cost on any bounded
box is at most the scaled volume of the part in *all* the zones.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open Radial SharedCat
open scoped Classical ENNReal
universe v u
variable {I : Type}

open MeasureTheory Set Filter Topology
variable [Fintype I]

lemma ae_avoid {f : Form I} (hf : f ≠ 0) (a : ℝ) : ∀ᵐ x ∂volume, f x ≠ a := by
  by_cases h : ∃ x, f x = a
  · obtain ⟨x,rfl⟩ := h
    rw [ae_iff, ← measure_preimage_add_right volume x]
    convert volume.addHaar_submodule f.ker (mt LinearMap.ker_eq_top.mp hf) using 2
    ext; simp
  · exact .of_forall fun x hx => h ⟨x,hx⟩

lemma measurable_zone (s : Zone I) : MeasurableSet (s : Set (I → ℝ)) := by
  obtain ⟨s,h⟩ := s; change MeasurableSet s
  induction h with
  | empty => exact MeasurableSet.empty
  | high f a => exact measurableSet_le measurable_const f.continuous_of_finiteDimensional.measurable
  | compl _ ih => exact ih.compl
  | union _ _ x y => exact x.union y

lemma zone_ae_stable (s : Zone I) :
    ∀ᵐ x ∂volume, ∀ᶠ y in 𝓝 x, y ∈ s ↔ x ∈ s := by
  obtain ⟨s,h⟩ := s
  change ∀ᵐ x ∂volume, ∀ᶠ y in 𝓝 x, y ∈ s ↔ x ∈ s
  induction h with
  | empty => simp
  | high f a =>
    by_cases hf : f = 0
    · simp [hf]
    filter_upwards [ae_avoid hf a] with x hx
    have h := f.continuous_of_finiteDimensional.tendsto x
    rcases hx.lt_or_gt with h'|h'
    · exact (h.eventually (gt_mem_nhds h')).mono fun y k =>
        iff_of_false (not_le.mpr k) h'.not_ge
    · exact (h.eventually (lt_mem_nhds h')).mono fun y k =>
        iff_of_true (le_of_lt k) h'.le
  | compl _ ih => exact ih.mono fun _ h => h.mono fun _ k => not_congr k
  | union _ _ x y =>
    filter_upwards [x,y] with _ h k
    filter_upwards [h,k] with _ p q
    exact or_congr p q

lemma zone_closure (s : Zone I) :
    ∀ᵐ x ∂volume, x ∈ closure (s : Set (I → ℝ)) → x ∈ s := by
  filter_upwards [zone_ae_stable s] with x h hx
  obtain ⟨y,hxy,hy⟩ := mem_closure_iff_nhds.mp hx _ h
  exact hxy.mp hy

namespace Mesh
open Shape
variable {C : Type u} [Category.{v} C] [Abelian C]
variable [SubobjectComplete C] [LengthInf C] {L : C}
variable (M : Mesh I L) {q r : Shape I}

/-- Normalized exponent volume in a Mesh. -/
def mass : Measure (I → ℝ) := ENNReal.ofReal M.weight • volume

instance : IsFiniteMeasureOnCompacts M.mass where
  lt_top_of_isCompact _ h := by
    rw [mass, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.measure_lt_top

lemma mass_ac : M.mass ≪ volume := by
  intro s h
  rw [mass,Measure.smul_apply,h,smul_zero]

lemma size_eq_mass (h : q.Short) : esize (M.box q) = M.mass q.zone := by
  have e : (q.zone : Set (I → ℝ)) = univ.pi fun i => (q i).range := by
    ext x; change (∀ i, _) ↔ _; simp [Set.mem_pi]
  rw [M.size h,mass,Measure.smul_apply,smul_eq_mul,ENNReal.ofReal_mul M.nonneg,e,volume_pi_pi,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => (Span.width_pos (h i)).le)]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by
    rw [Span.range_short (h i),Real.volume_Ico,add_sub_cancel_left]

lemma compact_box (h : q.Short) :
    IsCompact (closure (q.zone : Set (I → ℝ))) := by
  choose a b hab using h.bdd
  have : (q.zone : Set (I → ℝ)) ⊆ Icc a b :=
    fun x hx => ⟨fun i => (hab i x hx).1, fun i => (hab i x hx).2.le⟩
  exact isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal this isClosed_Icc)

lemma mass_finite {s : Zone I} (h : s.Bdd) : M.mass s < ⊤ := by
  obtain ⟨q,k,l⟩ := enclosed h
  exact lt_of_le_of_lt (measure_mono ((show (s : Set (I → ℝ)) ⊆ q.zone from l).trans
    subset_closure)) (compact_box k).measure_lt_top

/-- Bounded and subadditive for transverse splits. -/
structure Cost (l : Shape I → ℝ≥0∞) : Prop where
  bound (q : Shape I) : l q ≤ esize (M.box q)
  split {q u v : Shape I} : M.Fork q u v → l q ≤ l u + l v

/-- A persistent failure can be localised to arbitrary precision. -/
private lemma narrow_box {Bad : Shape I → Prop}
    (fork : ∀ {q u v}, M.Fork q u v → Bad q → Bad u ∨ Bad v)
    (hq : q.Short) (hq' : Bad q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r ≤ q, Bad r ∧ (r.zone : Set (I → ℝ)) ⊆ Metric.ball r.lo δ := by
  have cut (i : I) (a : ℝ) (r : Shape I) (hr : Bad r) :
      ∃ t ≤ r, Bad t ∧ (t.zone ≤ (high (ax i) a)ᶜ ∨ t.zone ≤ high (ax i) a) := by
    rcases M.bisect i a r with h|h|⟨u,v,d⟩
    · exact ⟨_,le_rfl,hr,.inl h⟩
    · exact ⟨_,le_rfl,hr,.inr h⟩
    rcases fork d.fork hr with h|h
    · exact ⟨u,d.fork.left,h,.inl (d.lower.le.trans inf_le_right)⟩
    · exact ⟨v,d.fork.right,h,.inr (d.upper.le.trans inf_le_right)⟩
  have rec' (s : Finset I) :
      ∃ r ≤ q, Bad r ∧ ∀ i ∈ s, ∀ x ∈ r.zone, ∀ y ∈ r.zone, dist (x i) (y i) < δ := by
    induction s using Finset.induction with
    | empty => exact ⟨q,le_rfl,hq',by simp⟩
    | @insert i s hi ih =>
      obtain ⟨r,rq,hr,h⟩ := ih
      let A := {a | ∃ t ≤ r, Bad t ∧ a = t.lo i}
      have ne : A.Nonempty := ⟨_,r,le_rfl,hr,rfl⟩
      obtain ⟨_,b,k⟩ := hq.bdd i
      have ba : BddAbove A :=
        ⟨b, by
          rintro _ ⟨t,l,_,rfl⟩
          exact (k _ (zone_mono (l.trans rq) lo_mem)).2.le⟩
      obtain ⟨_,⟨t,tr,ht,rfl⟩,g⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (sSup A) hδ)
      obtain ⟨v,vt,hv,l|l⟩ := cut i (t.lo i + δ) t ht
      · refine ⟨v,vt.trans (tr.trans rq),hv,?_⟩
        intro j hj x hx y hy
        rcases Finset.mem_insert.mp hj with rfl|hj
        · have dx := lo_le (zone_mono vt hx) j
          have dy := lo_le (zone_mono vt hy) j
          have ux : x j < t.lo j + δ := lt_of_not_ge (l hx)
          have uy : y j < t.lo j + δ := lt_of_not_ge (l hy)
          rw [Real.dist_eq,abs_lt]
          constructor <;> linarith
        · exact h j hj _ (zone_mono (vt.trans tr) hx) _ (zone_mono (vt.trans tr) hy)
      · have l' : t.lo i + δ ≤ v.lo i := l lo_mem
        exact (not_le_of_gt (sub_lt_iff_lt_add.mp g)
          (l'.trans (le_csSup ba ⟨v,vt.trans tr,hv,rfl⟩))).elim
  obtain ⟨r,l,g,h⟩ := rec' Finset.univ
  exact ⟨r,l,g,fun x hx => (dist_pi_lt_iff hδ).mpr fun i =>
    h i (Finset.mem_univ _) x hx _ lo_mem⟩

variable {M} {l : Shape I → ℝ≥0∞}
variable {κ : Type*}

private lemma cost_le_closed (c : M.Cost l) (hq : q.Short)
    (s : κ → Zone I)
    (zero : ∀ i r, r ≤ q → Disjoint (s i) r.zone → l r = 0) :
    l q ≤ M.mass (closure (q.zone : Set (I → ℝ)) ∩
      ⋂ i, closure (s i : Set (I → ℝ))) := by
  by_contra! e
  have cl := (compact_box hq).isClosed.inter
    (isClosed_iInter (fun i => isClosed_closure (s := (s i : Set (I → ℝ)))))
  obtain ⟨U,sub,op,hU⟩ := Measure.OuterRegular.outerRegular cl.measurableSet _ e
  let W : Option κ → Set (I → ℝ)
    | none => U
    | some i => (closure (s i : Set (I → ℝ)))ᶜ
  have openW (i) : IsOpen (W i) := by
    cases i
    · exact op
    · exact isClosed_closure.isOpen_compl
  have cover : closure (q.zone : Set (I → ℝ)) ⊆ ⋃ i, W i := by
    intro x hx
    rw [mem_iUnion]
    by_cases g : ∀ i, x ∈ closure (s i : Set (I → ℝ))
    · exact ⟨none,sub ⟨hx,mem_iInter.mpr g⟩⟩
    obtain ⟨i,h⟩ := not_forall.mp g
    exact ⟨some i,h⟩
  obtain ⟨δ,hd,k⟩ := lebesgue_number_lemma_of_metric (compact_box hq) openW cover
  let Bad (r : Shape I) := M.mass (U ∩ r.zone) < l r
  have bad : Bad q := (measure_mono inter_subset_left).trans_lt hU
  have fork {r u v} (f : M.Fork r u v) (b : Bad r) : Bad u ∨ Bad v := by
    have d : Disjoint (U ∩ (u.zone : Set (I → ℝ))) (U ∩ v.zone) :=
      Set.disjoint_left.mpr fun _ hx hy => disjoint_zone.mp f.zones.disjoint hx.2 hy.2
    have z : (r.zone : Set (I → ℝ)) = (u.zone : Set (I → ℝ)) ∪ v.zone :=
      congrArg _ f.zones.sup_eq.symm
    unfold Bad at *
    rw [z,inter_union_distrib_left,measure_union d (op.measurableSet.inter (measurable_zone _))] at b
    by_contra! h
    exact b.not_ge ((c.split f).trans (add_le_add h.1 h.2))
  obtain ⟨r,rq,rb,small⟩ := narrow_box M fork hq bad hd
  change M.mass _ < l r at rb
  obtain ⟨i,h⟩ := k r.lo (subset_closure (zone_mono rq lo_mem))
  cases i with
  | none =>
    have incl : (r.zone : Set (I → ℝ)) ⊆ U := small.trans h
    rw [inter_eq_self_of_subset_right incl, ← M.size_eq_mass (hq.down rq)] at rb
    exact rb.not_ge (c.bound r)
  | some i =>
    have d : Disjoint (s i) r.zone :=
      disjoint_zone.mpr fun _ hx hy => h (small hy) (subset_closure hx)
    rw [zero i r rq d] at rb
    exact rb.not_ge bot_le

theorem Cost.loss [Countable κ] (c : M.Cost l) (hq : q.Short)
    (s : κ → Zone I)
    (zero : ∀ i r, r ≤ q → Disjoint (s i) r.zone → l r = 0) :
    l q ≤ M.mass ((q.zone : Set (I → ℝ)) ∩ ⋂ i, (s i : Set (I → ℝ))) := by
  refine (cost_le_closed c hq s zero).trans (measure_mono_ae (M.mass_ac.ae_le ?_))
  filter_upwards [zone_closure q.zone, ae_all_iff.mpr (fun i => zone_closure (s i))] with x h k
  exact fun g => ⟨h g.1, mem_iInter.mpr fun i => k i (mem_iInter.mp g.2 i)⟩

variable (M) {s t : Zone I} {S : Subobject L}

lemma out_cost (S : Subobject L) : M.Cost (fun r => edefect (M.box r) S) where
  bound _ := edefect_le_esize ..
  split {q u v} f := by
    simpa [f.boxes.sup_eq] using edefect_sup_le (M.box u) (M.box v) S S

variable [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C]

lemma in_cost (S : Subobject L) : M.Cost (fun r => edefect S (M.off r)) where
  bound q := by
    exact (edefect_mono_left (le_top.trans M.parts_off.cover) _).trans
      ((edefect_sup_of_le (M.box q) le_rfl).le.trans (edefect_le_esize ..))
  split {q u v} f := by
    simpa [f.off_inf] using edefect_inf_le S S (M.off u) (M.off v)

variable [Countable κ]

lemma loss_in (hq : q.Short) (p : κ → Zone I)
    (h : ∀ i, S ≤ M.paint (p i) ⊔ M.off q) :
    edefect S (M.off q) ≤ M.mass ((q.zone : Set (I → ℝ)) ∩ ⋂ i, (p i : Set (I → ℝ))) :=
  (M.in_cost S).loss hq p fun i _ l d =>
    edefect_of_le ((h i).trans (sup_le (M.paint_le (hq.down l) d) (M.off_anti l)))

lemma off_of_ae (hq : q.Short) (p : κ → Zone I)
    (h : ∀ i, S ≤ M.paint (p i) ⊔ M.off q)
    (z : ∀ᵐ x ∂volume, x ∈ q.zone → (∀ i, x ∈ p i) → False) :
    S ≤ M.off q := by
  apply (edefect_eq_zero ..).mp
  refine bot_unique ((M.loss_in hq p h).trans (le_of_eq (M.mass_ac ?_)))
  apply compl_mem_ae_iff.mp
  exact z.mono fun _ g k => g k.1 (mem_iInter.mp k.2)

lemma paint_test_ae (p : κ → Zone I) (h : ∀ i, S ≤ M.paint (p i))
    (z : ∀ᵐ x ∂volume, (∀ i, x ∈ p i) → x ∈ s) : S ≤ M.paint s :=
  M.le_paint.mpr fun _ k d =>
    M.off_of_ae k p (fun i => (h i).trans le_sup_left)
      (z.mono fun _ g a b => disjoint_zone.mp d (g b) a)

lemma paint_eq_ae (h : ∀ᵐ x ∂volume, x ∈ s ↔ x ∈ t) : M.paint s = M.paint t :=
  le_antisymm
    (M.paint_test_ae (fun _ : Unit => s) (fun _ => le_rfl)
      (h.mono fun _ g a => g.mp (a ())))
    (M.paint_test_ae (fun _ : Unit => t) (fun _ => le_rfl)
      (h.mono fun _ g a => g.mpr (a ())))

/-- Countably many support constraints hold simultaneously (subobjects;
not necessarily individual FM elements). -/
public theorem paint_test (p : κ → Zone I) (h : ∀ i, S ≤ M.paint (p i))
    (z : ∀ x, (∀ i, x ∈ p i) → x ∈ s) : S ≤ M.paint s :=
  M.paint_test_ae p h (.of_forall z)

public theorem local_disjoint (hq : q.Short) (s : Zone I) :
    (M.paint s ⊔ M.off q) ⊓ (M.paint sᶜ ⊔ M.off q) ≤ M.off q :=
  M.off_of_ae hq (fun b : Bool => if b then s else sᶜ)
    (fun | true => inf_le_left | false => inf_le_right)
    (.of_forall fun _ _ h => (show _ ∉ s from h false) (h true))

public theorem paint_inf : M.paint (s ⊓ t) = M.paint s ⊓ M.paint t :=
  le_antisymm (le_inf (M.paint_mono inf_le_left) (M.paint_mono inf_le_right))
    (M.paint_test (fun b : Bool => if b then s else t)
      (fun | true => inf_le_left | false => inf_le_right)
      (fun _ h => ⟨h true,h false⟩))

public lemma paint_disjoint (h : Disjoint s t) : Disjoint (M.paint s) (M.paint t) := by
  rw [disjoint_iff, ← paint_inf, h.eq_bot, paint_bot]

public lemma pair_disjoint (s) : Disjoint (M.paint s) (M.paint sᶜ) :=
  M.paint_disjoint disjoint_compl_right

@[simp] public theorem paint_zone : M.paint q.zone = M.box q :=
  (M.parts_off.eq (M.box_paint le_rfl) le_top
    ((M.pair_disjoint _).mono_right M.off_paint)).symm

@[simp] public theorem paint_zone_compl : M.paint q.zoneᶜ = M.off q :=
  (M.parts_off.symm.eq M.off_paint le_top
    ((M.pair_disjoint _).symm.mono_right (M.box_paint le_rfl))).symm

/-- There is no mass on either side of an oblique seam itself. -/
public theorem paint_neg {f : Form I} (hf : f ≠ 0) (a : ℝ) :
    M.paint (high (-f) (-a)) = M.paint (high f a)ᶜ ∧
    M.paint (high (-f) (-a))ᶜ = M.paint (high f a) := by
  constructor <;> apply M.paint_eq_ae
  · filter_upwards [ae_avoid hf a] with x hx
    simpa using (show f x ≤ a ↔ f x < a from ⟨fun l => l.lt_of_ne hx,le_of_lt⟩)
  · filter_upwards [ae_avoid hf a] with x hx
    simpa using (show a < f x ↔ a ≤ f x from ⟨le_of_lt,fun l => l.lt_of_ne hx.symm⟩)

/-- Bounded regions are countably spanned. -/
public theorem paint_cover (hs : s.Bdd) (p : κ → Zone I)
    (h : ∀ x ∈ s, ∃ i, x ∈ p i) :
    M.paint s ≤ ⨆ i, M.paint (s ⊓ p i) := by
  obtain ⟨q,k,sq⟩ := enclosed hs
  let T := ⨆ i, M.paint (s ⊓ p i)
  let u : Option κ → Zone I
    | none => sᶜ
    | some i => s ⊓ p i
  have claims (i) : M.paint (u i) ≤ T ⊔ M.paint sᶜ := by
    cases i with
    | none => exact le_sup_right
    | some i => exact (le_iSup (fun i => M.paint (s ⊓ p i)) i).trans le_sup_left
  have e : (⋂ i, ((u i)ᶜ : Zone I) : Set (I → ℝ)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have g : ∀ i, x ∉ u i := mem_iInter.mp hx
    have xs : x ∈ s := not_not.mp (g none)
    obtain ⟨i,hi⟩ := h x xs
    exact g (some i) ⟨xs,hi⟩
  have b : M.box q ≤ T ⊔ M.paint sᶜ := by
    apply (edefect_eq_zero ..).mp
    apply bot_unique
    refine ((M.out_cost (T ⊔ M.paint sᶜ)).loss k (fun i => (u i)ᶜ) ?_).trans ?_
    · intro i r _ d
      have incl : r.zone ≤ u i := by simpa using le_compl_iff_disjoint_left.mpr d
      exact edefect_of_le ((M.box_paint incl).trans (claims i))
    · simp only [e,inter_empty,measure_empty]; exact le_rfl
  have ts : T ≤ M.paint s := iSup_le fun _ => M.paint_mono inf_le_left
  exact (eq_of_le_of_inf_le_of_le_sup ts ((M.pair_disjoint s).le_bot.trans bot_le)
    ((M.paint_mono sq).trans (M.paint_zone.le.trans b))).ge

lemma paint_mass (h : s.Bdd) : esize (M.paint s) ≤ M.mass s := by
  obtain ⟨q,k,sq⟩ := enclosed h
  have d := M.parts_off.disjoint.mono_left ((M.paint_mono sq).trans M.paint_zone.le)
  rw [← esize_inf_add_edefect _ (M.off q), d.eq_bot, esize_bot, zero_add]
  exact (M.loss_in k (fun _ : Unit => s) (fun _ => le_sup_left)).trans
    (measure_mono (fun _ hx => mem_iInter.mp hx.2 ()))

public lemma paint_finite (h : s.Bdd) : esize (M.paint s) < ⊤ :=
  (M.paint_mass h).trans_lt (M.mass_finite h)

/-- Continuity for costs on bounded regions trimmed by a slab. -/
public theorem paint_cont (h : s.Bdd) (f : Form I) (a : ℝ) {c : ℝ≥0∞} (hc : 0 < c) :
    ∃ b < a, esize (M.paint (s ⊓ slab f b a)) < c := by
  obtain ⟨u,d,l,e⟩ := exists_seq_strictMono_tendsto a
  let p (n : ℕ) := s ⊓ slab f (u n) a
  have bd (n) : (p n).Bdd := fun i =>
    let ⟨_,_,h⟩ := h i
    ⟨_,_, fun x hx => h x hx.1⟩
  have anti : Antitone (fun n => (p n : Set (I → ℝ))) :=
    fun _ _ h _ k => ⟨k.1,⟨(d.monotone h).trans k.2.1,k.2.2⟩⟩
  have z : (⋂ n, (p n : Set (I → ℝ))) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx' : ∀ n, x ∈ p n := mem_iInter.mp hx
    have low : f x < a := not_le.mp (hx' 0).2.2
    obtain ⟨n,k⟩ := (e.eventually (lt_mem_nhds low)).exists
    exact k.not_ge (hx' n).2.1
  have sm : ⨅ n, M.mass (p n) < c := by
    rwa [← anti.measure_iInter (fun _ => (measurable_zone _).nullMeasurableSet)
      ⟨0,(M.mass_finite (bd 0)).ne⟩, z, measure_empty]
  obtain ⟨n,k⟩ := iInf_lt_iff.mp sm
  exact ⟨u n,l n,(M.paint_mass (bd n)).trans_lt k⟩

end Mesh

end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
