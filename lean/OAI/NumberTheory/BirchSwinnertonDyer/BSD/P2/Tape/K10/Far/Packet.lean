module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Fuse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Lsc


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology

namespace BSD.P2.Tape.K10.Far
open H SharedCat
open scoped NNReal

variable {A : Arith}

open Set MeasureTheory
variable {p f g : Profile}

private structure Chip (F : Level) (f q : Profile) : Prop where
  packet : q.IsPacket
  level : q.AtLevel F
  witness x : 0 < q x → ∃ y, F.resTime x = F.resTime y ∧ q x < f y

private lemma chip (F : Level) (hf : f.Basic) {r : ℝ} (hr : 0 < r) :
    ∃ q : ℕ → Profile, (∀ n, Chip F f (q n)) ∧
      ∀ᵐ x ∂volume, r < f x → ∃ n, r ≤ q n x := by
  classical
  let S := {x | r < f x}
  have s : MeasurableSet S := measurableSet_lt measurable_const f.measurable
  obtain ⟨L,hL⟩ := hf.compact
  have b (x) (hx : x ∈ S) : |x.t| ≤ L := hL x (hr.trans hx).ne'
  have sf : volume S ≠ ⊤ :=
    ((measure_mono (fun x h => abs_le.mp (b x h))).trans_lt
      (TimeType.isCompact_preimage_t isCompact_Icc).measure_lt_top).ne
  suffices h : ∀ ε : ENNReal, ε ≠ 0 →
      ∃ q, Chip F f q ∧ volume {x ∈ S | ¬ r ≤ q x} < ε by
    obtain ⟨d,_,pos,lim⟩ := exists_seq_strictAnti_tendsto (0 : NNReal)
    choose q c l using fun n => h (d n) (by simp [(pos n).ne'])
    refine ⟨q,c,ae_iff.mpr ?_⟩
    simp only [not_forall, not_exists]
    apply le_antisymm _ zero_le
    have lim' := ENNReal.tendsto_coe.mpr lim
    exact ge_of_tendsto' lim' (fun n => (measure_mono (by grind)).trans (l n).le)
  intro ε he
  obtain ⟨K,k,c,m⟩ := s.exists_isCompact_sdiff_lt sf he
  let U := F.resTime ⁻¹' (F.resTime '' K)
  have bu : ∀ x ∈ U, |x.t| ≤ L := by
    rintro x ⟨y,hy,e⟩
    rw [← show y.t = x.t by simpa using congrArg TimeType.t e]
    exact b y (k hy)
  have cu : IsCompact U :=
    (TimeType.isCompact_preimage_t isCompact_Icc).of_isClosed_subset
      ((c.image F.continuous_resTime).isClosed.preimage F.continuous_resTime)
      (fun x h => abs_le.mp (bu x h))
  let a := U.indicator (fun _ => r)
  have fac : Function.FactorsThrough a F.resTime := fun _ _ e => by simp [a,U,indicator,e]
  have iff (x) : a x ≠ 0 ↔ x ∈ U := by simp [a,indicator,hr.ne']
  let q : Profile := ⟨a, ⟨F,fac⟩, fun _ =>
    (measurable_const.indicator cu.measurableSet).comp (by fun_prop),
    Profile.Tail.of_compact ⟨L,fun x h => bu x ((iff x).mp h)⟩
      ⟨r, fun x => by by_cases h : x ∈ U <;> simp [a,h,abs_of_pos hr,hr.le]⟩⟩
  have high x (h : x ∈ U) : q x = r := indicator_of_mem h (fun _ => r)
  refine ⟨q,⟨⟨⟨r,hr,fun x h => high x ((iff x).mp h)⟩, ?_⟩,fac,?_⟩,
    (measure_mono (s := {x ∈ S | ¬ r ≤ q x}) (fun x ⟨hx,l⟩ => (show x ∈ S \ K from
      ⟨hx,fun hx => l (high x ⟨x,hx,rfl⟩).ge⟩))).trans_lt m⟩
  · rwa [show {x | q x ≠ 0} = U from Set.ext iff]
  · intro x hx
    have u := (iff x).mp hx.ne'
    rw [high x u]
    obtain ⟨y,hy,e⟩ := u
    exact ⟨y,e.symm,k hy⟩

lemma exhaust_mass {q : ℕ → Profile} (h : ∀ n, 0 ≤ q n) (le : ∀ n, q n ≤ f)
    (lim : ∀ᵐ x ∂volume, Tendsto (fun n => q n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => |q n - f|.mu) atTop (𝓝 0) := by
  rw [← integral_zero TimeAxis ℝ (μ := volume)]
  refine tendsto_integral_of_dominated_convergence f
    (fun n => (Profile.measurable _).aestronglyMeasurable) f.integrable
    (fun n => .of_forall fun x => ?_) ?_
  · simp [abs_of_nonpos (sub_nonpos.mpr (le n x)),abs_of_nonneg (sub_nonneg.mpr (le n x)),show 0 ≤ q n x from h n x]
  · filter_upwards [lim] with x l
    simpa using (l.sub_const (f x)).abs

variable {T : Tape A} [T.Base]

private lemma gen (F : Level) (hf : f.Basic)
    {a : ℝ} (P : Set (Cut (T.obj a))) (cl : IsClosed P)
    (up : ∀ {x y}, x ≤ y → x ∈ P → y ∈ P)
    (inf : ∀ {x y}, x ∈ P → y ∈ P → x ⊓ y ∈ P)
    (pkt : ∀ q, Chip F f q → T.kernel a q ∈ P) :
    T.kernel a f ∈ P := by
  let R := {r : ℚ // 0 < r}
  have : Nonempty R := ⟨1,one_pos⟩
  choose q c h using fun r : R => chip F hf (Rat.cast_pos.mpr r.2)
  obtain ⟨i,sur⟩ := exists_surjective_nat (R × ℕ)
  let d k := q (i k).1 (i k).2
  let e n := (Finset.range (n+1)).sup' ⟨n,by simp⟩ d
  have he n : 0 ≤ e n ∧ T.kernel a (e n) ∈ P := by
    refine Finset.sup'_induction (p := fun x => 0 ≤ x ∧ T.kernel a x ∈ P) _ _ ?_
      (fun k _ => ⟨(c ..).packet.basic.nonneg,pkt _ (c ..)⟩)
    rintro x ⟨hx,h1⟩ y ⟨hy,h2⟩
    rw [T.kernel_sup _ hx hy]
    exact ⟨hx.trans le_sup_left, inf h1 h2⟩
  have nn n : 0 ≤ f ⊓ e n := le_inf hf.nonneg (he n).1
  refine cl.mem_of_tendsto (T.tendsto_kernel _ hf.nonneg (.of_forall nn)
    (exhaust_mass nn (fun _ => inf_le_left) ?_)) (.of_forall fun n =>
      up (T.kernel_antitone _ (nn n) inf_le_right) (he n).2)
  filter_upwards [ae_all_iff.mpr h] with x hx
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb =>
    .of_forall fun _ => lt_of_le_of_lt inf_le_left hb⟩
  rcases lt_or_ge b 0 with hb'|hb'
  · exact .of_forall fun n => hb'.trans_le (nn n x)
  obtain ⟨r,br,rx⟩ := exists_rat_btwn hb
  let s : R := ⟨r,Rat.cast_pos.mp (hb'.trans_lt br)⟩
  obtain ⟨l,hl⟩ := hx s rx
  obtain ⟨k,hk⟩ := sur (s,l)
  filter_upwards [eventually_ge_atTop k] with n hn
  have h : q s l ≤ e n := by
    rw [← show d k = q s l by simp [d,hk]]
    exact Finset.le_sup' _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  exact lt_min hb (br.trans_le (hl.trans (h x)))

structure FramePair (p : Profile) where
  f : Profile
  g : Profile
  first : f.Basic
  second : g.Basic
  test : p.TestPair f g

variable (T) (a b : ℝ)

def frame (m : FramePair p) :=
  box (T.kernel a m.f) (T.kernel b m.g)

def wall (p : Profile) := ⨅ m : FramePair p, frame T a b m

omit [T.Base] in
lemma wall_le (hf : f.Basic) (hg : g.Basic) (t : p.TestPair f g) :
    wall T a b p ≤ box (T.kernel a f) (T.kernel b g) :=
  iInf_le (frame T a b) (⟨f,g,hf,hg,t⟩ : FramePair p)

lemma packets {F : Level} (hF : p.AtLevel F) {Z}
    (h : ∀ f g : Profile, f.AtLevel F → g.AtLevel F → f.IsPacket → g.IsPacket →
      p.StrictPair f g → Z ≤ box (T.kernel a f) (T.kernel b g)) :
    Z ≤ wall T a b p := by
  have cont := box_continuous (X := T.obj a) (Y := T.obj b)
  have l (x : Cut (T.obj a)) := cont.comp ((continuous_const (y := x)).prodMk continuous_id)
  have r (y : Cut (T.obj b)) := cont.comp (continuous_id.prodMk (continuous_const (y := y)))
  refine le_iInf fun m => gen (T := T) (a := a) F m.first {X | Z ≤ box X (T.kernel b m.g)}
    (isClosed_le continuous_const (r (T.kernel b m.g)))
    (fun e x => le_trans x (box_mono e le_rfl)) ?_ ?_
  · intro x y hx hy
    exact (le_inf hx hy).trans_eq (inf_box ..).symm
  intro u hu
  refine gen (T := T) (a := b) F m.second {Y | Z ≤ box (T.kernel a u) Y}
    (isClosed_le continuous_const (l (T.kernel a u)))
    (fun e x => le_trans x (box_mono le_rfl e)) ?_ ?_
  · intro x y hx hy
    exact (le_inf hx hy).trans_eq (box_inf ..).symm
  intro v hv
  refine h _ _ hu.level hv.level hu.packet hv.packet ?_
  intro x y hx hy
  obtain ⟨s,e,l⟩ := hu.witness x hx
  obtain ⟨t,d,k⟩ := hv.witness y hy
  rw [show x.R = s.R by simpa using congrArg TimeType.R e,
      show y.R = t.R by simpa using congrArg TimeType.R d,
      show p (y*x⁻¹) = p (t*s⁻¹) from hF (by simp [d,e])]
  exact (add_lt_add (mul_lt_mul_of_pos_left l s.R_pos)
    (mul_lt_mul_of_pos_left k t.R_pos)).trans_le (m.test s t (hx.trans l) (hy.trans k))

omit [T.Base] in
lemma wall_anti : Antitone (wall T a b) := by
  intro p q le
  refine le_iInf fun m => wall_le T a b m.first m.second ?_
  exact fun x y hx hy => (m.test x y hx hy).trans
    (mul_le_mul_of_nonneg_left (le _) y.R_pos.le)

lemma wall_limit {q : ℕ → Profile} (mono : Monotone q) (le : ∀ n, q n ≤ p)
    (l : ∀ n, (q n).Lsc) (lim : ∀ z, Tendsto (fun n => q n z) atTop (𝓝 (p z))) :
    Tendsto (fun n => wall T a b (q n)) atTop (𝓝 (wall T a b p)) := by
  suffices e : (⨅ n, wall T a b (q n)) = wall T a b p by
    rw [← e]
    exact tendsto_atTop_iInf (fun _ _ h => wall_anti T a b (mono h))
  obtain ⟨F,hF⟩ := p.level
  refine le_antisymm (packets T a b hF ?_) (le_iInf fun n => wall_anti T a b (le n))
  intro f g _ _ hf hg h
  suffices t : ∃ n, (q n).TestPair f g by
    obtain ⟨n,t⟩ := t
    exact iInf_le_of_le n (wall_le T a b hf.basic hg.basic t)
  obtain ⟨r,pr,er⟩ := hf.height
  obtain ⟨s,ps,es⟩ := hg.height
  let z (x : TimeAxis × TimeAxis) := x.2 * x.1⁻¹
  let U n := {x : TimeAxis × TimeAxis |
    x.1.R * r + x.2.R * s < x.2.R * q n (z x)}
  have ho n : IsOpen (U n) := by
    have k : LowerSemicontinuous (fun x => (x : TimeAxis × TimeAxis).2.R * q n (z x)) :=
      Profile.lsc_mul_left (by fun_prop) (fun x => x.2.R_pos) ((l n).lsc.comp (by unfold z; fun_prop))
    have c : Continuous (fun x => (x : TimeAxis × TimeAxis).1.R * r + x.2.R * s) := by fun_prop
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    simp only [U,_root_.Set.mem_ofPred] at hx
    obtain ⟨u,d,e⟩ := exists_between hx
    filter_upwards [c.continuousAt.eventually (gt_mem_nhds d),k x u e] with y d' e'
    exact d'.trans e'
  have cover : {x | f x ≠ 0} ×ˢ {x | g x ≠ 0} ⊆ ⋃ n, U n := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have t := h x y ((er _ hx).symm ▸ pr) ((es _ hy).symm ▸ ps)
    rw [er _ hx,es _ hy] at t
    exact mem_iUnion.mpr (((lim _).const_mul _).eventually_const_lt t).exists
  obtain ⟨s,k⟩ := (hf.compact.prod hg.compact).elim_finite_subcover U ho cover
  refine ⟨s.sup id,fun x y hx hy => ?_⟩
  rw [er _ hx.ne',es _ hy.ne']
  obtain ⟨i,hi,t⟩ := mem_iUnion₂.mp (@k (x,y) ⟨hx.ne',hy.ne'⟩)
  exact le_trans (le_of_lt t) (mul_le_mul_of_nonneg_left (mono (Finset.le_sup (f:=id) hi) _) y.R_pos.le)

end BSD.P2.Tape.K10.Far

end OAI.NumberTheory.BirchSwinnertonDyer
