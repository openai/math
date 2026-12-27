module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Duet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Pairing.Account
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectSensors

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Real Filter SharedCat
open P2 P3 P3.Odd P4 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound

namespace Pairing
variable {R : Realization} [R.World] {P : Primary} (k : Pairing R P)

lemma eventual (t : ℝ) : ∀ᶠ v in atTop, t ≤ exp v :=
  tendsto_exp_atTop.eventually (eventually_ge_atTop _)

lemma normalized {x y : ℝ} (pair : x ≠ y)
    (b : Backdrop) (a p q T : ℝ) (D : ℕ) (ha : 0 < a) (pq : p ≤ q)
    (qm : q < b.mass) (hD : 0 < D) :
    ∃ d : k.Demand, T ≤ d.v ∧ D = d.D ∧
      x = d.s.x ∧ y = d.s.y ∧ p = d.s.p ∧ q = d.short ∧ d.s.a = min a (b.mass - q) ∧
      ∀ {z}, d.s.p ≤ z →
      (R.kit P).V d.s.x d.s.b d.a d.s.p z ≤ (R.kit P).V d.s.x b a d.s.p z := by
  let c := min a (b.mass - q)
  have hc : 0 < c := lt_min ha (sub_pos.mpr qm)
  let r := b.mass - q - c
  have hr : 0 ≤ r := sub_nonneg.mpr (min_le_right ..)
  let b' := (R.kit P).bump b (-r)
  let s : (R.kit P).Scene := ⟨x,y,b',c,p,(R.kit P).mass b' + c,pair,hc⟩
  have eq : q = s.prefixEnd := by
    rw [Kit.Scene.prefixEnd]
    change q = (R.kit P).mass ((R.kit P).bump b (-r)) - c
    rw [k.law.mass_bump]
    change q = b.mass + -(b.mass - q - c) - c
    ring
  have lo : 1 * s.a ≤ s.width := by
    rw [eq, Kit.Scene.prefixEnd] at pq
    change s.p ≤ _ at pq
    unfold Kit.Scene.width
    linarith
  apply (eventually_const (f := (atTop : Filter ℝ))).mp
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop 1, eventually_ge_atTop (log D),
    eventual s.a, eventual s.a⁻¹, eventual ((R.kit P).size s.b),
    eventual |s.p|, eventual |s.z|, eventually_ge_atTop (s.width / s.a)]
    with v hv hv1 h1 h2 h3 h4 h5 h6 hi
  have up : s.width ≤ pace v * s.a :=
    (div_le_iff₀ s.pos).mp (hi.trans (by unfold pace; linarith [le_abs_self v]))
  let d : k.Demand :=
    ⟨s,v,D,hv1,hD,h1,⟨h2,h3,h4,h5,h6⟩,⟨lo,up,by rw [one_mul]⟩⟩
  refine ⟨d,hv,rfl,rfl,rfl,rfl,eq,rfl,fun {z} hz => ?_⟩
  have e : (R.kit P).bump d.s.b r = b := by
    rw [k.law.bump_add, neg_add_cancel, k.law.bump_zero]
  rw [← e]
  exact (k.law.cutoff _ d.ha (d.low.trans (min_le_left ..)) d.early hz).trans
    (k.law.increase _ ha hr d.early hz)

lemma Demand.front (d : k.Demand) : d.F d.short = 𝟙 _ := by
  have h := d.ask.pre (le_refl d.short)
  change d.F d.short ≫ (R.kit P).crop _ _ _ _ _ = _ at h
  rwa [Kit.crop_self, Category.comp_id] at h

lemma leak {C : Type*} [Category* C] [Abelian C] [LengthInf C]
    {X Y : C} (f : X ⟶ Y) {g : X ⟶ Y} {S : Subobject Y}
    (h : Subobject.push g ⊤ ≤ S) :
    erk (f ≫ S.proj) ≤ erk (f - g) := by
  have e : g ≫ S.proj = 0 := by
    rw [← cancel_epi (⊤ : Subobject X).arrow, Subobject.push_le_iff.mp h, Limits.comp_zero]
  simpa only [Preadditive.sub_comp, e, sub_zero] using erk_comp_le_left (f - g) S.proj

include k in
public theorem duet : Duet R P := by
  obtain ⟨G,h⟩ := tour k
  obtain ⟨C,V,hC,S,price⟩ := h.tickets
  obtain ⟨U,dust⟩ := eventually_large.mp (h.2 1)
  refine ⟨C,hC,S,fun x y pair b a p q T D ha pq qm hD => ?_⟩
  obtain ⟨d,hv,rfl,rfl,rfl,rfl,rfl,e,widen⟩ :=
    k.normalized pair b a p q (max T (max U V)) D ha pq qm hD
  simp only [max_le_iff] at hv
  have v : d.v ≤ pace d.v := by unfold pace; linarith [le_abs_self d.v]
  refine ⟨d.F,(G d).G,Demand.front k d,(G d).pre,fun z hz => ?_⟩
  have pz := pq.trans hz
  have land : (R.kit P).Sends ((G d).G z) ⊤ ((R.kit P).V d.s.x b a d.s.p z) :=
    fun i => ((G d).stream.lands pz i).trans (widen pz i)
  refine ⟨fun _ le => ⟨d.raw_short le,(G d).stream.short pz le⟩,
    d.ask.over _ rfl,(G d).stream.supp pz,land,fun l n test => ?_,?_⟩
  · have low : erk ((R.eye l n).map ((G d).diff z)) ≤
        ENNReal.ofReal (exp (-T) * (n * log l.val)) := by
      refine le_trans ?_ ((R.erk_eye_le l n ((G d).diff d.z)).trans ?_)
      · rcases test with dv | dur
        · exact (G d).sensor l n dv pz
        · have le : z ≤ d.z := by linarith [d.far, exp_le_exp.mpr hv.1]
          rw [← (G d).short pz le, Functor.map_comp]
          exact erk_comp_le_left ..
      · have tiny : R.rankA.raw ((G d).diff d.z) ≤ exp (-1 * pace d.v) :=
          (ENNReal.ofReal_le_ofReal_iff (exp_pos _).le).mp (dust d (hv.2.1.trans v))
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (tiny.trans (exp_le_exp.mpr (by linarith [hv.1])))
          (mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast l.prop.one_lt.le))))
    refine ⟨low, le_trans ?_ low⟩
    rw [Demand.Roll.diff,Functor.map_sub]
    exact leak _ (land (l,n))
  · rw [← e]
    intro t ht dur fee
    have pay := price ⟨d,z,t,ht,hz,dur,fee⟩ (hv.2.2.trans v)
    exact ⟨pay.1,pay.2.1,fun le => pay.2.2 (le.trans hv.1)⟩

end Pairing

variable {R : Realization} [R.World] {P : Primary}

/-- Feeders with price control, taking exact pulses paid up to horizon
quadratic in the size to guarantee linear prices. -/
public theorem Duet.feeds (e : Duet R P) : (R.kit P).Feeds := by
  obtain ⟨C,-,S,e⟩ := e
  have one (v) (hv : 1 ≤ v) (s : (R.kit P).Scene) (fit : s.Fits v) (w : s.Window 1 v) :
      ∃ f, s.Extension f ∧
        ∀ t, pace v ≤ t → price f (S t) (exp (-t)) ∧
          (t ≤ pace v ^ 2 → price f (C*t) (exp (-t))) := by
    have lo := w.lo
    unfold Kit.Scene.width at lo
    have pq : s.p ≤ s.prefixEnd := by unfold Kit.Scene.prefixEnd; linarith
    have qm : s.prefixEnd < (R.kit P).mass s.b := sub_lt_self _ s.pos
    have qz : s.prefixEnd ≤ s.z := by linarith [w.long,s.pos]
    obtain ⟨_,G,-,pre,p⟩ := e _ _ s.pair s.b s.a s.p s.prefixEnd (pace v ^ 2) 1
      s.pos pq qm (by decide)
    obtain ⟨-, -, supp,send,-,pay⟩ := p s.z qz
    refine ⟨G s.z,⟨supp, ((p _ le_rfl).1 _ qz).2.trans pre,send⟩,fun t ht => ?_⟩
    rw [pace, abs_of_pos (zero_lt_one.trans_le hv)] at ht
    have dur : s.z - s.p ≤ exp t := by
      refine le_trans ?_ (exp_le_exp.mpr ht)
      rw [exp_add]
      nlinarith [add_one_le_exp 1, exp_pos v, (abs_le.mp fit.left).1, (abs_le.mp fit.right).2]
    refine (pay _ (by linarith) dur ?_).2
    change _ ≤ _ * min s.a ((R.kit P).mass s.b - ((R.kit P).mass s.b - s.a))
    rw [sub_sub_cancel,min_self]
    refine (sub_le_sub qm.le le_rfl).trans (w.upper.trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) s.pos.le
  let I := {d : ℝ × (R.kit P).Scene // 1 ≤ d.1 ∧ d.2.Fits d.1 ∧ d.2.Window 1 d.1}
  let u (i : I) := i.val.1
  choose f hf pay using fun i : I => one (u i) i.prop.1 i.val.2 i.prop.2.1 i.prop.2.2
  have ord : Ordinary u f := by
    refine ⟨S,fun i t ht => price_mono (pay i (|u i|+t) (by unfold pace; linarith)).1 le_rfl ?_⟩
    exact exp_le_exp.mpr (by linarith [abs_nonneg (u i)])
  have cheap : Cheap u f := by
    refine .of_eventually (ord.mild (.refl _)) fun M => ?_
    refine ⟨_, ((lin_pace u).const_mul (max M 1)).const_mul C, ?_⟩
    filter_upwards [eventually_le_pace u (max M 1)] with i hi
    have nn := (pace_pos (u i)).le
    refine price_mono ((pay i _ (le_mul_of_one_le_left nn (le_max_right ..))).2
      (by rw [sq]; exact mul_le_mul_of_nonneg_right hi nn)) le_rfl ?_
    rw [← neg_mul]
    gcongr; exact le_max_left ..
  obtain ⟨R',h⟩ := Radius.of_family ord cheap
  refine ⟨R',fun v hv s fit w => ?_⟩
  let i : I := ⟨(v,s),hv,fit,w⟩
  exact ⟨f i,hf i,h i⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
