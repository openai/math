module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Install
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Wave
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Tent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.OutputMask
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.LensPrice

/-!
# Sensor gain and spectral effect

Local height gain from installing a singleton sensor when its signal
already projects to a deep value on a neighborhood of the band.
See `Stock.probe_gain`.

Conversely, spectral vanishing from installing any sensor: see
`Stock.install_zero`. Here we use a strictly interior band for the
conclusion.

Bands are always full transverse, not truncated.
-/

/-!
# Shaving the tent

Compare mask fees by interpolation. Fix an integral signal which is
already deep (by d) on a neighborhood of the band. Compare the fee of
the sensor mask at size s with that of the mask shaved by z at a larger
size r. Here s=tr, tz=(1−t)d.

For the comparison we build three masks with interpolating profiles

```
d       / s tent     / r tent − z            (inside)
d+Ktent / K tent     / K tent − z            (outside)
```

with K large. The first imposes nothing new due to known depth. The
second and third duplicate the fees of the masks we wanted to compare.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.H

open MeasureTheory Filter
open scoped RealInnerProductSpace NNReal

variable {ι I J K L : Type} [Fintype I] [Fintype J]
  [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Finite L] [Nonempty L]
  {l : Lens ι K} {F : Reel ι K L} {x : L → K} {P : Page}

namespace Shave

structure Nice (A : Mask Plane I) : Prop where
  prop : A.Proper
  int : Integrable (fun q => max (A.profile q - 0) 0) Lam

lemma mono {A : Mask Plane I} {B : Mask Plane J}
    (good : l.Good F) (held : l.Holds F (locs 0) x) (deep : ∀ i, Deep 0 (x i))
    (a : Nice A) (b : Nice B)
    (le : ∀ q, 0 < A.profile q → A.profile q ≤ B.profile q) :
    l.inc F (l.mask 0 P A x) ≤ l.inc F (l.mask 0 P B x) := by
  have ga := (good.mask held deep a.prop a.int P).good
  have gb := (good.mask held deep b.prop b.int P).good
  have t := (ga.mask (held.mul _) deep b.prop b.int P).lo
  have u : l.inc (F * l.mask 0 P B x) (l.mask 0 P A x) ≤ 0 := by
    refine (gb.mask_free (held.mul _) deep a.prop a.int (.of_forall fun q => ?_)).hi
    rcases le_or_gt (A.profile q) 0 with lt|lt
    · exact .of_deep (((l.eval _ _).deep deep).mono lt)
    · exact (gb.live.deepAt_mask (held.mul _) b.prop
        (.of_forall fun _ => dvd_mul_left ..) q).mono (le q lt)
  rw [Lens.inc, mul_right_comm] at u
  unfold Lens.inc at *
  linarith

lemma tent_le (b : Band) (r : ℝ) : b.tent r ≤ b.b := by
  unfold Band.tent
  linarith [min_le_left (r-b.a) (b.b-r), min_le_right (r-b.a) (b.b-r), b.pos, b.pos_b]

variable (b : Band) (e : Axis)

lemma nice_mask {s : ℝ≥0} (hs : 0 < (s:ℝ)) : Nice (b.mask s e) := by
  refine ⟨b.mask_proper .., Mask.integrable_excess (C := s*b.b) ?_ ?_⟩
  · simpa [b.mask_profile] using mul_pos hs b.pos
  intro q; rw [b.mask_profile]; exact mul_le_mul_of_nonneg_left (tent_le ..) hs.le

/-- The four clauses. -/
def rise (s c : ℝ) : Pair Plane := (s • Base.plane e.val, -s*b.a+c)
def fall (s c : ℝ) : Pair Plane := (-s • Base.plane e.val, s*b.b+c)
def M (k s c : ℝ) : Mask Plane (Option Bool) :=
  ⟨.single (rise b e k c), fun
    | none => .single (fall b e k c)
    | some false => .single (rise b e s c)
    | some true => .single (fall b e s c)⟩

variable {k s c : ℝ}

lemma proper (hs : 0 ≤ s) (hk : s < k) : (M b e k s c).Proper := by
  constructor
  · rintro (_|(_|_)) <;> exact Clause.proper_single _
  · intro i a ha
    simp [M] at ha
    subst a
    left
    rcases i with (_|(_|_)) <;>
      simp [M,rise,fall] <;> nlinarith [b.pos,b.pos_b]

lemma pair (hs : 0 ≤ s) (q : Plane) :
    min ((rise b e s c).eval q) ((fall b e s c).eval q) =
      s * b.tent (horizontal e q) + c := by
  simp only [rise, fall, Pair.eval, real_inner_smul_left, Band.tent,
    horizontal_apply, mul_min_of_nonneg _ _ hs]
  rw [← min_add_add_right]
  congr 1 <;> ring

lemma profile (hs : 0 ≤ s) (hk : s < k) (q : Plane) :
    (M b e k s c).profile q =
      min (k * b.tent (horizontal e q) + c) (s * b.tent (horizontal e q) + c) := by
  rw [← pair b e (hs.trans hk.le), ← pair b e hs]
  apply eq_of_forall_le_iff
  intro a; simp [Mask.le_profile, M, and_assoc, Option.forall]

lemma nice (hs : 0 ≤ s) (hk : s < k) (hc : c < k*b.a) : Nice (M b e k s c) := by
  refine ⟨proper b e hs hk, Mask.integrable_excess (C := s*b.b+c) ?_ ?_⟩
  · rw [profile b e hs hk, horizontal_apply, inner_zero_right, b.tent_zero]
    exact (min_le_left ..).trans_lt (by linarith)
  intro q
  rw [profile b e hs hk]
  exact (min_le_right ..).trans (by gcongr; exact tent_le ..)

variable {t r d z : ℝ}

def Mix (t : ℝ) (a b c : Clause Plane) : Prop :=
  Clause.Interp t a b c ∧ ∀ q, c.profile q = (1-t) * a.profile q + t * b.profile q

lemma single (ht : t ∈ Set.Icc (0:ℝ) 1) {a b c : Pair Plane}
    (fst : c.1 = (1-t) • a.1 + t • b.1)
    (snd : c.2 = (1-t) * a.2 + t * b.2) :
    Mix t (.single a) (.single b) (.single c) := by
  refine ⟨⟨⟨.affine ht fst,snd⟩,.nil⟩, ?_⟩
  intro q; simp [Pair.eval, fst, snd, inner_add_left, real_inner_smul_left]; ring

lemma sides (ht : t ∈ Set.Icc (0:ℝ) 1) {u v : ℝ} (hs : s=(1-t)*u+t*v)
    (hc : c=(1-t)*d-t*z) :
    Mix t (.single (rise b e u d)) (.single (rise b e v (-z))) (.single (rise b e s c)) ∧
    Mix t (.single (fall b e u d)) (.single (fall b e v (-z))) (.single (fall b e s c)) := by
  subst s c
  refine ⟨single ht ?_ ?_,single ht ?_ ?_⟩
  · dsimp [rise]; module
  · dsimp [rise]; ring
  · dsimp [fall]; module
  · dsimp [fall]; ring

lemma profile_piece (hs : 0 ≤ s) (hk : s < k) (q : Plane) :
    (M b e k s c).profile q =
      (if 0 ≤ b.tent (horizontal e q) then s else k) * b.tent (horizontal e q) + c := by
  rw [profile b e hs hk]
  split
  · exact min_eq_right (by gcongr)
  · exact min_eq_left (by nlinarith)

omit [IsUltrametricDist K] [CompleteSpace K] [Finite L] [Nonempty L] in
lemma interp (ht : t ∈ Set.Icc (0:ℝ) 1) (hc : c=(1-t)*d-t*z)
    (hr : 0 ≤ r) (hk : r < k) :
    l.Interp t (l.mask 0 P (M b e k 0 d) x) (l.mask 0 P (M b e k r (-z)) x)
      (l.mask 0 P (M b e k (t*r) c) x) := by
  have hk₀ := hr.trans_lt hk
  have hs := mul_nonneg ht.1 hr
  have hk' := (mul_le_of_le_one_left hr ht.2).trans_lt hk
  have cl i : Mix t ((M b e k 0 d).clause i) ((M b e k r (-z)).clause i)
      ((M b e k (t*r) c).clause i) := by
    have a := sides b e ht (show k=(1-t)*k+t*k by ring) hc
    have m := sides b e ht (show t*r=(1-t)*0+t*r by ring) hc
    rcases i with (_|(_|(_|_)))
    · exact a.1
    · exact a.2
    · exact m.1
    · exact m.2
  refine Zoom.Interp.mask _ _ _ _ (proper b e le_rfl hk₀)
    (proper b e hr hk) (proper b e hs hk')
    ⟨(cl none).1, fun i => (cl (some i)).1⟩ (fun i => (cl i).2) ?_
  intro q
  rw [profile_piece b e hs hk', profile_piece b e le_rfl hk₀, profile_piece b e hr hk, hc]
  split <;> ring

lemma compare
    (good : l.Good F) (held : l.Holds F (locs 0) x) (deep : ∀ i, Deep 0 (x i))
    {ε : ℝ} (hε : 0 < ε)
    (depth : ∀ q, -ε < b.tent (horizontal e q) →
      (l.alg F 0).DeepAt P q d (l.eval F 0 x))
    {t r : ℝ≥0} (ht : 0 < (t:ℝ)) (ht' : (t:ℝ) < 1) (hr : 0 < (r:ℝ))
    (hz : 0 < z) (eq : (t:ℝ)*z = (1-(t:ℝ))*d)
    (ok : -z/(r:ℝ) ∈ b.interval) :
    l.inc F (l.mask 0 P (b.mask (t*r) e) x) ≤
      t * l.inc F (l.mask 0 P ((b.grow (-z/(r:ℝ))).mask r e) x) := by
  obtain ⟨k,hk⟩ := exists_gt (max (r:ℝ) (max (d / b.a) (d / ε)))
  obtain ⟨kr,kd,ke⟩ : (r:ℝ) < k ∧ d / b.a < k ∧ d / ε < k := by simpa using hk
  replace kd := (div_lt_iff₀ b.pos).mp kd
  replace ke := (div_lt_iff₀ hε).mp ke
  have kp := hr.trans kr
  have hs := mul_pos ht hr
  have ks := (mul_le_of_le_one_left hr.le ht'.le).trans_lt kr
  have a := nice b e le_rfl kp kd
  have w := mul_pos kp b.pos
  have m := nice b e hs.le ks w
  have n := nice b e hr.le kr ((neg_neg_of_pos hz).trans w)
  have free : l.Range F (l.mask 0 P (M b e k 0 d) x) 0 0 := by
    refine good.mask_free held deep a.prop a.int (.of_forall fun q => ?_)
    rw [profile b e le_rfl kp, zero_mul, zero_add]
    by_cases h : -ε < b.tent (horizontal e q)
    · exact (depth q h).mono (min_le_right ..)
    refine .of_deep (((l.eval _ _).deep deep).mono (min_le_of_left_le ?_))
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_gt h) kp.le, ke]
  have i := Lens.inc_interp ⟨ht.le,ht'.le⟩
    (interp b e ⟨ht.le,ht'.le⟩ (sub_eq_zero.mpr eq.symm).symm hr.le kr) free.good
    (good.mask held deep n.prop n.int P).good (good.mask held deep m.prop m.int P).good
  rw [free.eq, mul_zero, zero_add] at i
  refine (mono good held deep (nice_mask _ _ (s := t*r) hs) m ?_).trans (i.trans
    (mul_le_mul_of_nonneg_left (mono good held deep n (nice_mask _ _ hr) ?_) ht.le))
  · intro q
    rw [b.mask_profile, NNReal.coe_mul, profile_piece b e hs.le ks, add_zero]
    intro h
    rw [_root_.ite_eq_left (pos_of_mul_pos_right h hs.le).le]
  · intro q _
    rw [profile b e hr.le kr, Band.mask_profile, b.tent_grow ok,
      mul_add, mul_div_cancel₀ _ hr.ne']
    exact min_le_right ..

end Shave
end BSD.H

/-! # Installation laws -/


namespace BSD.H

open Filter
open scoped Topology NNReal

namespace Band
@[expose] public section

/-- Strict nesting. -/
def Inside (b B : Band) : Prop := B.a < b.a ∧ b.b < B.b

variable {b B C : Band}

lemma Inside.trans (h : b.Inside B) (g : B.Inside C) : b.Inside C :=
  ⟨g.1.trans h.1,h.2.trans g.2⟩

lemma Inside.subset (h : b.Inside B) : b.range ⊆ B.range :=
  fun _ m => ⟨h.1.trans m.1,m.2.trans h.2⟩

lemma Inside.cell_le (h : b.Inside B) (e : Axis) : b.cell e ≤ B.cell e :=
  fun _ m => Band.mem_cell.mpr (h.subset (Band.mem_cell.mp m))

lemma Inside.between (h : b.Inside B) : ∃ c, b.Inside c ∧ c.Inside B := by
  obtain ⟨a,l,r⟩ := exists_between h.1
  obtain ⟨d,x,y⟩ := exists_between h.2
  exact ⟨⟨a,d,B.pos.trans l,r.trans (b.lt.trans x)⟩, ⟨r,x⟩, ⟨l,y⟩⟩

lemma exists_mem_inside {r : ℝ} (h : r ∈ b.range) :
    ∃ c : Band, r ∈ c.range ∧ c.Inside b := by
  obtain ⟨a,l,x⟩ := exists_between h.1
  obtain ⟨d,y,u⟩ := exists_between h.2
  exact ⟨⟨a,d,b.pos.trans l,x.trans y⟩, ⟨x,y⟩, ⟨l,u⟩⟩

lemma inside_iff : b.Inside B ↔ Set.Icc b.a b.b ⊆ B.range :=
  ⟨fun h _ m => ⟨h.1.trans_le m.1,m.2.trans_lt h.2⟩,
    fun h => ⟨(h ⟨le_rfl,b.lt.le⟩).1,(h ⟨b.lt.le,le_rfl⟩).2⟩⟩

end

variable {b B : Band}

lemma Inside.tent_pos (h : b.Inside B) :
    ∃ ε > 0, ∀ r ∈ b.range, ε ≤ B.tent r := by
  refine ⟨min (b.a-B.a) (B.b-b.b),
    lt_min (sub_pos.mpr h.1) (sub_pos.mpr h.2),
    fun r m => min_le_min (by linarith [m.1]) (by linarith [m.2])⟩

lemma Inside.tent_subset (h : b.Inside B) :
    ∃ ε > 0, ∀ r, -ε < b.tent r → r ∈ B.range := by
  refine ⟨min (b.a-B.a) (B.b-b.b),
    lt_min (sub_pos.mpr h.1) (sub_pos.mpr h.2),
    fun r hr => ?_⟩
  obtain ⟨x,y⟩ := lt_min_iff.mp hr
  exact ⟨by linarith [min_le_left (b.a-B.a) (B.b-b.b)],
    by linarith [min_le_right (b.a-B.a) (B.b-b.b)]⟩

end Band

variable {F : Type} [Field F] [NumberField F] [Places F]
  {A B : Type}

lemma Sensor.reel_here (s : Sensor F B) (P : Page) (v : FPlace F)
    (f : A → B) (r : ℝ≥0) :
    Config.reel {s.here f r} v =
      Reel.record 0 f * ∏ i, DeskZoom.mask 0 P ((s.band i).mask r s.axis)
        (fun a => CPlus.embed v (s.z i (f a))) := by
  funext i
  rw [Config.reel_apply, Config.loc, Config.factor_singleton]
  simpa [here, Obs.factor, Scheme.factor] using s.mapCoeff_factor (CPlus.embed v) f r i.2 P

namespace Stock

variable (X : Stock F A) (f : A → B) (s : Sensor F B)
  (v : FPlace F) (P : Page)

lemma reel_here (r : ℝ≥0) :
    X.reel v * Reel.pull X.sym (Config.reel {s.here f r} v) =ᶠ[DeskZoom.ul]
      X.reel v * ∏ i, DeskZoom.mask 0 P ((s.band i).mask r s.axis)
        (fun a => CPlus.embed v (s.z i (f (X.sym a)))) := by
  rw [s.reel_here P, map_mul, ← mul_assoc, map_prod]
  simp only [Zoom.pull_mask, Reel.pull_record]
  exact ((X.held v).comp f).mul_record.mul (EventuallyEq.refl _ _)

/-- Vanishing on every strictly interior band. -/
public lemma install_zero (i : s.I) {b : Band} (inh : b.Inside (s.band i)) :
    ((X.install f s).alg v).pr.proj P (b.cell s.axis)
      ((X.install f s).mic v (fun a => CPlus.embed v (s.z i (f a)))) = 0 := by
  apply (continues_promote ..).zero (b.axBound s.axis)
  apply Deep.eq_zero
  intro d
  refine X.pass_adjoin _ (ClosedTest.hear
    (.proj P (b.cell s.axis) (.atom (fun a => CPlus.embed v (s.z i (f a))))) d) ?_
  obtain ⟨ε,e,lower⟩ := inh.tent_pos
  have hi : Tendsto (fun r : ℝ≥0 => (r:ℝ)*ε) Scales.high atTop :=
    (NNReal.tendsto_coe_atTop.mpr (tendsto_id.mono_left Scales.high_le)).atTop_mul_const e
  filter_upwards [hi.eventually (eventually_ge_atTop d)] with r hr
  rw [s.here_dilate]
  refine (X.live_add v _).force_mask (c := 0) (P := P) (U := b.cell s.axis)
    (((X.held v).comp (fun a => CPlus.embed v (s.z i (f a)))).mul _)
    ((s.band i).mask_proper r s.axis) ?_ ?_
  · filter_upwards [X.reel_here f s v P r] with j hj
    rw [hj, Pi.mul_apply, Finset.prod_apply]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  · intro q m
    rw [Band.mask_profile]
    exact hr.trans (mul_le_mul_of_nonneg_left (lower _ (Band.mem_cell.mp m)) r.coe_nonneg)

/-- Fee by masks when there is a single band. -/
lemma fee [Subsingleton s.I] (i : s.I) (r : ℝ≥0) :
    X.through (some (.full v)) {s.here f r} =
      (Submean.full v).lens.inc (X.reel v)
        (DeskZoom.mask 0 P ((s.band i).mask r s.axis)
          (fun a => CPlus.embed v (s.z i (f (X.sym a))))) := by
  rw [← (X.range _ _).eq, Lens.inc, Lens.inc]
  apply congrArg (· - _)
  apply Lens.press_congr
  have eq := X.reel_here f s v P r
  rw [Fintype.prod_subsingleton _ i] at eq
  exact eq

/-- Height recovery from a deep reading on a slightly wider band. -/
public lemma probe_gain [Subsingleton s.I] (i : s.I)
    {d : ℝ} (hd : 0 ≤ d)
    {b : Band} (inh : (s.band i).Inside b)
    (depth : Deep d ((X.alg v).pr.proj P (b.cell s.axis)
      (X.mic v (fun a => CPlus.embed v (s.z i (f a)))))) :
    d * s.actMinus (X.installTariff f s) i ≤ X.installGain f s v := by
  apply X.le_installGain_of_compare_all f s v i hd
  intro δ hδ hδ' z hz eq
  have tend : Tendsto (fun r : ℝ≥0 => -z/(r:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  filter_upwards [eventually_gt_atTop 0, tend.eventually (s.band i).interval_mem]
    with r hr ok
  have : Subsingleton (s.grow i (-z/(r:ℝ))).I := ‹Subsingleton s.I›
  rw [X.fee f s v P i, X.fee f (s.grow i (-z/(r:ℝ))) v P i]
  simp only [Sensor.grow, Function.update_self]
  obtain ⟨ε,e,sub⟩ := inh.tent_subset
  refine Shave.compare (s.band i) s.axis (P := P) (X.good (.full v))
    ((X.held v).comp (fun a => CPlus.embed v (s.z i (f a)))) ?_ e ?_
    hδ hδ' (NNReal.coe_pos.mpr hr) hz eq ok
  · intro l
    rw [Deep, neg_zero, Real.exp_zero, CPlus.norm_embed]
    exact s.integral _ _ v
  · intro q hq
    exact .of (Band.mem_cell.mpr (sub _ hq)) depth

end Stock
end BSD.H

end OAI.NumberTheory.BirchSwinnertonDyer
