module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.ChirpPair.KCloudMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hull.KSep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# Waveform algebra

This is the proof of the waveform closure theorem `CloudTheory` of
`K.Cloud`, used for the slotting argument of bchirp. One should have the
paired algebra (`K.Pair`) for movements along a ruling; nothing from
the proof of that algebra is needed here.

* Read slope locations (`slot_local`, `slot_grid`) and check liftability.
* Pass to the hull. We have the right regularity just from looking at
  each atom, so differentiation is normal.
* Real ruling movements only act on the paired part of the slot. We
  can even integrate on a half-line by dyadic decomposition
  (`wave_stream`).
* For averaging and convolution in the **mask** coordinate, debt zero
  makes sense: at trivial micro frequency the pair profile can handle
  a dummy move or averaging out, while at nontrivial micro frequency
  we can use nonstationary phase or Taylor depending on the scale.
  See `wave_mean`, `pan_fine`.
* `pan_coarse` is a general Fourier argument using means. Dyadic
  decomposition handles also the primitive kernel on the circle.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.ChirpPair

set_option autoImplicit false

-- For build speed on variable Cartesian shapes.

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

noncomputable section

section
open ZoomCalc Hull

variable [Zoom] {σ β X R : Type}

/-! ## Reading slope coordinates -/

namespace Cloud

variable {Y : Profile β X} {I : Interval} {k : Key β X}

-- For internal theorems, allow the full context of contract dependencies.

set_option linter.unusedSectionVars false

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [HullTheory] [SepTheory]
variable [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]

theorem slot_grid (hI : I.Valid) (h : Inside Y) (i z t) :
    slot I k Y i (z,t) = ∫ᶻ n, raw I k Y i (z,t+n) ∂gridZ := by
  rw [gridZ_eq_single (cartInt_k.mpr (IntK.floor t).neg), ← sub_eq_add_neg]
  · rfl
  · intro n hn hne
    exact not_ne_iff.mp fun e => hne (by
      rw [raw_unique hI h (cartInt_k.mp hn).neg (by rwa [sub_neg_eq_add]), neg_neg])

theorem good_raw (hk : ∀ i, Lifts (k.offset i)) (hy : Good Y) :
    Good (raw I k Y) := by
  intro i
  have l : Lifts (fun p : TwoPt X => (p.2 - I.center)/I.step) := by
    simp only [div_eq_mul_inv]
    exact .mul (.sub (.snd .id) (.const _)) (.const _)
  unfold raw Key.wave
  dsimp only
  exact .mul (.wave (.add (.post (.fst (.fst .id)) (hk i)) (.mul (.const _) l)))
    (.post (.pair (.fst .id) l) (hy i))

theorem good_slot (hI : I.Valid) (hk : ∀ i, Lifts (k.offset i)) (hy : Good Y) (h : Inside Y) :
    Good (slot I k Y) := by
  rw [show slot I k Y = fun i p => ∫ᶻ n, raw I k Y i (p.1,p.2+n) ∂gridZ from
    funext fun i => funext fun p => slot_grid hI h i p.1 p.2]
  refine stable_good.lattice
    (fun i => by
      unfold Function.uncurry
      exact .post (.pair (.fst (.fst .id)) (.add (.snd (.fst .id)) (.snd .id)))
        (good_raw hk hy i)) ?_
    (fun _ _ i => .post (.pair (.fst .id) (.add (.snd .id) (.const _))) (good_raw hk hy i))
  intro i r
  refine ⟨min r 0, fun p hp n _ hn => ?_⟩
  have e := raw_inner hI h hn
  have l := Price.one.of_le e.1.le e.2.le
  simpa only [add_sub_cancel_left] using
    (l.mono (min_le_right r _)).sub (hp.snd.mono (min_le_left _ _))

namespace Setup

variable {c : Cloud σ β X} {W : ℝ} (s : c.Setup W)
variable {a b : MI σ} {j j' μ : ℤ} {f f' : Profile β X}

include s

theorem of_atom (ha : a ∈ c.q.D) (hf : c.Atom a j f) : c.Wave a j f := by
  refine mem hf ?_
  cases hf with
  | low hu _ hr =>
    exact fun i => .mul (.post (.snd .id) hu.lifts) (.post (.fst .id) ((s.stable ha).good hr i))
  | slot hi hk hy h =>
    exact good_slot (s.valid hi) (s.offset hi hk) ((s.pair.closed.stable ha).good hy) h

omit s in
theorem wave_periodic (hf : c.Wave a j f) : periodic f := by
  intro i z t n hn
  refine (Hull.elim hf (stable_eqAt i (z,t+n) i (z,t)) (fun g hg h => ⟨h, ?_⟩)).2
  cases hg with
  | low _ hp _ => simp only [Cloud.low, hp t n hn]
  | @slot I => simp only [Cloud.slot, I.periodic_read t n hn]

/-! ## Regularity -/

theorem hol (i z) {w} (ha : a ∈ c.q.D) (hf : c.Wave a j f) (hw : c.q.U ≤ w)
    (hp : ∀ μ g, c.q.Paired a μ g → ∀ v, Price 0 v → Hol (g i) (disc w (z,v)))
    (hk : ∀ I ∈ c.lanes, ∀ k ∈ c.keys I, Hol (k.wave i) (disc w (z.1, 0)))
    (t) : Hol (f i) (disc w (z,t)) := by
  intro p ep dp
  have e (r) hr := mem_disc.mp (dp (x := r) hr)
  refine s.arc' i ha hf hw ep.fst ?_ ?_ ep.snd (fun r hr => ?_)
  · intro μ g hy v hv pv dv
    exact (hp _ _ hy _ pv).arc (ep.fst.pair hv) fun r hr => by
      rw [disc_prod]; exact ⟨(e r hr).fst, dv r hr⟩
  · intro I hi k he v hv dv
    exact (hk _ hi _ he).arc (ep.fst.fst.pair hv) fun r hr => by
      rw [disc_prod]
      exact ⟨(e r hr).fst.fst, mem_disc.mpr (by rw [sub_zero]; exact dv r hr)⟩
  · exact (e r hr).snd.sub_trans (e 0 zero_mem_delta).snd.sub_symm

theorem wave_common (i : β) (p : ℝ) : ∃ w, ∀ ⦃a j f⦄, a ∈ c.q.D → c.Wave a j f →
    ∀ z, Price p z → Hol (f i) (disc w z) := by
  obtain ⟨w,u⟩ := s.common i p
  obtain ⟨w',u'⟩ := s.pair.common i (min p 0)
  exact ⟨max c.q.U (max w w'), fun _ _ _ ha hf z hz =>
    s.hol _ _ ha hf (le_max_left ..) (fun _ _ hy v hv =>
      (u' ha hy (z.1,v) ⟨hz.fst.mono (min_le_left ..), hv.mono (min_le_right ..)⟩).mono
        (disc_anti (le_max_of_le_right (le_max_right ..))))
      (fun _ hi _ hk => (u hi hk _ hz.fst.fst).2.2.mono
        (disc_anti (le_max_of_le_right (le_max_left ..)))) _⟩

/-! ## Products -/

variable {χ : K → KC} {g : FieldOn β (OnePt X)}

omit s in
theorem replace_profile {T : Type} {P : (β → T → KC) → Prop} {f g} (h : P f)
    (e : ∀ i p, g i p = f i p) : P g :=
  (funext fun i => funext (e i)) ▸ h

theorem atW (ha : a ∈ c.q.D) (hg : c.q.Ret a g) : c.Wave a 0 (Request.atW g) := by
  have h := s.of_atom ha (.low (.const 1) (fun _ _ _ => rfl) hg)
  unfold low at h
  simp only [one_mul] at h
  exact h

theorem pair_coeff (ha : a ∈ c.q.D) (hg : c.q.Ret 0 g) (hy : c.q.Paired a μ Y) :
    c.q.Paired a μ (Request.atW g * Y) := by
  simpa only [zero_add] using s.pair.closed.mul (by rwa [zero_add])
    (s.pair.closed.atW s.down.zero hg) hy

theorem low_slot (hab : a + b ∈ c.q.D) (hu : UniformZ c.q.U χ) (hp : PeriodicZ χ)
    (hg : c.q.Ret a g) (hi : I ∈ c.lanes) (hk : k ∈ c.keys I) (hy : c.q.Paired b μ Y)
    (h : Inside Y) :
    c.Wave (a+b) (k.weight - μ) (low χ g * slot I k Y) := by
  have ha : a ∈ c.q.D := s.down.mem hab fun _ => Nat.le_add_right ..
  have vi := s.valid hi
  have ht : UniformZ c.q.U (fun v => χ (I.time v)) := by
    apply hu.comp (.add' (.const _) (.mul' (.const _) .id))
    intro v v' hv
    change High c.q.U (I.center + I.step*v' - (I.center + I.step*v))
    rw [add_sub_add_left_eq_sub, ← mul_sub]
    simpa only [zero_add] using vi.step.price.mul_high (mem_disc.mp hv)
  have ha' := s.pair.closed.mul (by rwa [zero_add]) (s.pair.closed.shape ht)
    (s.pair.closed.atW ha hg)
  rw [zero_add, zero_add] at ha'
  have hy' := s.pair.closed.mul hab ha' hy
  rw [zero_add] at hy'
  refine replace_profile (s.of_atom hab (.slot hi hk hy' (h.mul _))) ?_
  intro i p
  simp only [Pi.mul_apply, low, slot, Request.atW, vi.time_read]
  rw [sub_eq_add_neg, hp _ _ (cartInt_k.mpr (IntK.floor _).neg), mul_left_comm]

theorem wave_mul (hab : a + b ∈ c.q.D) (hf : c.Wave a j f) (hf' : c.Wave b j' f') :
    c.Wave (a+b) (j+j') (f * f') := by
  refine Hull.mul hf hf' fun _ _ l r _ _ => ?_
  cases l with
  | low hu hp hg =>
    rw [zero_add]
    cases r with
    | slot hi hk hy h => exact s.low_slot hab hu hp hg hi hk hy h
    | low hu' hp' hg' =>
      refine replace_profile (s.of_atom hab (.low (hu.mul' hu') ?_ (s.mul hab hg hg'))) ?_
      · intro t n hn
        simp only [hp t n hn, hp' t n hn]
      · intro i p
        exact mul_mul_mul_comm ..
  | @slot I k μ Y hi hk hy h =>
    cases r with
    | low hu hp hg =>
      rw [add_comm a, add_zero, mul_comm]
      exact s.low_slot (by rwa [add_comm]) hu hp hg hi hk hy h
    | @slot J l ν Z hj hl hz h' =>
      by_cases e : I = J
      · subst J
        rw [show k.weight - μ + (l.weight - ν) = (k+l).weight - (μ+ν)
            from sub_add_sub_comm ..]
        refine replace_profile (s.of_atom hab (.slot hi (s.key_add hi hk hl)
          (s.pair.closed.mul hab hy hz) (h'.mul _))) ?_
        intro i p
        simp only [Pi.mul_apply, slot, Key.wave]
        rw [mul_mul_mul_comm, ← KC.wave_add, add_add_add_comm, ← add_mul]
        rfl
      · refine replace_profile Hull.zero fun i p => not_ne_iff.mp fun hn => ?_
        exact e (s.disjoint hi hj (slot_region (s.valid hi) h (left_ne_zero_of_mul hn))
          (slot_region (s.valid hj) h' (right_ne_zero_of_mul hn)))

theorem wave_coeff (ha : a ∈ c.q.D) (hg : c.q.Ret 0 g) (hf : c.Wave a j f) :
    c.Wave a j (Request.atW g * f) := by
  simpa only [zero_add] using s.wave_mul (by rwa [zero_add]) (s.atW s.down.zero hg) hf

/-! ## Differentiation -/

theorem pair_holAt (ha : a ∈ c.q.D) (hy : c.q.Paired a μ Y) (i p) : HolAt (Y i) p :=
  let ⟨_,hp⟩ := exists_price p
  let ⟨_,hu⟩ := s.pair.common i _
  ⟨_,hu ha hy p hp⟩

theorem ret_holAt (ha : a ∈ c.q.D) (hg : c.q.Ret a g) (i z) : HolAt (g i) z := by
  obtain ⟨w,u⟩ := s.pair_holAt ha (s.pair.closed.atW ha hg) i (z,0)
  refine ⟨w, ?_⟩
  have e := u.comp (U:=disc w z) (.pair .id (.const 0)) fun _ hx => by
    rw [disc_prod]
    exact ⟨hx,mem_disc_self⟩
  exact e

omit s in
theorem low_uniform_dif {w : ℝ} (hu : UniformZ w χ) (d : K) :
    UniformZ w (fun t => difZ χ t d) where
  lifts := by
    have h := (stable_uniform (X:=K) (β:=Unit) w).normalOn_difZ d (fun _ h => h)
    exact h.good (f:=fun _ => χ) (fun _ => hu) ()
  hol x := (hu.hol x).hol_difZ_const (.disc ..) _

variable {u : TwoPt X}

theorem low_dif (ha : a ∈ c.q.D) (hu : UniformZ c.q.U χ) (hp : PeriodicZ χ)
    (hg : c.q.Ret a g) (hd : u.1.1 ∈ c.q.dirs) :
    c.Wave a 0 (fun i p => difZ (low χ g i) p u) := by
  have dper : PeriodicZ (fun t => difZ χ t u.2) := by
    intro t n hn
    apply HasDifZ.difZ
    refine ((hu.holAt t).hasDifZ u.2).congr_line (Filter.Eventually.of_forall fun _ => ?_)
    rw [add_right_comm t n, hp _ _ hn]
  refine replace_profile (Hull.add (s.of_atom ha (.low (low_uniform_dif hu _) dper hg))
    (s.of_atom ha (.low hu hp (s.dif ha hg hd)))) ?_
  intro i p
  have e := HasDifZ.id (x:=p) (v:=u)
  exact ((e.snd.comp (hu.holAt _)).mul (e.fst.comp (s.ret_holAt ha hg i _))).difZ

omit s in
theorem inside_dif (h : Inside Y) : Inside (fun i p => difZ (Y i) p u) := by
  refine h.of_near fun i p hn => ?_
  have hne : ∃ q ∈ disc 0 p, Y i q ≠ 0 := by
    by_contra! e
    refine hn ((HasDifZ.const 0).congr ?_).difZ
    filter_upwards [disc_mem_nhdsZ 0] with q hq
    exact (e q hq).symm
  obtain ⟨q,hq,hy⟩ := hne
  have he := (mem_disc.mp hq).sub_symm
  exact ⟨q,hy,he.fst.snd,he.snd⟩

def speed (k : Key β X) (v : TwoPt X) : FieldOn β (OnePt X) :=
  fun i z => KC.I * (2 * (K.pi : KC)) *
    (KC.ofK (difZ (k.offset i) z.1 v.1.1) + (k.freq * v.2 : K))

theorem ret_speed (hi : I ∈ c.lanes) (hk : k ∈ c.keys I) (hd : u.1.1 ∈ c.q.dirs) :
    c.q.Ret 0 (speed k u) :=
  s.coeffs.smul (KC.I * (2 * (K.pi : KC)))
    (s.coeffs.add (s.dif_offset hi hk hd) (s.coeffs.const (k.freq*u.2 : K)))

theorem carrier_dif (hi : I ∈ c.lanes) (hk : k ∈ c.keys I) (i p) (v : TwoPt X) :
    HasDifZ (fun q => k.wave i (q.1.1,q.2)) p v
      (speed k v i p.1 * k.wave i (p.1.1,p.2)) := by
  have lx : HolAt (k.offset i) p.1.1 :=
    let ⟨_,hp⟩ := exists_price p.1.1
    let ⟨_,hw⟩ := s.common i _
    ⟨_,(hw hi hk _ hp).2.1⟩
  have e := HasDifZ.id (x:=p) (v:=v)
  refine (ElemTheory.dif_wave ((e.fst.fst.comp lx).add
    ((HasDifZ.const _).mul e.snd))).congr_value ?_
  rw [zero_mul, zero_add, KC.ofK_add, mul_assoc, mul_assoc,
    ← mul_assoc KC.I, mul_comm]
  rfl

theorem slot_dif (ha : a ∈ c.q.D) (hi : I ∈ c.lanes) (hk : k ∈ c.keys I)
    (hy : c.q.Paired a μ Y) (h : Inside Y) (hd : u.1.1 ∈ c.q.dirs) :
    c.Wave a (k.weight - μ) (fun i p => difZ (slot I k Y i) p u) := by
  let v : TwoPt X := (u.1, u.2 / I.step)
  have dY := s.pair.closed.dif (h:=v) ha hy hd
  refine replace_profile (Hull.add (s.wave_coeff ha (s.ret_speed hi hk (u:=v) hd)
      (s.of_atom ha (.slot hi hk hy h)))
    (s.of_atom ha (.slot hi hk dY (inside_dif h)))) ?_
  intro i p
  let q : TwoPt X := (p.1,I.read p.2)
  have e := (s.carrier_dif hi hk i q v).mul ((s.pair_holAt ha hy i q).hasDifZ v)
  rw [mul_assoc] at e
  apply HasDifZ.difZ
  refine e.congr_line ?_
  obtain ⟨r,hr⟩ := exists_price u.2
  filter_upwards [eventually_high_nhdsZ (-r)] with t ht
  rw [sub_zero] at ht
  have hh : High 0 (p.2 + t * u.2 - p.2) := by
    rw [add_sub_cancel_left]
    simpa only [neg_add_cancel] using ht.mul_price hr
  refine Eq.trans ?_ (slot_local (s.valid hi) h i _ hh).symm
  rw [add_sub_cancel_left, mul_div_assoc]
  rfl

theorem wave_dif (ha : a ∈ c.q.D) (hf : c.Wave a j f) (hd : u.1.1 ∈ c.q.dirs) :
    c.Wave a j (fun i p => difZ (f i) p u) := by
  refine Hull.mapOn hf (normalOn_difZ u (fun _ => Hull.good) ?_) ?_
  · intro i p
    obtain ⟨w,e⟩ := s.wave_common i p
    exact ⟨w, fun _ => e ha⟩
  · intro _ h _
    cases h with
    | low hu hp hg => exact s.low_dif ha hu hp hg hd
    | slot hi hk hy h => exact s.slot_dif ha hi hk hy h hd

/-! ## Some integral tools -/

omit s

theorem mul_int (a : KC) (μ : MeasureZ K) (F : K → KC) :
    a * integralZ μ F = ∫ᶻ t, a * F t ∂μ :=
  map_integralZ μ F (LinearMap.mul K KC a)

theorem int_pull (a b : KC) (μ : MeasureZ K) (k m F : K → KC) :
    a * (∫ᶻ t, k t * (m t * (b * F t)) ∂μ) =
      b * (a * ∫ᶻ t, k t * (m t * F t) ∂μ) := by
  rw [mul_left_comm b a, mul_int b]
  refine congrArg (a * ·) (integralZ_congr' fun _ _ => ?_)
  rw [mul_left_comm _ b, mul_left_comm _ b]

theorem int_mul (μ : MeasureZ K) (F : K → KC) (a : KC) :
    integralZ μ F * a = ∫ᶻ t, F t * a ∂μ := by
  rw [mul_comm, mul_int]
  exact integralZ_congr' fun _ _ => mul_comm ..

theorem int_ne {F : K → KC} (h : integralZ volumeZ F ≠ 0) : ∃ t, F t ≠ 0 :=
  not_forall.mp fun e => h ((integralZ_congr' fun _ _ => e _).trans (integralZ_zero _))

theorem vol_window {F : K → KC} {r : K} (hl : Lifts F) (hr : 0 ≤ r)
    (h : ∀ t, F t ≠ 0 → |t| ≤ r) :
    integralZ volumeZ F = integralZ (boxZ (-r) r) F :=
  volumeZ_eq_boxZ hl (fun _ => neg_le_self hr) (fun _ ht _ =>
    Set.Icc_subset_uIcc (abs_le.mp (h _ ht)))

theorem vol_scale {F : K → KC} {d : K} (hd : d ≠ 0) (h : IntegrableZ F volumeZ) :
    integralZ volumeZ F = (|d| : K) * ∫ᶻ t, F (d*t) := by
  have e : Nat.card (Cart.Index K) = 1 := Nat.card_unique (α:=Unit)
  simpa only [e, pow_one, KC.smul_def, smul_eq_mul] using (volumeZ_scale h hd).symm

theorem vol_affine {F : K → KC} {d : K} (x : K) (hd : d ≠ 0) (h : IntegrableZ F volumeZ) :
    integralZ volumeZ F = (|d| : K) * ∫ᶻ t, F (x + d*t) := by
  have e := volumeZ_translate x h
  simp only [add_comm _ x] at e
  refine e.symm.trans (vol_scale hd ?_)
  obtain ⟨hl,r,u⟩ := integrableZ_volumeZ.mp h
  obtain ⟨p,hp⟩ := exists_price x
  refine integrableZ_volumeZ.mpr
    ⟨.post (.add (.const _) .id) hl, min r p, fun y hy => ?_⟩
  simpa only [add_sub_cancel_left] using ((u (x+y) hy).mono (min_le_left r p)).sub
    (hp.mono (min_le_right ..))

theorem normal_bound {k : β → X → K → KC} {u : β → X → K → X}
    (hk : ∀ i, Lifts (fun p : X × K => k i p.1 p.2))
    (hu : ∀ i, Lifts (fun p : X × K => u i p.1 p.2))
    (hb : ∀ i p, ∃ r, 0 ≤ r ∧ ∀ x, Price p x → ∀ t, k i x t ≠ 0 → |t| ≤ r) :
    IsNormal (fun f i x => ∫ᶻ t, k i x t * f i (u i x t)) := by
  refine normalOn_local fun i p => ?_
  obtain ⟨r,hr,h⟩ := hb i p
  refine ⟨_, normal_kernel (boxZ (-r) r) id (k:=k) (u:=u)
      (fun i => (hk i).mono (Set.subset_univ _))
      (fun i => (hu i).mono (Set.subset_univ _)),
    fun f hf x hx => vol_window ?_ hr fun t hn => h x hx t (left_ne_zero_of_mul hn)⟩
  have l : Lifts (fun t : K => (x,t)) := .pair (.const _) .id
  have lk := l.post (hk i)
  have lu := l.post (hu i)
  exact lk.mul (lu.post (hf i))

/-! ## Real movements -/

variable {r : Side} {ψ : K × K → KC} {d D : K} {m y : FieldOn β (OnePt X)}

theorem pull_good (h : Good y) : Good (Request.atW y) := by
  unfold Request.atW
  exact fun i => .post (.fst .id) (h i)

include s

theorem normal_edge (hψ : Disk c.q.U ψ) (hd : 0 < d) :
    IsNormal (Request.edgeW c.q.g ψ d) := by
  unfold Request.edgeW Request.oneEdge ChirpPair.edge Request.sliceV
  refine normal_bound (fun i => ?_)
    (fun _ => .pair (.pair (.fst (.fst (.fst .id))) (.snd .id)) (.snd (.fst .id)))
    (fun i p => ?_)
  · dsimp only [kernel, gap, sig]
    exact .post (.smul (.const _) (.sub
      (.pair (.snd .id) (.post (.pair (.fst (.fst (.fst .id))) (.snd .id)) (s.g i)))
      (.pair (.snd (.fst (.fst .id))) (.post (.fst (.fst .id)) (s.g i))))) hψ.uniform.lifts
  · exact ⟨2*d + mon (p-1), add_nonneg (by positivity) (mon_pos _).le,
      fun z hz t ht => (sub_le_iff_le_add.mp
          (abs_sub_abs_le_abs_sub t z.1.2)).trans
        (add_le_add (hψ.bound hd ht) (hz.fst.snd.high (sub_lt_self _ one_pos)).abs_lt_mon.le)⟩

theorem wave_edge (ha : a ∈ c.q.D) (hf : c.Wave a j f)
    (hψ : Ann c.q.U r ψ) (hd : 0 < d) (hm : c.q.Guard r m)
    (hy : c.q.Ret 0 y) (hs : ∀ i z, y i z ≠ 0 → Price 0 z.2) :
    c.Wave a j (Request.atW y * Request.edgeW c.q.g ψ d (Request.atW m * f)) := by
  refine Hull.map (T:=fun F => Request.atW y * Request.edgeW c.q.g ψ d (Request.atW m * F))
    hf ((normal_mul (pull_good (s.coeffs.good hy))).seq
    ((s.normal_edge hψ.toDisk hd).seq (normal_mul (pull_good (s.coeffs.good (s.guard hm)))))) ?_
  intro _ h _
  cases h with
  | low hu hp hg =>
    refine replace_profile (s.of_atom ha (.low hu hp
      (s.coeff_mul ha hy (s.edge ha hg hψ hd hm)))) ?_
    intro i p
    simp only [Pi.mul_apply, low, Request.edgeW, Request.atW, Request.oneEdge,
      Request.sliceV, ChirpPair.edge]
    exact int_pull ..
  | slot hi hk hY h =>
    refine replace_profile (s.of_atom ha (.slot hi hk
      (s.pair_coeff ha hy (s.pair.closed.w ha hY hψ hd hm)) ?_)) ?_
    · obtain ⟨n,hn⟩ := h.margin
      refine ⟨fun i p hne => hs i _ (left_ne_zero_of_mul hne), n, fun i p hne => ?_⟩
      obtain ⟨t,ht⟩ := int_ne (right_ne_zero_of_mul hne)
      exact hn i ((p.1.1,t),p.2) (right_ne_zero_of_mul (right_ne_zero_of_mul ht))
    · intro i p
      simp only [Pi.mul_apply, slot, Request.edgeW, Request.atW, Request.oneEdge,
        Request.sliceV, ChirpPair.edge]
      exact int_pull ..

omit s

theorem uniform_dilate {w : ℝ} (hu : UniformZ w χ) {b : K} (hb : Price 0 b) :
    UniformZ w (fun t => χ (b*t)) :=
  hu.comp (.mul' (.const _) .id) fun _ _ ht => by
    rw [mem_disc, ← mul_sub]
    simpa only [zero_add] using hb.mul_high (mem_disc.mp ht)

theorem disk_linear {w : ℝ} (hu : UniformZ w χ) (hs : ∀ t, χ t ≠ 0 → |t| ≤ 2)
    {b : K} (hb : |b| = 1) : Disk w (fun p => χ (b * p.1)) where
  uniform := (uniform_dilate hu (price_abs_iff.mp (hb.symm ▸ Price.one))).pre_fst
  support hn := by simpa only [abs_mul, hb, one_mul] using hs _ hn

theorem ann_ringlet {w : ℝ} (h : Ringlet χ) (hw : 0 ≤ w) (r : Side) :
    Ann w r (fun p => χ (r.sign * p.1)) where
  toDisk := disk_linear (h.uniform.mono' hw) (fun _ hn =>
    abs_le.mpr ⟨le_trans (by norm_num) (h.support hn).1,
      le_trans (h.support hn).2 (by norm_num)⟩) r.abs_sign
  separation hn := (h.support hn).1

theorem edge_linear {w : ℝ} (G : K → K) (x : K) {b : K}
    (h : Disk w (fun p => χ (b*p.1))) (hd : 0 < d)
    {F} (hl : Lifts F) (hD : D ≠ 0) :
    ChirpPair.edge G (fun p => χ (b*p.1)) d x F =
      (|D| : K) * ∫ᶻ t, χ (b*D*t/d) * F (x+D*t) := by
  unfold ChirpPair.edge
  rw [vol_affine x hD]
  · simp only [kernel, gap_fst, add_sub_cancel_left, ← mul_div_assoc, mul_assoc]
  · refine integrableZ_volumeZ.mpr ⟨.mul ?_ hl, ?_⟩
    · unfold kernel
      simp only [gap_fst, div_eq_mul_inv]
      have l : Lifts (fun y => (((y-x)*d⁻¹,0) : K × K)) :=
        .pair (.mul (.sub .id (.const _)) (.const _)) (.const _)
      have := l.post h.uniform.lifts
      exact this
    · obtain ⟨p,hp⟩ := exists_price (2*d + |x|)
      exact ⟨p, fun y hn => hp.of_abs_le
        (((sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub y x)).trans
          (add_le_add (h.bound hd (left_ne_zero_of_mul hn)) le_rfl)).trans (le_abs_self _))⟩

include s

theorem wave_stream (ha : a ∈ c.q.D) (hf : c.Wave a j f)
    (hm : c.q.Guard r m) (hy : c.q.Ret 0 y) (hD : 0 < D) (hp : Price 0 D)
    (hs : ∀ i p, f i p ≠ 0 → |p.1.2| ≤ D ∧ m i p.1 = 1)
    (hb : ∀ i z, y i z ≠ 0 → |z.2| ≤ D) :
    c.Wave a j (Request.atW y * stream r D f) := by
  let F i (p : TwoPt X) t :=
    y i p.1 * f i ((p.1.1,p.1.2+r.sign*t),p.2)
  refine replace_profile (Hull.stable.dyad_plus (F:=F) (r:=3*D) ?_ (by positivity) ?_ ?_)
    (fun _ _ => mul_int ..)
  · intro i
    unfold Function.uncurry F
    exact .mul (.post (.fst (.fst .id)) (s.coeffs.good hy i)) (.post
      (.pair (.pair (.fst (.fst (.fst .id))) (.add (.snd (.fst (.fst .id)))
        (.mul (.const _) (.snd .id)))) (.snd (.fst .id)))
      (Hull.good hf i))
  · intro i p t hn
    have e := hb _ _ (left_ne_zero_of_mul hn)
    have e' : |p.1.2 + r.sign*t| ≤ D := (hs _ _ (right_ne_zero_of_mul hn)).1
    have a := abs_sub (p.1.2 + r.sign*t) p.1.2
    rw [add_sub_cancel_left, abs_mul, r.abs_sign, one_mul] at a
    linarith only [a, e, e', le_abs_self t, hD]
  · intro e he χ hc
    have ac := ann_ringlet hc s.u_nonneg r
    have l := s.wave_edge ha hf ac he hm hy (fun _ _ hn =>
      hp.of_abs_le ((hb _ _ hn).trans (le_abs_self _)))
    have ef : Request.atW m * f = f := by
      funext i p
      change m i p.1 * f i p = _
      by_cases hz : f i p = 0
      · rw [hz, mul_zero]
      rw [(hs i p hz).2, one_mul]
    rw [ef] at l
    refine replace_profile l fun i p => ?_
    have sq : r.sign*r.sign = 1 := by cases r <;> simp
    simp only [Pi.mul_apply, Request.atW, Request.edgeW, Request.oneEdge,
      Request.sliceV]
    rw [edge_linear _ _ ac.toDisk he _ (D:=r.sign) (by cases r <;> simp),
      sq, r.abs_sign, KC.ofK_one, one_mul, mul_int]
    · refine integralZ_congr' fun t _ => ?_
      dsimp only [F]
      rw [one_mul, mul_assoc, mul_comm (χ _)]
    · exact .post (.pair (.pair (.const _) .id) (.const _)) (Hull.good hf i)

end Setup
end Cloud
end

section
open ZoomCalc Hull

variable [Zoom] {σ β X R : Type}

namespace Cloud.Setup

set_option linter.unusedSectionVars false

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [HullTheory] [SepTheory]
variable [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]
variable [FourierTheory]

/-! ## Mean and frequency -/

/-- Nonstationary phase at the natural width. -/
theorem freq_bound {g : K → KC} {w n} (hg : UniformZ w g) (hb : BoundSupportZ g)
    (hne : (∫ᶻ t, KC.wave (n*t) * g t) ≠ 0) : Price (-w) n := by
  let τ := -(2*K.pi)
  have hτ : ExactPrice 0 τ := by
    simpa only [τ, map_neg, map_mul, map_ofNat, K.pi] using
      ExactPrice.real (c:=-(2*Real.pi)) (neg_ne_zero.mpr (by positivity))
  have h : Price (-w) (τ * n) := by
    apply (hol_iff_fourierZ hg.lifts hb).mp hg.hol _
    rw [fourierZ_apply]
    apply smul_ne_zero (fourierScale_pos _).ne'
    simpa only [pairZ_k, smul_eq_mul, τ, neg_mul, neg_neg, KC.wave, mul_assoc] using hne
  simpa only [mul_div_cancel_left₀ _ hτ.ne_zero, sub_zero] using h.div hτ.low

variable {c : Cloud σ β X} {W : ℝ} (s : c.Setup W)
variable {a : MI σ} {μ : ℤ} {Y f : Profile β X} {I : Interval} {k : Key β X}

include s

theorem slice_uniform (ha : a ∈ c.q.D) (hy : c.q.Paired a μ Y)
    (h : Inside Y) (i z) : UniformZ W (fun v => Y i (z,v)) where
  lifts := .post (.pair (.const _) .id) ((s.pair.closed.stable ha).lifts hy i)
  hol v := by
    by_cases e : ∃ v' ∈ disc W v, Y i (z,v') ≠ 0
    · obtain ⟨v',hv,hn⟩ := e
      rw [← disc_eq hv]
      exact s.pair.widthV ha hy i z v' (h.w _ _ hn) (h.v hn)
    · exact (Hol.const 0).congr fun v' hv => (not_ne_iff.mp fun hn => e ⟨v',hv,hn⟩).symm

theorem slot_mean_formula (ha : a ∈ c.q.D) (hi : I ∈ c.lanes) (hk : k ∈ c.keys I)
    (hy : c.q.Paired a μ Y) (h : Inside Y) (i z) :
    mean (slot I k Y) i z = (|I.step| : K) * (KC.wave (k.offset i z.1) *
      ∫ᶻ v, KC.wave (k.freq*v) * Y i (z,v)) := by
  have vi := s.valid hi
  have l : IntegrableZ (fun t => raw I k Y i (z,t)) volumeZ :=
    integrableZ_volumeZ.mpr
      ⟨.post (.pair (.const _) .id)
        (good_raw (s.offset hi hk) ((s.pair.closed.stable ha).good hy) i),
       0, fun _ hn => let ⟨a,b⟩ := raw_inner vi h hn; Price.one.of_le a.le b.le⟩
  unfold mean
  simp only [slot_grid vi h]
  rw [← volumeZ_tile l, vol_affine I.center vi.step.ne_zero l, mul_int (KC.wave _)]
  simp only [raw, Key.wave, add_sub_cancel_left, mul_div_cancel_left₀ _ vi.step.ne_zero,
    KC.wave_add, mul_assoc]

omit s in
theorem cases_debt {p : Profile β X → Prop} (hf : c.Atom a 0 f)
    (hl : ∀ ⦃χ g⦄, UniformZ c.q.U χ → PeriodicZ χ → c.q.Ret a g → p (low χ g))
    (hs : ∀ ⦃I k Y⦄, I ∈ c.lanes → k ∈ c.keys I →
      c.q.Paired a k.weight Y → Inside Y → p (slot I k Y)) : p f := by
  generalize ej : (0 : ℤ) = j at hf
  cases hf with
  | low u h g => exact hl u h g
  | slot i k y h => exact hs i k ((sub_eq_zero.mp ej.symm) ▸ y) h

theorem wave_mean (ha : a ∈ c.q.D) (hf : c.Wave a 0 f) :
    c.q.Ret a (mean f) := by
  refine Hull.mapElim (T:=mean) hf (s.stable ha) (normal_integral unitZ) ?_
  intro _ h _
  refine cases_debt (p:=fun f => c.q.Ret a (mean f)) h ?_ ?_
  · intro χ g _ _ hg
    exact replace_profile ((s.stable ha).smul (integralZ unitZ χ) hg)
      fun i z => (int_mul unitZ χ (g i z)).symm
  · intro I k Y hi hk hy h
    by_cases hz : k = 0
    · subst k
      refine replace_profile ((s.stable ha).smul (|I.step| : K)
        (s.pair.average ha hy (fun _ _ => h.v))) ?_
      intro i z
      rw [s.slot_mean_formula ha hi hk hy h]
      change _ * (KC.wave 0 * ∫ᶻ v, KC.wave (0*v) * Y i (z,v)) = _
      simp only [zero_mul, KC.wave_zero, one_mul]
      rfl
    · refine replace_profile (s.stable ha).zero fun i z => ?_
      rw [s.slot_mean_formula ha hi hk hy h]
      have e : (∫ᶻ v, KC.wave (k.freq*v) * Y i (z,v)) = 0 := by
        refine not_ne_iff.mp fun hn => s.key_steep hi hk hz ?_
        exact (freq_bound (s.slice_uniform ha hy h i z) ⟨0, fun _ => h.v⟩ hn).mono
          (neg_le_neg (le_add_of_nonneg_right s.u_nonneg))
      rw [e, mul_zero, mul_zero]; rfl

/-! ## Fine-scale convolution

A fine pan stays in the same lane. After taking out the carrier wave
one gets (in `moved`) interaction of three scales: pan, profile width,
and micro frequency.
-/

variable {χ : K → KC} {d D : K}

structure Window (w : ℝ) (χ : K → KC) : Prop where
  uniform : UniformZ w χ
  support : ∀ t, χ t ≠ 0 → |t| ≤ 2

omit s in
theorem Window.price {w} (hc : Window w χ) {t} (hn : χ t ≠ 0) : Price 0 t :=
  (Price.ofNat 2).of_abs_le ((hc.support t hn).trans (le_abs_self _))

def moved (χ : K → KC) (D : K) (k : Key β X) (Y : Profile β X) : Profile β X :=
  fun i p => ∫ᶻ t, KC.wave (k.freq*D*t) * (χ t * Y i (p.1,p.2+D*t))

theorem paired_translate (ha : a ∈ c.q.D) (hy : c.q.Paired a μ Y)
    (h : Inside Y) {v} (hv : High W v) :
    c.q.Paired a μ (fun i p => Y i (p.1,p.2+v)) := by
  obtain ⟨w,hw,hv⟩ := hv
  let u : TwoPt X := (0,v)
  have e (p : TwoPt X) (t : K) : p + t • u = (p.1,p.2+t*v) :=
    Prod.ext (show p.1 + t • 0 = _ by rw [smul_zero, add_zero]) rfl
  refine replace_profile ((s.pair.closed.stable ha).taylor
    (F:=fun i p t => Y i (p+t • u)) (sub_neg.mpr hw) ?_ ?_ ?_) ?_
  · intro i
    unfold Function.uncurry
    exact .post (.add (.fst .id) (.smul (.snd .id) (.const _)))
      ((s.pair.closed.stable ha).lifts hy i)
  · intro i p
    simp only [e]
    refine ((s.slice_uniform ha hy h i p.1).hol p.2).comp (.add (.const _) (.mul .id (.const _)))
      (fun t ht => add_mem_disc ?_)
    rw [mem_disc, sub_zero] at ht
    simpa only [sub_add_cancel] using ht.mul_price hv
  · intro n
    simp only [iterZ_line]
    induction n with
    | zero => simpa only [iterZ_zero]
    | succ n ih =>
      simp only [iterZ_succ]
      exact s.pair.closed.dif (h:=u) ha ih s.dirs
  · simp only [e, one_mul, implies_true]

/-- If pan is finer than profile width, translate by Taylor regardless
of carrier frequency. -/
theorem moved_small (ha : a ∈ c.q.D) (hy : c.q.Paired a μ Y)
    (h : Inside Y) (hc : Window c.q.U χ) (hd : High W D) :
    c.q.Paired a μ (moved χ D k Y) := by
  have r := s.pair.closed.stable (μ:=μ) ha
  unfold moved
  refine r.volume ?_ (fun _ _ => ⟨0,fun _ _ _ hn =>
    hc.price (left_ne_zero_of_mul (right_ne_zero_of_mul hn))⟩) ?_
  · intro i
    unfold Function.uncurry
    exact .mul (.wave (.mul (.const _) (.snd .id))) (.mul (.post (.snd .id) hc.uniform.lifts)
      (.post (.pair (.fst (.fst .id)) (.add (.snd (.fst .id)) (.mul (.const _) (.snd .id))))
        (r.lifts hy i)))
  · intro t
    by_cases hn : χ t = 0
    · simp only [hn, zero_mul, mul_zero]
      exact r.zero
    · have he : High W (D*t) := by simpa only [add_zero] using hd.mul_price (hc.price hn)
      exact r.smul (KC.wave _) (r.smul _ (s.paired_translate ha hy h he))

/-- For the trivial key one can move even at coarser scales,
using a dummy edge (the crucial use of debt here). -/
theorem moved_zero (ha : a ∈ c.q.D) (hy : c.q.Paired a 0 Y)
    (h : Inside Y) (hc : Window c.q.U χ) (hd : D ≠ 0) :
    c.q.Paired a 0 (moved χ D 0 Y) := by
  let b := |D|/D
  have hb : |b| = 1 := by rw [abs_div, abs_abs, div_self (abs_ne_zero.mpr hd)]
  have hψ := disk_linear hc.uniform hc.support hb
  have hd' := abs_pos.mpr hd
  refine replace_profile ((s.pair.closed.stable ha).smul ((|D| : K) : KC)⁻¹
    (s.pair.closed.v ha hy hψ hd')) ?_
  intro i p
  simp only [moved, Pi.smul_apply, smul_eq_mul, Request.edgeV]
  have hn : ((|D| : K) : KC) ≠ 0 := by simpa using hd'.ne'
  rw [edge_linear _ _ hψ hd' (s.slice_uniform ha hy h i p.1).lifts hd,
    inv_mul_cancel_left₀ hn]
  simp only [show (0 : Key β X).freq = 0 from rfl, zero_mul, KC.wave_zero, one_mul,
    b, div_mul_cancel₀ _ hd, mul_div_cancel_left₀ _ hd'.ne']

/-- Otherwise the moved profile vanishes by nonstationary phase. -/
theorem moved_kill (ha : a ∈ c.q.D) (hi : I ∈ c.lanes) (hk : k ∈ c.keys I)
    (hy : c.q.Paired a μ Y) (h : Inside Y) (hc : Window c.q.U χ)
    (hd : Low W D) (hk0 : k ≠ 0) :
    moved χ D k Y = 0 := by
  obtain ⟨q,hq⟩ := exists_exact hd.ne_zero
  have hχ := hc.uniform.mono' (v:=W+c.q.U-q) (by linarith only [hq.price.le hd])
  funext i p
  have u : UniformZ (W+c.q.U-q) (fun t => Y i (p.1,p.2+D*t)) := by
    refine (s.slice_uniform ha hy h i p.1).comp (.add' (.const _) (.mul' (.const _) .id)) ?_
    intro t t' ht
    beta_reduce
    rw [mem_disc, add_sub_add_left_eq_sub, ← mul_sub]
    exact (hq.price.mul_high (mem_disc.mp ht)).mono (by linarith only [s.u_nonneg])
  change (∫ᶻ t, KC.wave (k.freq*D*t) * (χ t * Y i (p.1,p.2+D*t))) = 0
  refine not_ne_iff.mp fun hn => s.key_steep hi hk hk0 ?_
  have e := (freq_bound (hχ.mul' u) ⟨0,fun _ ht => hc.price (left_ne_zero_of_mul ht)⟩ hn).div hq.low
  rwa [mul_div_cancel_right₀ _ hd.ne_zero, neg_sub, sub_right_comm, sub_self, zero_sub] at e

theorem paired_moved (ha : a ∈ c.q.D) (hi : I ∈ c.lanes) (hk : k ∈ c.keys I)
    (hy : c.q.Paired a k.weight Y) (h : Inside Y) (hc : Window c.q.U χ) :
    c.q.Paired a k.weight (moved χ D k Y) := by
  by_cases hd : High W D
  · exact s.moved_small ha hy h hc hd
  by_cases hk0 : k = 0
  · subst k
    exact s.moved_zero ha hy h hc (Low.ne_zero hd)
  rw [s.moved_kill ha hi hk hy h hc hd hk0]
  exact (s.pair.closed.stable ha).zero

omit s in
theorem inside_moved (h : Inside Y) (hc : Window c.q.U χ) (hd : High 0 D) :
    Inside (moved χ D k Y) := by
  refine h.of_near fun i p hn => ?_
  obtain ⟨t,ht⟩ := int_ne hn
  have e := right_ne_zero_of_mul ht
  refine ⟨_, right_ne_zero_of_mul e, ?_, ?_⟩
  · dsimp only; rw [sub_self]; exact .zero
  · simpa only [add_zero] using
      (mem_disc.mp (add_mem_disc (x:=p.2)
        (hd.mul_price (hc.price (left_ne_zero_of_mul e))))).sub_symm

theorem pan_slot (ha : a ∈ c.q.D) (hi : I ∈ c.lanes) (hk : k ∈ c.keys I)
    (hy : c.q.Paired a k.weight Y) (h : Inside Y)
    (hc : Window c.q.U χ) (hd : High 0 d) :
    c.Wave a 0 (pan χ d (slot I k Y)) := by
  have vi := s.valid hi
  have l := s.of_atom ha (.slot hi hk (s.paired_moved ha hi hk hy h hc)
    (inside_moved h hc (vi.div hd)))
  rw [sub_self] at l
  refine replace_profile l fun i p => ?_
  change (∫ᶻ t, χ t * slot I k Y i (p.1,p.2+d*t)) = _ * (∫ᶻ t, _)
  rw [mul_int]
  refine integralZ_congr' fun t _ => ?_
  by_cases hn : χ t = 0
  · simp only [hn, zero_mul, mul_zero]
  have e : High 0 (p.2 + d*t - p.2) := by
    rw [add_sub_cancel_left]
    simpa only [add_zero] using hd.mul_price (hc.price hn)
  rw [slot_local vi h i p.1 e, add_sub_cancel_left, mul_div_right_comm]
  dsimp only
  rw [carrier_shift, ← mul_assoc k.freq, mul_left_comm (χ t), mul_assoc]

omit s in
theorem normal_pan (hc : Window c.q.U χ) :
    IsNormal (pan (β:=β) (X:=X) χ d) :=
  normal_bound (fun _ => .post (.snd .id) hc.uniform.lifts)
    (fun _ => .pair (.fst (.fst .id))
      (.add (.snd (.fst .id)) (.mul (.const _) (.snd .id))))
    (fun _ _ => ⟨2, by norm_num, fun _ _ => hc.support⟩)

theorem pan_fine (ha : a ∈ c.q.D) (hf : c.Wave a 0 f)
    (hc : Window c.q.U χ) (hd : High 0 d) :
    c.Wave a 0 (pan χ d f) := by
  refine Hull.map hf (normal_pan hc) ?_
  intro _ h _
  refine cases_debt (p:=fun f => c.Wave a 0 (pan χ d f)) h ?_
    (fun _ _ _ hi hk hy h => s.pan_slot ha hi hk hy h hc hd)
  intro g Y hu hp hy
  unfold pan
  refine Hull.stable.volume ?_
    (fun _ _ => ⟨0, fun _ _ _ hn => hc.price (left_ne_zero_of_mul hn)⟩) ?_
  · intro i
    unfold Function.uncurry low
    dsimp only
    exact .mul (.post (.snd .id) hc.uniform.lifts)
      (.mul (.post (.add (.snd (.fst .id)) (.mul (.const _) (.snd .id))) hu.lifts)
        (.post (.fst (.fst .id)) ((s.stable ha).lifts hy i)))
  · intro t
    have e : PeriodicZ (fun r => g (r+d*t)) := fun r n hn => by
      beta_reduce
      rw [add_right_comm r, hp _ _ hn]
    exact Hull.smul (χ t) (s.of_atom ha (.low (hu.translate _) e hy))

/-! ## Coarser pan via Fourier

Now the multiplier guarantees frequency support within low modulation.
Thus one only needs means with low modulation. (Cost-free synthesis in
the hull.)
-/

def harmonic (Y : Profile β X) (n : K) : FieldOn β (OnePt X) :=
  fun i z => fourierCoeffZ (fun t => Y i (z,t)) n

variable {n : K}

omit s

theorem shift_coeff (m : MeasureZ K) [m.Finite] {u : K → K} {g : K → KC}
    (hg : Lifts g) (hp : PeriodicZ g) (hc : Lifts χ) (hu : Lifts u)
    (hn : CartInt n) :
    fourierCoeffZ (fun r => ∫ᶻ t, χ t * g (r + u t) ∂m) n =
      (∫ᶻ t, waveZ n (u t) * χ t ∂m) * fourierCoeffZ g n := by
  rw [fourierCoeffZ_apply]
  simp only [smul_eq_mul, mul_int]
  rw [integralZ_swap_finite, int_mul]
  · refine integralZ_congr' fun t _ => ?_
    rw [mul_comm (waveZ n _), mul_assoc, ← smul_eq_mul (waveZ n _),
      ← fourierCoeffZ_translate hg hp _ hn, fourierCoeffZ_apply, mul_int]
    exact integralZ_congr' fun _ _ => mul_left_comm ..
  · unfold Function.uncurry
    simp only [waveZ, pairZ_k]
    exact .mul (.wave (.mul (.const _) (.fst .id))) (.mul (.post (.snd .id) hc)
      (.post (.add (.fst .id) (.post (.snd .id) hu)) hg))

def multiplier (χ : K → KC) (d n : K) : KC :=
  ∫ᶻ t, KC.wave (n*d*t) * χ t

theorem pan_coeff (hf : Good f) (hp : periodic f) (hc : Window c.q.U χ) (hn : CartInt n) :
    harmonic (pan χ d f) n = multiplier χ d n • harmonic f n := by
  funext i z
  have hg : Lifts (fun t => f i (z,t)) :=
    .post (.pair (.const _) .id) (hf i)
  have hu : Lifts (fun t => d*t) := .mul (.const _) .id
  have h r : pan χ d f i (z,r) =
      ∫ᶻ t in -2..2, χ t * f i (z,r+d*t) :=
    vol_window (.mul hc.uniform.lifts (.post (.pair (.const _) (.add (.const _) hu)) (hf i)))
      (by norm_num) (fun t ht => hc.support t (left_ne_zero_of_mul ht))
  have hm : multiplier χ d n = ∫ᶻ t in -2..2, waveZ n (d*t) * χ t := by
    simp only [waveZ, pairZ_k, ← mul_assoc]
    exact vol_window (.mul (.wave (.mul (.const _) .id)) hc.uniform.lifts)
      (by norm_num) (fun t ht => hc.support t (right_ne_zero_of_mul ht))
  simp only [harmonic, h, hm, Pi.smul_apply, smul_eq_mul]
  exact shift_coeff _ hg (hp i z) hc.uniform.lifts hu hn

theorem uniform_wave {w} (hn : Price (-w) n) : UniformZ w (waveZ n) := by
  unfold waveZ
  simp only [pairZ_k]
  refine UniformZ.wave.comp (.mul' (.const _) .id) fun _ _ ht => ?_
  rw [mem_disc, ← mul_sub]
  simpa only [neg_add_cancel] using hn.mul_high (mem_disc.mp ht)

include s

theorem ret_harmonic (ha : a ∈ c.q.D) (hf : c.Wave a 0 f)
    (hn : CartInt n) (hn' : Price (-c.q.U) n) :
    c.q.Ret a (harmonic f n) := by
  have g : c.Wave 0 0 (fun _ p => waveZ (-n) p.2) :=
    replace_profile (s.of_atom s.down.zero
      (.low (uniform_wave hn'.neg) (periodicZ_waveZ hn.neg) s.one))
        fun _ _ => (mul_one _).symm
  have l := s.wave_mul (by rwa [zero_add]) g hf
  rw [zero_add, zero_add] at l
  exact replace_profile (s.wave_mean ha l) fun _ _ => fourierCoeffZ_apply ..

theorem synthesize (ha : a ∈ c.q.D) (hf : Good f) (hp : periodic f)
    (h : ∀ n, CartInt n → harmonic f n ≠ 0 →
      Price (-c.q.U) n ∧ c.q.Ret a (harmonic f n)) :
    c.Wave a 0 f := by
  have hu n hn i z (he : harmonic f n i z ≠ 0) : Price (-c.q.U) n :=
    (h n hn (fun e => he (by rw [e]; rfl))).1
  refine replace_profile (Hull.stable.lattice
    (F:=fun i p n => waveZ n p.2 * harmonic f n i p.1) ?_
    (fun _ _ => ⟨_,fun _ _ n hn he => hu n hn _ _ (right_ne_zero_of_mul he)⟩) ?_) ?_
  · intro i
    unfold Function.uncurry harmonic
    simp only [waveZ, pairZ_k]
    refine .mul (.wave (.mul (.snd .id) (.snd (.fst .id)))) ?_
    apply liftsOn_fourierCoeffZ _ (.snd .id)
    unfold Function.uncurry
    exact .post (.pair (.fst (.fst (.fst .id))) (.snd .id)) (hf i)
  · intro n hn
    by_cases e : harmonic f n = 0
    · rw [e]
      simp only [Pi.zero_apply, mul_zero]
      exact Hull.zero
    obtain ⟨hn',hr⟩ := h n hn e
    exact s.of_atom ha (.low (uniform_wave hn') (periodicZ_waveZ hn) hr)
  · intro i p
    have l : Lifts (fun t => f i (p.1,t)) :=
      .post (.pair (.const _) .id) (hf i)
    exact (congrFun (synthZ_fourierCoeffZ l (hp i p.1)
      ⟨_, fun n hn => hu n hn i p.1⟩).symm p.2).trans (synthZ_apply ..)

theorem pan_coarse (ha : a ∈ c.q.D) (hf : c.Wave a 0 f)
    (hc : Window c.q.U χ) (hd : Low 0 d) :
    c.Wave a 0 (pan χ d f) := by
  have l := Hull.good hf
  have hp := wave_periodic hf
  refine s.synthesize ha ((normal_pan hc).good l) ?_ ?_
  · intro i z t n hn
    unfold pan
    dsimp only
    exact integralZ_congr' fun _ _ => by
      rw [add_right_comm t n]
      exact congrArg (_ * ·) (hp i z _ n hn)
  · intro n hn
    rw [pan_coeff l hp hc hn]
    intro h
    have hm : multiplier χ d n ≠ 0 := fun e => h (by rw [e, zero_smul])
    have h' := (freq_bound hc.uniform ⟨0,fun _ => hc.price⟩ hm).div hd
    rw [mul_div_cancel_right₀ _ hd.ne_zero, sub_zero] at h'
    exact ⟨h', (s.stable ha).smul _ (s.ret_harmonic ha hf hn h')⟩

theorem wave_pan (ha : a ∈ c.q.D) (hf : c.Wave a 0 f)
    (hc : Window c.q.U χ) : c.Wave a 0 (pan χ d f) :=
  (em (High 0 d)).elim (s.pan_fine ha hf hc) (s.pan_coarse ha hf hc)

/-! ## Circle primitive -/

def halfPan (g : K → KC) (d : K) (f : Profile β X) : Profile β X :=
  fun i p => ∫ᶻ t in 0..1, g t * f i (p.1,p.2+d*t)

theorem wave_halfPan (ha : a ∈ c.q.D) (hf : c.Wave a 0 f)
    (hc : UniformZ 0 χ) (hs : ∀ t, χ t ≠ 0 → t ≤ 1) :
    c.Wave a 0 (halfPan χ d f) := by
  have l := Hull.good hf
  unfold halfPan
  refine Hull.stable.dyad_plus ?_ zero_le_one
    (fun _ _ _ hn => hs _ (left_ne_zero_of_mul hn)) ?_
  · intro i
    unfold Function.uncurry
    exact .mul (.post (.snd .id) hc.lifts) (.post (.pair (.fst (.fst .id))
      (.add (.snd (.fst .id)) (.mul (.const _) (.snd .id)))) (l i))
  intro e he g hg
  have hu {i : β} {p : TwoPt X} {t}
      (hn : χ t * f i (p.1,p.2+d*t) * g (t/e) ≠ 0) : Price 0 t ∧ Price 0 e := by
    have h₁ := (le_div_iff₀ he).mp (hg.support (right_ne_zero_of_mul hn)).1
    have h₂ := hs t (left_ne_zero_of_mul (left_ne_zero_of_mul hn))
    exact ⟨Price.one.of_le ((by positivity : (0:K) ≤ 1/2*e).trans h₁) h₂,
      (Price.ofNat 2).of_le he.le (by linarith only [h₁,h₂])⟩
  by_cases h : Price 0 e
  · have hw : Window c.q.U (fun t => χ (e*t) * g t) := by
      refine ⟨((uniform_dilate hc h).mul' hg.uniform).mono' s.u_nonneg, fun t hn => ?_⟩
      have hm := hg.support (right_ne_zero_of_mul hn)
      exact abs_le.mpr ⟨le_trans (by norm_num) hm.1, hm.2.trans (by norm_num)⟩
    refine replace_profile (Hull.smul (|e| : K) (s.wave_pan (d:=d*e) ha hf hw)) ?_
    intro i p
    rw [vol_scale he.ne']
    · simp only [mul_div_cancel_left₀ _ he.ne', pan, Pi.smul_apply, smul_eq_mul, ← mul_assoc d]
      congr 1
      exact integralZ_congr' fun _ _ => mul_right_comm ..
    · refine integrableZ_volumeZ.mpr ⟨?_, 0, fun _ hn => (hu hn).1⟩
      simp only [div_eq_mul_inv]
      exact .mul (.mul hc.lifts (.post (.pair (.const _)
        (.add (.const _) (.mul (.const _) .id))) (l i)))
        (.post (.mul .id (.const _)) hg.uniform.lifts)
  · refine replace_profile Hull.zero fun i p => not_ne_iff.mp fun hn => ?_
    obtain ⟨t,ht⟩ := int_ne hn
    exact h (hu ht).2

omit s

def saw (t : K) : KC := t - (1/2 : KC)

theorem reflect_unit {F : K → KC} (h : Lifts F) :
    (∫ᶻ t in 0..1, F (1-t)) = integralZ (boxZ 0 1) F := by
  have e (t : K) : Cart.boxMap 1 0 t = 1-t := by
    change 1 + (0-1)*t = 1-t
    rw [zero_sub, neg_one_mul, sub_eq_add_neg]
  have l := boxZ_symm_k (a:=0) (b:=1) (h.mono (Set.subset_univ _))
  rw [boxZ_eq_unitZ (h.mono (Set.subset_univ _)), Cart.content_k,
    zero_sub, neg_one_smul, neg_inj] at l
  simp only [e] at l
  exact l

theorem saw_uniform : UniformZ 0 saw :=
  (UniformZ.id.ofK).sub' (.const _)

theorem uniform_reflect (hc : UniformZ 0 χ) : UniformZ 0 (fun t => χ (1-t)) :=
  hc.comp (.sub' (.const _) .id) fun _ _ ht => by
    rw [mem_disc, sub_sub_sub_cancel_left]
    exact (mem_disc.mp ht).sub_symm

include s

theorem wave_circle (ha : a ∈ c.q.D) (hf : c.Wave a 0 f) :
    c.Wave a 0 (fun i p => circlePrimitive (fun t => f i (p.1,t)) p.2) := by
  let a₀ t := saw t * (1 - (K.smoothTransition t : KC))
  let a₁ t := saw (1-t) * (K.smoothTransition (1-t) : KC)
  have u := UniformZ.smoothTransition.ofK
  have u₁ : UniformZ 0 a₁ := uniform_reflect (saw_uniform.mul' u)
  have u₀ : UniformZ 0 a₀ := saw_uniform.mul' (.sub' (.const _) u)
  have h₀ : c.Wave a 0 (halfPan a₀ 1 f) := by
    refine s.wave_halfPan ha hf u₀ (fun t ht => le_of_not_gt fun e => ht ?_)
    simp only [a₀, K.smoothTransition.one_of_one_le e.le, KC.ofK_one, sub_self, mul_zero]
  have h₁ : c.Wave a 0 (halfPan a₁ (-1) f) := by
    refine s.wave_halfPan ha hf u₁ (fun t ht => le_of_not_gt fun e => ht ?_)
    simp only [a₁, K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr e.le), KC.ofK_zero, mul_zero]
  refine replace_profile (Hull.add h₀ h₁) fun i p => ?_
  have l : Lifts (fun t => a₁ t * f i (p.1,p.2+(-1)*t)) :=
    .mul u₁.lifts (.post (.pair (.const _) (.add (.const _) (.mul (.const _) .id))) (Hull.good hf i))
  simp only [Pi.add_apply, halfPan, one_mul, circlePrimitive]
  rw [← reflect_unit l, ← integralZ_add]
  refine integralZ_congr' fun t _ => ?_
  have e : f i (p.1,p.2 + (-1)*(1-t)) = f i (p.1,p.2+t) := by
    rw [neg_one_mul, neg_sub, sub_eq_add_neg, ← add_assoc]
    exact wave_periodic hf i p.1 _ _ (cartInt_k.mpr IntK.one.neg)
  simp only [a₀, a₁, sub_sub_cancel, e, ← add_mul, ← mul_add, sub_add_cancel, mul_one]
  rfl

omit s

theorem int_saw : (∫ᶻ t in 0..1, saw t) = 0 := by
  have e (t) : saw (1-t) = -saw t := by
    rw [saw, saw, KC.ofK_sub, KC.ofK_one]
    ring
  have l := reflect_unit saw_uniform.lifts
  simp only [e, integralZ_neg] at l
  exact neg_eq_self.mp l

theorem saw_multiplier (hn : IntK n) :
    (∫ᶻ t in 0..1, waveZ n t * saw t) = (KC.I * 2 * K.pi * n)⁻¹ := by
  by_cases hz : n = 0
  · simp only [hz, KC.ofK_zero, waveZ_zero_left, one_mul, int_saw, mul_zero, inv_zero]
  let c := KC.I * 2 * K.pi * n
  have l : Lifts (waveZ n) := by
    unfold waveZ; simp only [pairZ_k]; exact .wave (.mul (.const _) .id)
  have u := l.mul saw_uniform.lifts
  have hd (t : K) : HasDifZ (fun r => waveZ n r * saw r) t 1
      (c * (waveZ n t * saw t) + waveZ n t) := by
    have id := HasDifZ.id (x:=t) (v:=1)
    have hs : HasDifZ saw t 1 ((1:K) - (0:KC)) :=
      (id.linear (Algebra.linearMap K KC)).sub (.const _)
    simp only [waveZ, pairZ_k]
    refine ((ElemTheory.dif_wave ((HasDifZ.const n).mul id)).mul hs).congr_value ?_
    rw [KC.ofK_one, sub_zero, mul_one, zero_mul, mul_one, zero_add]
    unfold c
    ac_rfl
  have h := integralZ_eq_sub (a:=0) (b:=1) (u.mono (Set.subset_univ _))
    (((LiftsOn.const c).mul u).add l |>.mono (Set.subset_univ _)) (fun t _ => hd t)
  have w0 : (∫ᶻ t in 0..1, waveZ n t) = 0 := (unitZ_waveZ (cartInt_k.mpr hn)).trans (ite_eq_right hz)
  rw [integralZ_add, w0, add_zero, ← mul_int, waveZ_zero_right, waveZ, pairZ_k, mul_one,
    hn.wave_eq_one, one_mul, one_mul, saw, saw, KC.ofK_one, KC.ofK_zero,
    sub_sub_sub_cancel_right, sub_zero] at h
  exact eq_inv_of_mul_eq_one_right h

theorem circle_coeff {g : K → KC} (hg : Lifts g) (hp : PeriodicZ g) (hn : IntK n) :
    fourierCoeffZ (circlePrimitive g) n =
      (KC.I * 2 * K.pi * n)⁻¹ * fourierCoeffZ g n :=
  (shift_coeff (boxZ 0 1) hg hp saw_uniform.lifts .id (cartInt_k.mpr hn)).trans
    (congrArg (· * _) (saw_multiplier hn))

include s in
theorem works : c.Works where
  of_atom := s.of_atom
  stable _ := Hull.stable
  atW := s.atW
  periodic _ := wave_periodic
  common := s.wave_common
  hol i z _ ha hf hw _ := s.hol i z ha hf hw
  mul := s.wave_mul
  dif := s.wave_dif
  mean := s.wave_mean
  pan _ ha hf hu hs := s.wave_pan ha hf ⟨hu,hs⟩
  circle := s.wave_circle
  w := s.wave_edge
  stream := s.wave_stream

end Cloud.Setup
end

open ZoomCalc Hull

public theorem makeCloudTheory [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
    [FourierTheory] [HullTheory] [SepTheory] : CloudTheory where
  cloud := Cloud.Setup.works
  coeff_circle := Cloud.Setup.circle_coeff

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.ChirpPair.makeCloudTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.ChirpPair
