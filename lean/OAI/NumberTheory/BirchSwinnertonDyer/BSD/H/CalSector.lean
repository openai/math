module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Tagged
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Cube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Shell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BoxPrice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open NumberField MeasureTheory Filter

/-- Hypothesis that a wedge accounts for a certain proportion of mass
(weighted by horizontal frequency) in every band. -/
@[expose] public def SectorMass (e : Axis) (T : Finset Base) (ω : ℝ) : Prop :=
  ∀ b : Band,
    (∫ q in {q | horizontal e q ∈ b.range ∧ ∀ d ∈ T, pitch d q ≤ 0},
      horizontal e q ∂Lam) = ω * b.len

variable {e : Axis} {T : Finset Base} {ω : ℝ}
  {p : Nat.Primes}

namespace SectorMass

public lemma empty (e : Axis) : SectorMass e ∅ 1 := by
  intro b
  simp only [Finset.notMem_empty,IsEmpty.forall_iff, implies_true,and_true,one_mul]
  have mp := (Shell.mp_horizontal e).restrict_preimage (measurableSet_Ioc (a := b.a) (b := b.b))
  rw [← b.lam_len, ← mp.map_eq, integral_map mp.measurable.aemeasurable (by fun_prop)]
  rw [Measure.restrict_congr_set ?_]
  filter_upwards [Shell.ae_horizontal e b.b] with q h
  exact propext (and_congr_right fun _ => lt_iff_le_and_ne.trans
    ((and_iff_left h)))

def wedge (e : Axis) (T : Finset Base) (b : Band) : Set Plane :=
  {q | horizontal e q ∈ b.range ∧ ∀ d ∈ T, pitch d q ≤ 0}

lemma mw (b : Band) : MeasurableSet (wedge e T b) := by
  unfold wedge
  rw [_root_.Set.ofPred_and]
  apply MeasurableSet.inter (measurableSet_Ioo.preimage (by fun_prop))
  simp only [_root_.Set.ofPred_forall]
  exact T.finite_toSet.measurableSet_biInter (fun d _ =>
    measurableSet_le (continuous_pitch d).measurable measurable_const)

variable (s : Shell p)

def whole : Band := ⟨s.a,s.b,s.pos,s.lt⟩

lemma sub {b : Band} (hb : b.range ⊆ (whole s).range) :
    wedge s.axis T b ⊆ s.region := by
  intro q h
  obtain ⟨lo,hi⟩ := hb h.1
  rw [s.mem, abs_of_pos (s.pos.trans lo)]
  exact ⟨lo,hi⟩

def w (s : Shell p) (T : Finset Base) (b : Band) : Plane → ℝ :=
  (wedge s.axis T b).indicator (horizontal s.axis)

lemma iw (b : Band) : Integrable (w s T b) s.μ :=
  (s.integrable_horizontal _).indicator (mw _)

lemma nw (b : Band) (q) : 0 ≤ w s T b q :=
  Set.indicator_nonneg (fun _ h => le_of_lt (b.pos.trans h.1.1)) _

lemma integral_w (h : SectorMass s.axis T ω) {b : Band} (hb : b.range ⊆ (whole s).range) :
    (∫ q, w s T b q ∂s.μ) = ω * b.len := by
  rw [w, integral_indicator (mw _), s.μ_def, Measure.restrict_restrict (mw _),
    Set.inter_eq_left.mpr (sub s hb)]
  exact h b

def stain (s : Shell p) (T : Finset Base) (b : Band) : Stain :=
  let h := (horizontal s.axis : Plane → ℝ) - w s T (whole s)
  ⟨h, h + w s T b⟩

lemma fit (b : Band) : (stain s T b).Fit s :=
  have i := (s.integrable_horizontal s.axis).sub (iw s (T := T) (whole s))
  ⟨i,i.add (iw s b), .of_forall fun q => le_add_of_nonneg_right (nw s b q)⟩

variable {K : Type} [Field K] [NumberField K]

lemma len_whole : (whole s).len = Real.log p := by
  simp [whole, Band.len, Shell.b, s.pos.ne']

lemma diff (a : BoxShape p K) (h : SectorMass a.shell.axis T ω)
    {b : Band} (hb : b.range ⊆ (whole a.shell).range)
    (N : ℕ) :
    a.diff N (stain a.shell T b) (.linear a.shell.axis.val) =
      ω * (Module.finrank ℚ K * Real.log N - a.m * b.len) := by
  let r := a.shell
  have le q : w r T b q ≤ w r T (whole r) q := by
    by_cases m : q ∈ wedge r.axis T b
    · exact le_of_eq ((Set.indicator_of_mem m _).trans
        (Set.indicator_of_mem (show q ∈ wedge r.axis T (whole r) from ⟨hb m.1,m.2⟩) _).symm)
    rw [w, Set.indicator_of_notMem m]; exact nw ..
  have price : a.diff N (stain r T b) (.linear r.axis.val) =
      ∫ q, (a.γ N + a.m) * w r T (whole r) q - a.m * w r T b q ∂r.μ := by
    refine integral_congr_ae (.of_forall fun q => ?_)
    simp only [Stain.linear_h,Stain.linear_j,stain,pitch_axis,Pi.sub_apply,Pi.add_apply,
      sub_sub_cancel,max_eq_left (nw ..)]
    rw [max_eq_left (by linarith [le q])]
    ring
  rw [price,a.gamma_add,integral_sub ((iw _ _).const_mul _) ((iw _ _).const_mul _),
    integral_const_mul,integral_const_mul,integral_w r h (Set.Subset.refl _),
    integral_w r h hb,len_whole]
  have lp := (Ink.logp_pos p).ne'
  field_simp

/-- Clear if we have gone outside sector, plus branch tint in band. -/
lemma clear (a : BoxShape p K) {b : Band}
    {A : BandAlg (CPlus p)} {z : Twist (Font p A) K}
    {q : Plane} (qmem : q ∈ a.shell.region)
    (gone : ∀ d ∈ T, 0 < pitch d q →
      ∃ U : Cell, q ∈ U ∧ A.twistProj a.page U z = 0)
    (tag : horizontal a.shell.axis q ∈ b.range → ∀ t,
      A.GTint a.page q 0 a.σ a.m t z) :
    a.Clear q ((stain a.shell T b).h q) ((stain a.shell T b).j q) z := by
  by_cases h : ∀ d ∈ T, pitch d q ≤ 0
  swap
  · push Not at h
    obtain ⟨d,m,pos⟩ := h
    obtain ⟨U,qu,zero⟩ := gone d m pos
    constructor
    · intro i M j k
      exact .of qu (by rw [← BandAlg.coeff_twistProj,zero,map_zero]; exact .zero)
    · exact .of qu (zero ▸ Twist.Tint.zero)
  have np : horizontal a.shell.axis q - w a.shell T (whole a.shell) q ≤ 0 := by
    rcases le_or_gt (horizontal a.shell.axis q) 0 with l|l
    · exact sub_nonpos.mpr (l.trans (nw ..))
    rw [a.shell.mem,abs_of_pos l] at qmem
    exact sub_nonpos.mpr (Set.indicator_of_mem (show q ∈ wedge a.shell.axis T (whole a.shell) from ⟨qmem,h⟩) _).ge
  refine ⟨fun _ _ _ _ => .nonpos np, ?_⟩
  by_cases qb : q ∈ wedge a.shell.axis T b
  · exact tag qb.1 _
  exact .nonpos (add_nonpos np (Set.indicator_of_notMem qb _).le)

end SectorMass

namespace Stock

variable {F K : Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
  {b : Band} {g : K →ₐ[ℚ] F} {m N : ℕ} {I A : Type}
  {M : Module.Basis I ℤ (𝓞 K)}

open SectorMass

lemma sector_ready {X : Stock F (𝓞 K)}
    (r : X.Ready e) (free : ∀ d ∈ T, X.Also d)
    (cube : ∀ x ∈ X.values, InCube M N x) (tag : X.Tagged e g b m id)
    (mass : SectorMass e T ω) (hN : 0 < N) (div : p.val^m ∣ N)
    (le : b.b ≤ p.val * b.a) :
    X.entropy e.val ≤ ω * (Module.finrank ℚ K * Real.log N - m * b.len) := by
  obtain ⟨v,hv⟩ := FPlace.below_surjective ℚ F (ratPlace p)
  have vp : v.p = p := by rw [← v.p_below ℚ,hv]; rfl
  subst p
  let s : Shell v.p := ⟨e,b.a,b.pos⟩
  have sub : b.range ⊆ (whole s).range :=
    fun _ h => ⟨h.1,h.2.trans_le le⟩
  let a : BoxShape v.p K := ⟨s,default,hue v g,m⟩
  have reads : a.Reads ((X.mic v).readK id) 0 (stain s T b) := by
    filter_upwards [s.ae_region] with q qm
    simp only [pitch_zero, Pi.zero_apply, sub_zero]
    refine clear a qm (fun d dm pos => ?_) (fun qb => tag.gTint qb v a.page)
    obtain ⟨δ,hδ,lt⟩ := exists_between pos
    let U : Cell := .cut (-Base.plane d) (-δ)
    have mem {q} : q ∈ U ↔ δ < pitch d q := by
      rw [Cell.mem_cut (neg_ne_zero.mpr hδ.ne'),inner_neg_left,neg_lt_neg_iff,pitch]
    exact ⟨U,mem.mpr lt,
      ((free d dm).page a.page).zero_readK hδ (fun _ m => (mem.mp m).le) id⟩
  have old : DeskZoom.Bounds (X.reel v) 0 X.sym a (stain s T b) := by
    apply Zoom.Bounds.of_center (c := 0) (X.live v) (X.held v)
    simpa [Stock.mic,Zoom.mic_readK] using reads
  have width : a.Width N := ⟨hN,div⟩
  have ub := (BoxOp.record (a := a) Function.injective_id e.val).fee
    (X.good (.full v)) old (fit s _) width (fun i => cube _ (X.sym_mem i))
  have exact_price := (r.range_copy (.full v) zero_le_one).eq
  rw [one_mul,one_smul] at exact_price
  rw [Zoom.play_record, add_zero] at ub
  exact exact_price.ge.trans (ub.trans (diff a mass sub N).le)

variable {X : Stock F A} {z : A → 𝓞 K}

/-- Sector entropy cap for one tagged signal. -/
public lemma Tagged.sector
    (tag : X.Tagged e g b m z)
    (free : ∀ d ∈ T, X.entropy d = 0)
    (cube : ∀ x ∈ X.values, InCube M N (z x))
    (mass : SectorMass e T ω) (hN : 0 < N) (div : p.val^m ∣ N)
    (le : b.b ≤ p.val * b.a) :
    (X.map z).entropy e.val ≤ ω * (Module.finrank ℚ K * Real.log N - m * b.len) := by
  have cp := (X.map z).continues_promote e
  obtain ⟨Y,cy,ey,_,ry,also⟩ := ((X.map z).promote e).enforce_all (fun d : T => d.val)
    (fun d => cp.free (X.free_mapped (free _ d.2) z))
  have c := cp.trans (cy e)
  have before : (X.map z).Tagged e g b m id := by rw [tagged_map]; exact tag
  have cubeY : ∀ y ∈ Y.values, InCube M N y := by
    rw [c.values,values_map]
    rintro _ ⟨x,m,rfl⟩; exact cube x m
  rw [← entropy_promote, ← ey]
  exact sector_ready (ry _ (ready_promote ..)) (fun d m => also ⟨d,m⟩)
    cubeY (before.continues c) mass hN div le

variable {L : Type} [Finite L] {x : L → A → 𝓞 K}

/-- Tuple version on a stock where the signals determine the symbol. -/
public lemma sector_cap
    (sep : X.values.InjOn (fun a i => x i a))
    (free : ∀ d ∈ T, X.entropy d = 0)
    (cube : ∀ i, ∀ a ∈ X.values, InCube M N (x i a))
    (tag : ∀ i, X.Tagged e g b m (x i))
    (mass : SectorMass e T ω) (hN : 0 < N) (div : p.val^m ∣ N)
    (le : b.b ≤ p.val * b.a) :
    X.entropy e.val ≤ Nat.card L * (ω * (Module.finrank ℚ K * Real.log N - m * b.len)) := by
  let : Fintype L := Fintype.ofFinite _
  rw [← X.entropy_map_eq _ sep, Nat.card_eq_fintype_card, ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  exact (X.entropy_tuple ..).trans (Finset.sum_le_sum fun i _ =>
    (tag i).sector free (cube i) mass hN div le)

/-- Without tags or side-divisibility restriction. -/
public lemma sector_cube (g : K →ₐ[ℚ] F)
    (sep : X.values.InjOn (fun a i => x i a))
    (free : ∀ d ∈ T, X.entropy d = 0)
    (cube : ∀ i, ∀ a ∈ X.values, InCube M N (x i a))
    (mass : SectorMass e T ω) (hN : 0 < N) :
    X.entropy e.val ≤ Nat.card L * (ω * (Module.finrank ℚ K * Real.log N)) := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  let s := Shell.std p e
  simpa using sector_cap (g := g) (p := p) (b := whole s) sep free cube
    (fun _ => .zero_order) mass hN (by simp) le_rfl

end Stock

namespace SectorMass

/-- Sector mass fraction bounds. -/
public lemma bounds (mass : SectorMass e T ω) : ω ∈ Set.Icc (0:ℝ) 1 := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  let s := Shell.std p e
  have pos : 0 < (whole s).len := by rw [len_whole]; exact Ink.logp_pos p
  constructor
  · rw [← mul_nonneg_iff_of_pos_right pos, ← integral_w s mass (Set.Subset.refl _)]
    exact integral_nonneg (nw _ _)
  · rw [← mul_le_mul_iff_of_pos_right pos, ← integral_w s mass (Set.Subset.refl _),
      ← integral_w s (empty e) (Set.Subset.refl _)]
    refine integral_mono (iw ..) (iw ..) fun q => ?_
    by_cases h : q ∈ wedge s.axis T (whole s)
    · have h' : q ∈ wedge s.axis ∅ (whole s) := ⟨h.1, by simp⟩
      rw [w,w,Set.indicator_of_mem h,Set.indicator_of_mem h']
    · rw [w,Set.indicator_of_notMem h]; exact nw ..

end SectorMass

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
