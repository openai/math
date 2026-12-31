module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Flow.Base

/-!
# The passive satellite; individual inverses

ADS §hmem, reflecting proof. The presence of an extremely narrow
passive species requires a different scaling of the gap, and we treat its
kinematics separately. We work with an operator centered at zero in
each quadrature and gain two powers of the small width, also for variations
at relative small change in data. Using the projective chart based at the
squeezed template, we deduce liftability, symmetry and perturbation
bounds from the gap about a single solution.

Also:

* The diagonal solver with estimates (`solo_ok`).
* Inversion at non-carrier harmonics given certificates of detuning
  (`dyeLaws`).
* Collect results (`ready`); analytic disc claim next file.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Flow

set_option autoImplicit false

@[expose] public section
noncomputable section

open Pack ZoomCalc
open scoped ComplexConjugate

open scoped OClear OEst ZoomCalc.KGrow

variable [Zoom]

variable [Engine]

-- We carry the Engine assumption through the analysis for convenience,
-- including some elementary lemmas.

set_option linter.unusedSectionVars false

variable {p q : Pairing} {c : Parameters} {ψ δ : K} {j : ℕ}
variable {α R : Type} [Reps α R] {s : Set α}

/-! ## Satellite chart -/

def moon (p : Pairing) (ψ : K) := chart squeezed (branch false p .sat ψ)
def satOp (p : Pairing) := p.op false (branch false p) .sat
def satDiag (p : Pairing) := p.diagonal false (branch false p) .sat
def crater (p : Pairing) (ψ : K) (u : Orbital) :=
  defect squeezed u (satOp p ψ u)

structure Sample (j : ℕ) (u : Orbital) : Prop where
  gal : HighGal u
  kip : kip2 squeezed u = 1
  bound : sob j u ≲ₖ 1

theorem squeeze_ok : GoodShape .sat squeezed := Species.template_good _

theorem squeeze_uniform (j) : Holds j 1 squeezed :=
  ⟨squeeze_ok.soft,(squeeze_ok.sob_bound j).up⟩

namespace Data

variable (h : Data c false p)
include h

theorem orbit (ψ) : Around .sat (moon p ψ) :=
  (around squeeze_ok).around_chart (around (h.sat ψ).good)

theorem dress_moon (ψ) : dress .sat (moon p ψ) = branch false p .sat ψ :=
  have w := around (h.sat ψ).good
  ((around squeeze_ok).chart_same w).symm.dress_eq _ |>.trans
    (w.dress_eq (h.sat ψ).good.unit (h.sat ψ).phase)

theorem sample (ψ j) : Sample j (moon p ψ) := by
  have w := (h.sat ψ).good
  refine ⟨w.gal.smul _, (around squeeze_ok).chart_kip (around w), ?_⟩
  unfold moon chart
  oest [w.sob_bound j]
  rw [KC.abs_inv]
  kgrow [(around squeeze_ok).kip (around w)]

theorem moon_band (ψ) : Band 0 (moon p ψ) := by
  unfold moon chart
  oclear [(h.sat ψ).good.band]

theorem moon_eigen (ψ) : satOp p ψ (moon p ψ) =
    p.cost false (branch false p) .sat ψ • moon p ψ := by
  unfold moon chart satOp
  rw [op_csmul,(h.sat ψ).station,smul_comm]

theorem flat (ψ) : crater p ψ (moon p ψ) = 0 := by
  rw [crater,h.moon_eigen]
  exact defect_parallel _ _ (h.sample ψ 0).kip _

end Data

variable {u : Orbital}

namespace Sample
variable (a : Sample j u)
include a

theorem soft : SoftZ u := (band_ceiling a.gal).softZ

theorem holds : Holds j 1 u := ⟨a.soft,a.bound.up⟩

theorem norm : knorm2 u ≲ₖ 1 := by
  rw [← sob_zero a.soft]
  exact (KBound.of_le (sob_nonneg ..) (sob_mono a.soft (Nat.zero_le _))).trans a.bound

theorem overlap {w} (l : GoodShape .sat w) : (kip2 w u).abs ≐ₖ 1 := by
  have b : (kip2 w u - 1).abs ≺ₖ 1 := by
    rw [← a.kip,← kip2_sub_left]
    kgrow [kip_bound (l.soft.sub squeeze_ok.soft) a.soft,a.norm,
      show knorm2 (w-squeezed) ≺ₖ 1 from l.close]
  kgrow [b]

end Sample

theorem crater_diag (a : kip2 squeezed u = 1) (p ψ) :
    crater p ψ u = defect squeezed u (satDiag p ψ u) := by
  rw [satDiag,Pairing.diagonal,defect_sub,defect_parallel _ _ a,sub_zero]
  rfl

namespace Data
variable (h : Data c false p)
include h

theorem uniform_hold (ψ j) : Holds j 1 (branch false p .sat ψ) :=
  ⟨(h.sat ψ).good.soft,((h.sat ψ).good.sob_bound j).up⟩

theorem diag_kip (s : SoftZ u) (ψ) :
    kip2 (branch false p .sat ψ) (satDiag p ψ u) = 0 := by
  rw [satDiag,h.sound.adj_diagonal sat_present h.stable.cov s (h.sat ψ).good.soft,
    Pairing.diagonal,(h.sat ψ).station,sub_self,kip2_zero_left]

theorem satSeat (ψ) : Seat false p (branch false p) .sat ψ :=
  ⟨h.sound,h.stable.cov,sat_present,(h.sat ψ).good,
    by rw [Pairing.diagonal,(h.sat ψ).station,sub_self]⟩

theorem diag_crater (a : Sample j u) (l : Holds j δ (crater p ψ u)) :
    Holds j δ (satDiag p ψ u) := by
  rw [crater_diag a.kip,defect] at l
  have k := (h.uniform_hold ψ j).kipRight l
  rw [kip2_sub_right,h.diag_kip a.soft,kip2_smul_right] at k
  have b : (kip2 squeezed (satDiag p ψ u)).abs ≲ₖ[haze] δ := by
    kgrow [k,a.overlap (h.sat ψ).good]
  simpa using l.add (a.holds.csmulLeft b)

theorem perp_bound (a : Sample j u) (l : Holds j δ (crater p ψ u)) :
    Holds j (p.f .sat ψ * δ) (perp (branch false p .sat ψ) u) := by
  have g : HighGal (perp (branch false p .sat ψ) u) :=
    a.gal.sub ((h.sat ψ).good.gal.smul _)
  have e := (h.sat ψ).elevated j g (kip_perp_zero (h.sat ψ).good.unit _)
  rw [← Pairing.diagonal,(h.satSeat ψ).perp_diag] at e
  exact ⟨(band_ceiling g).softZ,e.up.trans (KBound.rfl.mul (h.diag_crater a l).proj.bound)⟩

theorem crater_bound (a : Sample j u) (l : Holds j δ (crater p ψ u)) :
    Holds j (p.f .sat ψ * δ) (u - moon p ψ) := by
  have z (z : KC) : defect squeezed (moon p ψ) (z • branch false p .sat ψ) = 0 := by
    have k := (around squeeze_ok).kip_nz (around (h.sat ψ).good)
    rw [defect,kip2_smul_right,moon,chart,smul_smul,mul_inv_cancel_right₀ k,sub_self]
  have b := (squeeze_uniform j).defect (h.sample ψ j).holds (h.perp_bound a l)
  rwa [perp,defect_sub,z,sub_zero,defect,a.kip,one_smul] at b

theorem crater_unique (a : Sample j u) (l : crater p ψ u = 0) :
    u = moon p ψ := by
  have b := h.crater_bound (ψ:=ψ) (δ:=0) a (by rw [l]; exact .zero)
  rw [mul_zero] at b
  exact sub_eq_zero.mp b.null

end Data

/-! ## Joint liftability -/

def reset (u : Orbital) : Orbital :=
  u + (1 - kip2 squeezed u) • squeezed

theorem reset_eq (k : kip2 squeezed u = 1) : reset u = u := by simp [reset,k]

theorem reset_sample {n : ℕ} {x : OrbTest} (h : x ∈ orbBall 2 n) :
    Sample 2 (reset x) := by
  have b := squeeze_ok
  refine ⟨h.1.add (b.gal.smul _),?_,?_⟩
  · rw [reset,kip2_add_right,kip2_smul_right,b.unit,mul_one]
    ring
  have a : sob 2 x.val ≲ₖ 1 := (KBound.of_le (sob_nonneg ..) h.2).trans (by kgrow [])
  unfold reset
  have d := (KBound.of_le (sob_nonneg ..) (sob_mono h.1.soft (Nat.zero_le _))).trans a
  oest [a,h.1.soft,b.band,b.sob_bound,norm_one b.unit]
  kgrow [d]

theorem Family.comp {β T : Type} [Reps β T] {t : Set β} {f : β → α}
    {p : α → Pairing} {primary}
    (h : Family c primary p s) (l : LiftsOn f t) (m : Set.MapsTo f t s) :
    Family c primary (fun b => p (f b)) t :=
  ⟨h.joint.comp l m, fun _ hb => h.data _ (m hb)⟩

theorem Sample.trial (a : Sample 2 u) :
    ∃ n : ℕ, ∃ x ∈ orbBall 2 n, reset x = u := by
  obtain ⟨r,b⟩ := kbound_one_iff.mp a.bound
  obtain ⟨n,l⟩ := exists_nat_ge r
  have m := K.real_strictMono.monotone l
  rw [map_natCast] at m
  exact ⟨n,⟨u,a.soft.lifts⟩,⟨a.gal,le_trans (le_abs_self _) (b.trans m)⟩,reset_eq a.kip⟩

theorem clear_reset (s : Set α) (n : ℕ) :
    ClearOn 10 (fun z : α × OrbTest => reset z.2) (s ×ˢ orbBall 2 n) := by
  unfold reset
  oclear [clear_orb 2 n,squeeze_ok.band]; norm_num

namespace Family
variable {p : α → Pairing} {ψ : α → K} (h : Family c false p s)
include h

theorem clear_crater (l : LiftsOn ψ s) {u : α → Orbital} (a : ClearOn 10 u s) :
    ClearOn 10 (fun x => crater (p x) (ψ x) (u x)) s := by
  have k : ClearOn 10 (fun x => satOp (p x) (ψ x) (u x)) s :=
    h.joint.op (fun x hx => (h.data x hx).sound) sat_present (by norm_num)
      (h.sheet.cov.widen (by norm_num)) a l
  unfold crater defect
  oclear [squeeze_ok.band]; norm_num

theorem clear_moon (l : LiftsOn ψ s) : ClearOn 0 (fun a => moon (p a) (ψ a)) s := by
  let e (a : α) (x : OrbTest) :=
    (p a).f .sat (ψ a) * sob 2 (crater (p a) (ψ a) (reset x))
  have k (n : ℕ) : ClearOn 10
      (fun z => crater (p z.1) (ψ z.1) (reset z.2)) (s ×ˢ orbBall 2 n) :=
    (h.comp (f:=Prod.fst) (by oclear) (fun z hz => hz.1)).clear_crater (by oclear) (clear_reset s n)
  have t : Trials s (fun n => orbBall 2 n) e := by
    refine ⟨fun _ => compact_orb ..,fun n => ?_,fun a ha => ?_⟩
    · unfold Function.uncurry e
      oclear (width := 10) [h.joint.freq .sat sat_present,k n]
    · have d := h.data a ha
      obtain ⟨n,x,hx,q⟩ := (d.sample (ψ a) 2).trial
      refine ⟨n,x,hx,?_⟩
      unfold e
      rw [q,d.flat,(sob_eq_zero (u:=0) SoftZ.zero _).mpr rfl,mul_zero]
  have b a ha := (h.data a ha).moon_band (ψ a)
  refine ⟨(t.orbital (fun _ x => reset x) (fun a ha => ?_) (clear_reset s) ?_).lifts,b⟩
  · exact band_ceiling ((h.data a ha).sample _ 0).gal
  · intro a ha n x hx
    exact ((h.data a ha).crater_bound (reset_sample hx)
      (.self ((k n).band (a,x) ⟨ha,hx⟩).softZ _)).bound

theorem clear_sat (l : LiftsOn ψ s) :
    ClearOn 0 (fun a => branch false (p a) .sat (ψ a)) s :=
  ⟨(clear_dress (h.clear_moon l) le_rfl (fun a ha => (h.data a ha).orbit _)).lifts.congr
      (fun _ hz => congrFun ((h.data _ hz.1).dress_moon _) _),
    fun a ha => (h.data a ha).good sat_present _ |>.band⟩

end Family

theorem Family.clear {p : α → Pairing} {primary i} {ψ : α → K} (h : Family c primary p s)
    (hi : i ∈ present primary) (l : LiftsOn ψ s) :
    ClearOn 0 (fun a => branch primary (p a) i (ψ a)) s := by
  rcases present_cases hi with a|⟨rfl,rfl⟩
  · oclear [h.sheet.cov i a]
  · exact h.clear_sat l

theorem Data.clear {primary i} (h : Data c primary p) (hi : i ∈ present primary) :
    Clear 0 (branch primary p i) :=
  (show Family c primary (fun _ : K => p) Set.univ from
    ⟨h.sound.joint, fun _ _ => h⟩).clear (ψ:=id) hi .id

/-! ## Symmetry -/

namespace Data
variable (h : Data c false p)
include h

theorem same (k : Data c false q) {φ} (r : satOp p ψ = satOp q φ) :
    branch false p .sat ψ = branch false q .sat φ := by
  have e : crater q φ (moon p ψ) = 0 := by rw [crater, ← r]; exact h.flat ψ
  rw [← h.dress_moon,← k.dress_moon,k.crater_unique (h.sample ψ 0) e]

theorem same_spin {t} (k : Data c false q)
    (sp : Spun false t p q)
    (turn : Turned false t (branch false p) (branch false q))
    (r : q.width .sat ψ = p.width .sat (ψ+t)) :
    branch false q .sat ψ = branch false p .sat (ψ+t) :=
  k.same h (funext fun _ => by rw [satOp,Pairing.op,r,sp.potential turn turn]; rfl)

theorem const_sat (l : p.Uniform false) (ψ) :
    branch false p .sat ψ = branch false p .sat 0 := by
  simpa using (h.same_spin (ψ:=0) (t:=ψ) h (.uniform l) (.unmod (h.unmod l))
    (l.width sat_present _).symm).symm

theorem half_sat (ψ) : branch false p .sat (ψ+K.pi) = branch false p .sat ψ :=
  (h.same_spin h ⟨rfl,fun hi ψ => ((h.sound.mass hi).half ψ).symm,
    fun hi ψ => ((h.sound.freq (present_of_active hi)).half ψ).symm⟩
    ⟨fun hi ψ => (h.stable.half hi ψ).symm⟩ (h.sound.width_half sat_present ψ).symm).symm

theorem periodic_sat : PeriodicAngle (branch false p .sat) :=
  fun ψ _ k => (h.same_spin h ⟨rfl,fun hi ψ => ((h.sound.mass hi).periodic ψ k).symm,
    fun hi ψ => ((h.sound.freq (present_of_active hi)).periodic ψ k).symm⟩
    ⟨fun hi ψ => (h.stable.cyclic.val hi ψ k).symm⟩
    (h.sound.width_periodic sat_present ψ k).symm).symm

end Data

namespace Data
variable {primary : Bool} {i : Species} (h : Data c primary p)
include h

theorem periodic (hi : i ∈ present primary) : PeriodicAngle (branch primary p i) := by
  rcases present_cases hi with a|⟨rfl,rfl⟩
  · exact h.stable.cyclic.val a
  · exact h.periodic_sat

theorem half (hi : i ∈ present primary) (ψ) :
    branch primary p i (ψ+K.pi) = branch primary p i ψ := by
  rcases present_cases hi with a|⟨rfl,rfl⟩
  · exact h.stable.half a ψ
  · exact h.half_sat ψ

theorem shift_at (t) (hi : i ∈ present primary) (ψ) :
    branch primary (p.shift t) i ψ = branch primary p i (ψ+t) := by
  rcases present_cases hi with a|⟨rfl,rfl⟩
  · exact (h.turned t).eq a ψ
  · exact h.same_spin (h.shift t) .shift (h.turned t) rfl

end Data

def starO (u : Orbital) : Orbital := fun y => conj (u y)

theorem starO_same (k : ∀ y, (u y).im = 0) : starO u = u :=
  funext fun y => KC.ext (by simp [starO]) (by simp [starO,k])

theorem squeeze_star : starO squeezed = squeezed :=
  starO_same (Species.template_real .sat)

theorem starO_kip (u v) : kip2 (starO u) (starO v) = conj (kip2 u v) := by
  rw [kip2,kip2,conj_integralZ]
  simp [starO,kip_kc]

theorem starO_smul (r : K) (u) : starO (r • u) = r • starO u :=
  funext fun _ => kc_conj_smul ..

theorem ray_dress (e : kip2 squeezed u = 1) : dress .sat u = ray u := by
  unfold dress chart
  change ray ((kip2 squeezed u)⁻¹ • u) = _
  rw [e,inv_one,one_smul]

namespace Data
variable (h : Data c false p) (l : p.Uniform false)
include h l

theorem from_star {i} (hi : i ∈ active false) (a : SoftZ u) {s} (ns : s ≠ 0) (ψ y) :
    let w := branch false p i
    p.fromOne i w w s ψ (starO u) y = conj (p.fromOne i w w s ψ u y) := by
  intro w
  have k := h.unmod l
  have ip := present_of_active hi
  have cw : Clear 0 w := h.stable.cov i hi
  let f := p.ray i w w s
  have same (t φ v) : f t φ v = f t 0 v := by
    unfold f Pairing.ray w
    rw [k.const hi,l.mass i hi,l.width ip]
  have star (t) : f t 0 (starO u) = starO (f (-t) 0 u) := by
    have g := (k.good hi 0).soft
    have z := logTrapβ_conj g g a ns (h.sound.width_pos ip 0).ne' [] (-i.σ*t/2)
    change logTrapβ _ _ _ _ (starO _) (starO _) (starO _) = _ at z
    rw [starO_same (k.real hi)] at z
    simp only [List.count_nil,pow_zero,one_smul] at z
    unfold f Pairing.ray w
    rw [starO_smul,K.cos_neg, z, mul_neg,neg_div]
    rfl
  have r : PeriodicAngle (fun t => f t 0 u y) :=
    (h.sound.ray_periodic hi cw cw a ns 0).post (fun v => v y)
  obtain ⟨_,c⟩ := h.sound.clear_ray_soft hi cw cw a ns ψ
  have lf : Lifts (fun t => f t 0 u y) :=
    (c.eval (.const y)).congr fun t _ => congrFun (same t (ψ-t) u) y
  rw [Pairing.fromOne_eq, Pairing.fromOne_eq]
  change (∫ᶻ t, f t (ψ-t) (starO u) y ∂circleZ) = conj (∫ᶻ t, f t (ψ-t) u y ∂circleZ)
  simp only [show ∀ t v, f t (ψ-t) v = f t 0 v from fun t => same t _,star]
  rw [← circleZ_neg r lf,conj_integralZ]
  rfl

theorem star_op (a : SoftZ u) (ψ) :
    satOp p ψ (starO u) = starO (satOp p ψ u) := by
  funext y
  unfold satOp starO Pairing.op Pairing.potential
  rw [Finset.sum_apply,Finset.sum_apply,map_sum]
  exact Finset.sum_congr rfl fun i hi =>
    h.from_star l (Finset.mem_filter.mp hi).1 a (h.sound.width_pos sat_present _).ne' ψ y

theorem star_moon (ψ) : starO (moon p ψ) = moon p ψ := by
  have b := h.sample ψ 0
  have e : kip2 squeezed (starO (moon p ψ)) = 1 := by
    rw [← squeeze_star, starO_kip,b.kip,map_one]
  have g := gal_ceiling le_rfl (by norm_num) (h.moon_band ψ).conj
  refine h.crater_unique (j:=0) ⟨g,e,?_⟩ ?_
  · exact sob_conj b.soft 0 ▸ b.bound
  rw [crater,h.star_op l b.soft,h.moon_eigen,starO_smul]
  exact defect_parallel _ _ e _

theorem real_sat (ψ y) : (branch false p .sat ψ y).im = 0 := by
  have e : starO (branch false p .sat ψ) = branch false p .sat ψ := by
    rw [← h.dress_moon,ray_dress (h.sample ψ 0).kip,ray,starO_smul,h.star_moon l]
  have z := congrArg KC.im (congrFun e y)
  rw [starO,KC.conj_im] at z
  linarith

theorem const_all (i ψ) : branch false p i ψ = branch false p i 0 := by
  rcases present_cases (present_false i) with a|⟨_,rfl⟩
  · exact (h.unmod l).const a ψ
  · exact h.const_sat l ψ

theorem real_all (i y) : (branch false p i 0 y).im = 0 := by
  rcases present_cases (present_false i) with a|⟨_,rfl⟩
  · exact (h.unmod l).real a y
  · exact h.real_sat l _ _

end Data

theorem uniform (hc : c.Fits) :
    ∃ x : ℝ, 0 < x ∧ ∀ f, c.kit.Tuned f → ∀ z, |z| ≤ c.margin →
      let p := c.kit.uniform f z
      c.Distant p ∧ UniformOK p (branch false p) (K.real x) := by
  obtain ⟨x,hx,g⟩ := Static.API.gap
  refine ⟨x,hx,fun f hf z hz => ?_⟩
  have h := kit_data hc hf hz
  have l := Pairing.Uniform.kit c.kit f z
  have u := h.unmod l
  exact ⟨h.allow,h.const_all l,h.real_all l,g u,Static.API.broad u⟩

/-! ## Recentered potential -/

abbrev slim (p : Pairing) (ψ) := p.width .sat ψ

/-- Ratio of satellite receiver width to source width. -/
def rel (p : Pairing) (i ψ t) := slim p ψ / p.width i (ψ-t)

def piece (p : Pairing) (ψ : K) (i : Species) (u : Orbital) (t : K) :=
  let w := branch false p i (ψ-t)
  weight p i ψ t •
    qCenterβ [] (slim p ψ) (p.width i (ψ-t)) (-i.σ*t/2) w w u

def recentered (p : Pairing) (ψ : K) (u : Orbital) :=
  ∑ i ∈ (active false).filter (·.side ≠ false), oint circleZ (piece p ψ i u)

theorem recentered_constant (p : Pairing) (ψ : K) :
    ∃ z : KC, ∀ u, recentered p ψ u = satOp p ψ u - z • u := by
  let s := (active false).filter (·.side ≠ false)
  let w := branch false p
  let a := fun i t => weight p i ψ t •
    qAt [] (p.width i (ψ-t)) (-i.σ*t/2) (w i (ψ-t)) (w i (ψ-t))
  refine ⟨∑ i ∈ s, integralZ circleZ (a i),fun u => ?_⟩
  unfold recentered satOp Pairing.op Pairing.potential
  rw [show Species.sat.side = false from rfl, Finset.sum_smul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pairing.fromOne_eq]
  funext y
  simp only [oint,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [← integralZ_mul_const_c, ← integralZ_sub]
  congr 1
  funext t
  simp only [piece,qCenterβ,smul_sub,← smul_assoc]
  rfl

theorem recentered_sub (p ψ u v) :
    recentered p ψ (u-v) = recentered p ψ u - recentered p ψ v := by
  obtain ⟨z,e⟩ := recentered_constant p ψ
  simp only [e,satOp,Pairing.op, Pairing.potential_sub_u,smul_sub]
  abel

theorem crater_recentered (a : kip2 squeezed u = 1) (p ψ) :
    crater p ψ u = defect squeezed u (recentered p ψ u) := by
  obtain ⟨z,e⟩ := recentered_constant p ψ
  rw [crater,e,defect_sub]
  simp [defect,kip2_smul_right,a]

theorem Data.diag_recentered (h : Data c false p) (ψ u) :
    satDiag p ψ u = recentered p ψ u -
      kip2 (branch false p .sat ψ) (recentered p ψ (branch false p .sat ψ)) • u := by
  obtain ⟨z,e⟩ := recentered_constant p ψ
  rw [e,e,kip2_sub_right,kip2_smul_right,satOp,(h.sat ψ).station,
    ← kc_smul,kip2_smul_right,(h.sat ψ).good.unit,mul_one,mul_one,sub_smul,
    sub_sub_sub_cancel_right,kc_smul]
  rfl

/-! ## Narrow receiver estimates -/

structure Slim (σ x : K) : Prop where
  pos : 0 < x
  size : x ≐ₖ[haze] σ
  tiny : x ≺ₖ[haze] 1

variable {σ : K}

namespace Slim

variable {x y : K} (h : Slim σ x)
include h

theorem nz : x ≠ 0 := h.pos.ne'

theorem price : Price 0 x := by kgrow [h.tiny]

theorem le : |x| ≤ 1 := by kgrow [h.tiny]

theorem interval (k : Slim σ y) {t} (ht : t ∈ Set.uIcc x y) : Slim σ t := by
  rcases Set.mem_uIcc.mp ht with ⟨l,r⟩|⟨l,r⟩ <;>
    constructor <;> kgrow [h.pos,k.pos,h.size,k.size,h.tiny,l,r]

theorem div (k : Wide y) : Slim σ (x/y) :=
  ⟨div_pos h.pos k.pos, by kgrow [h.size,k.size], by kgrow [h.tiny,k.size]⟩

end Slim

section
variable {x y : K} {w v : Orbital}

theorem qcenter_div (nx : x ≠ 0) (ny : y ≠ 0)
    (a : SoftZ w) (b : SoftZ v) (d : SoftZ u) (θ) :
    qCenterβ [] x y θ w v u = qCenterβ [] (x/y) 1 θ w v u := by
  have z := div_ne_zero nx ny
  rw [qCenterβ_nil a b d nx ny,qCenterβ_nil a b d z one_ne_zero]
  congr 1
  funext _
  simp [qCPot,qPot_eq a b nx ny,qPot_eq a b z one_ne_zero]
end

structure Starlet (i : Species) (M : K) (w : Orbital) : Prop where
  holds (j : ℕ) : Holds j M w
  center : Centered i w

variable {M : K} {i : Species}

namespace Starlet
variable {x y N L : K} {w v : Orbital}

theorem rev (a : Centered i w) (y) : w (-y) = i.parity • w y := by
  let z := arr2 (y 0) (-y 1)
  rw [show -y = arr2 (-z 0) (z 1) by ext k; fin_cases k <;> rfl, (a z).1]
  exact (a y).2

variable (a : Starlet i N w)
include a

theorem soft : SoftZ w := (a.holds 0).soft

theorem twin (b : Starlet i L v) : QTwin w v :=
  ⟨_,by unfold Species.parity; split <;> norm_num,rev a.center,rev b.center⟩

theorem height (b : Starlet i L v) (d : Holds (j+2) M u) (h : Slim σ x)
    {l : List TrapD} (ok : .angle ∉ l) (θ) :
    Holds j (σ^2*N*L*M) (qCenterβ l x 1 θ w v u) := by
  refine ⟨(soft_logTrapβ a.soft b.soft d.soft h.nz one_ne_zero _ _).sub (o_csmul _ d.soft),?_⟩
  refine (sob_qCenterβ a.soft b.soft d.soft h.nz one_ne_zero (a.twin b)
    (by simpa using h.le) ok θ j).up.trans ?_
  let m := max j 4 + 2*l.length
  exact ((show (x/1)^2 ≲ₖ[haze] σ^2 from by kgrow [h.size]).mul (a.holds m).bound
    |>.mul (b.holds m).bound).mul d.bound

end Starlet

theorem Starlet.raw {x y : K} (a : Starlet i 1 u) {v : Orbital} (d : Holds (j+2) M v)
    (h : Slim σ x) (k : Slim σ y) (z : x-y ≲ₖ[haze] δ*σ) (θ) :
    Holds j (δ*(σ^2*M)) (qCenterβ [] x 1 θ u u v - qCenterβ [] y 1 θ u u v) := by
  rw [qCenterβ,qCenterβ,sub_sub_sub_cancel_right]
  obtain ⟨r,hr,b,_,c⟩ := soft3 a.soft a.soft d.soft
  have clear (l) : ClearOn r (fun x => logTrapβ l x 1 θ u u v) (Set.uIcc y x) :=
    Pairing.clear_trap_cross (.const b) (.const b) (.const c) .id (.const _) (.const _) hr hr
      (fun _ ht => (k.interval h ht).nz) (fun _ _ => one_ne_zero)
      (fun _ ht => by simpa using (k.interval h ht).price) l
  refine (holds_mean (clear [])
    (g := fun x => x⁻¹ • logTrapβ [.s] x 1 θ u u v) (M := σ*M) ?_ ?_ ?_ z).weaken (by kgrow [])
  · exact (clear _).smul (.inv .id fun _ ht => (k.interval h ht).nz)
  · intro t ht
    have n := (k.interval h ht).nz
    apply ((hasDifZ_logTrapβ a.soft a.soft d.soft n one_ne_zero [] θ .s).dir_smul t⁻¹).congr_line
    exact Filter.Eventually.of_forall fun y => by simp [TrapD.field,n]
  · intro t ht
    have s := k.interval h ht
    have r := a.height a d s (l:=[.s]) (by decide) θ
    simp [qCenterβ,qAt] at r
    exact (r.smul (a:=t⁻¹) .rfl).weaken (by kgrow [s.size])

theorem Starlet.change {x y : K} {w v : Orbital}
    (a : Starlet i 1 w) (b : Starlet i 1 v)
    (e : Starlet i δ (w-v)) (d : Holds (j+2) M u)
    (h : Slim σ x) (k : Slim σ y) (z : x-y ≲ₖ[haze] δ*σ) (θ) :
    Holds j (δ*(σ^2*M)) (qCenterβ [] x 1 θ w w u - qCenterβ [] y 1 θ v v u) := by
  refine (a.raw d h k z θ).trans ?_
  have r := e.height a d k (l:=[]) (by decide) θ
  have s := b.height e d k (l:=[]) (by decide) θ
  simp only [← qCenterβLinear_apply,map_sub,LinearMap.sub_apply] at r s ⊢
  exact (r.weaken (by kgrow [])).trans (s.weaken (by kgrow []))

namespace Data
variable (h : Data c false p)
include h

theorem slim_ok (ψ) : Slim (slim p ψ) (slim p ψ) :=
  ⟨h.sound.width_pos sat_present _, by rfl, h.sound.width_sat rfl ψ⟩

theorem width (hi : i ∈ active false) (ψ) : Wide (p.width i ψ) := .width h.sound hi ψ

theorem rel_ok (hs : Slim σ (slim p ψ)) (hi : i ∈ active false) (t) :
    Slim σ (rel p i ψ t) := hs.div (h.width hi _)

theorem starlet (hi : i ∈ active false) (ψ) : Starlet i 1 (branch false p i ψ) :=
  ⟨fun j => (h.stable.caps j).at_angle hi ψ,(h.stable.good hi ψ).centered⟩

theorem clear_piece {r : ℝ} (hr : 0 ≤ r) (hu : Band r u)
    (hi : i ∈ active false) (ψ) : Clear r (piece p ψ i u) := by
  let s := slim p ψ
  let x := fun t => p.width i (ψ-t)
  let w := fun t => branch false p i (ψ-t)
  let θ := fun t => -i.σ*t/2
  have cw : Clear r w := by unfold w; oclear [h.stable.cov i hi]
  have lx : Lifts x := by unfold x; oclear [h.sound.width_lifts (present_of_active hi)]
  have lθ : Lifts θ := by unfold θ; oclear; norm_num
  have nz (t) : x t ≠ 0 := (h.width hi _).nz
  have hs := h.slim_ok ψ
  have l := liftsOn_qPot cw.lifts cw.lifts cw.band cw.band (.const s) lx lθ (fun t _ => nz t)
  have a : Lifts (fun t => qAt [] (x t) (θ t) (w t) (w t)) := by
    exact (l.comp (f:=fun t => (t,0)) (by oclear) (fun _ _ => ⟨trivial,trivial⟩)).congr
      fun t ht =>
        let d := (cw.band t ht).softZ
        qPot_zero d d hs.nz (nz t) _
  have g := Pairing.clear_trap_cross cw cw (.const hu) (.const s) lx lθ hr hr
    (fun _ _ => hs.nz) (fun t _ => nz t)
    (fun t _ => sub_self r ▸ (h.rel_ok hs hi t).price) []
  exact (g.sub (.csmul a (.const hu))).smul (lifts_weight h.sound hi ψ)

theorem component (a : SoftZ u) (hi : i ∈ active false) (ψ t) :
    let w := branch false p i (ψ-t)
    piece p ψ i u t = weight p i ψ t • qCenterβ [] (rel p i ψ t) 1 (-i.σ*t/2) w w u := by
  have l := (h.starlet hi (ψ-t)).soft
  exact congrArg (weight p i ψ t • ·)
    (qcenter_div (h.slim_ok ψ).nz (h.width hi _).nz l l a _)

theorem signal (hs : Slim σ (slim p ψ)) (a : Holds (j+2) M u) (hi : i ∈ active false) (t θ) :
    let w := branch false p i (ψ-t)
    Holds j (σ^2*M) (qCenterβ [] (rel p i ψ t) 1 θ w w u) := by
  have w := h.starlet hi (ψ-t)
  simpa only [mul_one] using w.height w a (h.rel_ok hs hi t) (l:=[]) (by decide) θ

theorem beam (a : Holds (j+2) M u) (ψ) :
    Holds j M (recentered p ψ u) := by
  obtain ⟨r,hr,b,_⟩ := soft3 a.soft a.soft a.soft
  refine Holds.sum fun i hi => ?_
  have ip := (Finset.mem_filter.mp hi).1
  refine Holds.circle (h.clear_piece hr b ip ψ) fun t => ?_
  rw [h.component a.soft ip]
  have s := h.slim_ok ψ
  exact ((h.signal s a ip t _).smulRight (holds_weight h.sound ip ψ t)).weaken
    (by kgrow [s.tiny])

theorem fee_eq (ψ) : p.f .sat ψ * slim p ψ ^ 2 = 1 :=
  mul_comm .. |>.trans ((h.sound.width_sq_mul sat_present ψ).trans (h.sound.radius rfl))

end Data

/-! ## Secant -/

structure SatClose (c : Parameters) (p q : Pairing) (δ : K) : Prop where
  left : Data c false p
  right : Data c false q
  near : p.Near q false δ
  tiny : δ ≺ₖ[haze] 1

namespace SatClose

variable (d : SatClose c p q δ)
include d

theorem gap : Close false p q δ := d.left.close d.right d.near

theorem star_diff (hi : i ∈ active false) (ψ) :
    Starlet i δ (branch false p i ψ - branch false q i ψ) :=
  ⟨fun j => ((d.left.near d.right d.gap).caps j).at_angle hi ψ,
    (d.left.starlet hi ψ).center.sub (d.right.starlet hi ψ).center⟩

theorem width_same (ψ) : slim p ψ ≐ₖ[haze] slim q ψ := by
  kgrow [d.left.fee_eq ψ,d.right.fee_eq ψ,d.near.freq _ sat_present ψ,d.tiny]

theorem second (ψ) : Slim (slim p ψ) (slim q ψ) :=
  { d.right.slim_ok ψ with size := (d.width_same ψ).symm }

theorem width_change (ψ) : slim p ψ - slim q ψ ≲ₖ[haze] δ*slim p ψ := by
  have r : (slim p ψ - slim q ψ) * (slim p ψ + slim q ψ) * p.f .sat ψ =
      -(p.f .sat ψ - q.f .sat ψ) * (slim q ψ)^2 := by
    linear_combination d.left.fee_eq ψ - d.right.fee_eq ψ
  kgrow [r,d.near.freq _ sat_present ψ,d.width_same ψ,d.left.fee_eq ψ,
    (d.left.slim_ok ψ).pos,(d.right.slim_ok ψ).pos]

theorem rel_change (hi : i ∈ active false) (ψ t) :
    rel p i ψ t - rel q i ψ t ≲ₖ[haze] δ*slim p ψ := by
  have h := d.left.width hi (ψ-t)
  have k := d.right.width hi (ψ-t)
  rw [rel,rel,div_sub_div _ _ h.nz k.nz,
    show slim p ψ * q.width i (ψ-t) - p.width i (ψ-t)*slim q ψ =
      (slim p ψ - slim q ψ) * q.width i (ψ-t) - (p.width i (ψ-t)-q.width i (ψ-t))*slim q ψ
      by ring]
  kgrow [h.size,k.size,d.gap.width hi (ψ-t),d.width_same ψ,d.width_change ψ]

theorem beam_change (a : Holds (j+2) M u) (ψ) :
    Holds j (δ*((slim p ψ)^2*M)) (recentered p ψ u - recentered q ψ u) := by
  obtain ⟨r,hr,b,_⟩ := soft3 a.soft a.soft a.soft
  rw [recentered,recentered,← Finset.sum_sub_distrib]
  refine Holds.sum fun i m => ?_
  have hi := (Finset.mem_filter.mp m).1
  rw [← oint_sub]
  refine Holds.circle ((d.left.clear_piece hr b hi ψ).sub (d.right.clear_piece hr b hi ψ))
    fun t => ?_
  rw [d.left.component a.soft hi,d.right.component a.soft hi]
  exact ((d.left.starlet hi _).change (d.right.starlet hi _) (d.star_diff hi _)
    a (d.left.rel_ok (d.left.slim_ok ψ) hi t) (d.right.rel_ok (d.second ψ) hi t)
    (d.rel_change hi ψ t) _).smul_sub (d.right.signal (d.second ψ) a hi t _)
      (holds_weight d.left.sound hi ψ t) (d.gap.weight hi ψ t)

theorem near_moon (ψ j) : Holds j δ (moon p ψ - moon q ψ) := by
  have b := d.right.sample ψ j
  have f := d.beam_change (d.right.sample ψ (j+2)).holds ψ
  have r := (squeeze_uniform j).defect b.holds f
  rw [defect_sub,← crater_recentered b.kip,← crater_recentered b.kip,d.right.flat,sub_zero] at r
  exact ((d.left.crater_bound b r).weaken (by kgrow [d.left.fee_eq ψ])).symm

end SatClose

theorem Data.diff_moon (h : Data c false p) (k : Data c false q) (d : p.Near q false δ)
    (ψ j) : Holds j δ (moon p ψ - moon q ψ) := by
  by_cases t : δ ≺ₖ[haze] 1
  · exact SatClose.near_moon ⟨h,k,d,t⟩ ψ j
  · exact ((h.sample ψ j).holds.sub (k.sample ψ j).holds).weaken (by kgrow [t])

theorem Data.diff_hold {primary} (h : Data c primary p) (k : Data c primary q)
    (d : p.Near q primary δ) (hi : i ∈ present primary) (ψ j) :
    Holds j δ (branch primary p i ψ - branch primary q i ψ) := by
  rcases present_cases hi with a|⟨rfl,rfl⟩
  · exact ((h.near k (h.close k d)).caps j).at_angle a ψ
  · rw [← h.dress_moon, ← k.dress_moon]
    exact (h.orbit ψ).dress_diff (k.orbit ψ) (h.diff_moon k d ψ j) (k.sample ψ j).holds

theorem Data.diff {primary} (h : Data c primary p) (k : Data c primary q)
    (d : p.Near q primary δ) (hi : i ∈ present primary) (ψ) :
    SchwartzCap haze δ (branch primary p i ψ - branch primary q i ψ) :=
  schwartzCap_iff_sob.mpr ⟨(h.good hi ψ).band.sub (k.good hi ψ).band,
    fun j => (h.diff_hold k d hi ψ j).bound⟩

theorem Data.branch_ok {primary} (h : Data c primary p) : BranchOK primary p (branch primary p) where
  station := h.station
  centered _ hi ψ := (h.good hi ψ).centered
  tame _ hi ψ := (h.good hi ψ).tame
  lifts _ hi := by simpa using (h.clear hi).lifts
  periodic _ := h.periodic
  half _ := h.half
  bound_shift {δ t} d _ hi ψ := by
    rw [← h.shift_at t hi]
    have k := h.shift t
    exact schwartzCap_iff_sob.mpr ⟨(k.good hi ψ).band.sub (h.good hi ψ).band,
      fun j => (h.diff_hold k d hi ψ j).symm.bound⟩

/-! ## Solo inverse -/

namespace Data

variable (h : Data c false p) (k : Data c false q) (d : p.Near q false δ)
include h k d

theorem diff_beam (a : Holds (j+2) M u) (ψ) :
    Holds j (δ*M) (recentered p ψ u - recentered q ψ u) := by
  by_cases t : δ ≺ₖ[haze] 1
  · exact (SatClose.beam_change ⟨h,k,d,t⟩ a ψ).weaken (by kgrow [(h.slim_ok ψ).tiny])
  · exact ((h.beam a ψ).sub (k.beam a ψ)).weaken (by kgrow [t])

theorem diff_ray_value (ψ) :
    let z := branch false p .sat ψ
    let w := branch false q .sat ψ
    (kip2 z (recentered p ψ z) - kip2 w (recentered q ψ w)).abs ≲ₖ[haze] δ := by
  intro z w
  have m := h.diff_hold k d sat_present ψ (0+2)
  have e := h.beam m ψ
  rw [recentered_sub] at e
  have b : Holds (0+2) 1 w := k.uniform_hold _ _
  have l := h.diff_beam k d b ψ
  rw [mul_one] at l
  rw [← sub_add_sub_cancel _ (kip2 z (recentered q ψ w)),← kip2_sub_right,← kip2_sub_left]
  have r : Holds 0 δ (recentered p ψ z - recentered q ψ w) := e.trans l
  have t : Holds 0 1 z := h.uniform_hold _ _
  have g : Holds (0+2) δ (z-w) := m
  kgrow [t.kipRight r,g.kipLeft (k.beam b ψ)]

theorem diff_diag (a : Holds (j+2) M u) (ψ) :
    Holds j (δ*M) (satDiag p ψ u - satDiag q ψ u) := by
  rw [h.diag_recentered,k.diag_recentered,sub_sub_sub_comm,← sub_smul]
  exact (h.diff_beam k d a ψ).sub ((a.down (by omega)).csmul (h.diff_ray_value k d ψ))

end Data

variable {primary : Bool} {r : ℝ}

abbrev soloMap (primary : Bool) (p : Pairing) := team.solo primary p

abbrev row (primary : Bool) (p : Pairing) := block primary p (branch primary p)

namespace Data
variable (h : Data c primary p)
include h

theorem ready (hi : i ∈ present primary) (ψ) :
    ReadySeat primary p (branch primary p) i ψ := by
  rcases present_cases hi with a|⟨rfl,rfl⟩
  · exact h.stable.ready a ψ
  exact ⟨h.satSeat ψ,(h.satSeat ψ).strong fun hv e j => ((h.sat ψ).elevated j hv e).up⟩

theorem row_diff (k : Data c primary q) (d : p.Near q primary δ)
    (hi : i ∈ present primary) (a : Holds (j+2) M u) (ψ) :
    Holds j (δ*M) (row primary p i ψ u - row primary q i ψ u) := by
  have b := a.down (show j ≤ j+2 by omega)
  rcases present_cases hi with m|⟨rfl,rfl⟩
  · exact (h.near k (h.close k d)).block m b ψ
  unfold row block
  rw [add_sub_add_comm]
  exact (h.diff_diag k d a ψ).add
    (rank_diff (h.uniform_hold _ _) (k.uniform_hold _ _) (h.diff_hold k d hi ψ j) b)

theorem op_shift (t i ψ u) :
    (p.shift t).op primary (branch primary (p.shift t)) i ψ u =
      p.op primary (branch primary p) i (ψ+t) u :=
  Spun.shift.potential (h.turned t) (h.turned t) _ _ _ _

theorem row_shift (t) (hi : i ∈ present primary) (ψ u) :
    row primary (p.shift t) i ψ u = row primary p i (ψ+t) u := by
  simp only [row,block,Pairing.diagonal,Pairing.cost,h.op_shift,h.shift_at t hi]

variable (hi : i ∈ present primary)
include hi

theorem row_gap (g : HighGal u) (a : Holds j M (row primary p i ψ u)) :
    Holds j (p.fee i ψ * M) u :=
  ⟨g.soft, ((h.ready hi ψ).strong.elevated g j).trans (KBound.rfl.mul a.proj.bound)⟩

variable (hr : Bandwidth r) (hu : Band r u)
include hr hu

theorem row_solo (ψ) :
    row primary p i ψ (soloMap primary p i ψ u) = perp (branch primary p i ψ) u := by
  obtain ⟨_,a,b⟩ := (h.ready hi ψ).solve hr hu
  unfold row block soloMap team crew
  rw [a,b,zero_smul,add_zero]

theorem gal_solo (ψ) : HighGal (soloMap primary p i ψ u) :=
  lowHigh hr ((h.ready hi ψ).solve hr hu).1

theorem change_solo {v} (hv : Band r v) {t} (d : p.Near (p.shift t) primary δ) (ψ j) :
    sob j (soloMap primary p i (ψ+t) v - soloMap primary p i ψ u) ≲ₖ[haze]
      (p.fee i ψ + p.fee i (ψ+t)) ^ 2 * (sob j (v-u) + |δ| * sob (j+2) u) := by
  let D := sob j (v-u)
  let B := sob (j+2) u
  let S := D + |δ| * B
  have b : Holds (j+2) B u := .self hu.softZ _
  have a := h.row_diff (h.shift t) d hi ((h.ready hi ψ).solo_bound (lowHigh hr hu) b) ψ
  rw [h.row_shift t hi] at a
  have nn : 0 ≤ D := sob_nonneg ..
  have bn : 0 ≤ B := sob_nonneg ..
  have f := fee_one h.sound hi ψ
  have l := fee_one h.sound hi (ψ+t)
  change _ ≲ₖ[haze] _ * S
  refine (h.row_gap (ψ:=ψ+t) (M:=p.fee i ψ*S) hi
    ((h.gal_solo hi hr hv (ψ+t)).sub (h.gal_solo hi hr hu ψ)) ?_).bound.trans (by kgrow [f,l])
  rw [show ∀ x y, row primary p i (ψ+t) (x-y) = row primary p i (ψ+t) x -
      row primary p i (ψ+t) y by
    intros; unfold row block; rw [diag_sub,kip2_sub_right,sub_smul,add_sub_add_comm]]
  refine Holds.trans ?_ (a.weaken (by unfold S; kgrow [nn,bn]))
  change Holds _ _ (row primary p i (ψ+t) _ - row primary p i ψ (soloMap primary p i ψ u))
  rw [h.row_solo hi hr hv,h.row_solo hi hr hu]
  have z := h.diff_hold (h.shift t) d hi ψ j
  rw [h.shift_at t hi] at z
  have k := (h.ready hi (ψ+t)).holds j
  refine Holds.trans ?_ (((perp_diff ((h.ready hi ψ).holds j) k z (b.down (by omega))).symm).weaken
    (by unfold S; kgrow [nn,bn,f]))
  rw [← perp_sub]
  have m : Holds j D (v-u) := .self (hv.softZ.sub hu.softZ) _
  exact (k.perp m).weaken (by unfold S; kgrow [nn,bn,f])

theorem solo_ok (ψ) : SoloOK team primary p r i ψ u := by
  have s := h.ready hi ψ
  obtain ⟨a,b,t⟩ := s.solve hr hu
  exact ⟨a,b,t,fun l => s.unique (lowHigh hr l) (lowHigh hr hu),
    fun j => (s.solo_bound (lowHigh hr hu) (.self hu.softZ j)).bound,
    fun j _ _ _ d hv => h.change_solo hi hr hu hv d ψ j⟩

end Data

theorem Data.regular (h : Data c primary p) : Regular team primary p :=
  ⟨h.branch_ok, fun hr hi hu => h.solo_ok hi hr hu _, h.transOK⟩

namespace Family
variable {p : α → Pairing} (h : Family c primary p s)
include h

theorem clear_solo (hi : i ∈ present primary) {ψ : α → K} (l : LiftsOn ψ s)
    {u : α → Orbital} (k : ClearOn 1 u s) :
    ClearOn 10 (fun a => soloMap primary (p a) i (ψ a) (u a)) s := by
  have b := (h.clear hi l).widen (by norm_num : (0:ℝ) ≤ 10)
  have c := clear_perp b (k.widen (by norm_num))
  refine clear_undo h.joint (fun a ha => (h.data a ha).ready hi _)
    hi (h.sheet.cov.widen (by norm_num)) l b c ?_
  exact fun a ha => (lowHigh bandwidth_one (k.band a ha)).sub
    (((h.data a ha).good hi _).gal.smul _)

theorem joint_ok : JointOK team primary p s where
  solo hi l k b := (h.clear_solo hi l ⟨k,b⟩).lifts
  branch i hi := by
    change LiftsOn (fun a : α × K × Y => branch primary (p a.1) i a.2.1 a.2.2) _
    have f : Family c primary (fun a : α × K => p a.1) (s ×ˢ Set.univ) :=
      h.comp (by oclear) (fun _ hx => hx.1)
    oclear [f.clear hi (ψ:=Prod.snd) (by oclear)]
  trans {y g} k l b := by
    have cw : CoveredOn primary 1 y s := by
      intro i hi
      exact ⟨by oclear [k i hi],fun x hx => (b _ hx.1).band i hi _⟩
    have d := h.sheet.domTrans h.stable (cw.widen (by norm_num)) l bandwidth_one b
    refine ⟨fun i hi => ?_, d.lifts⟩
    simp only [team,crew]
    oclear (width := 10) [d.cov i hi]

end Family

/-! ## Dye: non-carrier transverse inverse

Given the `Guard` (established separately when doing detuning),
a Galerkin argument recovers the harmonic inverse on orbital
bands as well.
-/

def bath (primary : Bool) (p : Pairing) (b : Bool) (n : Label) (ψ : K) :=
  p.harmonic primary (branch primary p) b n ψ

def dye : Dye := fun primary p b n ψ => recover (bath primary p b n ψ)

def reach (p : Pairing) (n : Label) (ψ : K) :=
  p.R / K.sqrt (p.R * p.freq n ψ)

def tint (primary : Bool) (p : Pairing) (n : Label) (ψ : K) :=
  (∑ i, n i * p.f i ψ * p.cost primary (branch primary p) i ψ) / p.freq n ψ

theorem bath_eq (primary p b n ψ u) :
    bath primary p b n ψ u =
      p.potential primary (branch primary p) (branch primary p) b (reach p n ψ) ψ u -
        tint primary p n ψ • u := rfl

structure Tank (c : Parameters) (primary : Bool) (p : Pairing) (b : Bool)
    (n : Label) (ψ : K) : Prop extends Data c primary p where
  guard : Guard c team
  test : Test c primary p b n ψ

variable {b : Bool}

namespace Tank
variable {n : Label} (h : Tank c primary p b n ψ)
include h

theorem weight : ∃ i ∈ present primary, n i ≠ 0 := by
  by_contra! k
  have z (i) : n i = 0 := if hi : i ∈ present primary then k i hi else h.test.small.off i hi
  simpa [Pairing.freq,z] using h.test.pos

theorem reach_pos : 0 < reach p n ψ :=
  div_pos h.sound.r_pos (K.sqrt_pos.mpr (mul_pos h.sound.r_pos h.test.pos))

theorem discrete (nz : n i ≠ 0) : 1 ≤ |n i| := by
  rcases nz.lt_or_gt with l|l
  · rw [abs_of_neg l]
    simpa using IntK.zero.add_one_le (h.test.small.int i).neg (neg_pos.mpr l)
  · rw [abs_of_pos l]
    simpa using IntK.zero.add_one_le (h.test.small.int i) l

theorem reach_price : Price 0 (reach p n ψ) := by
  obtain ⟨i,hi,nz⟩ := h.weight
  have r : |n i * p.f i ψ| ≤ ∑ a, |n a * p.f a ψ| :=
    Finset.single_le_sum (f:=fun a => |n a * p.f a ψ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
  unfold reach
  kgrow [h.guard.freq h.allow h.test.small ψ,r,h.discrete nz,
    h.sound.width_price hi ψ,h.sound.width_sq_mul hi ψ,h.sound.r_pos,h.test.pos,
    slipRoot_pos,slipRoot_mist,mist_le_haze]

theorem strong : Strong (bath primary p b n ψ) (p.harmonicFee n ψ) where
  elevated g := h.guard.elevated h.allow h.test g
  add _ _ := by
    rw [bath_eq,bath_eq,bath_eq,Pairing.potential_add_u,smul_add,add_sub_add_comm]
  smul _ _ := by
    rw [bath_eq,bath_eq,Pairing.potential_smul_u,smul_sub]
    congr 1
    exact smul_comm ..
  adj x y := by
    rw [bath_eq,bath_eq,kip2_sub_left,kip2_sub_right,kip2_real_left,kip2_real_right,
      h.sound.adj_potential h.stable.cov h.stable.cov y.soft x.soft h.reach_pos.ne']
  clear hr k := by
    simp_rw [bath_eq]
    have l := h.stable.cov.widen hr
    exact (h.sound.clear_potential hr hr l l k (.const _) (.const _)
      (fun _ _ => h.reach_pos.ne') (fun _ _ => by rw [sub_self]; exact h.reach_price) b).sub
        (k.smul (.const _))

theorem dye_ok (hr : Bandwidth r) (k : Band r u) :
    DyeOK team dye primary p r b n ψ u where
  band := (h.strong.exact_band hr k).1
  solves := (h.strong.exact_band hr k).2
  bound := h.strong.bound (lowHigh hr k)
  unique {v} g l := by
    change bath primary p b n ψ v = u at l
    exact h.strong.unique (lowHigh hr g) (lowHigh hr (h.strong.exact_band hr k).1)
      (congrArg (kProj ceiling) (l.trans (h.strong.exact_band hr k).2.symm))

end Tank

structure Tanks (c : Parameters) (primary : Bool) (p : α → Pairing) (b : Bool)
    (n : α → Label) (ψ : α → K) (s : Set α) : Prop extends Family c primary p s where
  tank : ∀ x ∈ s, Tank c primary (p x) b (n x) (ψ x)
  labels : LiftsOn n s
  lifts : LiftsOn ψ s

namespace Tanks
variable {p : α → Pairing} {n : α → Label} {ψ : α → K}
  (h : Tanks c primary p b n ψ s)
include h

theorem nval (i) : LiftsOn (fun a => n a i) s := by oclear [h.labels]

theorem freq_cell (hi : i ∈ present primary) : LiftsOn (fun a => (p a).f i (ψ a)) s := by
  oclear [h.joint.freq _ hi,h.lifts]

theorem coeff (i) : LiftsOn (fun a => n a i * (p a).f i (ψ a)) s := by
  by_cases hi : i ∈ present primary
  · exact (h.nval i).mul (h.freq_cell hi)
  exact (LiftsOn.const 0).congr fun x hx => by rw [(h.tank x hx).test.small.off i hi,zero_mul]

theorem freq : LiftsOn (fun a => (p a).freq (n a) (ψ a)) s := by
  unfold Pairing.freq
  oclear [h.coeff]

theorem lifts_reach : LiftsOn (fun a => reach (p a) (n a) (ψ a)) s :=
  h.joint.radius.div ((h.joint.radius.mul h.freq).sqrt) fun a ha =>
    (K.sqrt_pos.mpr (mul_pos (h.data a ha).sound.r_pos (h.tank a ha).test.pos)).ne'

theorem lifts_tint : LiftsOn (fun a => tint primary (p a) (n a) (ψ a)) s := by
  unfold tint
  refine LiftsOn.div ?_ h.freq fun a ha => (h.tank a ha).test.pos.ne'
  apply LiftsOn.sum
  intro i _
  by_cases hi : i ∈ present primary
  · exact (h.coeff i).mul (h.joint.cost (fun a ha => (h.data a ha).sound) hi le_rfl
      h.sheet.cov (h.clear hi h.lifts) h.lifts)
  exact (LiftsOn.const 0).congr fun a ha => by simp [(h.tank a ha).test.small.off i hi]

theorem fee : LiftsOn (fun a => (p a).harmonicFee (n a) (ψ a)) s := by
  unfold Pairing.harmonicFee
  by_cases hi : Species.sat ∈ present primary
  · have k : LiftsOn (fun a => 1 + min 1 |n a .sat| * ((p a).f .sat (ψ a)^2 - 1)) s := by
      oclear [h.nval .sat,h.freq_cell hi]
    refine k.congr fun a ha => ?_
    split
    · rename_i e; simp [e]
    · dsimp only; rw [min_eq_left ((h.tank a ha).discrete ‹_›)]; ring
  exact (LiftsOn.const 1).congr fun a ha => by rw [ite_eq_left ((h.tank a ha).test.small.off _ hi)]

theorem fst (t : Set OrbTest) :
    Tanks c primary (fun a => p a.1) b (fun a => n a.1) (fun a => ψ a.1) (s ×ˢ t) :=
  ⟨h.toFamily.comp (by oclear) (fun _ hx => hx.1),fun _ hx => h.tank _ hx.1,
    by oclear [h.labels], by oclear [h.lifts]⟩

theorem clear_bath {u : α → Orbital} (k : ClearOn 10 u s) :
    ClearOn 10 (fun a => bath primary (p a) b (n a) (ψ a) (u a)) s := by
  simp_rw [bath_eq]
  have r : (0:ℝ) ≤ 10 := by norm_num
  have l := h.sheet.cov.widen r
  exact (h.joint.potential (fun a ha => (h.data a ha).sound) r r l l k h.lifts_reach h.lifts
    (fun a ha => (h.tank a ha).reach_pos.ne')
    (fun a ha => by rw [sub_self]; exact (h.tank a ha).reach_price) b).sub
      (k.smul h.lifts_tint)

theorem clear_dye {u : α → Orbital} (k : ClearOn 1 u s) :
    ClearOn 10 (fun a => dye primary (p a) b (n a) (ψ a) (u a)) s :=
  recover_clear (fun a ha => (h.tank a ha).strong) h.fee (k.widen (by norm_num))
    (fun a ha => lowHigh bandwidth_one (k.band a ha))
    (fun M => (h.fst _).clear_bath (by oclear [clear_orb 0 M]))

end Tanks

theorem dyeLaws (hc : c.Fits) (g : Guard c team) : DyeLaws c team dye where
  dye a r t k := Tank.dye_ok ⟨⟨hc,a⟩,g,t⟩ r k
  joint_dye j a l m k t b :=
    (Tanks.clear_dye
      ⟨⟨j,fun x hx => ⟨hc,a x hx⟩⟩,fun x hx => ⟨⟨hc,a x hx⟩,g,t x hx⟩,l,m⟩ ⟨k,b⟩).lifts

/-! ## Collect -/

theorem ready (hc : c.Fits)
    (fog : ∀ {n p}, Pairing.Foggy n p → (∀ t ∈ delta, c.Distant (p t)) →
      ∀ i ψ, FogCap haze n 1 (fun t => branch false (p t) i ψ)) :
    Ready c team where
  laws := {
    regular := fun a => Data.regular ⟨hc,a⟩
    joint := fun j a => Family.joint_ok ⟨j,fun x hx => ⟨hc,a x hx⟩⟩
    near := fun a b d i => Data.diff ⟨hc,a⟩ ⟨hc,b⟩ d (present_false i)
    shift := fun t a i => Data.shift_at (primary:=false) ⟨hc,a⟩ t (present_false i)
    fog := fog
    doublet := doublet hc
    uniform := uniform hc
  }
  good a := Data.good ⟨hc,a⟩
  unmod a := Data.unmod ⟨hc,a⟩
  perturb := perturb hc
  liftStress := liftStress hc
  stress := stress hc
  secant := secant hc
  dye g := ⟨dye,dyeLaws hc g⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Flow
