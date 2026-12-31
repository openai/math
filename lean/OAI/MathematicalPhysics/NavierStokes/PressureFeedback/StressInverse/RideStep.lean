module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Estimates


open OAI.Analysis.AsymptoticField SeparatedParameters
open SmoothRepresentative OAI.Analysis.PotentialTheory.BiotSavart
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.StressInverse

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

set_option autoImplicit false

namespace ProbeBudget.Ride
variable [Scale] [Params] {d : ProbeBudget} {χ : 𝓡 → 𝓡}
  [HarmonicTransfer.FarApart] [NearlyInternal.ColKernelTheory]

/-! ## Renewal -/

section Renewal

variable {m f : Vec} {g : AsymptoticVector3 → AsymptoticVector3}

/-- Identify impulses against global renewal by prefix uniqueness. -/
lemma impulse (c : d.Climate) (hc : d.Tone χ) (ne : d.tier ≠ .E)
    (hm : d.Renewal m f g)
    {t} (ht : t ∈ d.U) (hle : t ≤ d.taperStart)
    {n I} (ho : OpenRep I) (hs : uIcc d.launch t ⊆ I)
    (hr : RegularOn n (d.over I)) (hi : MovingDomain.Inside (d.over I) d.K n)
    (hl : d.Loaded n g) (hd : d.Drives n f (d.through t)) :
    EqOn n m (d.through t) ∧ EqOn (d.light n) (d.light m) (d.through t) := by
  have sub : d.over (I ∩ d.U) ⊆ d.over I :=
    fun _ hp => ⟨hp.1, hp.2.1.1, hp.2.2⟩
  have h₁ : Forward.Margin d t (I ∩ d.U) n :=
    ⟨fun _ h => ⟨hs h, c.timing.reach ht h⟩, inter_subset_right,
      ho.inter c.open_U, hr.mono sub, hi.mono sub⟩
  have h₂ : Forward.Margin d t (I ∩ d.U) m :=
    ⟨h₁.span, h₁.sub, h₁.op, (hm.ship.reg c).mono inter_subset_left,
      hm.ship.inside.mono inter_subset_left⟩
  suffices h : EqOn (n - m) 0 (d.through t) by
    have e : EqOn n m (d.through t) := fun _ hp => sub_eq_zero.mp (h hp)
    exact ⟨e, fun p hp => c.light_congr p.2 (fun _ hy => e ⟨hy, hp.2⟩)⟩
  refine Forward.zero (a := 0) c hc ne (h₁.diff h₂) ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    exact sub_eq_zero.mpr (c.move.eq_of_oneForm hx ((hl x hx).trans (hm.loaded x hx).symm))
  · intro p hp
    have nh := (h₁.inlage c).op.isOpen.mem_nhds (x := p) ⟨hp.1, h₁.span hp.2.1, hp.2.2⟩
    have le := hp.2.1.2.trans (max_le (c.timing.before.trans d.act_le_start) hle)
    have one := hc.one _ (c.time hp.1) le
    refine Line.diff (a := f) c ?_ ?_ (h₁.reg.regAt nh) (h₂.reg.regAt nh)
      (h₁.boat hp.2.1) (h₂.boat hp.2.1)
    · rw [Line, one, one_smul]; exact hd p hp
    · rw [Line, one, one_smul]; exact hm.drives p ⟨hp.1, le, hp.2.2⟩

/-- For any regular compact n solving the impulse lift of the test
velocity, the swirl difference is constant and hence zero on the
prefix; this identifies the velocity there. -/
lemma identify {v h n t} (c : d.Climate) (hf : d.Ship f) (hv : d.Tracks v h f g (d.through t))
    (hr : RegularOn n d.D) (hi : MovingDomain.Inside d.D d.K n)
    (hl : d.Loaded n g)
    (he : EqOn (MovingDomain.haul d.Y n) (fun p => MovingDomain.swirlDrive d.Y v p + f p) d.D) :
    EqOn v (d.light n) (d.through t) := by
  let diff := MovingDomain.swirl d.Y v - MovingDomain.swirl d.Y n
  have iff {p} (hp : p ∈ d.D) :
      diff p = 0 ↔ MovingDomain.curlY d.Y v p = MovingDomain.curlY d.Y n p :=
    sub_eq_zero.trans (c.move.swirl_eq_iff (hv.current.regAt hp)
      (hr.regAt (c.move.nhds hp)) hp)
  have rn := c.move.reg_swirl hr
  have rv := c.move.reg_swirl hv.current.reg
  have cin := hi.curlY c.layout.complement (Y := d.Y)
  have inside : MovingDomain.Inside d.D d.K diff := by
    intro p hp hn
    by_contra hk
    apply hn
    rw [iff hp, hv.current.inside.eq_zero hp hk, cin.eq_zero hp hk]
  have start x (hx : x ∈ d.era) : diff (d.launch, x) = 0 := by
    apply sub_eq_zero.mpr
    rw [hv.start.swirl_eq hx]
    exact (ccurl_congr (Filter.mem_of_superset (c.open_era.isOpen.mem_nhds hx)
      fun y hy => hl y hy)).symm
  have zero p (hp : p ∈ d.through t) : MovingDomain.dot diff p = 0 := by
    have nh := c.move.nhds hp.1
    have drive := (c.move.dot_swirl_drive_iff hv.current.reg
      ((hf.reg c).regAt nh) hp.1).mpr (hv.evolution p hp)
    refine ((rv.regAt nh).cdr.dirDerivWithin_sub (rn.regAt nh).cdr _).trans (sub_eq_zero.mpr ?_)
    change MovingDomain.dot _ _ = MovingDomain.dot _ _
    rw [drive, c.move.dot_swirl_drive hr hp.1, ← MovingDomain.haul_swirl d.Y n]
    apply MovingDomain.labelCurl_congr
    exact Filter.mem_of_superset nh fun q hq =>
      congrArg ((MovingDomain.frame d.Y q)ᵀ *ᵥ ·) (he hq).symm
  have curl p (hp : p ∈ d.through t) : MovingDomain.curlY d.Y v p = MovingDomain.curlY d.Y n p := by
    rw [← iff hp.1, ← norm_le_zero_iff]
    have u := c.time hp.1
    refine trace_blank c.layout.inlage (rv.sub rn) inside (c.timing.norm_sub u c.timing.start)
      (fun _ => c.timing.reach u) hp.1 le_rfl ?_ ?_
    · exact fun hx => norm_le_zero_iff.mpr (start _ hx)
    · exact fun s hs hq => norm_le_zero_iff.mpr
        (zero _ ⟨hq, uIcc_subset_uIcc_left hp.2.1 hs, mem_univ _⟩)
  obtain ⟨light, -, e⟩ := c.move.of_impulse c.layout.inlage.slice (c.layout.inlage.lading hr hi) cin
  rw [c.pull_light]
  intro p hp
  exact (hv.current.velocity p.1).eq_of_curl (light.velocity p.1)
    (fun _ hx => hv.zero ⟨hx, hp.2.1, mem_univ _⟩)
    (fun _ hx => (curl _ ⟨hx, hp.2.1, mem_univ _⟩).trans (e hx).symm) hp.1

/-- Lift velocity to an impulse so we can apply prefix uniqueness. -/
lemma velocity [EpochAPI] (c : d.Climate) (hc : d.Tone χ) (ne : d.tier ≠ .E)
    (hg : d.Seed g) (hf : d.Ship f) (hm : d.Renewal m f g)
    {t} (ht : t ∈ d.U) (hle : t ≤ d.taperStart) {v h} (hv : d.Tracks v h f g (d.through t)) :
    EqOn v (d.light m) (d.through t) := by
  have inside : MovingDomain.Inside d.D d.K (MovingDomain.swirlDrive d.Y v) :=
    c.ribbon.inside.of_imp fun _ _ e => by rw [d.swirl_B, e, Matrix.zero_mulVec]
  let n := green d d.launch g (fun p => MovingDomain.swirlDrive d.Y v p + f p)
  obtain ⟨hr, hi, he⟩ := green_leg c c.launch hg
    ((c.move.reg_swirlDrive hv.current.reg).add (hf.reg c)) (inside.add hf.inside)
  have hl : d.Loaded n g := (green_pin c c.launch).loaded
  have id := identify c hf hv hr hi hl he
  have hd : d.Drives n f (d.through t) := by
    intro p hp
    refine (he hp.1).trans ?_
    beta_reduce
    rw [d.swirl_B, id hp, add_comm]
  exact id.trans (impulse c hc ne hm ht hle OpenRep.univ (subset_univ _)
    (hr.mono inter_subset_left) (hi.mono inter_subset_left) hl hd).2

lemma renewable [AwakeAPI] [EpochAPI]
    (c : d.Climate) (hc : d.Tone χ) (hk : d.tier = .K) : d.Renewable := by
  have ne : d.tier ≠ .E := hk ▸ by decide
  have renew {g f} (hg : d.Seed g) (hf : d.Ship f) : ∃ m, d.Renewal m f g := by
    obtain ⟨m, r, pin⟩ := solve c hc c.launch (Forward.ready c hc ne) hg hf
    have l := r.toShip.light_glass c
    refine ⟨m, r.toShip, l.filed, l.lit, pin.loaded, fun p hp => ?_⟩
    rw [r.eqn _ hp.1, hc.one _ (c.time hp.1) hp.2.1, one_smul]
  refine ⟨renew, impulse c hc ne, velocity c hc ne, ?_⟩
  intro f g hg hf v h hv
  obtain ⟨m, hm⟩ := renew hg hf
  have eq := velocity c hc ne hg hf hm c.timing.pier_mem
    (c.timing.pier_act.le.trans d.act_le_start) hv
  intro k hk
  refine (hm.starry k hk).congr (c.fit hk).stable (eq.mono ?_)
  intro p hp
  exact ⟨(c.fit hk).sub hp,
    (uIcc_of_le c.timing.pier).ge ⟨(c.epoch.launch hk).ge.trans hp.1.1, c.sky_time hk hp.1⟩,
    mem_univ _⟩

end Renewal

/-! ## Pricing and putting the contracts together -/

variable {a m : Vec} {C : ℝ}

/-- Real estimate for the auxiliary solve. In tier E use
the stretch tariff. -/
lemma well_bound (c : d.Climate) (hc : d.Tone χ)
    (ha : d.Well a C) (h : d.Rider χ m a) (pin : d.Fastened m) :
    ∀ p ∈ d.D, ‖m p‖ ≤ d.tier.G ^ 4 * (d.stretch p.1 * C) := by
  have nn : 0 ≤ C := by
    simpa [c.stretch_one c.timing.done_days] using (ha.day _ c.timing.done_mem).nonneg
  have src p (hp : p ∈ d.D) := (ha.day _ (c.time hp)).bound (c.ok.day_mem hp)
  by_cases he : d.tier = .E
  · have tr := Mixed.tariff c c.timing.done_mem (.inr ⟨rfl, .inr rfl⟩)
    have z : Pin d d.done 0 m := by
      intro x hx i
      unfold base
      split
      next hi => subst i; exact pin.done he x hx
      next hi => exact pin.launch he x hx ⟨i, hi⟩
    exact Mixed.estimate c hc he tr h nn (Mixed.entry_zero c tr z nn) src
  · simp only [stretch_other he, one_mul] at src ⊢
    exact Forward.estimate c hc he h (pin.zero he) nn (fun p hp =>
      .late (src p hp) (fun ht => (ha.late he).eq_zero hp (fun h => ht h.2.1)))

/-- Real bound upgrades to day prices. -/
lemma invoice (c : d.Climate) (hc : d.Tone χ) (h : d.Rider χ m a)
    {t} (ht : t ∈ d.U) (ha : MovingDomain.LineExtensionBound (d.L.day t) a C)
    (real : ∀ p ∈ (d.L.day t).dom, ‖m p‖ ≤ d.tier.G ^ 4 * C) :
    MovingDomain.LineExtensionBound (d.L.day t) m (d.tier.rate 1 * C) ∧
    MovingDomain.LineExtensionBound (d.L.day t) (MovingDomain.dot m) (d.tier.rate 1 * C) := by
  have nn := ha.nonneg
  obtain ⟨u, v⟩ := upgrade c hc h ht (ha.mono (by trop [nn, four, d.tier.G_large])) real
  exact ⟨u.mono (by ratify d.tier [nn]), v.mono (by ratify d.tier [nn])⟩

lemma post (c : d.Climate) (hc : d.Tone χ) (h : d.Rider χ m a)
    (ha : MovingDomain.LineExtensionBound d.L a C)
    (real : ∀ p ∈ d.D, ‖m p‖ ≤ d.tier.G ^ 4 * C) :
    Post d.L (1, 0) 1 m (d.tier.rate 1 * C) := by
  have day (t) (ht : t ∈ d.U) :=
    invoice c hc h ht (ha.day t) fun p hp => real p hp.1
  have nn : 0 ≤ d.tier.rate 1 * C := by trop [ha.nonneg]
  refine Post.make c.sheet (.of_days c.ok nn h.filed.ni fun t ht => (day t ht).1) ?_
  rw [one_mul]
  exact .of_days c.ok nn ((h.filed.reg c.sheet).cds_univ c.op.isOpen [(1, 0)]).ni
    (fun t ht => (day t ht).2)

/-- The main a posteriori test. In tier E use the flat tariff. -/
lemma check (c : d.Climate) (hc : d.Tone χ) (h : d.Check χ m a C) :
    Post d.L (1, 0) 1 m (d.tier.rate 1 * C) := by
  have nn := h.loan.nonneg
  apply post c hc h.rider h.loan
  by_cases he : d.tier = .E
  · have tr := Mixed.tariff c c.timing.done_mem (.inr ⟨rfl, .inl rfl⟩)
    have ent x (hx : x ∈ d.era) : Mixed.Entry d d.done (fun _ => 1) m C x := by
      intro i
      dsimp only
      rw [base, mul_one]
      split
      next hi =>
        subst i
        rw [flare_two, c.stretch_one c.timing.done_days, one_pow, one_mul]
        exact h.done he x hx
      next hi =>
        rw [flare_h hi, stretch_E he, ← div_eq_inv_mul]
        exact h.launch he x hx ⟨i, hi⟩
    simpa only [one_mul] using Mixed.estimate c hc he tr h.rider nn ent
      (fun _ hq => by rw [one_mul]; exact h.loan.bound hq)
  · exact Forward.estimate c hc he h.rider (h.zero he) nn
      (fun p hp => ⟨h.loan.bound hp, h.early he p hp⟩)

variable [AwakeAPI] [EpochAPI]

lemma run (c : d.Climate) (hc : d.Tone χ) (ha : d.Ship a) :
    ∃ m, d.Rider χ m a ∧ d.Fastened m := by
  by_cases he : d.tier = .E
  · have anchor : d.Anchor d.done :=
      ⟨c.timing.done_mem, .inr (he ▸ by decide)⟩
    obtain ⟨m, r, pin⟩ := solve c hc anchor (Mixed.ready c hc he anchor.time) seed_zero ha
    refine ⟨m, r, (fun h => (h he).elim), fun _ x hx i => ?_, fun _ x hx => ?_⟩
    · simpa [base, i.2] using pin x hx i
    · simpa [base] using pin x hx 2
  · obtain ⟨m, r, pin⟩ := solve c hc c.launch (Forward.ready c hc he) seed_zero ha
    exact ⟨m, r, (fun _ => pin.unloaded c), (fun h => (he h).elim), fun h => (he h).elim⟩

theorem driving (c : d.Climate) (hc : d.Tone χ) : d.Driving χ where
  run := run c hc
  check := check c hc
  aux {a C} ha := by
    obtain ⟨m, r, pin⟩ := run c hc ha.toShip
    have day (t) (ht : t ∈ d.U) :
        MovingDomain.LineExtensionBound (d.L.day t) m (d.stretch t * (d.tier.rate 1 * C)) ∧
        MovingDomain.LineExtensionBound (d.L.day t)
          (MovingDomain.dot m) (d.stretch t * (d.tier.rate 1 * C)) := by
      rw [mul_left_comm]
      refine invoice c hc r ht (ha.day t ht) fun p hp => ?_
      rw [c.stretch_same ht hp.2]
      exact well_bound c hc ha r pin p hp.1
    have supp (ne : d.tier ≠ .E) := Forward.support c hc ne ha r (pin.zero ne)
    exact ⟨m, ⟨r.toShip, (fun t ht => (day t ht).1), (fun ne => (supp ne).1),
      fun hp => (supp (hp ▸ by decide)).2 hp⟩, r, pin, fun t ht => (day t ht).2⟩
  straight he {_ _} ha hl hs := by
    obtain ⟨m, r, pin⟩ := solve c hc c.launch (Mixed.ready c hc he c.timing.start) seed_zero ha
    refine ⟨m, r, pin.unloaded c, post c hc r hl ?_⟩
    have tr := Mixed.thin_tariff c c.timing.start
    intro p hp
    exact (Mixed.estimate c hc he tr r hl.nonneg (Mixed.entry_zero c tr pin hl.nonneg)
      (fun q hq => by rw [Mixed.thin, stretch_E he, ← div_eq_inv_mul]; exact hs q hq) p hp).trans
        (by trop [hl.nonneg, c.stretch_lo (c.time hp)])
  tour he {_ _ _ _ _} h := Mixed.tour c he h

end ProbeBudget.Ride

public theorem stepDriver [NearlyInternal.ColKernelTheory]
    [AwakeAPI] [EpochAPI] : WStep (HarmonicTransfer.FarApart) (: Driver) := by
  filter_upwards
  intros
  refine ⟨fun c _ => ProbeBudget.Ride.driving c, fun c => ?_⟩
  obtain ⟨_, hc⟩ := c.tone
  exact ProbeBudget.Ride.renewable c hc

end PressureFeedback.StressInverse

end

end OAI.MathematicalPhysics.NavierStokes
