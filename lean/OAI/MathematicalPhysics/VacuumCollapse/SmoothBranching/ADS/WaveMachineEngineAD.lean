module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Gauze
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice

/-!
# Analytic calculus on wallets

The spaces here need not be finite dimensional, nor must every element
have a finite price. Also, we often need estimates not just in price,
but with respect to a *wallet* (e.g., respecting a width or certain
stronger constraints). To support precise linearization in this setting
we give a small analytic calculus on top of `ArcTheory`.

* `ArcBall W p f`: an arc contained in a wallet ball of price `p`.
  Taylor coefficients exist with wallet bounds, by interpolation.
* `OnBall W V a b f o`: holomorphic from a wallet ball into a wallet
  ball. This is a useful package for doing calculus. Derivatives are
  just `difZ` on directions of finite W cost; they satisfy the usual
  linearity, bounds and chain rule. We have sharp quadratic and secant
  remainder estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Wave Filter Set
variable [Zoom]
variable {E F : Type}
variable [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Gauze E]
variable [AddCommGroup F] [Module K F] [Prices F] [Arcs F] [Gauze F]

/-! ## Arc algebra -/

namespace ZoomCalc

namespace Arc

variable {f g : K → E}

theorem gadd (hf : Arc f) (hg : Arc g) : Arc (fun t => f t + g t) :=
  Gauze.arc fun e => by simpa only [e.add] using (e.arc hf).add (e.arc hg)

theorem gneg (hf : Arc f) : Arc (fun t => - f t) :=
  Gauze.arc fun e => by simpa only [e.neg] using (e.arc hf).neg

theorem gsub (hf : Arc f) (hg : Arc g) : Arc (fun t => f t - g t) :=
  Gauze.arc fun e => by simpa only [e.sub] using (e.arc hf).sub (e.arc hg)

theorem gsmul {c : K → K} (hc : Arc c) (hf : Arc f) : Arc (fun t => c t • f t) :=
  Gauze.arc fun e => by simpa only [e.smul] using hc.smul (e.arc hf)

theorem gsum {ι : Type*} {s : Finset ι} {f : K → ι → E}
    (h : ∀ i ∈ s, Arc (fun t => f t i)) : Arc (fun t => ∑ i ∈ s, f t i) :=
  Gauze.arc fun e => by simpa only [e.sum] using Arc.sum (fun i hi => e.arc (h i hi))

theorem gline (x v : E) : Arc (fun t => x + t • v) := .gadd (.const _) (.gsmul .id (.const _))

theorem gcomp [ArcTheory] {c : K → K} (hf : Arc f) (hc : Arc c) (hm : MapsTo c delta delta) :
    Arc (fun t => f (c t)) :=
  Gauze.arc fun e => (e.arc hf).comp hc hm

end Arc

instance (priority := 3) [ArcTheory] : ArcLimitZ E where
  arc hs h := Gauze.arc fun e => arc_of_convs (fun n => e.arc (hs n)) fun t ht => e.convs (h t ht)

namespace Hol

variable {A : Type} [Arcs A] {f g : A → E} {S : Set A}

theorem gadd (hf : Hol f S) (hg : Hol g S) : Hol (fun t => f t + g t) S :=
  fun _ ha hm => (hf ha hm).gadd (hg ha hm)

theorem gneg (hf : Hol f S) : Hol (fun t => - f t) S := fun _ ha hm => (hf ha hm).gneg

theorem gsub (hf : Hol f S) (hg : Hol g S) : Hol (fun t => f t - g t) S :=
  fun _ ha hm => (hf ha hm).gsub (hg ha hm)

theorem gsmul {c : A → K} (hc : Hol c S) (hf : Hol f S) : Hol (fun t => c t • f t) S :=
  fun _ ha hm => (hc ha hm).gsmul (hf ha hm)

theorem gsum {ι : Type*} {s : Finset ι} {f : A → ι → E}
    (h : ∀ i ∈ s, Hol (fun t => f t i) S) : Hol (fun t => ∑ i ∈ s, f t i) S :=
  fun _ ha hm => Arc.gsum fun i hi => h i hi ha hm

end Hol
end ZoomCalc

namespace Wave.Wallet

omit [Arcs E] [Gauze E]

variable {W : Wallet E} {p : ℝ} {o x v : E}

theorem add_mem_ball (hx : x ∈ W.ball p o) (hv : W p v) : x + v ∈ W.ball p o := by
  rw [← ball_congr hx, mem_ball, add_sub_cancel_left]
  exact hv

theorem diff_mem (hx : x ∈ W.ball p o) {y} (hy : y ∈ W.ball p o) : W p (x-y) :=
  (mem_ball.mp hx).sub_trans (mem_ball.mp hy).sub_symm

end Wave.Wallet

namespace Wave.Engine

variable {W : Wallet E} {V : Wallet F} {p q : ℝ}

/-! ## Taylor on a wallet ball -/

/-- Approximating observed scalar data uniformly by elements at every
slightly weaker wallet price yields an exact element. -/
theorem realize (f : Eye E K → K)
    (h : ∀ q, q < p → ∀ r, ∃ x, W q x ∧ ∀ e, Price r (f e - e x)) :
    ∃ x, W p x ∧ ∀ e, e x = f e := by
  obtain ⟨q, _, hq, ht⟩ := exists_seq_strictMono_tendsto p
  choose s hs he using fun n => h _ (hq n) n
  have he' (r) : ∀ᶠ n in atTop, ∀ e, Price r (e (s n) - f e) :=
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)).mono fun n hn e =>
      (he n e).sub_symm.mono hn
  have hc : PriceCauchy s := priceCauchy_of_succ fun r =>
    (((tendsto_add_atTop_nat 1).eventually (he' r)).and (he' r)).mono
      fun _ hn => Gauze.price fun e => by rw [e.sub]; exact (hn.1 e).sub_trans (hn.2 e).sub_symm
  obtain ⟨x, hx⟩ := hc.complete
  exact ⟨x, .close fun _ hr => .limit hx
      ((ht.eventually (le_mem_nhds hr)).mono fun n h => (hs n).mono h),
    fun e => (e.convs hx).uniq fun r => (he' r).mono fun _ h => h e⟩

/-- An arc affordable at every point. -/
structure ArcBall (W : Wallet E) (p : ℝ) (f : K → E) : Prop where
  arc : Arc f
  bound : ∀ t ∈ delta, W p (f t)

section
variable [ArcTheory]

namespace ArcBall

variable {f : K → E} {t : K}

/-- The quotient error at zero, uniformly in scalar observations. -/
private theorem scalar_error {h : K → K} (ha : Arc h) (hb : ∀ s ∈ delta, Price p (h s))
    (ht : t ∈ delta) (ht0 : t ≠ 0) (hq : Price q t) :
    Price (p+q) (t⁻¹ • (h t - h 0) - difZ h 0 1) := by
  have g := ha.shift.price_sub (ha.price_shift hb) ht zero_mem_delta
    (q := q) (by rw [sub_zero]; exact hq)
  simpa only [shiftZ, slopeZ_zero, slopeZ_of_ne _ _ _ ht0, smul_eq_mul, mul_one, zero_add] using g

/-- Derivative by interpolation. -/
private theorem zero_deriv (h : ArcBall W p f) : ∃ x, W p x ∧ HasDifZ f 0 1 x := by
  let g (e : Eye E K) (s) := e (f s)
  have ha (e) : Arc (g e) := e.arc h.arc
  have hb (e) : ∀ s ∈ delta, Price p (g e s) := fun s hs => e.price (h.bound s hs).price
  have hx : ∃ x, W p x ∧ ∀ e : Eye E K, e x = difZ (g e) 0 1 := by
    refine realize _ fun q hq r => ?_
    obtain ⟨n, u, c, hu, hc, he⟩ :=
      arc_interp_coeffZ ha (fun s hs => ⟨p, fun e => hb e s hs⟩) (sub_pos.mpr hq) r 1
    simp only [coeffZ_one] at he
    simp only [Nat.cast_one, one_mul, neg_sub] at hc
    refine ⟨∑ j, c j • f (u j), .sum (fun j _ => ?_), fun e => ?_⟩
    · have := (h.bound _ ((hu j).high (sub_pos.mpr hq))).smul (hc j)
      rwa [sub_add_cancel] at this
    · simp only [e.sum, e.smul]
      exact he e
  obtain ⟨x, hx, he⟩ := hx
  refine ⟨x, hx, fun q => ⟨max (q-p) 1, fun s hs hs0 => Gauze.price fun e => ?_⟩⟩
  rw [e.sub, e.smul, e.sub, smul_eq_mul (a := s), mul_one, zero_add, he]
  have := scalar_error (ha e) (hb e) (hs.high (lt_max_of_lt_right zero_lt_one))
    hs0 (hs.mono (le_max_left ..))
  rwa [add_sub_cancel] at this

theorem comp (h : ArcBall W p f) {g : K → K} (hg : Arc g) (hm : MapsTo g delta delta) :
    ArcBall W p (fun t => f (g t)) :=
  ⟨h.arc.gcomp hg hm, fun _ ht => h.bound _ (hm ht)⟩

theorem line (h : ArcBall W p f) (ht : t ∈ delta) :
    ArcBall W p (fun s => f (t + s • (1 : K))) :=
  h.comp (.gline ..) fun _ hs => by
    rw [smul_eq_mul, mul_one]
    exact (mem_delta.mp ht).add (mem_delta.mp hs)

private theorem deriv_point (h : ArcBall W p f) (ht : t ∈ delta) :
    W p (difZ f t 1) ∧ HasDifZ f t 1 (difZ f t 1) := by
  obtain ⟨_, hx, hd⟩ := (h.line ht).zero_deriv
  have hd' := hasDifZ_line_iff.mp hd
  rw [hd'.difZ]
  exact ⟨hx, hd'⟩

theorem hasDifZ (h : ArcBall W p f) (ht : t ∈ delta) :
    HasDifZ f t 1 (difZ f t 1) := (h.deriv_point ht).2

theorem eye_difZ (h : ArcBall W p f) (e : Eye E K) (ht : t ∈ delta) :
    e (difZ f t 1) = difZ (fun s => e (f s)) t 1 :=
  (e.hasDifZ (h.hasDifZ ht)).difZ.symm

theorem deriv (h : ArcBall W p f) :
    ArcBall W p (fun s => difZ f s 1) :=
  ⟨Gauze.arc fun e =>
    ((e.arc h.arc).hol.arc_difZ .delta .id (.const 1) (fun _ => id)).congr
      fun _ ht => (h.eye_difZ e ht).symm,
    fun _ ht => (h.deriv_point ht).1⟩

theorem iter (h : ArcBall W p f) (n : ℕ) :
    ArcBall W p (fun s => iterZ n f s (fun _ => 1)) := by
  induction n with
  | zero => simpa only [iterZ_zero] using h
  | succ n ih =>
    simp only [iterZ_succ]
    exact ih.deriv

theorem coeff (h : ArcBall W p f) (n : ℕ) : W p (coeffZ f n) :=
  ((h.iter n).bound _ zero_mem_delta).smul0 (by
    simpa only [map_inv₀, map_natCast] using Price.real ((n.factorial : ℝ)⁻¹))

theorem eye_iter (h : ArcBall W p f) (e : Eye E K) (ht : t ∈ delta) (n : ℕ) :
    e (iterZ n f t (fun _ => 1)) =
      iterZ n (fun s => e (f s)) t (fun _ => 1) := by
  induction n generalizing t with
  | zero => rw [iterZ_zero, iterZ_zero]
  | succ n ih =>
    rw [iterZ_succ, iterZ_succ, (h.iter n).eye_difZ e ht]
    exact difZ_congr ((mem_nhdsZ.mpr (WideZ.delta.near ht)).mono fun _ => ih) _

theorem eye_coeff (h : ArcBall W p f) (e : Eye E K) (n : ℕ) :
    e (coeffZ f n) = coeffZ (fun s => e (f s)) n := by
  rw [coeffZ, e.smul, h.eye_iter e zero_mem_delta]
  rfl

theorem convs (h : ArcBall W p f) (ht : t ∈ delta) :
    Convs (fun n => ∑ i ∈ Finset.range n, t^i • coeffZ f i) (f t) := by
  obtain ⟨q, hq, ht⟩ := mem_delta.mp ht
  intro r
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((r-p)/q))] with n hn
  apply Price.sub_symm
  apply Gauze.price
  intro e
  simp only [e.sub, e.sum, e.smul, h.eye_coeff]
  exact ((e.arc h.arc).price_sub_sum_range
    (fun s hs => e.price (h.bound s hs).price) hq ht n).mono
    (sub_le_iff_le_add'.mp ((div_le_iff₀ hq).mp hn))

theorem taylor (h : ArcBall W p f) (hq : 0 < q) (ht : Price q t) (n : ℕ) :
    W (p+n*q) (f t - ∑ i ∈ Finset.range n, t^i • coeffZ f i) := by
  apply Wallet.val.limit ((h.convs (ht.high hq)).limZ.sub (.const _)).convs
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [← Finset.sum_Ico_eq_sub _ hm]
  apply Wallet.val.sum
  intro i hi
  refine ((h.coeff i).smul (ht.pow i)).mono (le_trans ?_ (add_comm ..).le)
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Finset.mem_Ico.mp hi).1) hq.le) p

theorem first (h : ArcBall W p f) (hq : 0 < q) (ht : Price q t) :
    W (p+q) (f t - f 0) := by
  simpa using h.taylor hq ht 1

theorem second (h : ArcBall W p f) (hq : 0 < q) (ht : Price q t) :
    W (p+2*q) (f t - f 0 - t • difZ f 0 1) := by
  simpa [Finset.sum_range_succ, coeffZ_one, sub_sub] using h.taylor hq ht 2

end ArcBall

/-- Relative-center form. -/
theorem arc_wallet_jet {f : K → E} (hf : Arc f) {x : E}
    (hm : MapsTo f delta (W.ball p x)) :
    HasDifZ f 0 1 (difZ f 0 1) ∧ W p (difZ f 0 1) ∧
    ∀ ⦃q : ℝ⦄, 0 < q → ∀ ⦃t : K⦄, Price q t →
      W (p+q) (f t - f 0) ∧ W (p+2*q) (f t - f 0 - t • difZ f 0 1) := by
  let g (t) := f t - x
  have hg : ArcBall W p g := ⟨hf.gsub (.const _), fun _ ht => hm ht⟩
  have hd : HasDifZ f 0 1 (difZ g 0 1) := by
    have he : f = fun t => g t + x := funext fun _ => (sub_add_cancel ..).symm
    exact he.symm ▸ (by simpa only [add_zero] using (hg.hasDifZ zero_mem_delta).add (.const x))
  rw [hd.difZ]
  refine ⟨hd, hg.deriv.bound 0 zero_mem_delta, fun _ hq t ht => ?_⟩
  rw [← show g t - g 0 = f t - f 0 from sub_sub_sub_cancel_right ..]
  exact ⟨hg.first hq ht, hg.second hq ht⟩

end

/-! ## Calculus on a wallet ball -/

/-- Holomorphic from a wallet ball to a wallet ball. -/
structure OnBall (W : Wallet E) (V : Wallet F) (a b : ℝ) (f : E → F) (o : E) : Prop where
  hol : Hol f (W.ball a o)
  bound : ∀ x ∈ W.ball a o, V b (f x - f o)

namespace OnBall

variable {a b : ℝ} {f : E → F} {o x y v w : E}

section
omit [Gauze E] [Gauze F]

theorem of_bound (hf : Hol f (W.ball a o)) (hb : ∀ x ∈ W.ball a o, V b (f x)) :
    OnBall W V a b f o :=
  ⟨hf, fun _ hx => (hb _ hx).sub (hb _ Wallet.ball_self)⟩

theorem weaken (h : OnBall W V a b f o) {b'} (hb : b' ≤ b) : OnBall W V a b' f o :=
  ⟨h.hol, fun _ hx => (h.bound _ hx).mono hb⟩

theorem mapsTo (h : OnBall W V a b f o) : MapsTo f (W.ball a o) (V.ball b (f o)) :=
  fun _ => h.bound _

theorem coarse (h : OnBall W V a b f o) (hx : x ∈ W.ball a o) (hy : y ∈ W.ball a o) :
    V b (f x - f y) :=
  (h.bound _ hx).sub_trans (h.bound _ hy).sub_symm

theorem center (h : OnBall W V a b f o) (hx : x ∈ W.ball a o) : OnBall W V a b f x :=
  ⟨(Wallet.ball_congr hx).symm ▸ h.hol, fun _ hy => h.coarse (Wallet.ball_congr hx ▸ hy) hx⟩

theorem comp {G : Type} [AddCommGroup G] [Module K G] [Prices G] [Arcs G]
    {U : Wallet G} {c} {g : F → G}
    (hg : OnBall V U b c g (f o)) (hf : OnBall W V a b f o) :
    OnBall W U a c (fun x => g (f x)) o :=
  ⟨hg.hol.comp hf.hol hf.mapsTo, fun _ hx => hg.bound _ (hf.mapsTo hx)⟩

end

section
omit [Gauze E]
variable {g : E → F}

theorem add (hf : OnBall W V a b f o) (hg : OnBall W V a b g o) :
    OnBall W V a b (fun x => f x + g x) o :=
  ⟨hf.hol.gadd hg.hol, fun _ hx => by
    rw [add_sub_add_comm]; exact (hf.bound _ hx).add (hg.bound _ hx)⟩

theorem sub (hf : OnBall W V a b f o) (hg : OnBall W V a b g o) :
    OnBall W V a b (fun x => f x - g x) o :=
  ⟨hf.hol.gsub hg.hol, fun _ hx => by
    rw [sub_sub_sub_comm]; exact (hf.bound _ hx).sub (hg.bound _ hx)⟩

end

variable [ArcTheory]

theorem line (h : OnBall W V a b f o) (hx : x ∈ W.ball a o) (hv : W a v) :
    HasDifZ f x v (difZ f x v) ∧ V b (difZ f x v) ∧
    ∀ ⦃q : ℝ⦄, 0 < q → ∀ ⦃t : K⦄, Price q t →
      V (b+q) (f (x + t • v) - f x) ∧
      V (b+2*q) (f (x + t • v) - f x - t • difZ f x v) := by
  have hm : MapsTo (fun t => x + t • v) delta (W.ball a o) := by
    rw [← Wallet.ball_congr hx]
    intro t ht
    rw [Wallet.mem_ball, add_sub_cancel_left]
    exact hv.smul0 (mem_delta.mp ht).price
  have g := arc_wallet_jet (h.hol (.gline x v) hm) (fun _ ht => h.mapsTo (hm ht))
  simpa only [difZ_line, hasDifZ_line_iff, zero_smul, add_zero] using g

/-- With arbitrary (even negative) relative price on `v`. -/
theorem jet (h : OnBall W V a b f o) (hx : x ∈ W.ball a o) (hv : W (a+p) v) :
    HasDifZ f x v (difZ f x v) ∧ V (b+p) (difZ f x v) ∧
    (0 < p → V (b+p) (f (x+v) - f x) ∧ V (b+2*p) (f (x+v) - f x - difZ f x v)) := by
  have hv' := hv.smul (.mon (-p))
  rw [add_comm a, neg_add_cancel_left, mon_neg] at hv'
  obtain ⟨hd, hb, hr⟩ := h.line hx hv'
  have hd' := hd.dir_smul (mon p)
  rw [smul_inv_smul₀ (mon_pos _).ne'] at hd'
  rw [hd'.difZ]
  refine ⟨hd', (add_comm p b) ▸ hb.smul (.mon p), fun hp => ?_⟩
  simpa only [smul_inv_smul₀ (mon_pos p).ne'] using hr hp (.mon p)

theorem hasDifZ (h : OnBall W V a b f o) (hx : x ∈ W.ball a o) (hv : W.Has v) :
    HasDifZ f x v (difZ f x v) :=
  let ⟨p, hp⟩ := hv
  (h.jet hx (p := p-a) (by rwa [add_sub_cancel])).1

theorem derivative (h : OnBall W V a b f o) (hx : x ∈ W.ball a o) (hv : W p v) :
    V (b+(p-a)) (difZ f x v) :=
  (h.jet hx (p := p-a) (by rwa [add_sub_cancel])).2.1

theorem difZ_smul (h : OnBall W V a b f o) (hx : x ∈ W.ball a o) (hv : W.Has v) (c : K) :
    difZ f x (c • v) = c • difZ f x v :=
  ((h.hasDifZ hx hv).dir_smul c).difZ

theorem lip (h : OnBall W V a b f o) (hx : x ∈ W.ball a o) (hy : y ∈ W.ball a o)
    (hp : W p (x-y)) : V (b+(p-a)) (f x - f y) := by
  rcases le_or_gt (p-a) 0 with he | he
  · exact (h.coarse hx hy).mono (add_le_of_nonpos_right he)
  have g := ((h.jet hy (p := p-a) (v := x-y) (by rwa [add_sub_cancel])).2.2 he).1
  rwa [add_sub_cancel] at g

theorem remainder (h : OnBall W V a b f o) (hx : x ∈ W.ball a o) (hy : y ∈ W.ball a o)
    (hp : W p (x-y)) :
    V (b+2*(p-a)) (f x - f y - difZ f y (x-y)) := by
  rcases le_or_gt (p-a) 0 with he | he
  · rw [two_mul]
    exact ((h.lip hx hy hp).sub (h.derivative hy hp)).mono
      (add_le_add_right (add_le_of_nonpos_right he) _)
  have g := ((h.jet hy (p := p-a) (v := x-y) (by rwa [add_sub_cancel])).2.2 he).2
  rwa [add_sub_cancel] at g

theorem narrow (h : OnBall W V a b f o) (hp : a ≤ p) :
    OnBall W V p (b+(p-a)) f o :=
  ⟨h.hol.mono (Wallet.ball_mono hp), fun _ hx =>
    h.lip (Wallet.ball_mono hp hx) Wallet.ball_self hx⟩

theorem difZ_add (h : OnBall W V a b f o) (hx : x ∈ W.ball a o)
    (hv : W.Has v) (hw : W.Has w) :
    difZ f x (v+w) = difZ f x v + difZ f x w := by
  apply Gauze.ext
  intro e
  let d (z : K × K) := z.1 • v + z.2 • w
  let g (z) := e (f (x + d z))
  have hg : HolAt g 0 := by
    obtain ⟨p, hp⟩ := hv
    obtain ⟨q, hq⟩ := hw
    let r := min p q
    refine Hol.at_disc (r := a-r) ?_ mem_disc_self
    intro z hz hm
    refine e.arc (h.hol ((Arc.const x).gadd
      ((hz.fst.gsmul (.const v)).gadd (hz.snd.gsmul (.const w)))) ?_)
    intro t ht
    have hp' := (mem_disc.mp (hm ht)).price
    rw [sub_zero] at hp'
    apply Wallet.add_mem_ball hx
    rw [← sub_add_cancel a r]
    exact ((hp.mono (min_le_left ..)).smul hp'.fst).add ((hq.mono (min_le_right ..)).smul hp'.snd)
  have chain (z) : difZ g 0 z = e (difZ f x (d z)) := by
    apply HasDifZ.difZ
    refine (e.hasDifZ (h.hasDifZ hx ((hv.smul z.1).add (hw.smul z.2)))).congr_line
      (.of_forall fun _ => ?_)
    simp only [g, d, zero_add, Prod.smul_fst, Prod.smul_snd, smul_add, smul_assoc]
  rw [e.add]
  simpa only [chain, d, Prod.fst_add, Prod.snd_add, zero_add, add_zero, zero_smul, one_smul]
    using hg.difZ_dir_add (1,0) (0,1)

theorem difZ_sub (h : OnBall W V a b f o) (hx : x ∈ W.ball a o)
    (hv : W.Has v) (hw : W.Has w) :
    difZ f x (v-w) = difZ f x v - difZ f x w := by
  rw [eq_sub_iff_add_eq, ← h.difZ_add hx (hv.sub hw) hw, sub_add_cancel]

/-- Jointly on point and direction (any fixed finite direction budget). -/
theorem arc_difZ (h : OnBall W V a b f o)
    {x v : K → E} (hx : Arc x) (hv : Arc v)
    (hm : MapsTo x delta (W.ball a o)) (hp : ∀ t ∈ delta, W p (v t)) :
    Arc (fun t => difZ f (x t) (v t)) := by
  refine Gauze.arc fun e => arc_of_hasDifZ
    (f := fun _ y => e (f y)) (x := x) (v := v)
    (fun t ht => e.hasDifZ (h.hasDifZ (hm ht) (hp t ht).has))
    (eventually_nhdsZ_iff.mpr ⟨a-p, fun s hs => ?_⟩)
  rw [sub_zero] at hs
  exact e.arc (h.hol (hx.gadd ((Arc.const s).gsmul hv)) fun t ht =>
    Wallet.add_mem_ball (hm ht) (sub_add_cancel a p ▸ (hp t ht).smul hs))

theorem derivative_map (h : OnBall W V a b f o) (hv : W p v) :
    OnBall W V a (b+(p-a)) (fun x => difZ f x v) o :=
  of_bound (fun _ hg hm => h.arc_difZ hg (.const v) hm (fun _ _ => hv))
    (fun _ hx => h.derivative hx hv)

/-- Two-point linearization at `o`. -/
theorem secant (h : OnBall W V a b f o) (hp : a ≤ p) (hpq : p ≤ q)
    (hy : W p (y-o)) (hq : W q (x-y)) :
    V (b+(q-a)+(p-a)) (f x - f y - difZ f o (x-y)) := by
  have hy' : y ∈ W.ball a o := hy.mono hp
  have hx : x ∈ W.ball a o := ((hq.mono hpq).sub_trans hy).mono hp
  refine Wallet.val.sub_trans ((h.remainder hx hy' hq).mono ?_)
    ((h.derivative_map hq).lip hy' Wallet.ball_self hy)
  rw [two_mul, ← add_assoc]
  exact add_le_add_right (sub_le_sub_right hpq _) _

/-- Chain rule along any arc mapping into the wallet ball. -/
theorem path (h : OnBall W V a b f o) {g : K → E} (hg : Arc g)
    (hm : MapsTo g delta (W.ball a o)) :
    HasDifZ (fun t => f (g t)) 0 1 (difZ f (g 0) (difZ g 0 1)) := by
  have hg0 := hm zero_mem_delta
  obtain ⟨_, hd, hr⟩ := arc_wallet_jet hg hm
  obtain ⟨hc, _, hj⟩ := arc_wallet_jet (h.hol hg hm) (h.mapsTo.comp hm)
  suffices e : difZ (fun t => f (g t)) 0 1 = difZ f (g 0) (difZ g 0 1) from e ▸ hc
  apply eq_of_price
  intro p
  obtain ⟨q, hq0, hqp⟩ := (exists_gt (max 0 (p-b))).imp fun _ => max_lt_iff.mp
  have ht := Price.mon q
  obtain ⟨h₁, h₂⟩ := hr hq0 ht
  have d := h.derivative hg0 h₂
  rw [add_sub_cancel_left, h.difZ_sub hg0 h₁.has ((hd.smul ht).has),
      h.difZ_smul hg0 hd.has] at d
  have r := h.remainder (hm (ht.high hq0)) hg0 h₁
  rw [add_sub_cancel_left] at r
  have e := (hj hq0 ht).2.sub_symm.sub_trans (r.sub_trans d)
  rw [← smul_sub, two_mul, ← add_assoc, add_comm _ q] at e
  exact ((Wallet.smul_iff (.mon q)).mp e).price.mono (sub_le_iff_le_add'.mp hqp.le)

variable {G : Type} [AddCommGroup G] [Module K G]

/-- Chain rule if the inner function gives an arc in the ball along a scaled line. -/
theorem chain_line (h : OnBall W V a b f o)
    {g : G → E} {x v} {c : K} (hc : c ≠ 0)
    (hg : Arc (fun t => g (x + t • c • v)))
    (hm : ∀ t ∈ delta, g (x + t • c • v) ∈ W.ball a o) :
    HasDifZ (fun y => f (g y)) x v (difZ f (g x) (difZ g x v)) := by
  have e := h.path hg (fun t => hm t)
  obtain ⟨hd, hd', _⟩ := arc_wallet_jet hg (fun t => hm t)
  -- descend by homogeneity
  rw [zero_smul, add_zero] at e
  have hd₁ := (hasDifZ_line_iff.mp hd).dir_smul c⁻¹
  have hd₂ := (hasDifZ_line_iff (f := fun y => f (g y)) |>.mp e).dir_smul c⁻¹
  rw [inv_smul_smul₀ hc] at hd₁ hd₂
  have hx : g x ∈ W.ball a o := by simpa only [zero_smul, add_zero] using hm 0 zero_mem_delta
  rwa [hd₁.difZ, h.difZ_smul hx hd'.has]

variable [Prices G] [Arcs G] [Gauze G]

/-- For holomorphic inner function mapping into the ball. -/
theorem difZ_comp (h : OnBall W V a b f o)
    {g : G → E} {U : Wallet G} {z x v} (hg : Hol g (U.ball p z))
    (hm : MapsTo g (U.ball p z) (W.ball a o))
    (hx : x ∈ U.ball p z) (hv : U.Has v) :
    difZ (fun y => f (g y)) x v = difZ f (g x) (difZ g x v) := by
  obtain ⟨q, hq⟩ := hv
  have hp := hq.smul (.mon (p-q))
  rw [sub_add_cancel] at hp
  have hl (t) (ht : t ∈ delta) := Wallet.add_mem_ball hx (hp.smul0 (mem_delta.mp ht).price)
  exact (h.chain_line (mon_pos (p-q)).ne' (hg (.gline ..) (fun t => hl t))
    (fun t ht => hm (hl t ht))).difZ

end OnBall
end Wave.Engine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
