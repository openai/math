module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CompilerRelay
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Aura
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Chops
import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientVelocitySpaces
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Tuning
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Crate
import OAI.Analysis.Calculus.JetBounds.Pointwise

/-!
# Journaling the chamber

Paper IV §§GM, GT. One movement at a time we take the firmware
emissions, filling a GT logbook with the SDK continuation for those
emissions (not any physical PDE recovery). With real weather through
the right-open intervals there is no need for the fillings themselves
to come from a real firmware computation; just project with real part.

At the low spatial orders required by GT there are overall derivative
fees (allowing costs quite large in nominal chamber units), while the
ambient sup bound in the logs only costs the motion pay bound and the
velocity input through the given interval. This distinction gives
good control of moments.

Thus a single logbook even for otherwise unrelated valid arrows
(at common weather), as needed
for time-rate control across movement seams.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace StableCascade.Packet

open scoped FastVector FastNormed

/-! ## Endpoint pace

We can upgrade a movement's pace claim to include the endpoint.
By pointwise continuity at the endpoint plus boundedness
of higher jets.
-/

variable {c : LocalizedVorticity.Caps} {S : LocalizedVorticity.MotionSchedule}
  {e : LocalizedVorticity.Env} {J : ℝ → LocalizedVorticity.VF}

theorem Trajectory.pace_end (h : LocalizedVorticity.Trajectory c S e J) (hL : 0 < c.L)
    {k A} (hA : LocalizedVorticity.Pace S.J k A J) : LocalizedVorticity.Pace S.I k A J := by
  rintro t ⟨ht, hle⟩
  rcases hle.lt_or_eq with hl | rfl
  · exact hA t ⟨ht, hl⟩
  obtain ⟨_, hb⟩ := (h.reg.of_le (nat_le_infty (k + 1))).exists_jetOn hL
  have hs : S.J ∈ 𝓝[<] S.b := Ico_mem_nhdsLT h.span
  have hi := mem_of_superset hs Ico_subset_Icc_self
  intro x hx
  refine ⟨((hb S.b ⟨ht, le_rfl⟩).order k.le_succ).smooth hx,
    le_of_tendsto (tendsto_jetNorm ?_)
      ((eventually_mem_set.mpr hs).mono fun s hs => (hA s hs x hx).le)⟩
  intro i hi'
  exact iterated_tendsto univ_mem one_pos ((eventually_mem_set.mpr hi).mono hb)
    (fun x _ => (h.left x).mono_of_mem_nhdsWithin hi) hi' tendsto_const_nhds

end StableCascade.Packet

namespace StableCascade.Aura

open Packet Chamber
open scoped LocalizedVorticity.Finance FastVector FastNormed

/-! ## Raw logbook -/

abbrev speed (c : LocalizedVorticity.Caps) := c.pay.P ^ 2
abbrev high (c : LocalizedVorticity.Caps) := c.tax 20 ^ (60000 : ℝ)
abbrev viscosity (c : LocalizedVorticity.Caps) := (c.V ^ 2)⁻¹

structure Current (c : LocalizedVorticity.Caps)
    (S : LocalizedVorticity.MotionSchedule) (H : ℝ → R3 → R3) : Prop where
  reg : CxRPer ∞ c.L H S.J
  div : ∀ t ∈ S.J, coordDivergence (H t) = 0
  bound : ∀ t ∈ S.J, ∀ x, ‖H t x‖ ≤ c.pay.P + 1
  jets : ∀ t ∈ S.J, bcNorm 20 (H t) ≤ high c

variable {c : LocalizedVorticity.Caps} {S : LocalizedVorticity.MotionSchedule}
  {H : ℝ → R3 → R3} {J : ℝ → LocalizedVorticity.VF}

theorem current [fu : c.Funds] (hs : S.Performs c.pay) {v : ℝ → R3 → R3}
    (hv : CxRPer ∞ c.L v S.J) (hd : ∀ t ∈ S.J, coordDivergence (v t) = 0)
    (hvj : ∀ t ∈ S.J, JetBoundOn 20 1 1 (v t) univ 1) :
    Current c S (S.H + v) := by
  have h : S.Regular c := LocalizedVorticity.MotionSchedule.Performs.regular (A := c.pay.seat) hs
  have a := h.reg.mono Ico_subset_Icc_self
  refine ⟨a.add hv (by pay []), ?_, ?_, ?_⟩
  · intro t ht
    funext x
    have hd1 := (a.slice t ht).smooth.differentiable (by decide) x
    have hd2 := (hv.slice t ht).smooth.differentiable (by decide) x
    change coordDivergence (fun x => S.H t x + v t x) x = 0
    rw [coordDivergence_op.add hd1 hd2, h.div t (Ico_subset_Icc_self ht), hd t ht]
    exact add_zero _
  · intro t ht x
    exact (norm_add_le _ _).trans (add_le_add (h.speed t (Ico_subset_Icc_self ht) x)
      ((hvj t ht).everywhere x).norm_le)
  · intro t ht
    have h20 : 20 ≤ c.depth := le_trans (by decide) fu.min_depth
    refine (((h.jets 20 h20 t (Ico_subset_Icc_self ht)).add
      (hvj t ht)).sup_le univ_nonempty).trans ?_
    pay []

/-- The raw ingredient before taking logs. -/
structure Journal (c : LocalizedVorticity.Caps) (a b : ℝ) (H J K : ℝ → R3 → R3) : Prop where
  rolls : ExchangeMoments.Rolls a b c.L (fun _ => viscosity c) (fun _ => 1)
    H J K
  drift (t) : t ∈ Ico a b → bcNorm 20 (H t) ≤ high c
  vort (t) : t ∈ Icc a b → bcNorm 20 (J t) ≤ high c
  cont (t) : t ∈ Icc a b → bcNorm 20 (K t) ≤ high c
  correction (t) : t ∈ Icc a b → ∀ x, ‖K t x - (J t) x‖ ≤ c.Q ^ (-0.1 : ℝ)
  ambient (t) : t ∈ Ico a b → ∀ x, ‖H t x‖ ≤ speed c
  vorticity (t) : t ∈ Ico a b → ∀ x, ‖(J t) x‖ ≤ speed c
  vel (t) : t ∈ Ico a b → ∀ x, ‖H t x + biotSavart c.L (J t) x‖ ≤ speed c

theorem journal [c.Funds] {E : ℝ} {e : LocalizedVorticity.Env} (he : c.Allows E)
    (r : LocalizedVorticity.Radiant c E S e J) (rj : ∀ t ∈ S.I, LocalizedVorticity.RealVF (J t))
    (p : LocalizedVorticity.Pace S.J 20 (c.tax 20 ^ (50000 : ℝ)) J)
    (span : S.b - S.a ≤ 1)
    (f : Current c S H)
    (d : EqOn (S.drift e) (complexify ∘ H) S.J)
    (n : EqOn e.ν (fun _ => (viscosity c : ℂ)) S.J) :
    ∃ K, Journal c S.a S.b H (LocalizedVorticity.reVF ∘ J) K := by
  have hl : 0 < c.L := by pay []
  obtain ⟨K, k⟩ := r.continues
  refine ⟨LocalizedVorticity.reVF ∘ K, ?_, f.jets, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine
      { hab := r.span.le
        period := by pay []
        nu := fun _ _ => continuousWithinAt_const
        speed := fun _ _ => continuousWithinAt_const
        bounds := fun _ _ => ⟨⟨by pay [], by pay []⟩, by norm_num⟩
        ambient := f.reg
        vort := LocalizedVorticity.reVF_rreg hl r.reg
        corr := LocalizedVorticity.reVF_reg hl k.reg
        hdiv := f.div
        kdiv := fun t ht => LocalizedVorticity.reVF_divg (k.reg.slice t ht).smooth (k.div t ht)
        eqn := ?_ }
    simp only [one_smul]
    have real : ∀ t ∈ S.J, LocalizedVorticity.RealVF
      (J t) := fun t ht => rj t (Ico_subset_Icc_self ht)
    exact LocalizedVorticity.hasDt_reVF real (LocalizedVorticity.induced_reVF real d _) n k.pde
  · intro t ht
    exact ((LocalizedVorticity.jet_reVF
      (Trajectory.pace_end r.toTrajectory hl p t ht)).sup_le univ_nonempty).trans (by pay [])
  · intro t ht
    have pa := p S.a ⟨le_rfl, r.span⟩
    rw [← k.start] at pa
    have j := (k.increment p t ht).add pa
    change LocalizedVorticity.Jets _ _ (K t - K S.a + K S.a) at j
    rw [sub_add_cancel] at j
    exact ((LocalizedVorticity.jet_reVF j).sup_le univ_nonempty).trans (by pay [span])
  · intro t ht x
    have hz := (norm_reVec_le (K t x - J t x)).trans (k.correction t ht x)
    rw [map_sub] at hz
    have hi : c.high ≤ c.Q := c.u_mono (by decide)
    exact hz.trans ((mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one)
      (by pay [])).trans (by pay [span, hi]))
  · intro t ht x
    exact (f.bound t ht x).trans (by pay [])
  · intro t ht x
    exact (LocalizedVorticity.reVF_le _ x).trans
      (((r.through t (Ico_subset_Icc_self ht)).size x).trans
      (by pay [he.1]))
  · intro t ht x
    have hi := Ico_subset_Icc_self ht
    have b := (r.through t hi).speed x
    rw [← (rj t hi).bs_from_reVF] at b
    simp only [complexify, Function.comp_apply, norm_ofRealVec] at b
    exact (norm_add_le _ _).trans ((add_le_add (f.bound t ht x) b).trans (by pay [he.1]))

open CapsuleExposure Analysis.AsymptoticField MemoryGeometry Concert
open ResponseSwitch (Phase)

variable [Scale] [Params]

def atmosphere (S : LocalizedVorticity.MotionSchedule) {i : ℕ} (v : Bell.raw i) : ℝ → R3 → R3 :=
  S.H + fun t => ⇑(v t)

variable [Rental] {i : ℕ} {p : Phase} {m : Movement}

theorem Paid.journal [(Rental.caps p i).Funds] {v : Bell.raw i} {g : Prop}
    (h : Paid (Rental.caps p i) m S v g J) (hg : g) (hs : S.Performs (Rental.caps p i).pay)
    (span : S.b - S.a ≤ 1) :
    ∃ K, Journal (Rental.caps p i) S.a S.b (atmosphere S v) (LocalizedVorticity.reVF ∘ J) K := by
  obtain ⟨E, e, hE, r, clim⟩ := h.radiant
  obtain ⟨w, n⟩ := clim hg
  refine Aura.journal hE r h.reality h.pace span
    (current hs ((SmTime.cxr v).mono (subset_univ _)) (fun t _ => funext (v t).div) ?_) ?_ n
  · intro t ht
    exact (SolX.norm_le_iff.mp (h.cheap t ht)).order (by decide)
  · intro t ht
    funext x
    simp [atmosphere, complexify, LocalizedVorticity.MotionSchedule.drift, w ht, still]

end StableCascade.Aura

namespace StableCascade.Aura

open ResponseSwitch (Phase)
open Set Analysis.AsymptoticField CapsuleExposure Concert Movement MemoryGeometry ExchangeMoments
open scoped FastVector FastNormed

section
variable [Scale] [s : Params]

/-! ### Across cuts -/

variable {p : Phase} {m : Movement} {v : ∀ i, Bell.raw i}
  {r z : Reel} {a b d : ℝ} {f : Fax.X}

/-- Endpoint vorticity vanishes even at rate scale. -/
def Silent (r : Reel) (t : RepresentativeSequence ℝ) :=
  ∀ x : RepresentativeSequence R3, Rapid fun i => r.J i (t i) (x i)

theorem Echo.congr (h : Echo p m r f) (hL : r.L = z.L)
    (eq : ∀ i, EqOn (r.J i) (z.J i) (slot p m)) :
    Echo p m z f := by
  obtain ⟨_, hf, hp, he⟩ := h.plays
  refine ⟨h.zero, _, hf, hp, ?_⟩
  filter_upwards [he] with i hi t ht
  rw [hi t ht, Reel.echo, Reel.echo, eq i ht, hL]

variable [Overture]

theorem Echo.left (h : Echo p m r f) (l : Segment p a b v r) (hm : finish p m ≤ b) :
    Echo p m (r.join z) f := by
  refine h.congr rfl fun i t ht => ?_
  dsimp only [Reel.join]
  rw [l.finish, ite_eq_left (ht.2.trans_le hm)]

theorem Echo.right (h : Echo p m z f) (l : Segment p a b v r) (k : Segment p b d v z)
    (hm : b ≤ start p m) : Echo p m (r.join z) f := by
  refine h.congr (k.period.trans l.period.symm) fun i t ht => ?_
  dsimp only [Reel.join]
  rw [l.finish, ite_eq_right (hm.trans ht.1).not_gt]

theorem Segment.edge_eq (l : Segment p a b v r) (k : Segment p b d v z)
    (le : b ≤ d) (i) : (r.join z).J i ((r.join z).b i) = z.J i (z.b i) := by
  dsimp only [Reel.join]
  rw [l.finish, k.finish, ite_eq_right le.not_gt]

theorem Segment.join [Moment] (l : Segment p a b v r) (k : Segment p b d v z)
    (h : Silent r r.b) (j : Silent z z.a) :
    Segment p a d v (r.join z) := by
  have adj : r.adjacent z := by
    filter_upwards with i
    rw [l.finish, k.start, l.period, k.period]
    exact ⟨rfl, rfl⟩
  refine ⟨l.start, k.finish, l.period, ?_,
    Moment.joinLogs l.logs k.logs adj (fun x => (h x).sub (j x)),
    Moment.joinFees l.fees k.fees adj⟩
  filter_upwards [l.climate, k.climate, adj] with i h k' adj t ht
  dsimp only [Reel.join] at *
  split
  · exact h t ⟨ht.1, by assumption⟩
  · exact k' t ⟨by rw [← adj.1]; exact le_of_not_gt ‹_›, ht.2⟩

structure Page (p : Phase) (m : Movement) (v : ∀ i, Bell.raw i)
    (f : Fax.X) (r : Reel) : Prop where
  segment : Segment p (start p m) (finish p m) v r
  echo : Echo p m r f
  left : m ≠ .entry → Silent r r.a
  right : m ≠ .exit → Silent r r.b

/-- Through flash. -/
structure Folio (p : Phase) (v : ∀ i, Bell.raw i) (f g : Fax.X) (r : Reel) : Prop where
  book : Book p (start p .exit) v r
  entry : Echo p .entry r f
  forge : Echo p .forge r g
  endPt : Silent r r.b

variable [Moment] {g j : Fax.X}

theorem Page.ignite (l : Page p .entry v f r) (k : Page p .forge v g z) :
    Folio p v f g (r.join z) where
  book := l.segment.join k.segment (l.right (by decide)) (k.left (by decide))
  entry := l.echo.left l.segment le_rfl
  forge := k.echo.right l.segment k.segment le_rfl
  endPt x := (k.right (by decide) x).congr (by
    filter_upwards with i
    rw [l.segment.edge_eq k.segment (spacing p .forge).1.le])

theorem Folio.finish (l : Folio p v f g r) (k : Page p .exit v j z) :
    Book p (finish p .exit) v (r.join z) ∧ Echo p .entry (r.join z) f ∧
    Echo p .forge (r.join z) g ∧ Echo p .exit (r.join z) j :=
  ⟨l.book.join k.segment l.endPt (k.left (by decide)),
    l.entry.left l.book (spacing p .forge).1.le,
    l.forge.left l.book le_rfl,
    k.echo.right l.book k.segment le_rfl⟩

end

/-! ### Pricing -/

open LocalizedVorticity (Caps MotionSchedule VF reVF reVF_le)

section
variable [Scale] [s : Params] [Rental] [Root.TunedTable]

theorem pay_low {p : Phase} {x : RepresentativeSequence R3}
    (h : Ev i, ‖x i‖ ≤ speed (Rental.caps p i)) :
    Fee (fun i => ‖x i‖) (budget p) := by
  cases p <;> refine (Fee.power _).of_norm_le ?_ <;>
    filter_upwards [h, Root.TunedTable.tuned] with i h tune <;>
    exact h.trans (by weave)

theorem pay_high [Rental.Sound] (p : Phase) {x : RepresentativeSequence (R3 → R3)}
    (h : Ev i, bcNorm 20 (x i) ≤ high (Rental.caps p i)) :
    PolyGrowth (fun i => bcNorm 20 (x i)) := by
  apply (polyGrowth_scalePower (Expo.visc * 1e40)).mono
  filter_upwards [h, Root.TunedTable.tuned, Rental.Sound.depth 20] with i h tune depth
  have hz : 0 ≤ bcNorm 20 (x i) := jetSupNorm_nonneg ..
  rw [Real.norm_of_nonneg hz, Real.norm_of_nonneg (scalePower_pos ..).le]
  apply h.trans
  rw [high, Caps.tax_eq _ depth]
  weave

open scoped LocalizedVorticity.Finance in
omit [Scale] s [Rental] [Root.TunedTable] in
lemma tiny (c : LocalizedVorticity.Caps) [c.Funds] {r : ℝ} (hr : r ≤ -0.1) :
    c.Q ^ r ≤ c.high⁻¹ := by
  have h : c.high ^ (1e80 : ℝ) ≤ c.Q := c.u_compare (by decide)
  exact (Real.rpow_le_rpow_of_exponent_le (by pay [h]) hr).trans (by pay [h])

theorem pay_tiny [Rental.Sound] (p : Phase) {x : RepresentativeSequence R3} {r : ℝ} (hr : r ≤ -0.1)
    (h : Ev i, ‖x i‖ ≤ (Rental.caps p i).Q ^ r) : Rapid x := by
  apply (Rental.high_rapid p).mono
  filter_upwards [h, Rental.Sound.funds] with i h fund
  have := fund p
  exact (h.trans (tiny _ hr)).trans (le_abs_self _)

end

/-! ### Writing one movement -/

section
variable [Scale] [s : Params] [Rental]
  {p : Phase} {m : Movement} {v : ∀ i, Bell.raw i} {w : (Weather p).X}
  {S : RepresentativeSequence LocalizedVorticity.MotionSchedule} {J : RepresentativeSequence
    (ℝ → LocalizedVorticity.VF)} {f : Fax.X} {K : RepresentativeSequence (ℝ → R3 → R3)}

def frame (p : Phase) (m : Movement) (v : ∀ i, Bell.raw i)
    (S : RepresentativeSequence LocalizedVorticity.MotionSchedule) (J : RepresentativeSequence
      (ℝ → LocalizedVorticity.VF)) (K : RepresentativeSequence (ℝ → R3 → R3)) : Reel where
  a _ := start p m
  b _ := finish p m
  L := scalePower (s.S 218)
  ν i _ := viscosity (Rental.caps p i)
  σ _ _ := 1
  H i := atmosphere (S i) (v i)
  J i := LocalizedVorticity.reVF ∘ J i
  K := K

section
variable (h : Ev i, Journal (Rental.caps p i) (start p m) (finish p m)
  (atmosphere (S i) (v i)) (LocalizedVorticity.reVF ∘ J i) (K i))
include h

variable [Root.TunedTable]

theorem logs [Rental.Sound] : Logs (frame p m v S J K) where
  rolls := h.mono fun _ => Journal.rolls
  per := polyGrowth_scalePower _
  hpoly _ ht := pay_high p ((h.and ht).mono fun _ hx => hx.1.drift _ hx.2)
  jpoly _ ht := pay_high p ((h.and ht).mono fun _ hx => hx.1.vort _ hx.2)
  kpoly _ ht := pay_high p ((h.and ht).mono fun _ hx => hx.1.cont _ hx.2)
  corr _ _ ht := pay_tiny p le_rfl ((h.and ht).mono fun _ hx => hx.1.correction _ hx.2 _)

theorem fees : Fees (frame p m v S J K) (budget p) groundNu 1 where
  nu_pos := inv_pos.mpr (pow_pos (cpowN_pos _) _)
  nu _ _ := ((represents_cpowN _).pow _).inv (pow_ne_zero _ (cpowN_pos _).ne')
  speed _ _ := Represents.one
  ambient _ _ ht := pay_low ((h.and ht).mono fun _ hx => hx.1.ambient _ hx.2 _)
  vort _ _ ht := pay_low ((h.and ht).mono fun _ hx => hx.1.vorticity _ hx.2 _)
  vel _ _ ht := pay_low (by
    filter_upwards [h, ht] with i hk ht'
    simp only [Reel.vel, frame, one_smul]
    exact hk.vel _ ht' _)

end

variable [Rental.Sound] [Root.TunedTable] [Feedback.Granted]

theorem Note.echo (n : Note p m S w f v J)
    (htimes : Ev i, (S i).a = start p m ∧ (S i).b = finish p m) :
    Echo p m (frame p m v S J K) f := by
  have voice : Voice p m f := ⟨_, _, _, _, n, htimes⟩
  refine ⟨voice.off, _, n.emits, ⟨_, n.orderly _⟩, ?_⟩
  filter_upwards [htimes, n.paid, Feedback.Granted.grants] with i hi hn kit t
  rw [show slot p m = (S i).J from (congrArg₂ Ico hi.1 hi.2).symm]
  have eq : (Rental.caps p i).proxyRad = clearance p i := by cases p <;> rfl
  intro ht
  rw [(kit p).inside hn.cadence ht, eq]
  rfl

variable [Overture]

def Part (p : Phase) (m : Movement) (S : RepresentativeSequence LocalizedVorticity.MotionSchedule) :=
  Ev i, Covered (Rental.caps p i) (start p m) (finish p m) (S i) ∧
    EqOn (S i).H (score p i).H (slot p m)

theorem Note.page (n : Note p m S w f v J) (g : Ground p w) (d : Part p m S) :
    ∃ z, Page p m v f z ∧ Ev i, z.J i (z.b i) = LocalizedVorticity.reVF (J i (S i).b) := by
  have htimes : Ev i, (S i).a = start p m ∧ (S i).b = finish p m :=
    d.mono fun _ hi => ⟨hi.1.1, hi.1.2.1⟩
  have entries : Ev i, ∃ K, Journal (Rental.caps p i) (start p m) (finish p m)
      (atmosphere (S i) (v i)) (LocalizedVorticity.reVF ∘ J i) K := by
    filter_upwards [d, htimes, n.paid, Rental.Sound.funds] with i hi ht hn fund
    have := fund p
    rw [← ht.1, ← ht.2]
    exact hn.journal g hi.1.2.2 (by rw [ht.1, ht.2]; exact (spacing p m).2)
  obtain ⟨K, h⟩ := holds_exists.mp entries
  refine ⟨frame p m v S J K,
    ⟨⟨rfl, rfl, rfl, ?_, logs h, fees h⟩, n.echo htimes, ?_, ?_⟩, ?_⟩
  · filter_upwards [d] with i hi t ht
    rw [← hi.2 ht]
    rfl
  · intro hm x
    refine pay_tiny p (show -0.405 ≤ _ by norm_num) ?_
    filter_upwards [htimes, n.paid] with i hi hn
    exact (LocalizedVorticity.reVF_le _ _).trans (by simpa only [hi.1] using! hn.start hm (x i))
  · intro hm x
    refine pay_tiny p (show -0.405 ≤ _ by norm_num) ?_
    filter_upwards [htimes, n.paid] with i hi hn
    exact (LocalizedVorticity.reVF_le _ _).trans (by simpa only [hi.2] using! hn.finish hm (x i))
  · filter_upwards [htimes] with i hi
    rw [hi.2]
    rfl

theorem CanPlay.page (h : CanPlay p m S w f) (g : Ground p w)
    (d : Part p m S) (hv : Represents v (velocity p w)) :
    ∃ z, Page p m v f z :=
  let ⟨_, n⟩ := h v hv
  let ⟨_, hz, _⟩ := n.page g d
  ⟨_, hz⟩

end

/-! ### Pinned scores and firmware notes -/

open WakeConstruction

section
theorem whole_H (s : Concert.Trio) (t) :
    s.whole.H t =
      if t < s.forge.b then
        if t < s.entry.b then s.entry.H t else s.forge.H t
      else s.exit.H t := rfl

wvariable Grimoire.Sound Album.Paid Warded Pinned

theorem part_entry (p) : Part p .entry fun i => (house p i).entry := by
  filter_upwards [staged p] with i h
  refine ⟨h.entry, fun t ht => ?_⟩
  rw [Pinned.motionSchedule_eq, whole_H]
  have he : t < start p .forge := ht.2
  have hf : t < start p .exit := he.trans_le (spacing p .forge).1.le
  rw [h.forge.2.1, ite_eq_left hf, h.entry.2.1, ite_eq_left he]

theorem part_forge (p) : Part p .forge fun i => (house p i).forge := by
  filter_upwards [staged p] with i h
  refine ⟨h.forge, fun t ht => ?_⟩
  rw [Pinned.motionSchedule_eq, whole_H]
  have hf : t < start p .exit := ht.2
  rw [h.forge.2.1, ite_eq_left hf, h.entry.2.1, ite_eq_right ht.1.not_gt]

theorem part_exit (p) : Part p .exit fun i => (house p i).exit := by
  filter_upwards [staged p] with i h
  refine ⟨h.exit, fun t ht => ?_⟩
  rw [Pinned.motionSchedule_eq, whole_H]
  rw [h.forge.2.1, ite_eq_right ht.1.not_gt]

wvariable Rental.Sound Root.TunedTable Feedback.Granted Ear
variable [Moment]

theorem Pair.read {p w f g} {v : ∀ i, Bell.raw i} (h : Pair p w f g)
    (gw : Ground p w) (hv : Represents v (velocity p w)) : ∃ r, Folio p v f g r := by
  have he : Enters p (fun i => (house p i).entry) := by
    cases p
    · exact Ear.door
    · exact Ear.arch
  have hf : Forges p (fun i => (house p i).forge) := by
    cases p <;> exact Ear.forge _
  obtain ⟨_, he', rfl⟩ := h.entry
  obtain ⟨_, _, hf', rfl⟩ := h.forge
  obtain ⟨_, l⟩ := (he _ he').page gw (part_entry p) hv
  obtain ⟨_, k⟩ := (hf _ _ hf').page gw (part_forge p) hv
  exact ⟨_, l.ignite k⟩

end

public theorem claims [Moment] :
    WStep (Grimoire.Sound Album.Paid Warded Pinned Rental.Sound Root.TunedTable
      Feedback.Granted Ear) (: Claims) := by
  filter_upwards
  intros
  constructor
  · intro w _ _ _ h v hv
    obtain ⟨_, hx, rfl⟩ := h.exit
    obtain ⟨_, l⟩ := h.toPair.read trivial hv
    obtain ⟨_, k⟩ := (Ear.cape _ hx).page trivial (part_exit .late) hv
    exact ⟨_, l.finish k⟩
  · intro w _ _ h gw v hv
    obtain ⟨_, l⟩ := h.read gw hv
    exact ⟨_, l.book, l.entry, l.forge⟩

public theorem crest [Moment] :
    WStep (Grimoire.Sound Album.Paid Warded Pinned Rental.Sound Root.TunedTable
      Feedback.Granted Ear WriterNote) (: Crest) := by
  filter_upwards
  intros
  constructor
  intro w _ _ _ _ h gw v hv
  obtain ⟨_, l⟩ := h.toPair.read gw hv
  obtain ⟨_, hx, out⟩ := h.exit
  obtain ⟨_, n, edge⟩ := WriterNote.writes _ hx v hv
  rw [out] at n edge
  obtain ⟨_, k, eq⟩ := n.page gw (part_exit .early)
  obtain ⟨book, a, b, c⟩ := l.finish k
  refine ⟨_, book, a, b, c, fun u hu x => (edge u hu x).congr ?_⟩
  filter_upwards [eq] with i hi
  rw [l.book.edge_eq k.segment (spacing .early .exit).1.le, hi]
  rfl

end StableCascade.Aura

end

end OAI.MathematicalPhysics.NavierStokes
