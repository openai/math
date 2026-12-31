module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Sound

/-!
# Changing to the player's seat

A seat is a translated site frame with high charge along the light
axis and residual pitch of unit or smaller price size.

* Hard fields are precisely tones in such a seat.
* Transport of grabs: only pay for tensor Jacobians.
* Transport of oscillator sectors: exact, by relabelling.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix ComplexConjugate

variable [Zoom]
variable {M N : ℝ} {p : Plane} {l : Label} {y : K}

/-! ## The centered seat -/

theorem ratio_left (pos : 0 ≤ N) {t x : K} (hx : t ∈ ratioDisc N x)
    (ht : Price 0 t) : Price 0 x := by
  have h : High 0 ((t-x)/(1+|x|)) := High.mono hx pos
  have d := h.abs_lt (show Low 0 (2⁻¹:K) by simpa using two_unit.inv.low)
  rw [abs_div, abs_of_pos (show 0 < 1+|x| by positivity),
    abs_of_pos (show 0 < (2⁻¹:K) by positivity), div_lt_iff₀ (by positivity)] at d
  apply price_abs_iff.mp
  refine ((ht.abs.add ht.abs).add Price.one).of_le (abs_nonneg _) ?_
  have e : |x| ≤ |t|+|t-x| := by simpa using abs_sub (t) (t-x)
  linarith only [d, e]

theorem ratio_subset {x : K} (hx : Price 0 x) : ratioDisc N x ⊆ disc N x := by
  intro t ht
  simpa only [mem_disc, add_zero, div_mul_cancel₀ _ (show 1+|x| ≠ 0 by positivity)] using
    (show High N ((t-x)/(1+|x|)) from ht).mul_price (Price.one.add hx.abs)

theorem subset_ratio (x : K) : disc N x ⊆ ratioDisc N x := by
  intro t ht
  have q : Low 0 (1+|x|) := ExactPrice.one.low.of_abs_le
    (by rw [abs_one, abs_of_pos (by positivity)]; exact le_add_of_nonneg_right (abs_nonneg _))
  exact ((mem_disc.mp ht).div q).mono (by simp)

theorem Loud.self (p : Plane) (hq : ExactPrice (-N) l.q) :
    Loud N (p.retune l.pitch l) := by
  constructor
  · exact hq
  rw [p.pitch_retune _ hq.ne_zero, sub_self]
  exact .zero

theorem centered_centered {A : Type} (u : X4 → A) (p : Plane) (a b : K) :
    p.centered a (p.centered b u) = p.centered (a+b) u := by
  funext
  simp only [Plane.centered, p.site_site, add_comm b a]

theorem centered_zero {A : Type} (u : X4 → A) (p : Plane) :
    p.centered 0 u = u := by
  funext
  simp only [Plane.centered, p.site_zero]

theorem profile_center_iff (site : SiteLaw p) (y) (u : MF) :
    Profile (p.retune y l) (p.centered y u) ↔ Profile l u := by
  refine ⟨fun h => ?_, fun h => site.profile_centered h _⟩
  simpa only [centered_centered, p.retune_retune, neg_add_cancel,
    centered_zero, p.retune_zero] using site.profile_centered h (-y)

theorem hard_tone [ElemTheory] (site : SiteLaw p) (hq : ExactPrice (-N) l.q)
    (pos : 0 ≤ N) (u : MF) :
    Hard p N l u ↔ Tone N (p.retune l.pitch l) (p.centered l.pitch u) := by
  constructor
  · intro h
    apply tone_wide (Loud.self p hq)
    refine ⟨site.profile_centered h.toProfile _, h.within, fun x s => ?_⟩
    rw [disc_rate (Loud.self p hq).charge]
    exact (h.hol x s).mono (Set.prod_mono (subset_ratio _) le_rfl)
  · intro t
    refine ⟨(profile_center_iff site _ _).mp t.toProfile,
      (t.wide (Loud.self p hq).charge).within, fun x s => ?_⟩
    by_cases hx : Price 0 x
    · exact (slice_of_hol t.width.hol x s).mono (Set.prod_mono (ratio_subset hx) le_rfl)
    refine (Hol.const 0).congr fun z hz => ?_
    symm
    by_contra h
    exact hx (ratio_left pos hz.1 (t.support (section4 z.1 z.2) h))

theorem radial_disc {X x : X4} (pos : 0 ≤ N) (hx : Price 0 (X 2)) (h : x ∈ disc N X) :
    Price 0 (x 2) :=
  (Blend.of_gap (((mem_disc.mp h).mono pos).apply 2) hx).left

theorem radial_site [PlaneTheory] (hp : p.Valid M) (hy : Price 0 y) (X : X4) :
    Price 0 (p.site y X 2) ↔ Price 0 (X 2) := by
  have q : Price 0 (y * p.ξ (X 3)) := by simpa using hy.mul (hp.bounds.ξ.value (X 3)).price
  change Price 0 (X 2 + y * p.ξ (X 3)) ↔ _
  exact ⟨fun h => by simpa using h.sub q, fun h => h.add q⟩

theorem dir_price [ArcTheory] {f : X4 → X4} {x} (h : HolAt f x)
    (q : Price 0 (Cal.Jac f x)) {v : X4} (hv : Price 0 v) :
    Price 0 (difZ f x v) := by
  rw [← Finset.univ_sum_single v, h.difZ_dir_sum]
  refine Price.sum (fun i _ => ?_)
  have d : Price 0 (difZ f x (Pi.single i 1)) := by
    intro j
    rw [← h.difZ_apply, ← Cal.D_zoom]
    exact q j i
  rw [show v i = v i • 1 by simp, Pi.single_smul, h.difZ_dir_smul]
  simpa using (hv.apply i).smul d

section
variable [PlaneTheory] [ArcTheory]

theorem site_disc (hp : p.Valid M) (tape : TapeLaw p M)
    (width : M ≤ N) (hy : Price 0 y) {X : X4} (hx : Price 0 (X 2)) :
    Set.MapsTo (p.site y) (disc N X) (disc N (p.site y X)) := by
  have a := (hp.geometry.site_uniform y).mono' width
  have d x (h : x ∈ disc N X) : Price 0 (Cal.Jac (p.site y) x) := by
    have q := radial_disc (hp.nonneg.trans width) hx h
    simpa using tape.price_jac (R := 0) le_rfl (y := y) (X := x) (by simpa) (by simpa)
  intro x h
  simpa only [zero_add, mem_disc] using (a.hol X).high_sub_of_difZ
    (fun x hx _ => dir_price (a.holAt x) (d x hx)) h mem_disc_self (mem_disc.mp h)

theorem Tone.shift {u : MF} (t : Tone N l u) (hp : p.Valid M)
    (site : SiteLaw p) (tape : TapeLaw p M) (width : M ≤ N)
    (hy : Price 0 y) :
    Tone N (p.retune y l) (p.centered y u) := by
  have supp X h := (radial_site hp hy X).mp (t.support _ h)
  have prof := site.profile_centered t.toProfile y
  refine ⟨prof, ⟨prof.reg.lifts, ?_⟩, supp⟩
  intro X
  by_cases hx : Price 0 (X 2)
  · exact (t.width.hol _).comp (((hp.geometry.site_uniform y).mono' width).hol X)
      (site_disc hp tape width hy hx)
  refine (Hol.const 0).congr (fun x h => Eq.symm ?_)
  by_contra g
  exact hx (radial_disc (hp.nonneg.trans width) (supp x g)
    (by rw [disc_eq h]; exact mem_disc_self))

theorem tone_centered_near {u : MF} (hp : p.Valid M)
    (site : SiteLaw p) (tape : TapeLaw p M) (width : M ≤ N)
    {z} (hy : Price 0 (y-z)) (t : Tone N (p.retune z l) (p.centered z u)) :
    Tone N (p.retune y l) (p.centered y u) := by
  simpa only [p.retune_retune, centered_centered, sub_add_cancel] using
    t.shift hp site tape width hy

end

/-! ## Tensor wrappers -/

structure Silk (M J : ℝ) (a : MF) : Prop where
  reg : UniformZ M a
  price (x : X4) (hx : Price 0 (x 2)) : Price (-J) (a x)

variable {a b u : MF} {J : ℝ}

def wrap (a b u : MF) : MF := fun x => a x * u x * b x

namespace Silk

theorem transpose (ha : Silk M J a) :
    Silk M J (fun x => (a x)ᵀ) :=
  ⟨UniformZ.matrix (fun _ _ => ha.reg.entry _ _),
    fun x hx _ _ => ha.price x hx _ _⟩

theorem width (ha : Silk M J a) (hb : Silk M J b)
    (w : M ≤ N) (h : UniformZ N u) : UniformZ N (wrap a b u) :=
  ((ha.reg.mono' w).matMul h).matMul (hb.reg.mono' w)

theorem tone (ha : Silk M J a) (hb : Silk M J b)
    (w : M ≤ N) (h : Tone N l u) (prof : Profile l (wrap a b u)) :
    Tone N l (wrap a b u) :=
  ⟨prof, ha.width hb w h.width, fun x hx =>
    h.support x (fun e => hx (by rw [wrap, e, mul_zero, zero_mul]))⟩

theorem cost (ha : Silk M J a) (hb : Silk M J b) {r} {x : X4}
    (hx : Price 0 (x 2)) (pr : Price r (u x)) :
    Price (r-2*J) (wrap a b u x) :=
  (((ha.price _ hx).matMul pr).matMul (hb.price _ hx)).mono (by linarith only)

theorem costly (ha : Silk M J a) (hb : Silk M J b) {r}
    (t : Tone N l u) (pr : Price r u) : Price (r-2*J) (wrap a b u) := by
  intro x
  by_cases h : u x = 0
  · simp [wrap, h]
  exact ha.cost hb (t.support _ h) (pr x)

theorem cross [PacketTheory]
    (ha : Silk M J a) (hb : Silk M J b) (w : M < N) {X k r}
    (hx : Price 0 (X 2)) (screen : ScreenM N u X)
    (h : GrabM N (wrap a b u) X k r) :
    GrabM N u X k (r+2*J) := by
  obtain ⟨i, j, h⟩ := h
  simp_rw [wrap, Matrix.mul_apply, Finset.sum_mul] at h
  obtain ⟨s, _, h⟩ := h.sum
  obtain ⟨t, _, h⟩ := h.sum
  simp_rw [mul_right_comm _ (u _ _ _)] at h
  have c := Screen.of_uniform ((ha.reg.entry i t).mul' (hb.reg.entry s j)) X
  obtain ⟨k₁, k₂, q₁, q₂, rfl, rfl, f, g⟩ := h.mul (c.mono w.le) (screen t s)
  obtain ⟨x, he, bad⟩ := f.point (c.mono w.le)
  have hw := radial_disc le_rfl hx he
  have lt : -J + -J < q₁ := lt_of_not_ge (fun h => bad
    (((ha.price x hw).entry _ _).mul ((hb.price x hw).entry _ _) |>.mono h))
  exact ⟨t, s, (g.mono (by linarith only [lt])).shift
    (by rw [mem_disc, add_sub_cancel_right]; exact f.slow c w)⟩

end Silk

theorem sleeve_width {A B : Type} [Arcs A] [Reps A B] {f : X4 → A}
    {r} (s : Sleeve r M f) (le : r ≤ M) : UniformZ M f := by
  refine ⟨s.lifts, ?_⟩
  rw [← funext s.still.section_eq]
  exact hol_of_slice fun x t => (s.hol x t).mono
    (Set.prod_mono (disc_anti le) le_rfl)

def fwd (p : Plane) (y : K) : MF :=
  fun x => (Cal.Jac (p.site y) x).map (algebraMap K KC)

def bwd (p : Plane) (y : K) : MF :=
  fun x => ((Cal.Jac (p.site y) x)⁻¹).map (algebraMap K KC)

/-- One seat. `l` is always the original unshifted label. -/
structure Seat (p : Plane) (M N R : ℝ) (y : K) (l : Label) : Prop
    extends Stereo p M N (p.retune y l) where
  tape : TapeLaw p M
  site : SiteLaw p
  nonneg : 0 ≤ R
  at_y : Price (-R) y

def fee (R : ℝ) := 2*(2*R)

variable {R : ℝ}

namespace Seat

theorem q (s : Seat p M N R y l) : ExactPrice (-N) l.q := s.charge

theorem near (s : Seat p M N R y l) : Price 0 (l.pitch-y) :=
  p.pitch_retune y s.q.ne_zero ▸ s.pitch

theorem forward (s : Seat p M N R y l) : Silk M (2*R) (fwd p y) := by
  constructor
  · exact .matrix (fun _ _ => ((sleeve_width (s.tape.sleeve_jac M y) le_rfl).entry _ _).ofK)
  · intro x hx
    rw [← neg_mul]
    exact fun i j => ((s.tape.price_jac s.nonneg s.at_y
      (hx.mono (neg_nonpos.mpr s.nonneg))).entry i j).ofK

theorem backward (s : Seat p M N R y l) : Silk M (2*R) (bwd p y) := by
  constructor
  · exact .matrix (fun _ _ =>
      ((sleeve_width (s.tape.sleeve_inv_jac M y) le_rfl).entry _ _).ofK)
  · intro x hx
    rw [← neg_mul]
    exact fun i j => ((s.tape.price_inv_jac s.nonneg s.at_y
      (hx.mono (neg_nonpos.mpr s.nonneg))).entry i j).ofK

theorem F_eq (p : Plane) (y) (u : MF) :
    p.siteF y u = wrap (fun x => (fwd p y x)ᵀ) (fwd p y) (p.centered y u) := rfl

theorem D_eq (p : Plane) (y) (u : MF) :
    p.siteDen y u = wrap (bwd p y) (fun x => (bwd p y x)ᵀ) (p.centered y u) := rfl

variable [PlaneTheory]

theorem inverse (s : Seat p M N R y l) (x) : fwd p y x * bwd p y x = 1 := by
  have h : IsUnit (Cal.Jac (p.site y) x).det := by
    rw [s.plane.geometry.site_det]
    exact isUnit_one
  rw [fwd, bwd, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
    Matrix.mul_nonsing_inv _ h, map_one]

theorem F_rev (s : Seat p M N R y l) (u : MF) :
    p.centered y u = wrap (fun x => (bwd p y x)ᵀ) (bwd p y) (p.siteF y u) := by
  funext x
  rw [F_eq, wrap, wrap, ← mul_assoc _ (_*_) _, mul_assoc (_ * (_ * _)), s.inverse, mul_one,
    ← mul_assoc, ← Matrix.transpose_mul, s.inverse, Matrix.transpose_one, one_mul]

theorem D_rev (s : Seat p M N R y l) (u : MF) :
    p.centered y u = wrap (fwd p y) (fun x => (fwd p y x)ᵀ) (p.siteDen y u) := by
  funext x
  rw [D_eq, wrap, wrap, ← mul_assoc _ (_*_) _, mul_assoc (_ * (_ * _)),
    ← Matrix.transpose_mul, s.inverse, Matrix.transpose_one, mul_one,
    ← mul_assoc, s.inverse, one_mul]

variable [ArcTheory] [ElemTheory]

theorem tone_iff (s : Seat p M N R y l) :
    Tone N (p.retune y l) (p.centered y u) ↔ Hard p N l u := by
  rw [hard_tone s.site s.q s.pos.le]
  exact ⟨tone_centered_near s.plane s.site s.tape s.gap.le s.near,
    tone_centered_near s.plane s.site s.tape s.gap.le (by simpa using s.near.neg)⟩

theorem F_iff (s : Seat p M N R y l) :
    Tone N (p.retune y l) (p.siteF y u) ↔ Hard p N l u := by
  constructor
  · intro t
    have prof : Profile l u := by
      simpa only [p.retune_retune, ← s.site.add_siteF, neg_add_cancel,
        add_neg_cancel, p.retune_zero, s.site.zero_siteF] using
        s.site.profile_siteF t.toProfile (-y)
    apply s.tone_iff.mp
    have q := s.site.profile_centered prof y
    rw [s.F_rev] at q ⊢
    exact s.backward.transpose.tone s.backward s.gap.le t q
  · intro h
    exact s.forward.transpose.tone s.forward s.gap.le (s.tone_iff.mpr h)
      (s.site.profile_siteF h.toProfile y)

theorem F_cross [PacketTheory] (s : Seat p M N R y l)
    (hard : Hard p N l u) {X k r} (hx : Price 0 (X 2))
    (h : GrabM N (p.siteF y u) X k r) :
    GrabM N (p.centered y u) X k (r+fee R) :=
  s.forward.transpose.cross s.forward s.gap hx
    ((s.tone_iff.mpr hard).screen _) h

theorem D_iff (s : Seat p M N R y l) :
    Tone N (p.retune y l) (p.siteDen y u) ↔ Hard p N l u := by
  constructor
  · intro t
    have prof : Profile l u := by
      simpa only [p.retune_retune, ← s.site.add_siteDen, neg_add_cancel,
        add_neg_cancel, p.retune_zero, s.site.zero_siteDen] using
        s.site.profile_siteDen t.toProfile (-y)
    apply s.tone_iff.mp
    have q := s.site.profile_centered prof y
    rw [s.D_rev] at q ⊢
    exact s.forward.tone s.forward.transpose s.gap.le t q
  · intro h
    exact s.backward.tone s.backward.transpose s.gap.le (s.tone_iff.mpr h)
      (s.site.profile_siteDen h.toProfile y)

theorem D_cross [PacketTheory] (s : Seat p M N R y l)
    (hard : Hard p N l u) {X k r} (hx : Price 0 (X 2))
    (h : GrabM N (p.siteDen y u) X k r) :
    GrabM N (p.centered y u) X k (r+fee R) :=
  s.backward.cross s.backward.transpose s.gap hx
    ((s.tone_iff.mpr hard).screen _) h

theorem F_cost (s : Seat p M N R y l) (hard : Hard p N l u)
    {r} (pr : Price r u) :
    Price (r-fee R) (p.siteF y u) :=
  s.forward.transpose.costly s.forward (s.tone_iff.mpr hard) (fun _ => pr _)

end Seat

/-! ## Exact oscillator sector changes -/

/-- Translate a key. -/
def keyAt (p : Plane) (y : K) (l : Label) (k : K) :=
  (p.retune y (l.1, k)).ell

theorem key_sub (p : Plane) (y : K) (l : Label) (a b) :
    keyAt p y l a - keyAt p y l b = a-b :=
  add_sub_add_right_eq_sub ..

theorem retuned (p : Plane) (y : K) (l : Label) (k : K) :
    p.retune y (l.1, k) = ((p.retune y l).1, keyAt p y l k) := rfl

theorem key_back (p : Plane) (y : K) (l : Label) (k : K) :
    keyAt p (-y) (p.retune y l) (keyAt p y l k) = k := by
  rw [keyAt, ← retuned, p.retune_retune, neg_add_cancel, p.retune_zero]

theorem key_surj (p : Plane) (y : K) (l : Label) :
    Function.Surjective (keyAt p y l) := by
  intro k
  refine ⟨keyAt p (-y) (p.retune y l) k, ?_⟩
  simpa only [neg_neg, p.retune_retune, neg_add_cancel, p.retune_zero] using
    key_back p (-y) (p.retune y l) k

section
variable [ModeTheory] [ArcTheory] [PlaneTheory]

theorem coeff_centered (hp : p.Valid M) (site : SiteLaw p)
    {n : Note} (q : n.q ≠ 0) (i : IntK n.level) (r : 0 ≤ n.level)
    {f : X4 → KC} (t : Profile n.lab f) (y) :
    p.coeff (retuneNote p y n) (p.centered y f) = p.coeff n f := by
  have s := ModeTheory.spectral hp
  let w := fun x => (p.A (x 3) * p.clockRate (x 3)) • (conj (p.basis n x) * f x)
  have h : Profile 0 w := by
    have v := (s.basis q i r).profile.conjKC.mul t
    simpa only [Pi.mul_apply, w, weight, one_mul, KC.smul_def, neg_add_cancel] using
      v.still_mul (weight_still hp 1) (.of_uniform (weight_field hp 1))
  unfold Plane.coeff
  rw [show p.basis (retuneNote p y n) = _ from (s.site_basis q y).symm]
  exact site.pave_centered h y

theorem sector_centered (hp : p.Valid M) (site : SiteLaw p)
    (q : l.q ≠ 0) {f} (t : Profile l f)
    {a b L W} (sector : p.Sector l a b L W f) (y) :
    p.Sector (p.retune y l) a (keyAt p y l b) L W (p.centered y f) := by
  intro h k
  obtain ⟨k, rfl⟩ := key_surj p y l k
  intro i r j ne
  change IntK (keyAt p y l k - keyAt p y l l.ell) at j
  rw [key_sub] at j ⊢
  apply sector i r j
  let n : Note := (l.1, 0, h, k)
  have syn : n.lab.Syn l := ⟨rfl, j⟩
  rw [← coeff_centered hp site (n := n) q i r (t.syn syn.symm) y]
  exact ne

theorem matrixSector_centered (hp : p.Valid M) (site : SiteLaw p)
    (q : l.q ≠ 0) (t : Profile l u)
    {a b L W} (sector : p.MatrixSector l a b L W u) (y) :
    p.MatrixSector (p.retune y l) a (keyAt p y l b) L W (p.centered y u) :=
  fun i j => sector_centered hp site q (t.entry i j) (sector i j) y

theorem Seat.sector (s : Seat p M N R y l)
    (t : Profile l u) {a b L W} :
    p.MatrixSector (p.retune y l) a (keyAt p y l b) L W (p.centered y u) ↔
      p.MatrixSector l a b L W u := by
  constructor
  · intro h
    simpa only [centered_centered, p.retune_retune, neg_add_cancel, p.retune_zero,
      centered_zero, key_back] using
      matrixSector_centered s.plane s.site s.ne (s.site.profile_centered t y) h (-y)
  · exact fun h => matrixSector_centered s.plane s.site s.q.ne_zero t h y

end

/-! ## Dual recital -/

/-- Ellipticity for one rest relative to the unperturbed cone. -/
def LocalLaw (p : Plane) (N : ℝ) (G : Rest) : Prop :=
  ∀ {X k : X4} {r : ℝ}, Price 0 (X 2) →
    ∀ {u : MF}, Light u → ScreenM N u X →
    GrabM N u X k r →
    Low 0 (char p X k) → Low 0 (k 1) →
    GrabM N (keepOff 1 (G.L u)) X k (r-2*N)

/-- Playing a single slot: at a seat, with light ellipticity
and pin on the cone, and solver costs. -/
structure Recital (p : Plane) (M N R : ℝ) (y : K) (l : Label)
    (G : Rest) (Y : MF) (loss : ℝ) : Prop extends Seat p M N R y l where
  solve : G.Pass l Y (Hard p N l) loss
  cov : G.CovarianceLaw
  law : (G.site p y).CurrentLaw
  localLaw : LocalLaw p N (G.site p y)
  pin : Pure N (Null p) (p.siteDen y Y)

/-- Level stability available around a reference level. -/
def AnchorLevel (p : Plane) (M N : ℝ) (l : Label) (G : Rest) (Y : MF) (a : K) : Prop :=
  ∃ b, ∀ ⦃f⦄, SymF f → Hard p N l f →
    ∀ {L W}, 0 ≤ L → M ≤ W →
    p.MatrixSector l a b L W f →
    p.MatrixSector l a b L W (G.answer Y f 0).1

def detectPrice (N R : ℝ) := fee R + 5*N

def reachPrice (N R loss : ℝ) := N+loss+fee R

namespace Recital

variable {G : Rest} {Y f : MF} {loss : ℝ} {X k : X4} {r : ℝ}

local notation "P!" => Port.atSite N p y l G Y

theorem pin_pure (s : Recital p M N R y l G Y loss) :
    Pure N (Null p) (P!).pin :=
  fun hx h => s.pin hx h.of_keep

variable [ElemTheory] [PacketTheory]

/-- Elliptic propagation in any response. -/
theorem off (s : Recital p M N R y l G Y loss)
    (resp : (P!).Response f u)
    (hx : Price 0 (X 2)) (h : GrabM N u X k r)
    (low : Low 0 (char p X k)) :
    GrabM N f X k (r-2*N) :=
  resp.off s.pin_pure hx (s.localLaw hx resp.light (resp.tone.screen X)
    h low (resp.tone.axis h s.charge.low)) low

theorem pure (s : Recital p M N R y l G Y loss)
    (resp : (P!).Response f u)
    (pure : Pure N (Null p) f) : Pure N (Null p) u := by
  intro X k r hx h
  by_contra low
  exact low (pure hx (s.off resp hx h low))

variable [PlaneTheory] [ArcTheory]

omit [PacketTheory] in
theorem answer (s : Recital p M N R y l G Y loss)
    (hard : Hard p N l f) (sym : SymF f) :
    (P!).Response (p.siteDen y f) (p.siteF y (G.answer Y f 0).1) :=
  Port.response_site s.plane s.site s.cov s.solve.slot.toProfile
    (s.solve.solves hard sym (fun _ => rfl)).toSolution
    (s.D_iff.mpr hard) (s.F_iff.mpr (s.solve.maps hard sym (fun _ => rfl)))

omit [PacketTheory] [ElemTheory] [PlaneTheory] [ArcTheory] in
theorem listen_move (site : SiteLaw p)
    (tu : Profile l u) (tf : Profile l f) (y : K) :
    listen (p.siteDen y f) (p.siteF y u) =
      listen (p.centered y f) (p.centered y u) := by
  rw [← conj_listen, site.listen_site tu tf, conj_listen]
  have h := tf.bar.eePair tu
  rw [neg_add_cancel] at h
  exact (site.pave_centered h y).symm

variable [IntegrationTheory] [GenericTheory] [FourierTheory]
variable [FilterTheory] [TransferTheory] [ModeTheory]

theorem anchor_out (s : Recital p M N R y l G Y loss)
    {n} (mic : Mic p M N (p.retune y l) n (p.centered y f))
    (sym : SymF f)
    {a} (anchor : AnchorLevel p M N l G Y a)
    (gap : High (-N) (n.level - a)) :
    Pure N (Round p N (p.retune y l) a) (p.siteF y (G.answer Y f 0).1) := by
  obtain ⟨b, hb⟩ := anchor
  obtain ⟨r, hr, pg⟩ := gap
  obtain ⟨q, pq⟩ := exists_price (n.key - keyAt p y l b)
  let L := max 0 (-r)
  let W := max M (-q)
  have L₀ : 0 ≤ L := le_max_left ..
  have W₀ : M ≤ W := le_max_left ..
  have hard := s.tone_iff.mp mic.tone
  have src : p.MatrixSector l a b L W f :=
    (s.sector hard.toProfile).mp fun i j => sector_shift (mic.sector i j) L₀ W₀
      (pg.mono (neg_le.mp (le_max_right ..)))
      (pq.mono (neg_le.mp (le_max_right ..)))
  have target := s.solve.maps hard sym (fun _ => rfl : Y = 0 → (0:KC) = 0)
  have dst := (s.sector target.toProfile).mpr (hb sym hard L₀ W₀ src)
  intro X k r hx h
  have small : L < N := max_lt s.pos (by linarith only [hr])
  exact s.round (s.tone_iff.mpr target) small dst hx (s.F_cross target hx h)

/-- A single probe detects both invariants. Its response has level
stability when we can anchor at a reference level. -/
theorem probe (s : Recital p M N R y l G Y loss)
    (t : Tone N (p.retune y l) u) (light : Light u)
    (hx : Price 0 (X 2)) (h : GrabM N u X k r) :
    ∃ f v n, ¬Price (r + detectPrice N R) (listen f u) ∧
      (P!).Response f v ∧ Price (-reachPrice N R loss) v ∧
      Mark p N (p.retune y l) n X k ∧ Pure N (Mark p N (p.retune y l) n) f ∧
      ∀ a, AnchorLevel p M N l G Y a → High (-N) (n.level-a) →
        Pure N (Round p N (p.retune y l) a) v := by
  obtain ⟨w, rfl, sym⟩ : ∃ w : MF, u = p.siteF y w ∧ SymF w :=
    ⟨p.siteF (-y) u, by rw [← s.site.add_siteF, neg_add_cancel, s.site.zero_siteF],
      s.site.sym_siteF light.sym _⟩
  have hw := s.F_iff.mp t
  obtain ⟨n, c, _, m, g, mic, bad⟩ := s.listen (s.tone_iff.mpr hw)
    (fun _ => sym _) hx (s.F_cross hw hx h)
  obtain ⟨f, rfl, sym', cheap⟩ :
      ∃ f : MF, g = p.centered y f ∧ SymF f ∧ Price (-N) f :=
    ⟨p.centered (-y) g,
      by rw [centered_centered, add_neg_cancel, centered_zero],
      fun _ => mic.sym _, fun _ => mic.price _⟩
  have hf := s.tone_iff.mp mic.tone
  refine ⟨_, _, n, ?_, s.answer hf sym', ?_, m, ?_, fun _ => s.anchor_out mic sym'⟩
  · rwa [listen_move s.site hw.toProfile hf.toProfile, detectPrice, ← add_assoc]
  · have ok : Y = 0 → (0:KC) = 0 := fun _ => rfl
    have pr := s.F_cost (s.solve.maps hf sym' ok)
      (s.solve.price hf sym' ok cheap Price.zero).fst
    exact pr.mono (by unfold reachPrice; linarith only)
  · intro X' k' r' hx' h'
    exact s.fixed mic.tone c.fst (by simp [c.spin]) mic.sector hx' (s.D_cross hf hx' h')

theorem detect_null (s : Recital p M N R y l G Y loss) :
    (P!).Detects (detectPrice N R) (reachPrice N R loss) (Null p) := by
  intro u X k r t light hx h
  obtain ⟨f, v, n, bad, resp, pr, m, pure, _⟩ := s.probe t light hx h
  have seen : Pure N (fun Y j => Null p Y j ↔ Null p X k) f :=
    fun hy g => (pure hy g).null.trans m.null.symm
  exact ⟨f, v, bad, resp, pr, seen, fun null =>
    s.pure resp (fun hy g => (seen hy g).mpr null)⟩

theorem detect_round (s : Recital p M N R y l G Y loss)
    {a} (anchor : AnchorLevel p M N l G Y a) :
    (P!).Detects (detectPrice N R) (reachPrice N R loss)
      (Round p N (p.retune y l) a) := by
  intro u X k r t light hx h
  obtain ⟨f, v, n, bad, resp, pr, m, pure, out⟩ := s.probe t light hx h
  have iff := m.round.iff (b := a) s.toLoud
  exact ⟨f, v, bad, resp, pr, fun hy g =>
      ((pure hy g).round.iff s.toLoud).trans iff.symm,
    fun ray => out a anchor (iff.mp ray)⟩

theorem characteristic (s : Recital p M N R y l G Y loss)
    (resp : (P!).Response f u)
    (hx : Price 0 (X 2)) (h : GrabM N u X k r) (high : High 0 (char p X k)) :
    ∃ X' k', Price 0 (X' 2) ∧ High 0 (char p X' k') ∧
      GrabM N f X' k' (r + detectPrice N R + reachPrice N R loss) :=
  s.detect_null.trace s.pos s.law resp hx h high

theorem round_preservation (s : Recital p M N R y l G Y loss)
    (resp : (P!).Response f u) {a}
    (anchor : AnchorLevel p M N l G Y a) :
    Pure N (Round p N (p.retune y l) a) f →
    Pure N (Round p N (p.retune y l) a) u :=
  (s.detect_round anchor).preserves s.pos s.law resp

end Recital

/-! ## Narrow seats -/

theorem Λ_retune (p : Plane) (y : K) {n : Note} (q : n.q ≠ 0) :
    p.Λ (retuneNote p y n) = p.Λ n := by
  rw [Λ_formula, Λ_formula, ← p.tune_retune y (l := n.lab) q]
  rfl

/-- A packet on the cone with given radial energy. -/
def Ringing (p : Plane) (N : ℝ) (l : Label) (a : K) (X k : X4) : Prop :=
  Null p X k ∧ Round p N l a X k

section
variable [IntegrationTheory] [GenericTheory] [ArcTheory] [FilterTheory] [TransferTheory]
variable [PacketTheory] [PlaneTheory] [ElemTheory] [ModeTheory] [FourierTheory]

theorem Recital.ring {G : Rest} {Y f : MF} {loss : ℝ}
    (s : Recital p M N R y l G Y loss)
    (resp : (Port.atSite N p y l G Y).Response f u)
    {a} (anchor : AnchorLevel p M N l G Y a)
    (t : Pure N (Ringing p N (p.retune y l) a) f) :
    Pure N (Ringing p N (p.retune y l) a) u :=
  fun hx h =>
    ⟨s.pure resp (fun hx h => (t hx h).1) hx h,
      s.round_preservation resp anchor (fun hx h => (t hx h).2) hx h⟩

theorem Seat.narrow (s : Seat p M N R y l)
    {n} (quiet : Quiet p N n) (e : n.1 = l.1) (spin : Price 0 n.spin)
    (hard : Hard p N l u)
    (sector : p.MatrixSector l n.level n.key 0 M u) :
    Pure N (Ringing p N (p.retune y l) n.level) (p.siteF y u) ∧
    Pure N (Ringing p N (p.retune y l) n.level) (p.siteDen y u) := by
  have q : n.q ≠ 0 := by rw [Note.q, e]; exact s.q.ne_zero
  have ty := s.tone_iff.mpr hard
  let m := retuneNote p y n
  have i : m.1 = (p.retune y l).1 := by
    simp only [m, retuneNote, Plane.retune, Label.b, Label.q, Note.lab, e]
  have j : m.key = keyAt p y l n.key := by
    simp only [m, retuneNote, keyAt, Note.lab, e]
  have qm : Quiet p N m := by rwa [Quiet, Λ_retune p y q]
  have pure : Pure N (Ringing p N (p.retune y l) n.level) (p.centered y u) := by
    intro X k r hx h
    have mark := s.fixed ty i spin
      (by rw [j]; exact (s.sector hard.toProfile).mpr sector) hx h
    exact ⟨mark.null.mpr qm, mark.round⟩
  exact ⟨fun hx h => pure hx (s.F_cross hard hx h),
    fun hx h => pure hx (s.D_cross hard hx h)⟩

end

/-- Top toric frequencies agree in the residue field. -/
structure Unison (N : ℝ) (l l' : Label) : Prop where
  b : Blend (mon N*l.b) (mon N*l'.b)
  q : Blend (mon N*l.q) (mon N*l'.q)

theorem pitch_scale (l : Label) (N : ℝ) :
    l.pitch = (mon N*l.b)/(mon N*l.q) :=
  (mul_div_mul_left _ _ (ExactPrice.mon N).ne_zero).symm

theorem energy_scale (q a : K) (N : ℝ) :
    (2*a+1) / |q| = (mon N*(2*a+1)) / |mon N*q| := by
  rw [abs_mul, abs_of_pos (mon_pos N),
    mul_div_mul_left _ _ (ExactPrice.mon N).ne_zero]

theorem Blend.abs {a b} (h : Blend a b) : Blend |a| |b| :=
  ⟨h.left.abs, h.right.abs, h.gap.of_abs_le (abs_abs_sub_abs_le_abs_sub a b)⟩

namespace Unison
variable {l' : Label}

theorem self (h : Loud N l) : Unison N l l :=
  ⟨.same h.B, .same h.Q.price⟩

theorem symm (h : Unison N l l') : Unison N l' l := ⟨h.b.symm, h.q.symm⟩

theorem plus (h : Loud N l) (b : High (-N) l'.b) (q : High (-N) l'.q) :
    Unison N (l+l') l where
  b := .of_gap (by
    change High 0 (_ * (l.b+l'.b) - _)
    rw [mul_add, add_sub_cancel_left]
    simpa using (Price.mon N).mul_high b) h.B
  q := .of_gap (by
    change High 0 (_ * (l.q+l'.q) - _)
    rw [mul_add, add_sub_cancel_left]
    simpa using (Price.mon N).mul_high q) h.Q.price

theorem pitch (h : Unison N l l') (t : Loud N l') : Blend l.pitch l'.pitch := by
  rw [pitch_scale l N, pitch_scale l' N]
  exact h.b.div h.q t.Q.low

theorem loud (h : Unison N l l') (t : Loud N l') : Loud N l := by
  refine ⟨?_, (h.pitch t).left⟩
  have q : ExactPrice 0 (mon N*l.q) := ⟨h.q.left, h.q.low t.Q.low⟩
  simpa only [add_zero, inv_mul_cancel_left₀ (ExactPrice.mon N).ne_zero] using
    (ExactPrice.mon N).inv.mul q

theorem ring (h : Unison N l l') (t : Loud N l')
    {X k a} (v : Venue p M X) (pos : 0 ≤ N) (level : Price (-N) a)
    (freq : Price 0 k) :
    Ringing p N l a X k ↔ Ringing p N l' a X k := by
  refine and_congr_right (fun _ => ?_)
  let d := h.pitch t
  let ρ := Blend.same v.ρ.price
  have z : Blend (p.xiCoord l.pitch X) (p.xiCoord l'.pitch X) :=
    ((Blend.same v.x.price).sub (d.mul (.same v.ξ.price))).div ρ (v.unitρ X).low
  have sl : Blend (radialSlope p l.pitch X) (radialSlope p l'.pitch X) :=
    (d.mul (.same v.ξ'.price)).add ((Blend.same v.ρ'.price).mul z)
  have sp : Blend (speed p N l X k) (speed p N l' X k) :=
    ρ.mul (((Blend.same (freq.apply 2)).div h.q t.Q.low).sub sl)
  refine Blend.high_iff ((z.sq.add sp.sq).sub ?_)
  rw [energy_scale l.q a N, energy_scale l'.q a N]
  have ha : Price (-N) (2*a) := by simpa using two_unit.price.mul level
  apply Blend.div (.same _) h.q.abs t.Q.abs.low
  simpa using (Price.mon N).mul (ha.add (Price.one.mono (neg_nonpos.mpr pos)))

end Unison

theorem Tone.freq [PacketTheory] (t : Tone N l u) {X k r}
    (h : GrabM N u X k r) : Price 0 k :=
  let ⟨i, j, g⟩ := h
  g.freq (t.screen X i j)

theorem Seat.runs [Request] [Design] [Forecast]
    [IntegrationTheory] [ArcTheory] [PlaneTheory] [FilterTheory] [TransferTheory]
    [ElemTheory] [PacketTheory]
    {s : Stage} (seat : Seat s.toPlane M s.bandN R y l)
    (hard : Hard s.toPlane s.bandN l u) {n : Note} (level : Price (-s.bandN) n.level)
    (uni : Unison s.bandN (s.retune y l) (s.retune y n.lab))
    (ring : Pure s.bandN (Ringing s.toPlane s.bandN (s.retune y l) n.level) (s.siteF y u)) :
    Runs s y n l u := by
  refine ⟨hard, ?_⟩
  intro X k r hx h
  have tone := seat.F_iff.mpr hard
  have freq := tone.freq h
  have nn := uni.symm.loud seat.toLoud
  have eq := uni.ring nn (venue seat.plane hx) seat.pos.le level freq
  have ⟨null, round⟩ := eq.mp (ring hx h)
  obtain ⟨i, j, g⟩ := h
  have ⟨b, q⟩ := g.toric (tone.screen X i j) (tone.flo.entry i j)
  refine ⟨freq, null, b.sub_trans uni.b.gap, q.sub_trans uni.q.gap, ?_⟩
  have nq : n.lab.q ≠ 0 := nn.ne
  rw [Round, radius, speed, radialSlope, s.pitch_retune y nq, ← sub_sub] at round
  exact round

/-! ## Local cone comparison -/

theorem char_sq (p : Plane) (X k : X4) :
    SW.sq (p.cometric X) k = char p X k := by
  simp only [SW.sq, dotProduct, Matrix.mulVec, Fin.sum_univ_four,
    Plane.cometric, Matrix.of_apply, Plane.getFour, Plane.k, Plane.f, char,
    zero_mul, one_mul, add_zero, zero_add]
  ring

theorem plane_sq [PlaneTheory] (hp : p.Valid M) (X k : X4) :
    SW.sq (p.rest.gc X)⁻¹ (cov k) = (char p X k : KC) := by
  let f := algebraMap K KC
  have d : IsUnit (p.metric X).det :=
    isUnit_iff_ne_zero.mpr (hp.geometry.valid.neg X).ne
  have e : (p.rest.gc X)⁻¹ = (p.cometric X).map f := by
    apply Matrix.inv_eq_right_inv
    change f.mapMatrix (p.metric X) * f.mapMatrix _ = 1
    rw [← hp.geometry.metric_inv, ← map_mul, Matrix.mul_nonsing_inv _ d, map_one]
  have v : f ∘ ((p.cometric X) *ᵥ k) = (p.cometric X).map f *ᵥ cov k :=
    funext (f.map_mulVec _ _)
  rw [e, SW.sq, ← v, ← char_sq]
  exact (f.map_dotProduct _ _).symm

theorem low_sq {u v : KM} {k : X4}
    (pr : Price 0 k) (gap : High 0 (u-v))
    (lo : Low 0 (SW.sq v (cov k))) : Low 0 (SW.sq u (cov k)) := by
  have s : High 0 (SW.sq u (cov k)-SW.sq v (cov k)) := by
    rw [SW.sq, SW.sq, ← dotProduct_sub, ← Matrix.sub_mulVec]
    rw [dotProduct]
    refine High.sum fun i _ => ?_
    have pk i : Price 0 (cov k i) := (pr.apply i).ofK
    have h : High 0 (((u-v) *ᵥ cov k) i) := by
      change High _ ((u-v) i ⬝ᵥ cov k)
      unfold dotProduct
      refine High.sum fun j _ => ?_
      simpa only [zero_add] using (high_matrix_iff.mp gap i j).mul_price (pk j)
    simpa only [zero_add] using (pk i).mul_high h
  rw [← sub_add_cancel (SW.sq u _) (SW.sq v _), add_comm]
  exact lo.add s

/-- Local background in a seat frame. The Jacobi operator
has reference characteristics there. -/
structure Hall (p : Plane) (M : ℝ) (G : Rest) : Prop where
  plane : p.Valid M
  valid : G.Valid
  width : UniformZ M G.base
  base {X} (hx : Price 0 (X 2)) : Price 0 (G.base X)
  gc {X} (hx : Price 0 (X 2)) : Price 0 (G.gc X)
  inverse {X} (hx : Price 0 (X 2)) :
    High 0 ((G.gc X)⁻¹ - (p.rest.gc X)⁻¹)
  mu (X) : Low 0 (G.mu X)

variable {G : Rest}

theorem Hall.backdrop (h : Hall p M G) {X} (hx : Price 0 (X 2)) :
    Backdrop M G X :=
  ⟨h.valid, fun a => Screen.of_uniform (h.width.apply a) _,
    fun _ d => h.base (radial_disc le_rfl hx d)⟩

theorem Hall.law [PlaneTheory] [SW.Theory] [IntegrationTheory] [GenericTheory]
    [ArcTheory] [FilterTheory] [TransferTheory] [FourierTheory]
    (h : Hall p M G) (small : M ≤ N/2) : LocalLaw p N G := by
  intro X k r hx u light screen g lo low
  apply elliptic (h.backdrop hx) h.plane.nonneg small low _ screen light g
  intro pr x d
  have hw := radial_disc le_rfl hx d
  refine ⟨h.gc hw, h.mu x, low_sq pr (h.inverse hw) ?_⟩
  have gap : Blend (char p x k) (char p X k) := by
    rw [char_eq, char_eq p X k]
    exact (venue h.plane hx).pitch_gap (.same (pr.apply _)) (.same (pr.apply _)) d pr
  rw [plane_sq h.plane]
  exact (gap.low lo).ofK

omit [Zoom] in
theorem price_plus {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A]
    {x y : A} {e} (hx : Price 0 x) (diff : Price e (y-x)) (he : 0 ≤ e) : Price 0 y := by
  simpa only [sub_add_cancel] using (diff.mono he).add hx

theorem hall (hp : p.Valid M) (tape : TapeLaw p M)
    (hg : G.Valid) (cost : G.CostLaw)
    {r} (coat : G.CoatLaw r M) (small : r ≤ M)
    {step} {G' : Rest}
    (bridge : ∀ X, Price 0 (X 2) → Rest.Tape R step p.rest G G' X)
    (pos : 0 ≤ R) (gap : 18*R < step) : Hall p M G := by
  have center X (hx : Price 0 (X 2)) :=
    tape.tape (R := 0) le_rfl (X := X) (by simpa) step
  refine ⟨hp, hg, sleeve_width coat.base small, ?_, ?_, ?_, fun x => (cost.mu x).low⟩
  · exact fun hx => price_plus (by simpa using (center _ hx).base.center)
      (bridge _ hx).base.gap (by linarith only [gap, pos])
  · exact fun hx => price_plus (by simpa using (center _ hx).gc.center)
      (bridge _ hx).gc.gap (by linarith only [gap, pos])
  · exact fun hx => (bridge _ hx).inv.gap.high (by linarith only [gap])

/-! ## Operators in the seat -/

theorem Tone.zeroOutside (t : Tone N l u) (X) (hx : ¬Price 0 (X 2)) :
    u X = 0 := by
  by_contra g
  exact hx (t.support X g)

theorem outside_disc (pos : 0 ≤ N) {X x : X4} (hx : ¬Price 0 (X 2)) (h : x ∈ disc N X) :
    ¬Price 0 (x 2) :=
  fun g => hx (radial_disc pos g (by rw [disc_eq h]; exact mem_disc_self))

theorem Tone.ofLocal (pr : Profile l u) (pos : 0 ≤ N)
    (supp : ∀ X, ¬Price 0 (X 2) → u X = 0)
    (hol : ∀ X, Price 0 (X 2) → ∀ i j, Hol (fun x => u x i j) (disc N X)) :
    Tone N l u := by
  refine ⟨pr, ⟨pr.reg.lifts, fun X => ?_⟩, fun X ne => by
    by_contra g
    exact ne (supp X g)⟩
  by_cases hx : Price 0 (X 2)
  · exact hol_pi_iff.mpr fun i => hol_pi_iff.mpr (hol X hx i)
  exact (Hol.const 0).congr fun x h => (supp x (outside_disc pos hx h)).symm

theorem D_out {f : X4 → KC} (h : ∀ X, ¬Price 0 (X 2) → f X = 0) (i) :
    ∀ X, ¬Price 0 (X 2) → Cal.D i f X = 0 := by
  intro X hx
  rw [Cal.D_zoom, difZ_congr (g := fun _ => 0) _, difZ_const]
  exact Filter.mem_of_superset (disc_mem_nhdsZ 0)
    (fun _ g => h _ (outside_disc le_rfl hx g))

theorem Tone.jet_out (t : Tone N l u) {X} (hx : ¬Price 0 (X 2)) (d) :
    jet4 u X d = 0 := by
  have h i j (x : X4) (g : ¬Price 0 (x 2)) : u x i j = 0 := by rw [t.zeroOutside x g]; rfl
  cases d with
  | v i j => exact h i j X hx
  | d m i j => exact D_out (h i j) m X hx
  | dd m n i j => exact D_out (D_out (h i j) n) m X hx

theorem Hall.L [PacketTheory]
    (s : Hall p M G) (law : G.HessLaw) (wide : M ≤ N)
    (t : Tone N l u) : Tone N l (G.L u) := by
  have pos := s.plane.nonneg.trans wide
  apply Tone.ofLocal (law.profile_L t.toProfile) pos
  · intro X hx
    ext i j : 1
    simp [s.valid.expand_L, t.jet_out hx]
  intro X hx i j
  simp_rw [s.valid.expand_L]
  exact Hol.sum fun d _ =>
    let c := coeff_screen (Invoice.kernel_L d i j).recipe (s.backdrop hx)
    ((c.mono wide).times (jet_screen pos (t.screen X) d)).hol _ mem_disc_self

theorem ScreenM.mono {X} (h : ScreenM M u X) (wide : M ≤ N) :
    ScreenM N u X :=
  fun i j => (h i j).mono wide

theorem Backdrop.mono {X} (h : Backdrop M G X) (wide : M ≤ N) :
    Backdrop N G X :=
  ⟨h.valid, fun a => (h.screen a).mono wide, h.base⟩

theorem Hall.D2 [PacketTheory]
    (s : Hall p M G) {B} (grow : M ≤ B) (small : B < N)
    {H} (slow : ∀ X, Price 0 (X 2) → ScreenM B H X)
    (t : Tone N l u) {l'} (pr : Profile l' (G.D2 H u))
    {ray : X4 → X4 → Prop} (pure : Pure N ray u) :
    Tone N l' (G.D2 H u) ∧ Pure N ray (G.D2 H u) := by
  have lo := s.plane.nonneg.trans grow
  have pos := lo.trans small.le
  refine ⟨.ofLocal pr pos ?_ ?_, ?_⟩
  · intro X hx
    ext i j : 1
    simp [G.expand_D2, t.jet_out hx]
  · intro X hx i j
    simp_rw [G.expand_D2]
    exact Hol.sum fun a _ => Hol.sum fun b _ =>
      let c := coeff_screen (Invoice.kernel_B a b i j).recipe (s.backdrop hx)
      ((((c.mono grow).times (jet_screen lo (slow X hx) a)).mono small.le).times
        (jet_screen pos (t.screen X) b)).hol _ mem_disc_self
  intro X k r hx g
  obtain ⟨q, h⟩ := grab_D2 ((s.backdrop hx).mono grow) lo small (slow X hx) (t.screen X) g
  exact pure hx h

theorem ScreenM.matMul {X} (ha : ScreenM N a X) (hb : ScreenM N b X) :
    ScreenM N (fun x => a x * b x) X := by
  intro i j
  simp_rw [Matrix.mul_apply]
  have s k := (ha i k).times (hb k j)
  exact ⟨LiftsOn.sum (fun k _ => (s k).lifts),
    fun x hx => Hol.sum (fun k _ => (s k).hol x hx)⟩

theorem Seat.insert (s : Seat p M N R y l)
    {B} (grow : M ≤ B) {H : MF} (reg : Reg H)
    (hol : ∀ X, Price 0 (X 2) → Hol (p.centered y H) (disc B X))
    (X) (hx : Price 0 (X 2)) : ScreenM B (p.siteF y H) X := by
  have lift : Lifts (p.centered y H) :=
    reg.lifts.comp (s.site.reg_site y).lifts (fun _ _ => trivial)
  have t : ScreenM B (p.centered y H) X :=
    fun i j => ⟨((lift.apply i).apply j).mono (Set.subset_univ _), fun _ d =>
      ((hol _ (radial_disc le_rfl hx d)).apply i).apply j⟩
  have a : ScreenM B (fwd p y) X :=
    fun i j => (Screen.of_uniform (s.forward.reg.entry i j) X).mono grow
  have b : ScreenM B (fun x => (fwd p y x)ᵀ) X := fun i j => a j i
  exact (b.matMul t).matMul a

theorem Seat.drive [ElemTheory] [PlaneTheory] [ArcTheory] [PacketTheory]
    (s : Seat p M N R y l) (bg : Hall p M (G.site p y))
    (cov : G.CovarianceLaw) (law : G.HessLaw)
    {B} (grow : M ≤ B) (small : B < N)
    {H : MF} (reg : Reg H) (sym : SymF H) {l₁ l₂}
    (flo : Flo l₁ H) (hol : ∀ X, Price 0 (X 2) → Hol (p.centered y H) (disc B X))
    (ptr : l₂+l₁=l)
    (pr : Profile l₂ u) (tone : Tone N (p.retune y l₂) (p.siteF y u)) (su : SymF u)
    {ray : X4 → X4 → Prop} (pure : Pure N ray (p.siteF y u)) :
    Hard p N l (G.D2 H u) ∧ SymF (G.D2 H u) ∧ Pure N ray (p.siteDen y (G.D2 H u)) := by
  have prof : Profile l (G.D2 H u) := by
    rw [← ptr, law.D2_comm]
    exact ⟨law.reg_D2 pr.reg reg, law.short_D2 pr.reg pr.short _,
      law.flo_D2 pr.reg reg pr.flo flo⟩
  have e := cov.D2_site s.plane y reg pr.reg sym su
  have tp := s.site.profile_siteDen prof y
  rw [← e] at tp
  have h := bg.D2 grow small (s.insert grow reg hol) tone tp pure
  rw [e] at h
  exact ⟨s.D_iff.mp h.1, law.sym_D2 reg pr.reg sym su, h.2⟩

theorem Tone.neg (t : Tone N l u) : Tone N l (-u) :=
  ⟨t.toProfile.neg, t.width.neg', fun X h => t.support X (fun e => h (by simp [e]))⟩

theorem Tone.keep (t : Tone N l u) (a) : Tone N l (keepOff a u) := by
  refine ⟨t.toProfile.keepOff _, .matrix (fun i j => ?_), fun X h => t.support X ?_⟩
  · by_cases h : i=a ∨ j=a
    · simp only [keepOff, Matrix.of_apply, ite_eq_left h]
      exact .const _
    · simp only [keepOff, Matrix.of_apply, ite_eq_right h]
      exact t.width.entry i j
  · exact fun e => h (by ext i j : 1; simp [keepOff, e])

theorem Port.residual [PacketTheory] {P : Port} (bg : Hall p M P.G)
    (small : M ≤ P.N) (law : P.G.HessLaw) (zero : P.pin=0)
    (t : Tone P.N P.l u) (h : Light u) :
    P.Response (-keepOff 1 (P.G.L u)) u := by
  refine ⟨((bg.L law small t).keep _).neg, t, h,
    by rw [zero, listen_zero_left], 0, ?_⟩
  rw [zero_smul]
  ext X i j : 2
  simp only [keepOff, Matrix.of_apply, Pi.add_apply, Pi.neg_apply,
    Matrix.add_apply, Matrix.neg_apply]
  split <;> simp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF
