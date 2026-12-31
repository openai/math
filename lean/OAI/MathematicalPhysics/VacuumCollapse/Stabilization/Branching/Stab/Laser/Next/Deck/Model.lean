module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck.Tackle
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck

open scoped Names

open_stabilization_methods

/-!
# Linear solver for WKB continuation

We implement the linear solver step of `Cruise` using the three-channel
model of `Tackle`. (Later, we will specify its coefficients and
verify the gain hypotheses.)

Amplitude transport contributes to the deleted-wave equation
via its angle derivative, which cannot absorb a mean.
Accordingly we feed a periodic primitive of the error to the transport
solver. Its missing mean term goes into the **slow** wave equation.

Our solving operator extends prescribed input while correcting error.
It is linear, totalized even on nonsmooth fields; we can thus also use
estimates with arbitrarily tiny increments. The linear equations
themselves hold up to a tail (a large negative power of frequency
times size of input), due to cutting amplitude transport short
at large ray ages.

We also do the structural parts of proving gain (echoes, support, dark
row) and conclude that `Rigged` with `Improves` suffice for the
desired `Pilot`.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.Ha SmoothBranching.Ha Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra Set
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

/-!
## Individual channel solves in the WKB model

We solve the slow, phase and amplitude channels with given sources.
For phase this includes treating the coupling from slow as source;
at assembly (`Fit`) we can thus use a triangular solve.

In all three channels we have a matching problem: solve with a
prescribed field on the row (open layer of matching), and with the
right-hand side tapered appropriately. This allows using retarded
solutions with zero input from the past.
-/

open Filter Branching.Micro SmoothBranching.Micro
open scoped Real

variable {d : Deck} {q b n k j : ℕ} {a a' : Hy ℝ}
  {flag : Prop} {A : Set Sp} {ω : Scale} {S : Hy Screen} {σ : Screen}
variable {r : Rig}

/-! ## Linear patching with two inputs

Extend data `f` with operator `L`, tapered across a collar, to solve up
to source `s`. The inverse `R` is used on the residual (which should
vanish on the row); thus it only has to solve with support.
-/

namespace Ramp

variable {X E : Type} [AddCommGroup E] [Module ℝ E]

def mul (m : X → ℝ) : (X → E) →ₗ[ℝ] (X → E) where
  toFun f := m • f
  map_add' f g := funext fun x => smul_add (m x) (f x) (g x)
  map_smul' r f := funext fun x => smul_comm (m x) r (f x)

variable (m : X → ℝ) (L R : (X → E) →ₗ[ℝ] (X → E))

def debt : (X → E) × (X → E) →ₗ[ℝ] (X → E) :=
  LinearMap.snd .. + (((mul m).comp L - L.comp (mul m)).comp (.fst ..))

def patch : (X → E) × (X → E) →ₗ[ℝ] (X → E) :=
  (mul m).comp (.fst ..) + R.comp (debt m L)

variable (L R : Hy ((X → E) →ₗ[ℝ] (X → E)))

/-- Regularity/cost, row agreement and equation in target area. -/
structure Ticket (row : Set X) (target : Hy (Set X)) (p : Hy (X → E) → Prop)
    (f s u : Hy (X → E)) : Prop where
  cost : p u
  same : Ev (EqOn u f row)
  solve : Ev (EqOn (L u) (m • L f + s) target)

theorem run {row : Set X} {target : Hy (Set X)} {p : Hy (X → E) → Prop}
    (charge : Hy (X → E) → Prop) {f s : Hy (X → E)}
    (hm : EqOn m 1 row)
    (hL : Ev (∀ {g h}, EqOn g h row → EqOn (L g) (L h) row))
    (h0 : Ev (EqOn s 0 row))
    (pay : charge (s + (m • L f - L (m • f))))
    (add : ∀ g : Hy (X → E), p g → p (m • f + g))
    (fix : ∀ g : Hy (X → E), charge g → Ev (EqOn g 0 row) →
      p (R g) ∧ Ev (EqOn (R g) 0 row) ∧ Ev (EqOn (L (R g)) g target)) :
    Ticket m L row target p f s (patch m L R (f, s)) := by
  have em (g : X → E) : EqOn (m • g) g row := fun _ hx =>
    (congrArg (· • _) (hm hx)).trans (one_smul _ _)
  obtain ⟨h, hz, he⟩ := fix (debt m L (f, s)) pay (by
    filter_upwards [h0, hL] with _ h hL x hx
    change s x + ((m • L f) x - L (m • f) x) = 0
    rw [h hx, em _ hx, hL (em _) hx, sub_self, add_zero]; rfl)
  exact ⟨add _ h, hz.mono (fun h x hx => (congrArg₂ (· + ·) (em _ hx) (h hx)).trans (add_zero _)),
    he.mono fun he x hx => by
      change L (m • f + R _) x = _
      rw [map_add, Pi.add_apply, he hx]
      change _ + (s x + ((m • L f) x - L (m • f) x)) = (m • L f) x + s x
      abel⟩

end Ramp

theorem veil_row (d : Deck) : EqOn d.veil 1 d.row :=
  fun _ hx => veil_shadow hx.2.le

theorem Signal.veil {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Hy Scalar} {f : Hy (Sp → E)} (hf : Signal flag d.collar d.jump n Q f) (hd : d.Firm q b) :
    Signal flag d.active d.jump n Q (d.veil • f) :=
  hf.cut hd.cut hd.veil_periodic

theorem Rigged.firm (h : d.Rigged ω S r q b) : d.Firm q b := h.crew.toFirm

/-! ## Slow channel -/

theorem Rigged.hit_voice (h : d.Rigged ω S r q b) {f : Hy TenField}
    (ha : d.Boxed A) (room : n + 30 ≤ q) (hf : Voice flag A d.jump (n+2) a f) :
    Voice flag A d.jump n a (r.hit f) :=
  h.wave_voice ha room hf dial_valid.zero
    (fun _ => .of_forall ⟨fun _ => rfl, fun _ _ _ => rfl⟩)

def supply (d : Deck) : TenField →ₗ[ℝ] State :=
  d.walk.comp (d.stack.comp (.inl ..))

def fixWave (d : Deck) : TenField →ₗ[ℝ] TenField where
  toFun f := (d.rescue (d.supply f)).uncurry
  map_add' _ _ := by rw [map_add, map_add]; rfl
  map_smul' _ _ := by rw [map_smul, map_smul]; rfl

def motor (d : Deck) (r : Rig) := Ramp.patch d.veil r.hit d.fixWave

namespace Rigged

variable [PanelAPI] [RegAPI] [ParaPhysAPI] [BulwarkAPI]

theorem fixWave_ok (h : d.Rigged ω S r q b) (lower : 2 * W ≤ k) (upper : k + W ≤ q)
    (take : n < k - W)
    {g : Hy TenField} (hg : Voice flag d.active d.jump (k+10) a g)
    (hz : Ev (EqOn g 0 d.row)) :
    Voice flag d.active d.jump n a (d.fixWave g) ∧
    Ev (EqOn (d.fixWave g) 0 d.row) ∧ Ev (EqOn (r.hit (d.fixWave g)) g d.active) := by
  obtain ⟨bound, ext, e⟩ := (h.firm.stack_jb hg.jb JB.zero hz).walk h.firm.radius
  change d.supply g ≲g[Iso k univ] a at bound
  have high : Ev (Global k (d.supply g)) := ext.mono fun h => ⟨h.per, h.iso⟩
  have vanish : Ev (d.Vanishes (d.supply g)) :=
    filter_all _i => h.firm.of_shadow ¡ext (by unfold W at lower; omega)
      (fun _ hx => ((¡e) hx.1).trans (stack_shadow ¡hz hx))
  have reserve := BulwarkAPI.rescue h.firm lower upper
  obtain ⟨C, _, hC⟩ := reserve.bound
  have hb : d.rescue (d.supply g) ≲g[Iso (k-W) univ] a :=
    bound.map_constant C (filter_all _i => fun _ => hC _ (¡high).1 ¡vanish _)
  have h2 : JB univ 2 a (d.fixWave g) :=
    JB.of_iso (hb.iso_of_le (by unfold W at *; omega))
  have he : Ev (d.Rescues (k-W) (d.supply g) (d.rescue (d.supply g))) :=
    filter_all _i => reserve.solves _ ¡high ¡vanish
  refine ⟨⟨(JB.of_iso (hb.iso_of_le take)).restrict (subset_univ _),
    fun p => ?_⟩, he.mono (fun h _ hx => h.2.1.shadow ⟨hx.1.1, hx.2⟩), ?_⟩
  · exact filter_all _i => fun x _ => jump_periodic
      (reserve.periodic _ ¡high ¡vanish
        (walk_periodic (h.firm.stack_shifts ¡(hg.echo p) .zero))) x
  filter_upwards [he, h2.cd, e] with _ he cd e x hx
  have eq := h.wave (η := 0) (fun y _ => by simpa using cd y (mem_univ _)) hx
  rw [show Ground.curry (d.fixWave g) = _ from curry_uncurry (d.rescue _)] at eq
  exact ((eq.trans (he.2.2 hx.1)).trans (e hx.1)).trans (stack_active hx)

theorem motor_ok (h : d.Rigged ω S r q b) {f s : Hy TenField}
    (room : n + 4 * W ≤ q)
    (hf : Voice flag d.collar d.jump (n + 3 * W) a f)
    (hs : Voice flag d.active d.jump (n + 3 * W) a s)
    (h0 : Ev (EqOn s 0 d.row)) :
    Ramp.Ticket d.veil r.hit d.row d.active
      (Voice flag d.active d.jump n a) f s (d.motor r (f, s)) := by
  let k := n + 2 * W
  have lower : 2 * W ≤ k := Nat.le_add_left ..
  have upper : k + W ≤ q := by omega
  have room' : k + 10 + 30 ≤ q := by unfold W at *; omega
  have le : k + 10 + 2 ≤ n + 3 * W := by unfold k W; omega
  have x := hf.lower le
  have y := x.veil h.firm
  exact Ramp.run _ _ _ (Voice flag d.active d.jump (k+10) a) d.veil_row (.of_forall h.hit_row) h0
    ((hs.lower (by omega)).add
      (((h.hit_voice (.inr rfl) room' x).veil h.firm).sub (h.hit_voice (.inl rfl) room' y)))
    (fun _ => (y.lower (by omega)).add)
    (fun _ => h.fixWave_ok lower upper (by unfold k W; omega))

end Rigged

/-! ## Phase channel -/

theorem Rigged.rise_voice (h : d.Rigged ω S r q b) (ha : d.Boxed A) (room : n+30 ≤ q)
    {f : Hy TenField} (hf : Voice flag A d.jump n a f) :
    Signal flag A d.jump n (fun x => a * S.pw' x) (r.rise S f) :=
  (((h.tilt room).restrict ha.subset).clm hf).enlarge fun _ _ => by ugrow []

theorem Signal.drift {f Q : Hy Scalar} (hf : Signal flag A d.jump (n+1) Q f)
    (h : d.Rigged ω S r q b) (ha : d.Boxed A) (room : n+30 ≤ q) :
    Signal flag A d.jump n (fun x => Q x * S.w x) (d.drift S f) :=
  ((hf.dlin (h.firm.open_box ha)).clm ((h.ray room).restrict ha.subset)).smul 2

def phaseInverse (σ : Screen) : Scalar →ₗ[ℝ] Scalar :=
  σ.phase.comp ((2:ℝ)⁻¹ • LinearMap.id)

def fly (d : Deck) (σ : Screen) :=
  Ramp.patch d.veil (d.drift σ) (phaseInverse σ)

theorem Firm.drift_row (hd : d.Firm q b) {f g} (he : EqOn f g d.row) :
    EqOn (d.drift σ f) (d.drift σ g) d.row :=
  fun _ hx => congrArg (fun (l : Sp →L[ℝ] ℝ) => (2:ℝ) • l _)
    (Dlin_congr (he.eventuallyEq_of_mem (hd.open_row.mem_nhds hx)))

theorem Rigged.fly_ok (hr : d.Rigged ω S r q b) {f s : Hy Scalar} (pos : 0 < n)
    (room : n + 100 ≤ q)
    (hf : Signal flag d.collar d.jump (n+1) (fun x => a * S.pw x) f)
    (hs : Signal flag d.active d.jump n (fun x => a * S.pw' x) s)
    (h0 : Ev (EqOn s 0 d.row)) :
    Ramp.Ticket d.veil (d.drift S) d.row (S.core d.active)
      (Signal flag d.active d.jump n (fun x => a * S.pw x)) f s (d.fly S (f, s)) := by
  have hd := hr.firm
  -- Strengthen the collar term before estimating the debit.
  have cf : Signal flag d.collar d.jump (n+1) (fun x => a * S.w x) f :=
    hf.enlarge fun x hx => by unfold Screen.pw; ugrow [hr.crew.collar_easy x hx]
  have debit := ((cf.drift hr (.inr rfl) (by omega)).veil hd).sub
    ((cf.veil hd).drift hr (.inl rfl) (by omega))
  refine Ramp.run _ _ _ (Signal flag d.active d.jump n (fun x => a * S.pw' x))
    d.veil_row (.of_forall hd.drift_row) h0
    (hs.add (debit.enlarge fun _ _ => by unfold Screen.pw'; ugrow []))
    (fun _ => ((hf.veil hd).lower (Nat.le_succ _)).add) (fun g hg hz => ?_)
  have cost := hg.smul 2⁻¹
  obtain ⟨jb, e⟩ := hr.crew.screen.phase pos room cost.cost (hz.mono fun h _ hx =>
    (congrArg ((2:ℝ)⁻¹ • ·) (h hx)).trans (smul_zero _))
  refine ⟨⟨jb, fun p => filter_all _i => (¡e).2.1 ¡(cost.echo p)⟩, e.mono (·.1), ?_⟩
  filter_upwards [e, jb.cd] with _ e cd x hx
  change (2 : ℝ) • Dlin (S.phase ((2:ℝ)⁻¹ • g)) x (S.ray d x) = g x
  rw [Dlin_eq ((cd x hx.1).differentiableAt (by exact_mod_cast pos.ne')), e.2.2 x hx,
    Pi.smul_apply, smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

/-! ## Amplitude channel -/

structure Song (d : Deck) (S : Hy Screen) (flag : Prop) (A : Set Sp) (n : ℕ)
    (B : Hy (Pad → ℝ)) (a : Hy ℝ) (f : Hy Carrier) : Prop where
  voice : Signal flag (padded A) (d.jump, 0) n (fun z => a * B z) f
  shape : Ev (Next.Shape S.toBeam A f)

section
variable {B B' : Hy (Pad → ℝ)} {f g : Hy Carrier}

namespace Song

theorem lower (h : d.Song S flag A n B a f) (le : k ≤ n) : d.Song S flag A k B a f :=
  ⟨h.voice.lower le, h.shape⟩

theorem mono (h : d.Song S flag A n B a f) (ha : a ≲ a') : d.Song S flag A n B a' f :=
  ⟨h.voice.enlarge fun _ _ => ha.mul .rfl, h.shape⟩

theorem add (h : d.Song S flag A n B a f) (hg : d.Song S flag A n B a g) :
    d.Song S flag A n B a (f+g) :=
  ⟨h.voice.add hg.voice, filter_all _i => (¡h.shape).add ¡hg.shape⟩

theorem sub (h : d.Song S flag A n B a f) (hg : d.Song S flag A n B a g) :
    d.Song S flag A n B a (f-g) :=
  ⟨h.voice.sub hg.voice, filter_all _i => (¡h.shape).sub ¡hg.shape⟩

theorem smul (h : d.Song S flag A n B a f) (s : ℝ) : d.Song S flag A n B a (s • f) :=
  ⟨h.voice.smul s, h.shape.mono (fun h => h.mul (fun _ => s))⟩

theorem angles (h : d.Song S flag A n B a f) :
    Signal True (padded A) (0, 2*π) n (fun z => a * B z) f :=
  ⟨h.voice.cost, fun _ => h.shape.mono (fun h => h.shifts)⟩

theorem veil (h : d.Song S flag d.collar n B a f) (hd : d.Firm q b) :
    d.Song S flag d.active n B a (d.curtain • f) := by
  refine ⟨h.voice.cut hd.cut_pad hd.curtain_periodic, h.shape.mono fun sh => ?_⟩
  have off x hx hu := (hd.cut.off x hx hu).eq_of_nhds
  constructor
  · intro x hx t
    change d.veil x • f (x, t+_) = d.veil x • f (x, t)
    by_cases hu : x ∈ d.collar
    · exact congrArg _ (sh.periodic x hu t)
    · rw [off x hx hu, Pi.zero_apply, zero_smul, zero_smul]
  · intro x hx hi t
    change d.veil x • f (x, t) = 0
    by_cases hu : x ∈ d.collar
    · rw [sh.support x hu hi t, smul_zero]
    · rw [off x hx hu, Pi.zero_apply, zero_smul]

theorem reprice (h : d.Song S flag A n B a f) (le : ∀ z : Hy Pad, Ev (z ∈ padded A) → B z ≲ B' z) :
    d.Song S flag A n B' a f :=
  ⟨h.voice.enlarge fun _ hz => .mul .rfl (le _ hz), h.shape⟩

theorem apply {L : Hy (Carrier →ₗ[ℝ] Carrier)} (h : d.Song S flag A n B a f)
    (c : d.Crew ω S q b) (ha : d.Boxed A)
    (loc : Ev (∀ {f g z}, f =ᶠ[𝓝 z] g → L f z = L g z))
    (move : ∀ {p : Prop} {w : Pad}, w.1 = 0 ∨ w.1 = d.jump →
      Signal p (padded A) w n (fun z => a * B z) f →
      Signal p (padded A) w k (fun z => a * B' z) (L f)) :
    d.Song S flag A k B' a (L f) := by
  refine ⟨move (.inr rfl) h.voice, ?_⟩
  filter_upwards [(move (.inl rfl) h.angles).echo trivial, h.shape, c.screen.matches', loc]
    with _ he hs m loc
  refine ⟨fun x hx t => ?_, fun x hx hi t => ?_⟩
  · simpa only [Prod.mk_add_mk, add_zero] using he (x, t) hx
  · rw [loc (m.flat c.toFirm ha hs hx hi t), map_zero, Pi.zero_apply]

end Song

theorem twirl_congr {f g z} (he : f =ᶠ[𝓝 z] g) : twirl f z = twirl g z :=
  congrArg (fun l : Pad →L[ℝ] Ten ℝ => l _) (Dlin_congr he)

theorem breeze_congr {f g z} (he : f =ᶠ[𝓝 z] g) :
    d.breeze σ f z = d.breeze σ g z := by
  simp only [breeze, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Dlin_congr he, he.eq_of_nhds]

theorem Signal.twist {v} (hv : Signal flag (padded A) v (n+1) B f) (op : IsOpen A) :
    Signal flag (padded A) v n B (twirl f) :=
  (hv.dlin (padded_open op)).map (ContinuousLinearMap.apply ℝ _ (0, 1))

theorem Song.twist (h : d.Song S flag A (n+1) B a f) (c : d.Crew ω S q b) (ha : d.Boxed A) :
    d.Song S flag A n B a (twirl f) :=
  h.apply c ha (.of_forall twirl_congr) (fun _ hv => hv.twist (c.open_box ha))

theorem Signal.pad {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (Sp → E)} {Q : Hy Scalar} {w : Sp}
    (h : Signal flag A w n Q f) {v : Pad} (hv : v.1 = 0 ∨ v.1 = w) :
    Signal flag (padded A) v n (fun z => Q z.1) (fun z => f z.1) := by
  refine ⟨h.cost.pad, fun p => (h.echo p).mono fun he z hz => ?_⟩
  dsimp only
  rcases hv with e | e
  · rw [Prod.fst_add, e, add_zero]
  · rw [Prod.fst_add, e, he z.1 hz]

theorem Song.breeze (h : d.Song S flag A (n+1) B a f) (hr : d.Rigged ω S r q b)
    (ha : d.Boxed A) (room : n + 30 ≤ q) :
    d.Song S flag A n (fun z => B z * S.w z.1) a (d.breeze S f) := by
  refine h.apply hr.crew ha (.of_forall breeze_congr) (fun {p v} e hv => ?_)
  have ray := (((hr.ray (flag := p) room).restrict ha.subset).pad e).map
    (.inl ℝ Sp ℝ)
  have pot := ((hr.potential (flag := p) room).restrict ha.subset).pad e
  have x := (hv.dlin (padded_open (hr.firm.open_box ha))).clm ray
  have y := pot.clm (hv.lower (Nat.le_succ _))
  exact ((x.enlarge (fun _ _ => by ugrow [])).add
    (y.enlarge (fun _ _ => by ugrow []))).smul (-2)

def breezeInverse (σ : Screen) : Carrier →ₗ[ℝ] Carrier :=
  σ.amp.comp ((-2 : ℝ)⁻¹ • LinearMap.id)

def sing (d : Deck) (σ : Screen) :=
  Ramp.patch d.curtain (d.breeze σ) (breezeInverse σ)

theorem Rigged.sing_ok (hr : d.Rigged ω S r q b) {s : Hy Carrier}
    (pos : 0 < n) (room : n + 100 ≤ q)
    (hf : d.Song S flag d.collar (n+1) S.aw a f)
    (hs : d.Song S flag d.active n S.aw' a s)
    (h0 : Ev (EqOn s 0 (padded d.row))) :
    Ramp.Ticket d.curtain (d.breeze S) (padded d.row) (padded (S.young d q ω.K))
      (d.Song S flag d.active n S.aw a) f s (d.sing S (f, s)) := by
  -- Strengthen the collar term to afford applying transport to it.
  have cf : d.Song S flag d.collar (n+1) (fun z => S.aw' z / S.w z.1) a f :=
    hf.reprice fun z hz => by unfold Screen.aw'; ugrow [hr.crew.collar_easy z.1 hz]
  have debit := ((cf.breeze hr (.inr rfl) (by omega)).veil hr.firm).sub
    ((cf.veil hr.firm).breeze hr (.inl rfl) (by omega))
  refine Ramp.run _ _ _ (d.Song S flag d.active n S.aw' a) (fun _ hx => d.veil_row hx)
    (.of_forall (fun he _ hx => breeze_congr (he.eventuallyEq_of_mem
      ((padded_open hr.firm.open_row).mem_nhds hx)))) h0
    (hs.add (debit.reprice fun _ _ => by ugrow []))
    (fun _ => ((hf.veil hr.firm).lower (Nat.le_succ _)).add) (fun g hg hz => ?_)
  have cost := hg.smul (-2)⁻¹
  obtain ⟨jb, e⟩ := hr.crew.screen.amp pos room cost.voice.cost cost.shape
    (hz.mono fun h _ hx => (congrArg ((-2:ℝ)⁻¹ • ·) (h hx)).trans (smul_zero _))
  refine ⟨⟨⟨jb, fun p => filter_all _i => (¡e).2.2.1 ¡(cost.voice.echo p)⟩, e.mono (·.1)⟩,
    e.mono (·.2.1), ?_⟩
  filter_upwards [jb.cd, e] with _ cd e x hx
  let w := S.amp ((-2:ℝ)⁻¹ • g)
  change (-2 : ℝ) • (Dlin w x _ + S.potential d _ (w x)) = _
  have ew : fderiv ℝ w x (S.ray d x.1, 0) + S.potential d _ (w x) = _ := e.2.2.2 x hx
  rw [Dlin_eq ((cd x hx.1.1).differentiableAt (by exact_mod_cast pos.ne')), ew,
    Pi.smul_apply, smul_inv_smul₀ (by norm_num : (-2:ℝ) ≠ 0)]

end

variable {μ ν : Hy ℝ}

/-! ## Splitting carrier sources -/

/-- Source for amplitude transport; primitive of nonconstant harmonics. -/
def melody : Carrier →ₗ[ℝ] Carrier :=
  .pi fun z => (LinearMap.proj z.2).comp ((total Continuous circlePrim).comp (inlet z.1))

/-- Mean; contributes to slow source. -/
def tone : Carrier →ₗ[ℝ] TenField :=
  .pi fun x => (total Continuous circleMean).comp (inlet x)

theorem melody_eq {x f} (hf : Continuous (inlet x f)) :
    inlet x (melody f) = circlePrim (inlet x f) := by
  change total Continuous circlePrim (inlet x f) = _
  refine total_eq ?_ ?_ hf
  · intro f g h k
    exact ⟨h.add k, funext fun _ => circlePrim_add h k _⟩
  · intro c g h
    exact ⟨h.const_smul c, funext (circlePrim_smul c g)⟩

theorem tone_eq {x f} (hf : Continuous (inlet x f)) :
    tone f x = circleMean (inlet x f) := by
  change total Continuous circleMean (inlet x f) = _
  refine total_eq ?_ ?_ hf
  · intro f g h k
    exact ⟨h.add k, circleMean_add h k⟩
  · intro c g h
    exact ⟨h.const_smul c, circleMean_smul c g⟩

theorem inlet_echo {f : Carrier} {x}
    (hf : Shifts (padded A) (d.jump, 0) f) (hx : x ∈ A) :
    inlet (x + d.jump) f = inlet x f :=
  funext fun t => by
    have h := hf (x, t) hx
    rw [Prod.mk_add_mk, add_zero] at h
    exact h

namespace Source

variable {s : Hy Defect} (h : d.Source S flag n μ ν s)
include h

theorem cont : Ev (∀ x ∈ d.active, Continuous (inlet x s.1)) :=
  h.del.cd.mono fun h x hx => continuous_iff_continuousAt.mpr fun t =>
    (h (x, t) hx).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)

theorem tone_voice (hd : d.Firm q b) :
    Voice flag d.active d.jump n ν (tone s.1) := by
  have m : JB d.active n ν (fun x => circleMean (inlet x s.1)) :=
    fun x hx => jetAt_circleMean fun t => h.del (x, t) hx
  refine ⟨m.eqOn hd.open_active (h.cont.mono fun h x hx => (tone_eq (h x hx)).symm),
    fun p => (h.echo p).mono fun h x hx => ?_⟩
  exact congrArg (total Continuous circleMean) (inlet_echo h.1 hx)

theorem tone_dark : Ev (EqOn (tone s.1) 0 d.row) :=
  h.dark.mono fun h x hx =>
    (congrArg (total Continuous circleMean)
      (show inlet x s.1 = 0 from funext fun _ => h.1 hx)).trans (map_zero _)

theorem melody_dark : Ev (EqOn (melody s.1) 0 (padded d.row)) :=
  h.dark.mono fun h ⟨x, t⟩ hx => congrFun
    ((congrArg (total Continuous circlePrim)
      (show inlet x s.1 = 0 from funext fun _ => h.1 hx)).trans (map_zero _)) t

theorem pitches : Ev (∀ x ∈ d.active, Function.Periodic (inlet x s.1) (2 * π)) :=
  h.pattern.mono fun h x hx t => by
    simpa only [Prod.mk_add_mk, add_zero] using! h.periodic (x, t) hx

theorem melody_song (hd : d.Firm q b) :
    d.Song S flag d.active n S.aw' μ (melody s.1) := by
  -- Only angle dependence counts: primitive of a constant is zero.
  have m : WJB (padded d.active) n S.aw' μ
      (fun z => circlePrim (inlet z.1 (flicker s.1)) z.2) :=
    fun z hz => jetAt_circlePrim (f := fun x => inlet x (flicker s.1)) (x := z.1)
      (fun t => h.osc (z.1, t) hz) z.2
  refine ⟨⟨m.eqOn (padded_open hd.open_active) ?_, ?_⟩, ?_⟩
  · filter_upwards [h.cont] with _ hc ⟨x, t⟩ hx
    change circlePrim (fun τ => inlet x s.1 τ - s.1 (x,0)) t = inlet x (melody s.1) t
    rw [circlePrim_sub (hc x hx) continuous_const, circlePrim_const, sub_zero,
      melody_eq (hc x hx)]
  · intro p
    filter_upwards [h.echo p] with _ e ⟨x, t⟩ hx
    rw [Prod.mk_add_mk, add_zero]
    exact congrFun (congrArg (total Continuous circlePrim) (inlet_echo e.1 hx)) t
  filter_upwards [h.cont, h.pattern, h.pitches] with _ hc hs hp
  constructor
  · intro x hx
    change Function.Periodic (inlet x (melody s.1)) _
    rw [melody_eq (hc x hx)]
    exact periodic_circlePrim (hp x hx)
  · intro x hx hi t
    have hi : inlet x s.1 = fun _ => s.1 (x, 0) := funext (hs.flat x hx hi)
    change inlet x (melody s.1) t = _
    rw [melody_eq (hc x hx), hi, circlePrim_const]

/-- Exact angular identity at the target for amplitude transport. -/
theorem beat {B : Hy (Pad → ℝ)} {f : Hy Carrier} (hd : d.Firm q b)
    (hf : Quote (padded d.collar) 1 B f)
    (hg : Quote (padded d.active) 1 B (d.curtain • f + melody s.1)) :
    Ev (∀ z ∈ padded d.active, twirl (d.curtain • f + melody s.1) z =
      d.veil z.1 • twirl f z + (s.1 z - tone s.1 z.1)) := by
  filter_upwards [hf.cd, hg.cd, h.pitches, h.cont] with _ cf cg hp hc ⟨x, t⟩ hx
  have eg : inlet x (d.curtain • f + melody s.1) =
      d.veil x • inlet x f + circlePrim (inlet x s.1) := by
    rw [← melody_eq (hc x hx)]
    rfl
  have hf : HasDerivAt (d.veil x • inlet x f) (d.veil x • twirl f (x, t)) t := by
    by_cases hm : x ∈ d.collar
    · exact (twirl_deriv ((cf (x, t) hm).differentiableAt (by norm_num))).const_smul _
    rw [(hd.cut.off _ hx hm).eq_of_nhds, Pi.zero_apply, zero_smul, zero_smul]
    exact hasDerivAt_const t _
  refine (twirl_deriv ((cg _ hx).differentiableAt (by norm_num))).unique ?_
  rw [eg, tone_eq (hc x hx)]
  exact hf.add (hasDerivAt_circlePrim (hp x hx) (hc x hx) _)

end Source

/-- Tail discrepancy paid for cutting amplitude transport short. -/
def arrears (d : Deck) (s f g : Carrier) : Carrier :=
  fun z => twirl g z - (d.veil z.1 • twirl f z + (s z - tone s z.1))

theorem Source.tail {s : Hy Defect} {f g : Hy Carrier} (h : d.Source S flag (n+1) μ ν s)
    (c : d.Crew ω S q b)
    (hf : d.Song S flag d.collar (n+1) (fun z => S.aw z * S.w z.1) μ f)
    (hg : d.Song S flag d.active (n+1) (fun z => S.aw z * S.w z.1) μ g)
    (solve : Ev (EqOn g (d.curtain • f + melody s.1) (padded (S.young d q ω.K)))) :
    JB (padded d.active) n (μ * toll ω q) (d.arrears s.1 f g) := by
  have target := (hf.veil c.toFirm).add ((h.melody_song c.toFirm).reprice fun z hz => by
    unfold Screen.aw'; ugrow [(c.bank z.1 hz).mild])
  have diff := hg.sub target
  have tail : Voice False (padded d.active) 0 (n+1) (μ * toll ω q)
      (g - (d.curtain • f + melody s.1)) :=
    ⟨c.tail diff.voice.cost diff.shape (solve.mono fun h _ hz => sub_eq_zero.mpr (h hz)),
      False.elim⟩
  refine (tail.twist c.open_active).jb.eqOn (padded_open c.open_active) ?_
  have le := Nat.succ_pos n
  exact (h.beat c.toFirm (hf.voice.cost.lower le) (target.voice.cost.lower le)).mono
    fun e z hz => by rw [map_sub, Pi.sub_apply, e z hz]; rfl

/-! ## Model solver

The slow solver is applied to a discrepancy from a proposed leading
slow field in the wave kernel (at its dial). We thus only need to
build slow corrections on the scale of that discrepancy and the
deleted-wave source term.
-/

namespace Fit

variable (d : Deck) (σ : Screen) (r : Rig)

abbrev In := Leap × Defect

def lead : In →ₗ[ℝ] TenField := (LinearMap.snd ..).comp (.fst ..)
def rep : In →ₗ[ℝ] Rep :=
  (LinearMap.snd ..).comp ((LinearMap.fst ..).comp (.fst ..))
def slow : In →ₗ[ℝ] TenField := (LinearMap.fst ..).comp rep
def fast : In →ₗ[ℝ] Carrier := (LinearMap.fst ..).comp ((LinearMap.snd ..).comp rep)
def phase : In →ₗ[ℝ] Scalar := (LinearMap.snd ..).comp ((LinearMap.snd ..).comp rep)
def del : In →ₗ[ℝ] Carrier := (LinearMap.fst ..).comp (.snd ..)
def eik : In →ₗ[ℝ] Scalar := (LinearMap.snd ..).comp (.snd ..)

def wave : In →ₗ[ℝ] TenField :=
  (d.motor r).comp ((slow - lead).prod (tone.comp del)) + lead

def amp : In →ₗ[ℝ] Carrier :=
  (d.sing σ).comp (fast.prod (melody.comp del))

/-- Load for phase transport. Includes the coupling, using the
previously solved slow field. -/
def load : In →ₗ[ℝ] Scalar :=
  eik + ((Ramp.mul d.veil).comp ((r.rise σ).comp slow) - (r.rise σ).comp (wave d r))

def orbit : In →ₗ[ℝ] Scalar :=
  (d.fly σ).comp (phase.prod (load d σ r))

end Fit

def helm (d : Deck) (σ : Screen) (r : Rig) : Helm where
  wave := r.wave
  base := d.system σ r
  act := (Fit.wave d r).prod ((Fit.amp d σ).prod (Fit.orbit d σ r))

theorem Packed.slow_voice {c : Hy Cargo} (h : d.Packed S flag A n a c) :
    Voice flag A d.jump n a c.2.g :=
  ⟨h.rep.g, fun p => (h.echo p).mono (·.g)⟩

theorem Packed.amp_song {c : Hy Cargo} (h : d.Packed S flag A n a c) :
    d.Song S flag A n S.aw a c.2.amp :=
  ⟨⟨h.rep.amp, fun p => (h.echo p).mono (·.amp)⟩, h.shape⟩

theorem Packed.phase_voice {c : Hy Cargo} (h : d.Packed S flag A n a c) :
    Signal flag A d.jump n (fun x => a * S.pw x) c.2.φ :=
  ⟨h.rep.φ, fun p => (h.echo p).mono (·.φ)⟩

namespace Fit

variable {l : Hy Leap} {s : Hy Defect}

private theorem identity {x s G A P} (d : Deck) (r : Rig) (l : Leap)
    (hx : x = (l.1, (G + l.2, A, P)))
    (kernel : EqOn (r.wave (l.1.1, l.2)) 0 d.active)
    (wave : EqOn (r.hit G)
      (d.veil • r.hit (l.1.2.g - l.2) + tone s.1) d.active)
    (orbit : EqOn (d.drift σ P)
      (d.veil • d.drift σ l.1.2.φ + (s.2 + (d.veil • r.rise σ l.1.2.g - r.rise σ (G + l.2))))
      (σ.core d.active)) :
    let t := d.model (d.helm σ r) x - s
    EqOn t.1 (d.arrears s.1 (d.breeze σ l.1.2.amp) (d.breeze σ A)) (padded d.active) ∧
    EqOn t.2 0 (σ.core d.active) := by
  subst x
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have split f : r.wave (l.1.1, f) z.1 = r.hit (f-l.2) z.1 := by
      change _ = r.wave (0, f-l.2) _
      rw [show (0, f-l.2) = (l.1.1, f) - (l.1.1, l.2) from Prod.ext (sub_self _).symm rfl,
        map_sub, Pi.sub_apply, kernel hz, Pi.zero_apply, sub_zero]
    change r.wave (l.1.1, G+l.2) z.1 + twirl (d.breeze σ A) z -
      d.veil z.1 • (r.wave (l.1.1, l.1.2.g) z.1 + twirl (d.breeze σ l.1.2.amp) z) - s.1 z = _
    rw [split, split, add_sub_cancel_right, wave hz, Pi.add_apply, smul_add]
    unfold arrears
    change (d.veil z.1 • r.hit (l.1.2.g-l.2) z.1 + _) + _ - _ - _ = _
    abel
  · change d.drift σ P z + r.rise σ (G+l.2) z - d.veil z •
      (d.drift σ l.1.2.φ z + r.rise σ l.1.2.g z) - s.2 z = 0
    rw [orbit hz, Pi.add_apply, Pi.add_apply, Pi.sub_apply, smul_add]
    change d.veil z • d.drift σ l.1.2.φ z + (_ + (d.veil z • r.rise σ l.1.2.g z - _))
      + _ - _ - _ = 0
    abel

variable {G : Hy TenField} {amp' : Hy Carrier}

/-- Assemble given solutions in the slow and amplitude channels. -/
private theorem combine (hr : d.Rigged ω S r q b)
    (room : j + loss ≤ q) (small : ν ≲ μ)
    (leap : d.Ticket S (d.helm S r) flag (j+2) μ ν l) (source : d.Source S flag (j+2) μ ν s)
    (motor : Ramp.Ticket d.veil r.hit d.row d.active (Voice flag d.active d.jump (j+2) ν)
      (l.1.2.g - l.2) (tone s.1) G)
    (fast : Ramp.Ticket d.curtain (d.breeze S) (padded d.row) (padded (S.young d q ω.K))
      (d.Song S flag d.active (j+2) S.aw μ)
      l.1.2.amp (melody s.1) amp') :
    let g : Hy TenField := G + l.2
    let debt : Hy Scalar := s.2 + (d.veil • r.rise S l.1.2.g - r.rise S g)
    let orbit : Hy Scalar := d.fly S (l.1.2.φ, debt)
    let x : Hy SpanPair := (l.1, g, amp', orbit)
    d.Pays S flag j μ ν l x ∧ Through S d.active j (μ * toll ω q) (d.model (d.helm S r) x - s) := by
  intro g debt orbit x
  have hd := hr.firm
  have gv : Voice flag d.active d.jump (j+2) μ g :=
    (motor.cost.mono small).add ⟨leap.lead, leap.echo⟩
  have ge : Ev (EqOn g l.1.2.g d.row) :=
    motor.same.mono fun h _ hx => eq_sub_iff_add_eq.mp (h hx)
  unfold loss W at room
  have ok : j + 2 + 30 ≤ q := by omega
  have el : Signal flag d.active d.jump (j+2) (fun x => μ * S.pw' x) s.2 :=
    ⟨.ofJB source.eik (fun x hx => by unfold Screen.pw'; ugrow [(hr.crew.bank x hx).mild]),
      fun p => (source.echo p).mono (·.2)⟩
  have dv : Signal flag d.active d.jump (j+2) (fun x => μ * S.pw' x) debt :=
    el.add (((hr.rise_voice (.inr rfl) ok leap.first.slow_voice).veil hd).sub
      (hr.rise_voice (.inl rfl) ok gv))
  have hz : Ev (EqOn debt 0 d.row) := by
    filter_upwards [source.dark, ge] with _ hs he z hz
    change s.2 z + (d.veil z • r.tilt S z (l.1.2.g z) - r.tilt S z (g z)) = 0
    rw [he hz, d.veil_row hz, Pi.one_apply, one_smul, sub_self, add_zero]
    exact hs.2 hz
  have fly := hr.fly_ok (n := j+1) (by omega) (by omega) leap.first.phase_voice
    (dv.lower (by omega)) hz
  have pv := fly.cost.lower (Nat.le_succ j)
  refine ⟨⟨⟨leap.first.lower (by omega),
    ⟨leap.first.dial, ⟨gv.jb.lower (by omega), fast.cost.voice.cost.lower (by omega), pv.cost⟩,
      fast.cost.shape, leap.first.periodic, fun p => filter_all _i =>
        ⟨¡(gv.echo p), ¡(fast.cost.voice.echo p), ¡(pv.echo p)⟩⟩,
    filter_all _i => ⟨¡ge, ¡fast.same, ¡fly.same⟩⟩,
    (motor.cost.jb.lower (by omega)).congr (.of_forall (add_sub_cancel_right _ _).symm)⟩, ?_⟩
  have tail := (source.lower (Nat.le_succ _)).tail hr.crew
    (leap.first.amp_song.breeze hr (.inr rfl) (by omega))
    (fast.cost.breeze hr (.inl rfl) (by omega)) fast.solve
  have eq := (leap.kernel.and (motor.solve.and fly.solve)).mono fun h =>
    identity (x := x) (s := s) (G := G) d r l rfl h.1 h.2.1 h.2.2
  exact ⟨tail.eqOn (padded_open hd.open_active) (eq.mono fun h => h.1.symm),
    Quote.zero.agree hr.crew.open_core (eq.mono fun h => h.2.symm)⟩

end Fit

theorem Rigged.advance [PanelAPI] [RegAPI] [ParaPhysAPI] [BulwarkAPI]
    (hr : d.Rigged ω S r q b)
    {μ ν : Hy ℝ} {l : Hy Leap} {s : Hy Defect}
    (room : j + loss ≤ q) (small : ν ≲ μ)
    (leap : d.Ticket S (d.helm S r) flag (j + loss) μ ν l)
    (source : d.Source S flag (j + loss) μ ν s) :
    d.Pays S flag j μ ν l (Deck.advance (d.helm S r) (l, s)) ∧
    Through S d.active j (μ * toll ω q)
      (d.model (d.helm S r) (Deck.advance (d.helm S r) (l, s)) - s) := by
  have le : j + 2 + 4 * W ≤ j + loss := by unfold loss W; omega
  have pos : 100 ≤ W := by decide
  have lead : Voice flag d.active d.jump (j+loss) μ l.2 := ⟨leap.lead, leap.echo⟩
  have slow : Voice flag d.collar d.jump (j+loss) ν (l.1.2.g - l.2) :=
    ⟨leap.slow, (leap.first.slow_voice.sub (lead.restrict d.collar_active)).echo⟩
  have motor := hr.motor_ok (le.trans room)
    (slow.lower (by omega)) ((source.tone_voice hr.firm).lower (by omega)) source.tone_dark
  have amp := hr.sing_ok (n := j+2) (by omega) (by omega)
    (leap.first.amp_song.lower (by omega))
    ((source.melody_song hr.firm).lower (by omega)) source.melody_dark
  exact Fit.combine hr room small (leap.lower (by omega)) (source.lower (by omega)) motor amp

theorem Rigged.reads (hr : d.Rigged ω S r q b) : d.Reads (d.helm S r) := by
  intro c hc
  filter_upwards [hc.equation, (hc.bound.lower (show 2 ≤ W by decide)).cd] with _ he cd x hx
  have hw := hr.wave (f := c.2.uncurry) (η := c.1) (by simpa using cd) hx
  rw [curry_uncurry] at hw
  exact hw.trans (he hx)

/-! ## Structural part of the gain

In addition to a norm bound with gain, we must check shifts and
carrier pattern for the Picard step, and that the row vanishes. We do
this here; as a result it will suffice to prove just the norm bound,
working locally with arbitrary small representatives.
-/

/-- The pattern and echo requirements. -/
structure Law (d : Deck) (S : Hy Screen) (flag : Prop) (A : Set Sp) (s : Hy Defect) : Prop where
  pattern : Ev (Pattern S A s.1)
  echo : flag → Ev (d.BillEcho A s)

theorem Law.sub {s t : Hy Defect} (hs : d.Law S flag A s) (ht : d.Law S flag A t) :
    d.Law S flag A (s-t) :=
  ⟨filter_all _i => ⟨(¡hs.pattern).periodic.sub (¡ht.pattern).periodic,
    fun x hx hi z => congrArg₂ (· - ·)
      ((¡hs.pattern).flat x hx hi z) ((¡ht.pattern).flat x hx hi z)⟩,
    fun p => ((hs.echo p).and (ht.echo p)).mono fun h =>
      ⟨h.1.1.sub h.2.1, h.1.2.sub h.2.2⟩⟩

theorem Law.veil {s : Hy Defect} (hs : d.Law S flag d.collar s) (hd : d.Firm q b) :
    d.Law S flag d.active (d.veilDefect s) := by
  refine ⟨hs.pattern.mono (fun h => ⟨?_, fun x hx hi t => ?_⟩),
    fun p => (hs.echo p).mono fun h =>
      ⟨hd.cut_pad.shifts hd.curtain_periodic h.1, hd.cut.shifts hd.veil_periodic h.2⟩⟩
  · exact hd.cut_pad.shifts (fun z => congrArg d.veil (add_zero _)) h.periodic
  · change d.veil x • s.1 (x, t) = d.veil x • s.1 (x, 0)
    by_cases hu : x ∈ d.collar
    · rw [h.flat x hu hi t]
    · rw [(hd.cut.off x hx hu).eq_of_nhds, Pi.zero_apply, zero_smul, zero_smul]

variable {x y : Hy Cargo}

theorem Rigged.system_law (h : d.Rigged ω S r q b) (ha : d.Boxed A)
    (hy : d.Packed S flag A 2 a y) : d.Law S flag A (d.system S r y) := by
  have lo := h.firm.large
  unfold W at lo
  have amp := (hy.amp_song.breeze (n := 1) h ha (by omega)).twist (n := 0) h.crew ha
  refine ⟨amp.shape.mono (fun sh => ⟨?_, ?_⟩), fun p => ?_⟩
  · refine Shifts.add ?_ sh.shifts
    exact fun z _ => congrArg (r.wave (y.1, y.2.g)) (add_zero z.1)
  · intro x hx hi t
    exact congrArg (r.wave (y.1, y.2.g) x + ·)
      ((sh.support x hx hi t).trans (sh.support x hx hi 0).symm)
  · have w := h.wave_voice (k := 0) ha (by omega) hy.slow_voice hy.dial hy.periodic
    have φ := hy.phase_voice.drift (n := 1) h ha (by omega)
    have tilt := h.rise_voice ha (by omega) hy.slow_voice
    exact filter_all _i => ⟨(¡(w.echo p)).pad.add ¡(amp.voice.echo p),
      (¡(φ.echo p)).add ¡(tilt.echo p)⟩

namespace Firm

variable (hd : d.Firm q b)
include hd

theorem bill_pattern (ha : d.Boxed A) {x : Cargo} (K)
    (m : Screen.Matches d q K σ)
    (h : Next.Shape σ.toBeam A x.2.amp) : Pattern σ A (d.bill K x).1 := by
  constructor
  · intro z hz
    rw [bill_del, bill_del, Prod.fst_add, add_zero,
      h.shifts.jFast ((hd.open_box ha).preimage continuous_fst) z hz]
  · intro z hz hi t
    have e τ : jFast x.2.amp (z, τ) = 0 :=
      (jFast_congr (m.flat hd ha h hz hi τ)).trans (reads_jFast.zero _)
    rw [bill_del, bill_del, e, e]

variable [CableAPI]

theorem bill_echo (ha : d.Boxed A) {x : Cargo} (K)
    (hx : Rep.Periodic A d.P x.2) (v : d.setup.Valid d.P x.1) :
    d.BillEcho A (d.bill K x) := by
  have glob {y : Cargo} (hy : Rep.Periodic d.active d.P y.2)
      (v : d.setup.Valid d.P y.1) : Function.Periodic (d.air K y) d.jump :=
    jump_periodic (hd.cable.env_per v (by rw [uncurry_curry]; exact hy.eval K))
  have sh : Shifts A d.jump (d.air K x) := by
    rcases ha with rfl|rfl
    · exact fun z _ => glob hx v z
    · intro z hz
      have v₀ : d.setup.Valid d.P (0 : Dial) := ⟨fun _ => rfl, fun _ _ _ => rfl⟩
      rw [hd.local_air ((hd.jump_collar z).mpr hz) K x 0,
        glob (y := 0) .zero v₀, hd.local_air hz K x 0]
  have ho := hd.open_box ha
  constructor
  · intro z hz
    rw [bill_del, bill_del, Prod.fst_add, sh _ hz, hx.g.j2 ho _ hz, hx.φ.jCov ho _ hz,
      hx.amp.jFast (ho.preimage continuous_fst) z hz]
  · intro z hz
    rw [bill_eik, bill_eik, sh z hz, hx.g z hz, hx.φ.jCov ho z hz]

theorem dark_balance {x} (h : d.Joins x) (K) : d.Dark (d.balance K x) := by
  constructor
  · intro z hz
    change (d.bill K (outside x)).1 z - d.veil z.1 • (d.bill K x.1).1 z = 0
    have nh := hd.open_row.mem_nhds hz
    rw [d.veil_row hz, Pi.one_apply, one_smul, bill_del, bill_del,
      hd.local_air (d.row_collar hz) K (outside x) x.1]
    simp only [outside, j2_congr (h.g.eventuallyEq_of_mem nh), jCov_congr (h.φ.eventuallyEq_of_mem nh),
      jFast_congr (h.amp.eventuallyEq_of_mem
        ((hd.open_row.preimage continuous_fst).mem_nhds hz)), sub_self]
  · intro z hz
    change (d.bill K (outside x)).2 z - d.veil z • (d.bill K x.1).2 z = 0
    rw [d.veil_row hz, Pi.one_apply, one_smul, bill_eik, bill_eik,
      hd.local_air (d.row_collar hz) K (outside x) x.1]
    simp only [outside, h.g hz, jCov_congr
      (h.φ.eventuallyEq_of_mem (hd.open_row.mem_nhds hz)), sub_self]

end Firm

theorem Crew.calm_echo (c : d.Crew ω S q b) (A) :
    Ev (Rep.Periodic A d.P (d.calm S).2) :=
  c.screen.matches'.mono fun m =>
    ⟨fun z _ => jump_periodic c.base_per z, .zero, fun z _ => m.periodic z⟩

theorem Crew.bill_law [CableAPI] (c : d.Crew ω S q b) (ha : d.Boxed A)
    (hx : d.Packed S flag A n a (x - d.calm S)) :
    d.Law S flag A (d.bill ω.K x) := by
  refine ⟨?_, fun p => ?_⟩
  · filter_upwards [hx.shape, c.screen.matches'] with _ h m
    change Next.Shape _ _ (x.2.amp - 0) at h
    rw [sub_zero] at h
    exact c.bill_pattern ha _ m h
  filter_upwards [hx.echo p, hx.periodic p, c.calm_echo A] with _ he hv ec
  rw [← sub_add_cancel x (d.calm S)]
  exact c.bill_echo ha _ (he.add ec) ⟨hv.1.add c.valid.1, fun n i hi =>
    (congrArg₂ (· + ·) (hv.2 n i hi) (c.valid.2 n i hi)).trans (add_zero _)⟩

theorem Rigged.dark_model (rdy : d.Rigged ω S r q b) {x} (h : d.Joins x) :
    d.Dark (d.model (d.helm σ r) x) := by
  rcases x with ⟨⟨η, f⟩, g⟩
  have ha : EqOn (d.breeze σ g.amp) (d.breeze σ f.amp) (padded d.row) :=
    fun _ hz => breeze_congr (h.amp.eventuallyEq_of_mem
      ((rdy.firm.open_row.preimage continuous_fst).mem_nhds hz))
  constructor
  · intro z hz
    have hw (w) : r.wave (η, w) z.1 = r.wave (η, 0) z.1 + r.hit w z.1 := by
      rw [show (η, w) = (η, 0)+(0, w) from Prod.ext (add_zero _).symm (zero_add _).symm, map_add]
      rfl
    change r.wave (η, g.g) z.1 + twirl (d.breeze σ g.amp) z -
      d.veil z.1 • (r.wave (η, f.g) z.1 + twirl (d.breeze σ f.amp) z) = 0
    rw [d.veil_row hz, Pi.one_apply, one_smul, hw g.g, hw f.g,
      twirl_congr (ha.eventuallyEq_of_mem ((rdy.firm.open_row.preimage continuous_fst).mem_nhds hz))]
    have hg : r.hit g.g z.1 = r.hit f.g z.1 := rdy.hit_row h.g hz
    rw [hg, sub_self]
  · intro z hz
    change d.drift σ g.φ z + r.tilt σ z (g.g z) - d.veil z • (d.drift σ f.φ z + r.tilt σ z (f.g z)) = 0
    have hg : g.g z = f.g z := h.g hz
    have he : d.drift σ g.φ z = d.drift σ f.φ z := rdy.firm.drift_row h.φ hz
    rw [d.veil_row hz, Pi.one_apply, one_smul, hg, he, sub_self]

theorem Dark.sub {s t} (hs : d.Dark s) (ht : d.Dark t) : d.Dark (s-t) :=
  ⟨fun _ hz => (congrArg₂ (· - ·) (hs.1 hz) (ht.1 hz)).trans (sub_self _),
    fun _ hz => (congrArg₂ (· - ·) (hs.2 hz) (ht.2 hz)).trans (sub_self _)⟩

theorem Anchor.joins {x : Hy SpanPair} (hx : d.Anchor ω S flag n x) : Ev (d.Joins x) :=
  hx.3.mono fun h => by
    rw [← sub_add_cancel x (d.quiet S)]
    exact h.add ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

variable [CableAPI]

theorem Rigged.dark (rdy : d.Rigged ω S r q b) {x} (h : d.Joins x) (K) :
    d.Dark (d.residue (d.helm σ r) K x) :=
  (rdy.dark_model h).sub (rdy.firm.dark_balance h K)

theorem Rigged.law (rdy : d.Rigged ω S r q b) (ha : d.Boxed A) (small : a ≲ β ω)
    (hx : d.Packed S flag A (j+loss) (β ω) (x - d.calm S))
    (hy : d.Packed S flag A (j+loss) a y) :
    d.Law S flag A (d.surcharge S r ω.K x y) := by
  have both : d.Packed S flag A (j+loss) (β ω) (x + y - d.calm S) := by
    simpa only [sub_add_eq_add_sub] using hx.add (hy.mono small)
  exact (rdy.system_law ha (hy.lower (by unfold loss W; omega))).sub
    ((rdy.crew.bill_law ha both).sub (rdy.crew.bill_law ha hx))

theorem Rigged.pilot [PanelAPI] [RegAPI] [ParaPhysAPI] [BulwarkAPI]
    (rdy : d.Rigged ω S r q b) (hi : d.Improves ω S r q) : d.Pilot ω S (d.helm S r) q := by
  refine ⟨fun room => rdy.advance room, ?_⟩
  intro flag j μ x y room small hx hy
  have hz := (hx.add hy small).joins
  have dark : Ev (d.Dark (d.residue (d.helm S r) ω.K (x+y) - d.residue (d.helm S r) ω.K x)) :=
    filter_all _i => (rdy.dark ¡hz _).sub (rdy.dark ¡hx.joins _)
  have id (S K x y) : d.residue (d.helm S r) K (x+y) - d.residue (d.helm S r) K x =
      d.surcharge S r K (outside x) (outside y) - d.veilDefect (d.surcharge S r K x.1 y.1) := by
    rw [residue, residue, sub_sub_sub_comm, ← map_sub, add_sub_cancel_left, balance, balance,
      sub_sub_sub_comm (d.bill K _), ← map_sub, surcharge, surcharge,
      map_sub _ (d.system S r _)]
    exact sub_sub_sub_comm (d.system S r (outside y)) _ _ _
  have hx' : d.Packed S flag d.active (j + loss) (β ω) (outside x - d.calm S) := hx.out
  have hx₁ : d.Packed S flag d.collar (j + loss) (β ω) (x.1 - d.calm S) := hx.first
  have active := hi (.inl rfl) room small hx' hy.out
  have collar := hi (.inr rfl) room small hx₁ hy.first
  have law := (rdy.law (.inl rfl) small hx' hy.out).sub
    ((rdy.law (.inr rfl) small hx₁ hy.first).veil rdy.firm)
  simp only [id] at dark ⊢
  exact ⟨active.sub (collar.veil rdy.firm), law.pattern, dark, law.echo⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck
