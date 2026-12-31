module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber.SysLoadJacket

/-!
# Feeding throughs

Along with data from Cartesian calculations, we want profiles
for through terms (ADS jbelt; also dstations).
We make them even before choosing the book. They will be
lit with **any** valid book.

* Quiet-frequency fields in the rig (unscaled). This includes
  throughs on both sides—the active side uses the stationary rig
  geometry in *addition* to the lead metric. Extend in the sky
  rotational parameters. We get e.g. Frond widths for such fields at
  blank ink.
* Either side: cut off as needed (beyond the through region),
  then extract beats.
* A variant for uniform quiet-frequency fields on the rig:
  beat expansion with no cutoff. Gives even frequency localization
  to the fast lattice.
* A field switching between throughs.

Finally we finish `LoaderTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

-- Throughout this internal implementation, work with a common set
-- of hypotheses or theories even when a lemma uses just a few.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

section
namespace Chamber
open scoped DPrice XPay KArith

open ZoomCalc D Rotate
open scoped Matrix ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom]

attribute [local instance 1001] AddCommGroup.toAddCommMonoid
attribute [local instance 1001] moduleAction

variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
variable [PlaneTheory] [BookTheory] [FaintTheory] [BarkTheory] [RoomTheory]
variable [IntegrationTheory] [HullTheory] [FourierTheory] [GenericTheory]
variable [RawTheory] [RindTheory] [TrellisTheory]

/-- Eligibility before choosing the book. -/
structure Before (c : Chamber) (s : Stage) (d : Slip) (G : Rest) (w : ℝ) (j : Metric) : Prop
    extends c.Quay s d G where
  ticket : c.Ticket s G w j
  visa : c.LoaderTicket s

variable {c : Chamber} {s : Stage} {d : Slip} {G : Rest} {w : ℝ} {j : Metric}
variable (B : c.Before s d G w j)
variable {b : Book} {v : Speed b} {l r : ℝ}
variable {u y P : K4} {a : Sky}

theorem before_of (t : c.Ticket s G w j) (p : c.LoaderTicket s) :
    ∃ d, c.Before s d G w j :=
  let ⟨d, h⟩ := p.setup
  ⟨d, ⟨h, t.currency, t.proper⟩, t, p⟩

def calm (b : Book) : Speed b := ⟨fun _ _ => 0⟩

theorem calm_valid : (calm b).Valid s l where
  lifts := .const _
  sym _ _ := (map_zero _).symm
  allowed _ _ h := (h rfl).elim
  slow _ _ h := (h rfl).elim
  clean m _ := by
    funext i
    exact m.word.dot_zero
  mesh _ := by simpa [calm] using s.onGrid_zero
  mean _ := .zero
  weak _ _ _ := .zero

namespace Before
include B

theorem valid : s.Valid := B.proper.valid

theorem calm_batch (hb : b.Valid s) :
    c.Batch s d G (calm b) (0.34*s.w) s.firstBand where
  toQuay := B.toQuay
  book := hb
  speed := calm_valid
  first := le_rfl
  last := by xpay s.weight_pos []
  ingress := ⟨_, _, B.ticket⟩
  visa := B.visa
  lower := le_rfl
  upper := by xpay []

end Before

section
/-! ## Zero-ink extraction -/

variable {E R : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
variable [Module KC E] [TowerKC E] [Grille E] [PriceSMul KC E]
variable [Reps E R] [AddCommGroup R] [Module ℝ R] [RepsCart E R]

/-- Naked reading. -/
def glimmer (s : Stage) (f : Mic → E) (i : Beat) (u : K4) :=
  s.readBeat (fun t => f (eraSky t, u)) i

variable {f : Mic → E}

theorem pivot_nil : pivot s v 0 a u = 0 := by simp [pivot, Book.charge]

theorem veil_nil : veil s v 0 f u a = f (a, u) := by simp [veil, pivot_nil]

theorem pluck_nil : pluck s v 0 f = glimmer s f := by
  funext i u; simp only [pluck, veil_nil, glimmer]

theorem pour_nil (h : Beat → K4 → E) (u : K4) :
    v.pour s 0 h u = ∫ᶻ i, h i u ∂s.beats := by simp [Speed.pour]

theorem bare_nil : c.bare s v 0 f = f := by
  funext z; simp [bare, foil_nil]

/-! ## The fast lattice in sky -/

def flick (s : Stage) (t : K) := IntK (s.fast * t / (2*K.pi))

theorem flick_period (hs : s.Valid) (h : Period s a) : flick s (a 0) := by
  unfold flick
  rw [← div_mul_cancel₀ s.fast hs.clk.mesh_pos.ne', mul_assoc, mul_div_assoc]
  exact hs.clk.fast_mesh.mul h.1

/-- Fast lattice condition in the rig at a point. -/
def LatticeAt (s : Stage) (F : K4 → E) (y : K4) :=
  ∀ x u k, IntK k →
    IntK (s.fast * (s.ct * x / (2*K.pi) + s.τ * k)) →
    F (y + shift4 x u k) = F y

/-- Sky time on the rig, realized by a shift in its first coordinate. -/
def feel (s : Stage) (a : Sky) : K4 :=
  (a 0 / s.ct) • ![1, 0, 0, 0]

theorem feel_add (s : Stage) (a b : Sky) : feel s (a+b) = feel s a + feel s b := by
  rw [feel, Pi.add_apply, add_div, add_smul]; rfl

theorem feel_zero (s : Stage) : feel s 0 = 0 := by simp [feel]

theorem feel_hol (s : Stage) (U) : Hol (feel s) U := by
  unfold feel; simp only [div_eq_mul_inv]
  exact .smul (.mul (.apply .id 0) (.const _)) (.const _)

theorem feel_lifts (s : Stage) : Lifts (feel s) := by
  unfold feel; simp only [div_eq_mul_inv]
  exact .smul (.mul (.apply .id 0) (.const _)) (.const _)

/-- Test width in the rig. -/
abbrev flicker (s : Stage) := s.fy (0.7*s.b')

theorem feel_heat (hs : s.Valid) {x : Sky} {w : Fin 4 → ℝ}
    (hw : w 0 ≤ flicker s) (mx : x ∈ disc (s.fy s.b') a) :
    feel s x ∈ box w (feel s a) := by
  refine mem_box.mpr fun i => ?_
  fin_cases i <;> simp [feel]
  refine High.mono ?_ hw
  rw [← sub_div, div_eq_mul_inv]
  have h := (mem_disc.mp mx).apply 0
  have p : Price (-(s.fy s.geom)) s.ct⁻¹ := hs.frame.drift.ct_inv_price
  exact (h.mul_price p).mono (by xpay s.weight_pos [])

theorem feel_two (s : Stage) (a : Sky) : feel s a 2 = 0 := by simp [feel]

theorem feel_mem (hy : y ∈ s.Y) (a) : y + feel s a ∈ s.Y := by
  change High s.shirt ((y + feel s a) 2)
  rw [Pi.add_apply, feel_two, add_zero]
  exact hy

variable {F : K4 → E}

namespace LatticeAt
variable (h : LatticeAt s F y)
include h

theorem flick_move (hs : s.Valid) (e : flick s (a 0)) :
    F (y + feel s a) = F y := by
  have ea : feel s a = shift4 (a 0 / s.ct) 0 0 := by
    funext i; fin_cases i <;> simp [shift4, feel]
  rw [ea]
  refine h _ _ _ (by simp) ?_
  rw [mul_zero, add_zero, mul_div_cancel₀ _ (show s.ct ≠ 0 from hs.frame.drift.ct_ne),
    ← mul_div_assoc]
  exact e

theorem slip (hs : s.Valid) (e : Drives s P a) :
    F (y + (dil s.α P - feel s a)) = F y := by
  obtain ⟨⟨x, u, k, hk, rfl⟩, et, _⟩ := e
  have ep : dil s.α (shift4 x u k) - feel s a =
      shift4 (s.α*x - a 0 / s.ct) (s.α^2*u) k := by
    funext i; fin_cases i <;> simp [feel, dil, dilWeight, shift4]
  rw [ep]
  refine h _ _ _ hk ?_
  rw [show a 0 = s.α*s.ct*x + s.τ*(2*K.pi*k) from et]
  rw [mul_sub, mul_div_cancel₀ _ (show s.ct ≠ 0 from hs.frame.drift.ct_ne),
    ← mul_assoc, mul_comm s.ct, sub_add_cancel_left, neg_div, mul_left_comm s.τ,
    mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero K.pi_pos.ne'), neg_add_cancel, mul_zero]
  simp

end LatticeAt

/-- Sky response of a rig field (argument includes a Penrose point). -/
def gleam (s : Stage) (F : K4 → E) (z : Mic) :=
  F (dil s.α z.2 + feel s z.1)

theorem gleam_zero : gleam s F (0, u) = F (dil s.α u) := by
  rw [gleam, feel_zero, add_zero]

/-- Quiet test on the rig. We only need a restriction on the first
width to get temporal spectra. -/
structure Silk (s : Stage) (Z : Set K4) (w : Fin 4 → ℝ) (F : K4 → E) : Prop where
  heat : w 0 ≤ flicker s
  stays {y : K4} : y ∈ Z → ∀ a, y + feel s a ∈ Z
  lifts : LiftsOn F Z
  lattice {y : K4} : y ∈ Z → LatticeAt s F y
  hol {y : K4} : y ∈ Z → Hol F (box w y)

theorem dil_lifts (s : Stage) : Lifts (dil s.α) :=
  .pi fun i => .mul (.const _) (.apply .id i)

theorem dil_hol (s : Stage) (U) : Hol (dil s.α) U :=
  hol_pi_iff.mpr fun i => .mul (.const _) (.apply .id i)

theorem dil_add (s : Stage) (u v) : dil s.α (u + v) = dil s.α u + dil s.α v :=
  funext fun i => mul_add _ (u i) (v i)

theorem box_sum {q z : K4} {W : Fin 4 → ℝ}
    (hu : u ∈ box W y) (hz : z ∈ box W q) : u + z ∈ box W (y + q) := by
  refine mem_box.mpr fun i => ?_
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
  exact (mem_box.mp hu i).add (mem_box.mp hz i)

namespace Silk
variable {Z : Set K4} {W : Fin 4 → ℝ} (h : Silk s Z W F)
include h

theorem gleam_lifts {U : Set K4} (hm : Set.MapsTo (dil s.α) U Z) :
    LiftsOn (gleam s F) (Set.univ ×ˢ U) :=
  h.lifts.comp (.add (.post (.snd .id) (dil_lifts s)) (.post (.fst .id) (feel_lifts s)))
    (fun _ hx => h.stays (hm hx.2) _)

theorem shift (hs : s.Valid) (hu : dil s.α u ∈ Z) (e : Drives s P a) (d : Sky) :
    gleam s F (d, u+P) = gleam s F (d+a, u) := by
  rw [gleam, gleam, dil_add]
  convert (h.lattice (h.stays hu (d+a))).slip hs e using 2
  rw [feel_add]; abel

theorem flick (hs : s.Valid) (hu : dil s.α u ∈ Z) (e : flick s (a 0)) (d : Sky) :
    gleam s F (d+a, u) = gleam s F (d, u) := by
  rw [gleam, gleam, feel_add, ← add_assoc]
  exact (h.lattice (h.stays hu d)).flick_move hs e

theorem sky_lifts (hu : dil s.α u ∈ Z) : Lifts (fun a => gleam s F (a, u)) :=
  h.lifts.comp (.add (.const (dil s.α u)) (feel_lifts s)) (fun _ _ => h.stays hu _)

theorem sky_hol (hs : s.Valid) (hu : dil s.α u ∈ Z) (a) :
    Hol (fun a => gleam s F (a, u)) (disc (s.fy s.b') a) :=
  (h.hol (h.stays hu a)).comp (.add (.const (dil s.α u)) (feel_hol s _))
    (fun _ mz => box_sum (mem_box.mpr (fun _ => by rw [sub_self]; exact .zero))
      (feel_heat hs h.heat mz))

end Silk

theorem Stock.silk_thin (A : c.Stock s d G v l)
    {Z W} (h : Silk s Z W F) (hu : dil s.α u ∈ Z) (i) :
    Thin s l (fun a => tap i (gleam s F (a, u))) := by
  have hs := A.proper.valid
  have lift := tap_lifts.mp (h.sky_lifts hu) i
  exact A.thin_round lift (fun a _ e => congrArg _ (h.flick hs hu e.1 a))
    (fun a => tap_hol.mp (h.sky_hol hs hu a) i)

/-! ## The lantern -/

section

private theorem slow_beat {i : Beat} (hs : s.Valid) (hi : s.Allows s.firstBand i)
    (h : IntK (s.sound i / s.fast)) : i.2 = 0 := by
  -- An integral turn count with tiny non-fast part.
  have turn : IntK ((i.2.val * s.slow) / s.fast) := by
    change IntK ((i.1.val * s.fast + i.2.val * s.slow) / s.fast) at h
    rw [add_div, mul_div_cancel_right₀ _ hs.clk.fast_pos.ne'] at h
    simpa only [add_sub_cancel_left] using h.sub i.1.int
  have p : High 0 ((i.2.val * s.slow) / s.fast) := by
    dprice s.weight_pos [hi.snd, hs.clk.slow_price, hs.clk.fast_inv_price]
  let z : Zed := ⟨_, turn⟩
  have zz : z = 0 := by
    by_contra n
    exact Zed.low_val n p
  have zero := congrArg Zed.val zz
  rcases (mul_eq_zero.mp ((div_eq_zero_iff.mp zero).resolve_right hs.clk.fast_pos.ne'))
    with e|e
  · exact Zed.ext e
  · exact hi.1 e

namespace Stock
variable (A : c.Stock s d G v s.firstBand)
include A

private theorem slow_quiet {g : Sky → KC} (hg : Thin s s.firstBand g)
    (h : ∀ a z : Sky, flick s (z 0) → g (a+z) = g a)
    {i : Beat} (hi : s.Allows s.firstBand i)
    (n : s.readBeat (fun t => g (eraSky t)) i ≠ 0) :
    i.2 = 0 := by
  refine slow_beat A.stage hi (KC.wave_eq_one_iff.mp ?_)
  let t := 2*K.pi/s.fast
  have turn : flick s t := by
    unfold flick
    rw [mul_div_cancel₀ _ A.stage.clk.fast_pos.ne',
      div_self (mul_ne_zero two_ne_zero K.pi_pos.ne')]
    simp
  have e := A.read_shift hg (eraSky t) i
  simp only [h _ (eraSky t) turn] at e
  change _ = KC.phase (s.sound i * t) * _ at e
  unfold KC.wave
  rw [show 2*K.pi * (s.sound i / s.fast) = s.sound i * t by unfold t; ring]
  exact mul_right_cancel₀ n (e.symm.trans (one_mul _).symm)

variable {F : K4 → KC} (hw : UniformZ (flicker s) F)
variable (ht : ∀ y, LatticeAt s F y)
include hw

private theorem lantern_lifts : Lifts (gleam s F) := by
  unfold gleam
  exact .post (.add (.post (.snd .id) (dil_lifts s)) (.post (.fst .id) (feel_lifts s))) hw.lifts

variable {X : Type} [Arcs X] {U : Set X}

private theorem lantern_hol {u : X → K4}
    (l : Hol (fun x => dil s.α (u x)) U)
    (m : ∀ x ∈ U, dil s.α (u x) ∈ disc (flicker s) y) (i : Beat) :
    Hol (fun x => glimmer s (gleam s F) i (u x)) U := by
  refine read_hol (g := fun x t => gleam s F (eraSky t, u x)) (fun t => ?_) (fun x _ => ?_) i
  · refine (hw.hol (y + feel s (eraSky t))).comp (l.add (.const (feel s (eraSky t)))) ?_
    intro x hx; rw [mem_disc, add_sub_add_right_eq_sub]; exact mem_disc.mp (m x hx)
  · exact .post (.pair era_lifts (.const (u x))) (A.lantern_lifts hw)

private theorem glimmer_lifts : Lifts (Function.uncurry (glimmer s (gleam s F))) := by
  rw [← pluck_nil (v := v)]
  refine A.pluck_lifts ?_ (.const _) (.fst .id) (.snd .id)
  exact LiftsOn.post (p := gleam s F) (.snd .id) (A.lantern_lifts hw)

private theorem lantern_wide (i) : UniformZ s.bandN (glimmer s (gleam s F) i) where
  lifts := LiftsOn.post (p := Function.uncurry _) (.pair (.const i) .id) (A.glimmer_lifts hw)
  hol y := A.lantern_hol hw (u := id) (dil_hol s _)
    (fun _ hx => disc_anti (by xpay s.weight_pos []) (Quay.dil_disc hx)) i

private theorem lantern_soft (i x u) :
    Hol (onSlice (glimmer s (gleam s F) i))
      (disc s.sill x ×ˢ disc s.bandN u) := by
  unfold onSlice
  refine A.lantern_hol hw (y := dil s.α (section4 x u))
    (u := fun z : K × K => section4 z.1 z.2)
    ?_ ?_ i
  · refine hol_pi_iff.mpr fun i => .mul (.const _) ?_
    fin_cases i
    · exact .const 0
    · exact .const 0
    · exact .fst .id
    · exact .snd .id
  intro z mz
  rw [← box_const]
  refine mem_box.mpr fun i => ?_
  fin_cases i <;> simp [dil, dilWeight, section4]
  · rw [← mul_sub]
    exact ((alpha_exact s).price.mul_high (mem_disc.mp mz.1)).mono (by xpay s.weight_pos [])
  · exact (mem_disc.mp mz.2).mono (by xpay s.weight_pos [])

include ht

theorem lantern : Lantern s b F (glimmer s (gleam s F)) := by
  have rig : Silk s Set.univ (fun _ => flicker s) F :=
    ⟨le_rfl, fun _ _ => trivial, hw.lifts, fun _ => ht _, fun _ => by
      rw [box_const]; exact hw.hol _⟩
  have thin (u) : Thin s s.firstBand (fun a => gleam s F (a, u)) :=
    A.silk_thin rig trivial ()
  have swell : Swell s v s.firstBand 0 (gleam s F) := by
    intro u i
    cases i
    simp only [veil_nil]
    exact thin u
  have taut : Taut s (gleam s F) := fun _ _ e _ => rig.shift A.stage trivial e
  exact {
    lifts := A.glimmer_lifts hw
    uniform := A.lantern_wide hw
    allowed i hn := by
      have al := A.pluck_allowed swell i (by rwa [pluck_nil])
      obtain ⟨u, h⟩ := Function.ne_iff.mp hn
      exact ⟨al, A.slow_quiet (thin u) (fun d _ e => rig.flick A.stage trivial e d) al h⟩
    cane i := {
      reg := ⟨_, A.lantern_wide hw i⟩
      flo := by
        rw [← pluck_nil (v := v)]
        exact A.pluck_flo swell taut i
      hard h := by rw [A.tine_q, flag_nil] at h; exact (h rfl).elim
      soft _ x r hx hr := A.bark.stage.of_shell (fun _ _ _ => A.lantern_soft hw i ..)
        x r hx hr.sill
      sector _ := .zero
    }
    price hp := by
      rw [← pluck_nil (v := v)]
      exact A.pluck_price (fun _ => rig.sky_lifts trivial) (fun _ => hp _)
    exact u := by
      have e := A.pour_pluck swell u
      rw [pour_nil, pluck_nil, gleam_zero] at e
      exact e.symm
  }

end Stock

theorem Before.lantern (B : c.Before s d G w j) (F : K4 → KC)
    (hw : UniformZ (flicker s) F) (ht : ∀ y, LatticeAt s F y) :
    ∃ h, ∀ b, b.Valid s → Lantern s b F h :=
  ⟨_, fun _ hb => (B.calm_batch hb).lantern hw ht⟩

end

/-! ## Quiet rig widths -/

abbrev VeilRig (s : Stage) (F : K4 → E) :=
  Silk s s.Y (Room.hushWidth s) F

namespace Before
include B

theorem rig_float (h : VeilRig s F) : Float s (gleam s F) :=
  ⟨fun _ _ e _ hu => h.shift B.valid (B.dilates hu) e, fun a ha _ hu => by
    simpa only [zero_add] using h.flick B.valid (B.dilates hu) (flick_period B.valid ha) 0⟩

theorem rig_lifts (h : VeilRig s F) : LiftsOn (gleam s F) (Set.univ ×ˢ s.U) :=
  h.gleam_lifts B.dilates

theorem rig_patch (h : VeilRig s F) {q Z r} (p : c.Patch s Z r q) (a) :
    Hol (fun z => gleam s F (z.1, c.upChart s z.2)) (gateBox s r a q) := by
  have y := B.proper.fold_maps p.mem
  have g := h.hol (h.stays y a)
  have fol := (p.fold B.toQuay).comp (U := gateBox s r a q)
    (.snd .id) (fun _ mz => mz.2)
  refine (g.comp (fol.add ((feel_hol s Set.univ).comp (.fst .id) (fun _ _ => trivial)))
    (fun z mz => box_sum (p.hush B.toQuay mz.2) (feel_heat B.valid h.heat
      (disc_anti (by xpay s.weight_pos []) mz.1)))).congr ?_
  intro z _
  simp only [gleam, up_scaled]

theorem rig_frond (A : c.Stock s d G v l) (h : VeilRig s F) :
    c.Frond s v l 0 (gleam s F) where
  lifts := B.rig_lifts h
  taut := (B.rig_float h).1
  edge k := by
    unfold Seal
    rw [bare_nil]
    intro i
    exact {
      active := fun _ _ => A.ready_nil
      thin := A.silk_thin h (B.dilates (A.edge_here k rind_self)) i
      hol := fun a => tap_hol.mp (B.rig_patch h (k.patch B.toQuay) a) i
    }

end Before

end

/-! ## Metric throughs -/

/-- Tensor action of the dilation. -/
def shrink (s : Stage) : RM →ₗ[K] KM where
  toFun x := (Matrix.of fun i j =>
    (dilWeight s.α i*dilWeight s.α j / s.α^2) * x i j).map (algebraMap K KC)
  map_add' x y := Matrix.ext fun i j => by
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.add_apply, mul_add, map_add]
  map_smul' p x := Matrix.ext fun i j => by
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    rw [mul_left_comm, map_mul, Algebra.smul_def]

theorem shrink_sym (s : Stage) {x : RM} (h : x.IsSymm) : (shrink s x).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  change algebraMap K KC (_ * x j i) = algebraMap K KC (_ * x i j)
  rw [mul_comm (dilWeight _ _) (dilWeight _ _), h.apply]

theorem shrink_twin (s : Stage) (x : RM) : Twin (shrink s x) (shrink s x) :=
  fun _ => KC.conj_ofK _

theorem shrink_price (s : Stage) {p : ℝ} {x : RM} (h : Price p x) :
    Price (p - s.fy 1) (shrink s x) := by
  intro i j
  change Price _ (algebraMap K KC (_ * x i j))
  rw [sub_eq_add_neg, add_comm]
  have m : Price (-s.fy 1) (dilWeight s.α i*dilWeight s.α j / s.α^2) := by
    dprice s.weight_pos [Quay.dil_price s i, Quay.dil_price s j, alpha_exact s]
  exact (m.mul (h i j)).ofK

/-- Sky version of `wash`. -/
def lum (s : Stage) (g : Metric) := gleam s (fun y => shrink s (g y))

theorem lum_zero (s : Stage) (g : Metric) (u) : lum s g (0, u) = s.wash g u :=
  gleam_zero

theorem lum_twin (s : Stage) (g : Metric) (z) : Twin (lum s g z) (lum s g z) :=
  shrink_twin s _

/-- Input condition on a metric through. -/
structure Floss (s : Stage) (g : Metric) : Prop where
  lifts : LiftsOn g s.Y
  hol (y : K4) : y ∈ s.Y → Hol g (box (Room.hushWidth s) y)
  lattice (y : K4) : y ∈ s.Y → LatticeAt s g y
  sym (y : K4) : y ∈ s.Y → (g y).IsSymm

variable {g : Metric}

theorem Floss.rig (h : Floss s g) : VeilRig s (fun y => shrink s (g y)) where
  heat := by
    rw [Room.hushWidth, ite_eq_right (by decide)]
    unfold flicker
    xpay s.weight_pos []
  stays := feel_mem
  lifts := h.lifts.linear _
  lattice hy _ _ _ hk hi := congrArg _ (h.lattice _ hy _ _ _ hk hi)
  hol hy := (h.hol _ hy).linear _

theorem Floss.add {j : Metric} (h : Floss s g) (h' : Floss s j) :
    Floss s (g+j) where
  lifts := h.lifts.add h'.lifts
  hol y hy := (h.hol y hy).add (h'.hol y hy)
  lattice y hy x u k hk hi := by
    rw [Pi.add_apply, Pi.add_apply, h.lattice y hy x u k hk hi, h'.lattice y hy x u k hk hi]
  sym y hy := (h.sym y hy).add (h'.sym y hy)

namespace Before
include B

theorem lum_sym (h : Floss s g) (hu : u ∈ s.U) (a : Sky) :
    (lum s g (a, u)).IsSymm :=
  shrink_sym _ (h.sym _ (feel_mem (B.dilates hu) a))

private theorem wage : 100*w ≤ s.shirt :=
  (mul_le_mul_of_nonneg_left B.ticket.eligible.bound (by norm_num : (0:ℝ) ≤ 100)).trans
    (by xpay s.weight_pos [])

private theorem thin_box (y : K4) : box (Room.hushWidth s) y ⊆ disc (100*w) y := by
  rw [← box_const]
  intro x hx
  refine mem_box.mpr fun i => (mem_box.mp hx i).mono (B.wage.trans ?_)
  unfold Room.hushWidth; split <;> xpay s.weight_pos []

theorem ground : Floss s G.g where
  lifts := B.ticket.eligible.trains.uniform.lifts.mono (Set.subset_univ _)
  hol y _ := (B.ticket.eligible.trains.uniform.hol y).mono
    ((B.thin_box y).trans (disc_anti (by linarith [B.ticket.eligible.pos])))
  lattice y _ _ _ _ hk _ := B.ticket.eligible.trains.timber.valid.still y _ _ _ hk
  sym y _ := B.ticket.eligible.trains.timber.valid.sym y

private theorem rig_mem : s.Y ⊆ sleeve (100*w) :=
  fun _ h => High.mono h B.wage

theorem jolt : Floss s j where
  lifts := B.ticket.report.adapted.lifts.mono B.rig_mem
  hol y hy := (B.ticket.report.adapted.hol y (B.rig_mem hy)).mono (B.thin_box y)
  lattice y hy _ _ _ hk _ := B.ticket.report.still y (B.rig_mem hy) _ _ _ hk
  sym y hy := B.ticket.report.symm y (B.rig_mem hy)

theorem hot : Floss s (G.g+j) := B.ground.add B.jolt

theorem quiet_floss : Floss s c.shh where
  lifts := B.ticket.whisper.quiet.lifts.mono (Set.subset_univ _)
  hol y _ := B.ticket.whisper.quiet.hol y
  lattice y _ := B.ticket.whisper.quiet.lattice y
  sym y _ := B.ticket.whisper.quiet.sym y

theorem quiet_price (u) :
    Price (s.fy s.entry) (s.wash c.shh u - s.wash G.g u) := by
  have h := shrink_price s (B.ticket.whisper.quiet.close (dil s.α u))
  rw [Pi.sub_apply, map_sub] at h
  exact h.mono (by xpay s.weight_pos [])

end Before

/-! ## Throughs on both sides

The active side uses the lead metric and the trained geometry;
the quiet side uses the quiet extension and the ground geometry.
In either case we need the difference on a trail, as lit profiles.

The lead metric has inherited widths. The other fields are
available on wider sleeves. Together these have Frond widths.
Cut these off before applying beat extraction; this uses less
than the full wake.
-/

/-- Lead readings. -/
def leading (c : Chamber) (s : Stage) : Mic → KM :=
  (c.coatG s).recv (c.lead.g 0)

/-- Pair of raw throughs. -/
def stem (c : Chamber) (s : Stage) (G : Rest) (j : Metric) (e : ℤˣ) (z : Mic) :=
  if e = -1 then c.leading s z - lum s (G.g+j) z else lum s c.shh z - lum s G.g z

abbrev thru (s : Stage) := s.fy (0.323 * s.w)

/-- Depth budget. -/
def stopFee (c : Chamber) (s : Stage) := thru s + c.baseFee

/-- Sleeve cutoff. -/
def canopy (c : Chamber) (s : Stage) (x : K) :=
  1 - K.smoothTransition ((x / mon (c.stopFee s) - 1)/1)

/-- Include side cutoff. -/
def parasol (c : Chamber) (s : Stage) (e : ℤˣ) (u : K4) :=
  c.canopy s (c.depth s u) * c.scarf s e u

/-- Raw throughs with cutoff. -/
def stems (c : Chamber) (s : Stage) (G : Rest) (j : Metric) (e : ℤˣ) : Mic → KM :=
  clipPen s (fun z => c.parasol s e z.2 • c.stem s G j e z)

namespace Before
include B

variable {x : K} {e : ℤˣ}

theorem parasol_cut (e) : c.Brooch s (c.parasol s e) := by
  have lo : c.stopFee s ≤ s.frontCost :=
    (add_le_add (le_refl (thru s)) B.base_bounds.2).trans
      (by unfold Params.frontCost; xpay s.weight_pos [])
  have h : Batten s (c.canopy s) :=
    .sub (.one _) (.step ((ExactPrice.mon _).low.mono lo) 1 1 (by zprice []))
  exact (B.brooch_depth h).mul (B.brooch_scarf e)

private theorem canopy_one (hx : High (c.stopFee s) x) : c.canopy s x = 1 := by
  have lt : x < mon (c.stopFee s) :=
    lt_of_le_of_lt (le_abs_self x) (by
      simpa only [abs_of_pos (mon_pos _)] using hx.abs_lt (ExactPrice.mon _).low)
  rw [canopy, div_one, K.smoothTransition.zero_of_nonpos, sub_zero]
  exact sub_nonpos.mpr ((div_le_one (mon_pos _)).mpr lt.le)

theorem parasol_one (hu : u ∈ c.Cradle s (0.70 * s.front)) (he : s.half e u) :
    c.parasol s e u = 1 := by
  rw [parasol, scarf_one hu _ he, mul_one]
  refine B.canopy_one ((B.trail_haze hu.2).high ?_)
  unfold stopFee
  exact add_lt_add_of_lt_of_le (by xpay s.weight_pos []) le_rfl

private theorem canopy_bound (lo : 0 ≤ x) (h : c.canopy s x ≠ 0) :
    c.Haze (thru s) x := by
  refine (show Price (c.stopFee s) (2*mon (c.stopFee s)) by zprice []).of_le lo ?_
  by_contra! e
  apply h
  rw [canopy, div_one, K.smoothTransition.one_of_one_le, sub_self]
  have h' : 2 ≤ x / mon (c.stopFee s) := (le_div_iff₀ (mon_pos _)).mpr e.le
  karith [h']

theorem parasol_bound (hu : u ∈ s.U) (hp : c.parasol s e u ≠ 0) :
    c.Haze (thru s) (c.depth s u) ∧ s.front/2 ≤ c.depth s u := by
  obtain ⟨m, n⟩ := mul_ne_zero_iff.mp hp
  have d : s.front/2 ≤ c.depth s u := by
    rcases Int.units_eq_one_or e with rfl|rfl
    · exact (B.scarf_quiet hu n).2
    · karith [front_sign s, B.scarf_active hu n]
  exact ⟨B.canopy_bound (by karith [front_sign s, d]) m, d⟩

/-! ### Widths -/

theorem lead_wide : UniformZ c.gauge (skyM (c.lead.g 0)) :=
  B.ticket.wears.wide

theorem leading_zero (u) :
    c.leading s (0, u) = c.pullG s (c.lead.g 0) u :=
  B.frameG.recv_zero _ _

theorem leading_lifts : LiftsOn (c.leading s) (Set.univ ×ˢ s.U) :=
  B.frameG.recv_lifts₁ B.toQuay B.lead_wide.lifts

theorem leading_float : Float s (c.leading s) :=
  B.frameG.float B.toQuay (fun a ha => congrFun (B.ticket.wears.periodic a ha))

end Before

theorem Batch.lead_legacy (A : c.Batch s d G v r l) (i j) :
    c.Legacy 1 (fun z => skyM (c.lead.g 0) z i j) := by
  simpa only [Wind.metric, Sky.turn_still, still_two] using A.legacy_met i j

namespace Before
variable {e : ℤˣ}
include B

theorem leading_frond (A : c.Batch s d G v r l) :
    c.Frond s v l 0 (c.leading s) :=
  B.frameG.frond A.toStock B.lead_wide.lifts
    (fun i => A.legacy_rind A.visa (A.lead_legacy i.1 i.2) A.one_arm)

section
variable (A : c.Batch s d G v r l)
include A

theorem stems_orchid (e) :
    c.Orchid s v (0.323*s.w) l 0 (c.stems s G j e) := by
  have h : c.Frond s v l 0 (c.stem s G j e) := by
    unfold stem; split
    · exact A.frond_sub (B.leading_frond A) (B.rig_frond A.toStock B.hot.rig)
    · exact A.frond_sub (B.rig_frond A.toStock B.quiet_floss.rig)
        (B.rig_frond A.toStock B.ground.rig)
  refine A.orchid_clip (by xpay s.weight_pos []) (A.frond_cut (B.parasol_cut _) h)
    (fun a u hu hn => ?_)
  obtain ⟨w, d⟩ := B.parasol_bound hu (left_ne_zero_of_smul hn)
  exact ⟨(B.haze_depth hu (by xpay s.weight_pos [])).mp w,
    B.beacon (haze_mono w (by xpay s.weight_pos [])) d⟩

end

/-! ### Earnings

Active side uses the placement. Price after rotational
extension is obtained via shifts.
-/

private theorem stems_price_zero (u e) :
    Price (s.fy s.entry) (c.stems s G j e (0, u)) := by
  simp only [stems, clipPen]
  split
  case isFalse => exact .zero
  rename_i hu
  by_cases h : c.parasol s e u = 0
  · rw [h, zero_smul]; exact .zero
  apply scale_free ((B.parasol_cut e).price u)
  unfold stem
  split
  · subst e
    rw [B.leading_zero, lum_zero]
    obtain ⟨w, _⟩ := B.parasol_bound hu h
    obtain ⟨_, n⟩ := mul_ne_zero_iff.mp h
    rw [scarf, ite_eq_left rfl] at n
    have d := B.active_lip hu (.shade n)
    exact (B.ticket.placement u hu ((B.haze_price w).mono (by xpay s.weight_pos []))
      (by karith [d, B.center_pos])).mono (by xpay s.weight_pos [])
  · rw [lum_zero, lum_zero]
    exact B.quiet_price u

theorem stems_price (A : c.Batch s d G v r l) (e) :
    Price (s.fy s.entry) (c.stems s G j e) := by
  rintro ⟨a, u⟩
  obtain ⟨P, h⟩ := B.drives a
  have t := (B.stems_orchid A e).taut h u 0
  rw [zero_add] at t
  rw [← t]
  exact B.stems_price_zero _ _

/-! ### Symmetries -/

theorem leading_sym (z) : (c.leading s z).IsSymm :=
  B.frameG.recv_sym B.ticket.wears.sym z

theorem leading_twin (z) : Twin (c.leading s z) (c.leading s z) :=
  B.frameG.recv_twin (fun X i => B.ticket.wears.real X i.1 i.2) z

theorem stems_sym (e z) : (c.stems s G j e z).IsSymm := by
  simp only [stems, clipPen]
  split
  case isFalse => exact Matrix.isSymm_zero
  rename_i hu
  unfold stem; split
  · exact ((B.leading_sym z).sub (B.lum_sym B.hot hu _)).smul _
  · exact ((B.lum_sym B.quiet_floss hu _).sub (B.lum_sym B.ground hu _)).smul _

theorem stems_twin (e z) : Twin (c.stems s G j e z) (c.stems s G j e z) := by
  simp only [stems, clipPen]
  split
  case isFalse => exact .zero
  unfold stem; split
  · exact ((B.leading_twin z).sub (lum_twin _ _ z)).scale _
  · exact ((lum_twin _ _ z).sub (lum_twin _ _ z)).scale _

/-! ### Through construction -/

private theorem stems_pour (A : c.Batch s d G v r l)
    (hu : u ∈ c.Cradle s (0.70*s.front)) (he : s.half e u) :
    (∫ᶻ i, pluck s v 0 (c.stems s G j e) i u ∂s.beats) =
      c.stem s G j e (0, u) := by
  rw [← pour_nil (v := v), A.pour_pluck
    (A.swell (by xpay s.weight_pos []) (B.stems_orchid A e)), stems, clip_pen hu.1,
    B.parasol_one hu he, one_smul]

private theorem stems_through (A : c.Batch s d G v r s.firstBand) :
    c.Through s G j b (fun e => pluck s v 0 (c.stems s G j e)) where
  spray e := A.pluck_spray (by xpay s.weight_pos []) (B.stems_orchid A e)
    (fun _ => by simp)
  sym e i := pluck_sym (B.stems_sym e) i
  bar e i := by
    rw [twin_bar]
    intro u k
    simpa only [Ink.flip_zero] using pluck_conj (s := s) (v := v) (m := 0) (u := u)
      (f := c.stems s G j e) (g := c.stems s G j e) (fun _ => B.stems_twin e _) i k
  price e := A.pluck_price
    (fun u => .post (.pair .id (.const u)) (B.stems_orchid A e).lifts)
    (B.stems_price A e)
  left hu he := by
    rw [B.stems_pour A hu he, stem, ite_eq_left rfl, B.leading_zero, lum_zero, add_sub_cancel]
  right hu he := by
    rw [B.stems_pour A hu he, stem, ite_eq_right (by decide), lum_zero, lum_zero, add_sub_cancel]

theorem through : ∃ h, ∀ b, b.Valid s → c.Through s G j b h := by
  refine ⟨fun e => glimmer s (c.stems s G j e), fun _ hb => ?_⟩
  simpa only [pluck_nil] using B.stems_through (B.calm_batch hb)

end Before

/-! ## Installing a switch between active and quiet geometries

For `tiptoe`, we do not cut to the trail. Instead we want
the quiet geometry also toward the tail.
Thus the contribution is sent using `Frond`, *not* necessarily
from lit profiles everywhere.

Two bookkeeping points: we need to attain
the gauge and earnings of the lead metric exactly. In each case
separate the lead term in Cartesian coordinates; that way it
incurs no additional coordinate change fees.
-/

def switchPen (c : Chamber) (s : Stage) (z : Mic) :=
  s.hush z.2 • (lum s c.shh z - c.leading s z)

namespace Before
include B

theorem port : Port d G (c.coatG s) where
  toQuay := B.toQuay
  toGood := B.frameG.toGood
  axial := B.ticket.eligible.trains.axial

theorem switch_zero (u) : c.switchPen s (0, u) =
    s.hush u • (s.wash c.shh u - c.pullG s (c.lead.g 0) u) := by
  rw [switchPen, lum_zero, B.leading_zero]

theorem tip_send : c.tiptoe s = (c.coatG s).send (c.switchPen s) := by
  simp only [Jacket.send, B.switch_zero]
  rfl

theorem sym_tip : SymF (c.tiptoe s) := by
  rw [B.tip_send, Jacket.send]
  refine B.frameG.launch_sym (fun u => ?_)
  exact ((shrink_sym _ (B.ticket.whisper.quiet.sym _)).sub (B.leading_sym _)).smul _

theorem bar_tip : bar (c.tiptoe s) = c.tiptoe s := by
  rw [B.tip_send, twin_bar, Jacket.send]
  exact B.frameG.launch_twin fun _ => ((lum_twin _ _ _).sub (B.leading_twin _)).scale _

theorem switch_lifts : LiftsOn (c.switchPen s) (Set.univ ×ˢ s.U) :=
  .smul (B.brooch_hush.lifts.comp (.snd .id) (fun _ hx => hx.2))
    ((B.rig_lifts B.quiet_floss.rig).sub B.leading_lifts)

theorem switch_float : Float s (c.switchPen s) := by
  have f : Float s (lum s c.shh) := B.rig_float B.quiet_floss.rig
  constructor
  · intro _ _ e _ hu _
    rw [switchPen, switchPen, B.brooch_hush.shift e _ hu, f.1 e hu, B.leading_float.1 e hu]
  · intro _ h _ hu
    rw [switchPen, switchPen, f.2 h hu, B.leading_float.2 h hu]

theorem switch_fits : c.Fits s (clearFee s) (c.switchPen s) :=
  fun _ hu ht _ n => B.quiet_lip hu (.hush (left_ne_zero_of_smul n)) ht

theorem switch_frond (A : c.Batch s d G v r l) :
    c.Frond s v l 0 (c.switchPen s) :=
  A.frond_cut B.brooch_hush
    (A.frond_sub (B.rig_frond A.toStock B.quiet_floss.rig) (B.leading_frond A))

theorem tip_bundle (A : c.Batch s d G v r l) :
    c.Bundled s v 0 1 r l (fun t => if t then c.tiptoe s else 0) := by
  rw [B.tip_send]
  exact A.send_bundle B.frameG B.switch_float (B.switch_fits.mono A.r_slot.2)
    (B.switch_frond A) (fun _ => by simp)

theorem tip_pull (hu : u ∈ s.U) :
    c.pullG s (c.tiptoe s) u = s.χtail (c.depth s u) • c.switchPen s (0, u) := by
  rw [B.tip_send]
  exact B.port.pull B.switch_float hu

/-- Formula with no reframing of the lead term in Cartesian. -/
theorem tip_pen (hu : u ∈ s.U) (a) :
    skyM (c.tiptoe s) (a, c.pen s u) =
      s.χtail (c.depth s u) • s.hush u •
        ((c.coatG s).down u (lum s c.shh (a, u)) - skyM (c.lead.g 0) (a, c.pen s u)) := by
  change (c.coatG s).view _ _ = _
  rw [B.tip_send, B.port.at_pen B.switch_float hu, switchPen, leading, Jacket.recv,
    LinearMap.map_smul_of_tower, map_sub, B.frameG.back hu]
  rfl

/-! ### Earnings -/

abbrev pouch (c : Chamber) := c.z.x * (c.z.menu.v 225 : ℝ)

/-- Ground in Cartesian coordinates agrees with venue. -/
theorem ground_venue (hu : u ∈ s.U)
    (hp : Price (s.fy (0.3*s.w)) (c.depth s u)) :
    (c.coatG s).down u (s.wash G.g u) = c.full.venue 0 (c.pen s u) := by
  have e : s.wash G.g u = (c.pullG s c.ann.gCart u).map (algebraMap K KC) := by
    rw [B.gear.pullG_ann hu]; rfl
  have e' : s.wash G.g u = (c.coatG s).up u (c.full.venue 0 (c.pen s u)) := by
    rw [e, B.ticket.venue _ _ hp]
    change _ = c.toPenG s u _
    rw [Room.pullG, Room.toPenG_apply, Room.toPenG_apply]
    rw [Matrix.map_smul, Matrix.map_mul, Matrix.map_mul]
    · rfl
    · intro x
      rw [smul_eq_mul, map_mul, Algebra.smul_def]
  rw [e', B.frameG.back hu]

theorem quiet_venue (hu : u ∈ s.U) (hp : c.Haze (clearFee s) (c.depth s u)) :
    Price (pouch c) ((c.coatG s).down u (s.wash c.shh u) - c.full.venue 0 (c.pen s u)) := by
  rw [← B.ground_venue hu ((B.haze_price hp).mono (by xpay s.weight_pos [])), ← map_sub]
  refine (B.frameG.lower.price hu (B.quiet_price u)).mono ?_
  unfold pouch
  rw [B.future]
  xpay s.weight_pos [B.advance]

theorem tip_support {X} (hn : skyM (c.tiptoe s) (a, X) ≠ 0) :
    X ∈ c.X s ∧ c.Haze (clearFee s) (c.ann.level X) := by
  rw [B.tip_send] at hn
  refine ⟨?_, B.port.fits B.switch_float B.switch_fits hn⟩
  obtain ⟨_, hu, rfl, _⟩ := B.port.sends B.switch_float hn
  exact B.gear.pen_maps hu

theorem tip_price : Price (pouch c) (c.tiptoe s) := by
  intro X
  have zero (g) (X) : skyM g (0, X) = g X := B.frameG.view_zero g X
  rw [← zero (c.tiptoe s) X]
  by_cases hn : skyM (c.tiptoe s) (0, X) = 0
  · rw [hn]; exact .zero
  obtain ⟨hx, p⟩ := B.tip_support hn
  obtain ⟨u, hu, rfl⟩ := B.gear.pen_onto hx
  rw [B.tip_pen hu, lum_zero, zero]
  refine scale_free ((B.brooch_tail).price u) (scale_free (B.brooch_hush.price u) ?_)
  rw [← sub_sub_sub_cancel_right _ _ (c.full.venue 0 (c.pen s u))]
  exact (B.quiet_venue hu p).sub (B.ticket.wears.price _)

/-! ### Rough width, without reframing the lead -/

theorem corn_gauge : s.fy 20 ≤ c.gauge := by
  unfold gauge
  rw [B.future]
  xpay s.weight_pos []

theorem tip_hol {q}
    (p : c.Patch s ∅ (patchMax s) q) (a) :
    Hol (skyM (c.tiptoe s)) (disc c.gauge (a, c.ann.chart q)) := by
  let U := disc c.gauge (a, c.ann.chart q)
  let f (z : Mic) := c.perch q z.2
  let u (z : Mic) := c.upChart s (f z)
  have stay {z} (hz : z ∈ U) :=
    disc_anti B.corn_gauge (show z.2 ∈ disc c.gauge _ from mem_disc.mpr (mem_disc.mp hz).snd)
  have hf : Hol f U := (B.perch_hol p.mem).comp (.snd .id)
    (fun _ hz => disc_anti (by xpay s.weight_pos []) (stay hz))
  have mf : Set.MapsTo f U (rindBox s (patchMax s) q) :=
    fun _ hz => chaff_box (B.perched p.mem (stay hz)).2
  have sky : Set.MapsTo (fun z => (z.1, f z)) U (gateBox s (patchMax s) a q) :=
    fun _ hz => ⟨disc_anti (le_trans (by xpay s.weight_pos []) B.corn_gauge)
      (mem_disc.mpr (mem_disc.mp hz).fst), mf hz⟩
  have k := (B.rig_patch B.quiet_floss.rig p a).comp (.pair (.fst .id) hf) sky
  have quiet : Hol (fun z => lum s c.shh (z.1, u z)) U := k
  have fresh := (B.frameG.lower.hol p).comp (.pair hf quiet) (fun _ hz => ⟨mf hz, trivial⟩)
  have cut := (B.brooch_tail.hol p).comp hf mf
  have hush := (B.brooch_hush.hol p).comp hf mf
  refine (cut.smul (hush.smul (fresh.sub (B.lead_wide.hol _)))).congr ?_
  intro z hz
  have m := (p.move B.valid (mf hz)).mem
  have g := B.tip_pen (B.up_mem m) z.1
  rw [B.up_pos m, (B.perched p.mem (stay hz)).1] at g
  exact g.symm

theorem tip_wide : c.Cut s (c.tiptoe s) := by
  rw [B.tip_send]
  refine B.port.cut B.frameG B.switch_float
    ⟨B.port.view_lifts_send B.switch_float (B.switch_fits.mono (by xpay s.weight_pos []))
      B.switch_lifts, ?_⟩
  rw [← B.tip_send, B.frameG.view]
  intro z
  by_cases e : ∀ y ∈ disc c.gauge z, skyM (c.tiptoe s) y = 0
  · exact (Hol.const 0).congr (fun y hy => (e y hy).symm)
  push Not at e
  obtain ⟨⟨a, X⟩, m, n⟩ := e
  rw [← disc_eq m]
  obtain ⟨hx, f⟩ := B.tip_support n
  obtain ⟨q, hq, rfl⟩ := B.chart_onto hx
  rw [B.level_chart hq] at f
  exact B.tip_hol (B.pitch_patch (((B.haze_pitch le_rfl).mp f).mono
    (by xpay s.weight_pos []))) a

/-! ## Extra, and finishing -/

theorem sky_venue (a X) :
    skyM (c.full.venue 0) (a, X) = c.full.venue (still a) X := by
  simpa only [add_zero] using (congrFun (B.visa.rotates a 0).venue X).symm

theorem venue_sym : SymF (c.full.venue 0) :=
  fun X => (B.ticket.full.venue_background 0 X).symmetric

theorem venue_twin (X) : Twin (c.full.venue 0 X) (c.full.venue 0 X) :=
  fun _ => B.ticket.full.venue_real ..

theorem room_gauge : c.gauge ≤ c.silent.room := by
  rw [B.ticket.blank.room]
  unfold gauge
  rw [B.future]
  xpay s.weight_pos []

theorem venue_wide : UniformZ c.silent.room (skyM (c.full.venue 0)) := by
  rw [B.ticket.blank.room, ← B.ticket.full.room]
  convert B.ticket.full.venue_joint mild_still () using 1
  exact funext fun ⟨a, X⟩ => B.sky_venue a X

theorem venue_legacy (A : c.Batch s d G v r l) (i j) :
    c.Legacy 0 (fun z => skyM (c.full.venue 0) z i j) := by
  convert A.legacy_cue (B.ticket.full.venue_cue i j) using 1
  exact funext fun ⟨a, X⟩ => congrArg (fun m => m i j) (B.sky_venue a X)

theorem sky_extra (t) :
    skyM (c.extra s t) = skyM (c.lead.g 0) - skyM (c.full.venue 0) +
      skyM (if t then c.tiptoe s else 0) := by
  funext z
  rw [extra, skyM, (pull_linear _).map_add, (pull_linear _).map_sub]
  rfl

theorem extra_wide (t) : UniformZ c.silent.room (skyM (c.extra s t)) := by
  rw [B.sky_extra]
  apply ((B.lead_wide.mono B.room_gauge).sub B.venue_wide).add
  split
  · exact B.tip_wide.wide.mono B.room_gauge
  · have z : skyM 0 = 0 := by
      funext z; rw [skyM, (pull_linear _).map_zero]; rfl
    rw [z]; exact ⟨.const _, fun _ => .const _⟩

theorem extra_price (t) : Price (pouch c) (c.extra s t) := by
  apply B.ticket.wears.price.add
  split
  · exact B.tip_price
  · exact .zero

theorem extra_sym (t) : SymF (c.extra s t) := by
  intro X
  rw [extra, Pi.add_apply, Pi.sub_apply]
  apply ((B.ticket.wears.sym X).sub (B.venue_sym X)).add
  split
  · exact B.sym_tip X
  · exact Matrix.isSymm_zero

theorem extra_bar (t) : bar (c.extra s t) = c.extra s t := by
  rw [twin_bar]
  intro X
  rw [extra, Pi.add_apply, Pi.sub_apply]
  have lead : Twin (c.lead.g 0 X) (c.lead.g 0 X) := fun _ => B.ticket.wears.real ..
  apply (lead.sub (B.venue_twin X)).add
  split
  · exact twin_bar.mp B.bar_tip X
  · exact .zero

theorem extra_bundle (A : c.Batch s d G v r l) :
    c.Bundled s v 0 1 r l (c.extra s) := by
  intro i j
  have stable := A.plank_stable 1 r 0
  have old := stable.sub (A.plank_old (A.lead_legacy i j) r)
    ((A.plank_old (B.venue_legacy A i j) r).mono (by decide) le_rfl le_rfl)
  change c.Plank s v _ _ _ _ (fun t z => skyM (c.extra s t) z i j)
  have add := stable.add old (B.tip_bundle A i j)
  convert add using 1
  funext t z
  exact congrArg (fun g : Mic → KM => g z i j) (B.sky_extra t)

theorem seedling : c.Seedling s G j where
  through := B.through
  lantern := B.lantern
  active := B.active
  quiet := B.quiet
  tiptoe hu := by rw [B.tip_pull hu, B.switch_zero]; rfl
  wide := B.tip_wide
  price := B.tip_price
  extra_price := B.extra_price
  uniform := B.extra_wide
  sym_tip := B.sym_tip
  bar_tip := B.bar_tip
  sym := B.extra_sym
  bar := B.extra_bar

end Before

theorem Batch.harvest (A : c.Batch s d G v r l) :
    c.Harvest s v r l where
  toGrain := A.grain
  toEncoder := A.encoder
  decoderD := A.decoderD
  decoderB := A.decoderB
  rear_level hx lo := A.haze_price (A.forest_haze hx lo)
  extra := by
    obtain ⟨_, _, t⟩ := A.ingress
    exact Before.extra_bundle ⟨A.toQuay, t, A.visa⟩ A

end Chamber
end

section
open Chamber ZoomCalc
variable [Request] [Design] [Forecast]
variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
variable [PlaneTheory] [BookTheory] [FaintTheory] [BarkTheory] [RoomTheory]
variable [IntegrationTheory] [HullTheory] [FourierTheory] [GenericTheory]
variable [RawTheory] [RindTheory] [TrellisTheory]

/-- Operations for junction problems with load. -/
theorem loaderTheory : LoaderTheory where
  seedling t p :=
    let ⟨_, B⟩ := before_of t p
    B.seedling
  harvest t p hb hv hr :=
    let ⟨_, A⟩ := batch_of t p hb hv hr
    A.harvest
  cellar t p hb hv hr :=
    let ⟨_, A⟩ := batch_of t p hb hv hr
    A.cellar hr.count

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.loaderTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
