module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Join.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DFareBirth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Scanner
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive.Layout

/-!
# The optical part of finishing the exit

We will have to adjust the plate to a solved effective Hamiltonian.
There is a peeling homotopy, ending close to the graph targeted by
that plate:
* outside a bay of shallow depths, we achieve an endpoint fit;
* inside the bay, the mixed generator is zero, and we achieve an
  endpoint fit after a further change of static graph.

For the static edit we use the axial average. Then we carry backwards
to fit the plate to the actual effective equation. In this way we use
the peeling solves to get from a jet-level symmetry to an actual
optical fit with an exactly symmetric reference graph in the join.
See ADS `dann`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Join

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Plate Stage Silo Prize

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [T.Glide.Early]
variable [AlmanacTables] [Script] [Zoom] [Desk] [Desk.Compact] [Scenario]

abbrev bay : Region :=
  {X | X ∈ domain ∧ Fuzzy (level X) (3e-6 * dial.W)}

abbrev wing : Region :=
  {X | X ∈ domain ∧ Fuzzy (level X) (10 * dial.W) ∧ ap 605 X}

abbrev court : Region := Candle.court plans

theorem zone_bay : bay ⊆ zone := fun _ h => domain_zone h.1

theorem court_main : court ⊆ main := by
  intro X h
  exact ⟨by depths [h.1], h.2⟩

theorem court_zone : court ⊆ zone := fun _ h => domain_zone (court_main h).1

theorem wing_window : wing ⊆ window := by
  intro X h
  change Fuzzy |level X| _
  rw [abs_of_pos (domain_pos h.1)]
  depths [h.2.1]

theorem wing_zone : wing ⊆ zone := wing_window.trans window_zone

variable {X Y : KV 4}

theorem Through.bay (h : PassL X Y) (x : X ∈ bay) : Y ∈ bay :=
  ⟨h.domain x.1, h.upper (by depths []) x.2⟩

theorem Through.court (h : PassL X Y) (x : X ∈ court) : Y ∈ court :=
  ⟨⟨h.lower (by depths []) x.1.1, h.upper (by depths []) x.1.2⟩,
    (h.same (court_zone x)).mpr x.2⟩

theorem Through.wing (h : PassL X Y) (x : X ∈ wing) : Y ∈ wing :=
  ⟨h.domain x.1, h.upper (by depths []) x.2.1, (h.same (wing_zone x)).mpr x.2.2⟩

theorem side_out (h : X ∈ side) : X ∉ wing :=
  fun x => h.2 (admits x.2.2 (by norm_num))

/-! ## Prices of the fit -/

open Classical in
/-- Chamber fee, with a little allowance for recovering from jets. -/
def fit (X : KV 4) : ℝ :=
  if Fuzzy (level X) (0.42 * dial.Odiam) then 9.49 * aheadDay.year.P 1
  else 9.49 * aheadDay.year.P 2

theorem fit_le (X : KV 4) : fit X ≤ 9.5 * aheadDay.year.P 2 := by
  unfold fit
  split <;> fare

theorem fit_ok (X : KV 4) :
    fit X ≤ Candle.fee plans aheadDay X - 2 * E.Ark.pitchCost today := by
  unfold fit Candle.fee
  split <;> fare

theorem fee_ok (X : KV 4) :
    Candle.fee plans aheadDay X ≤ E.Ark.crest today := by
  unfold Candle.fee
  split <;> fare

theorem cost_pos : 0 < cost := by fare

theorem cost_to_draft : draft ≤ cost := by fare

theorem gap : 2 * cost < wage := by fare

abbrev Wide := MoorWide cost

variable {z : Pt K} {U : Region} {P Q : Plate K}

section
variable [Warden.Entry]

theorem pass (h : Y ∈ disc cost X) : PassL X Y := passL (h.mono cost_to_draft)

theorem pass_phase {y : Pt K} (h : y ∈ disc cost z) : PassL z.1 y.1 := pass h.fst

theorem fit_move (h : Y ∈ disc cost X) : fit Y = fit X := by
  have k := pass (X := Y) (Y := X) (High.sub_symm h)
  classical
  apply if_congr _ rfl rfl
  exact ⟨k.upper (by depths []), (pass h).upper (by depths [])⟩

theorem wide_zone : Wide zone := fun _ x _ h => (pass h).inside x
theorem wide_window : Wide window :=
  fun _ x _ h => window_wide _ x (h.mono (by fare))
theorem wide_wing : Wide wing := fun _ x _ h => (pass h).wing x
theorem wide_bay : Wide bay := fun _ x _ h => (pass h).bay x

theorem Scan.moves [FrontTheory] (h : Scan z) (x : z.1 ∈ zone)
    {y} (hy : y ∈ sphere ∩ disc cost z) : Scan y :=
  h.move (zone_exact x) (by fare) hy

end

/-! ## Locality and motion -/

def Rest (U : Region) (P : Plate K) : Prop :=
  ∀ z ∈ band, z.1 ∈ U → P.S z = 0

theorem Stored.moor (h : Stored P) (w : Wide U) (sub : U ⊆ zone) :
    Moor cost wage P U :=
  ⟨w, h.valid, gap, fun _ hz hx => h.small hz (sub hx)⟩

section
variable [Theory]

theorem Stored.still (h : Stored P) (r : Rest U P) (w : Wide U)
    (hz : z ∈ band) (x : z.1 ∈ U) :
    P.target z = P.H z := by
  refine (h.valid.read.still (band_subset_slit hz)
    (Filter.mem_of_superset (disc_mem_nhdsZ cost) ?_)).2
  exact fun y hy => r y (disc_subset_band hz cost_pos.le hy) (w.over x hy)

variable [ArcTheory]

theorem Fixed.keep (a : Fixed U P Q) (p : Stored P) (q : Stored Q)
    (w : Wide U) (sub : U ⊆ zone)
    (hz : z ∈ band) (x : z.1 ∈ U) :
    P.target z = Q.target z :=
  (p.moor w sub).keep q.valid (fun y hy => a y (band_subset_slit hy)) hz x

theorem Fixed.off (a : Fixed Uᶜ P Q) (p : Stored P) (q : Stored Q)
    (w : Wide U) (sub : U ⊆ zone)
    (hz : z ∈ band) (x : z.1 ∉ U) :
    P.target z = Q.target z :=
  (p.moor w sub).off q.valid (fun y hy => a y (band_subset_slit hy)) hz x

theorem Stored.dst_out (p : Stored P) (w : Wide U) (sub : U ⊆ zone)
    (hz : z ∈ band) (x : z.1 ∉ U) :
    (dst P.S z).1 ∉ U := by
  intro j
  have e := ((p.moor w sub).ofDst_iff (p.valid.read.dst_map.band_mem hz)).mpr j
  rw [p.valid.read.ofDst_dst (band_subset_slit hz)] at e
  exact x e

end

/-! ## Playback

Properties of a peeling homotopy step read backwards. The generator
used here includes any cutoffs.
-/

/-- Sufficient payment for the generator. -/
abbrev generous := today.f * today.page.v 231.5

structure Record (G : Family K) : Prop where
  stream : Stream cost generous G
  equiv (s) : Price 0 s → ∀ a, late a → Like (a 0) (a 1) (G s) (G s)

def Local (G : Family K) (U : Region) : Prop :=
  ∀ s, Price 0 s → ∀ z ∈ band, z.1 ∉ U → G s z = 0

namespace Record

variable [CarryTheory] {G : Family K} {s : K} (h : Record G) (p : Stored P)
include h p

theorem carried : Carried cost generous P G 1 :=
  Plate.carried cost_pos (by fare) p.valid h.stream Price.one

theorem stores (hs : Price 0 s) : Stored (P.carry G 1 s) where
  valid := (h.carried p).valid hs
  small {z} hz x := by
    have d : Price wage ((P.carry G 1 s).S z - P.S z) :=
      ((h.carried p).change_S hs _ hz).mono (by fare)
    simpa only [sub_add_cancel] using d.add (p.small hz x)
  repeatable a ha :=
    ⟨carry_equiv cost_pos (by fare) Price.one hs p.valid p.valid h.stream h.stream
      (p.repeatable a ha).mix (fun t ht => h.equiv t ht a ha), (p.repeatable a ha).graph⟩
  axial := p.axial

variable [Theory] [ArcTheory]

theorem fixed (l : Local G U) (w : Wide U) (sub : U ⊆ zone) (hs : Price 0 s) :
    Fixed Uᶜ (P.carry G 1 s) P := by
  have band_eq (z) (hz : z ∈ band) (x : z.1 ∉ U) :
      (P.carry G 1 s).S z = P.S z := by
    apply (h.carried p).kept hs (band_subset_slit hz)
    exact fun t ht => Filter.mem_of_superset (disc_mem_nhdsZ cost) fun y hy =>
      l t ht y (disc_subset_band (p.valid.read.dst_map.band_mem hz) cost_pos.le hy)
        (w.compl.over (p.dst_out w sub hz x) hy)
  intro z hz x
  refine ⟨?_, rfl⟩
  rw [← zoom_snapUnit hz,
    p.valid.mix.conic (snapUnit_mem_slit hz) (len_pos hz),
    (h.stores p hs).valid.mix.conic (snapUnit_mem_slit hz) (len_pos hz),
    band_eq _ (snapUnit_mem_band hz) x]

end Record

/-! ## Static graph -/

/-- A candidate component of a static edit. -/
structure Paper (f : Fn K) : Prop where
  regular : Regular cost f
  like (a) : late a → Like (a 0) (a 1) f f

def Shade (U : Region) (f : Fn K) : Prop :=
  ∀ z ∈ slit, z.1 ∈ U → AxialAt f z

def stain (c : KV 4 → K) (f g : Fn K) (z : Pt K) : K :=
  dye (c z.1) (f z) (g z)

section
variable {f g : Fn K} {c : KV 4 → K}

theorem Paper.zero : Paper 0 :=
  ⟨.zero cost_pos.le, fun _ _ _ _ => rfl⟩

theorem Stored.paper (p : Stored P) : Paper P.H :=
  ⟨p.valid.graph, fun a ha => (p.repeatable a ha).graph⟩

theorem Stored.shade (p : Stored P) : Shade zone P.H := fun _ => p.axial

theorem Tap.level (h : Tap cost c) : Level c := h.steady

theorem Tap.rot (h : Tap cost c) (θ z) :
    c (Plate.rot θ z).1 = c z.1 := by
  rw [← rigid_rot]
  exact h.level.rigid ..

theorem Paper.stain (p : Paper f) (q : Paper g) (h : Tap cost c) : Paper (stain c f g) :=
  ⟨(h.tint.blend p.regular.joint q.regular.joint).regular 0,
    fun a ha => h.level.blend (p.like a ha) (q.like a ha)⟩

theorem Tap.axis_stain (h : Tap cost c)
    (p : c z.1 ≠ 1 → AxialAt f z)
    (q : c z.1 ≠ 0 → AxialAt g z) : AxialAt (stain c f g) z := by
  intro θ
  rw [stain, h.rot, stain]
  by_cases e : c z.1 = 1
  · rw [q (e ▸ one_ne_zero) θ, e, dye_one, dye_one]
  rw [p e θ]
  by_cases a : c z.1 = 0
  · rw [a, dye_zero, dye_zero]
  rw [q a θ]

theorem Shade.stain (p : Shade U f) (q : Shade U g) (h : Tap cost c) :
    Shade U (stain c f g) :=
  fun z hz x => h.axis_stain (fun _ => p z hz x) (fun _ => q z hz x)

theorem Stored.change (p : Stored P) (q : Paper g) (ax : Shade zone g) :
    Stored ⟨P.S, g⟩ where
  valid := ⟨p.valid.mix, q.regular, p.valid.safe⟩
  repeatable a ha := ⟨(p.repeatable a ha).mix, q.like a ha⟩
  small := p.small
  axial hz x := ax _ hz x

theorem Paper.time (p : Paper f) : Time today.time.merged f := by
  let P : Plate K := ⟨f, f⟩
  exact (Recurrent.time (P := P) fun a ha => ⟨p.like a ha, p.like a ha⟩).2

theorem Paper.price_avg [IntegrationTheory] [GenericAPI.BoundTheory] {q : ℝ}
    (p : Paper f) (hz : z ∈ band)
    (h : ∀ θ, Price q (f (rot θ z) - f z)) :
    Price q (Archive.avg f z - f z) := by
  have a : Price (0 + q)
      (integralZ unitZ fun t => f (rot (t*(2*K.pi)) z) - f z) := by
    refine price_integralZ_finite (by rw [unitZ_mass]; exact Price.one)
      (.sub ?_ (.const _)) (fun _ _ => h _)
    apply p.regular.lifts.comp _ (fun _ _ => rot_mem_band _ hz)
    exact ⟨fun t => Archive.rotR (t*(2*Real.pi)) (rep z),
      fun _ _ _ r => Archive.rot_read (r.mul ((Reads.ofNat 2).mul .pi_const)) (.rep z)⟩
  rwa [integralZ_sub, integralZ_const, unitZ_mass, one_smul, zero_add] at a

variable [IntegrationTheory]

theorem Paper.shade_avg (p : Paper f) : Shade zone (Archive.avg f) :=
  fun _ hz _ => Archive.avg_axial p.regular hz

theorem Paper.avg [GenericAPI.FubiniTheory] [GenericAPI.BoundTheory] (p : Paper f) :
    Paper (Archive.avg f) where
  regular := Archive.avg_regular p.regular
  like a ha z hz := by
    unfold rigid
    rw [Function.comp_apply, Archive.avg_time p.time _ ha.round.2 _ (rot_mem_slit _ hz)]
    exact Archive.avg_axial p.regular hz _

end

/-! ## Switches -/

/-- Angular cutoff specification. -/
structure Visor (j : K) (f : KV 4 → K) : Prop extends Tap breeze f where
  one {X : KV 4} : X ∈ zone → ap (j+1) X → f X = 1
  aperture {X : KV 4} : f X ≠ 0 → ap j X

def visor (j : K) : KV 4 → K :=
  Classical.epsilon (Visor j)

def Shutters : Prop :=
  ∀ j, 0 ≤ j → Visor j (visor j)

theorem shutters (h : ∀ j, 0 ≤ j → ∃ f, Visor j f) : Shutters :=
  fun _ l => Classical.epsilon_spec (h _ l)

/-- Switch for the peel generator. -/
def clip := tap (2e-16 * dial.Ldiam) (4e-16 * dial.Ldiam)

/-- Switch for the static edit. -/
def vignette :=
  clip * (1 - tap (2.25e-6 * dial.W) (2.75e-6 * dial.W)) * visor 605

theorem clip_one (h : Fuzzy (0.6e-14 * dial.Ldiam) (level X)) : clip X = 1 :=
  tap_one (by depths []) (by depths [h])

theorem clip_low (h : clip X ≠ 0) : Fuzzy (1e-16 * dial.Ldiam) (level X) := by
  by_contra k
  exact h (tap_zero (by depths []) (by depths [k]))

theorem vignette_one (s : Shutters) (x : X ∈ court)
    (l : Fuzzy (level X) (2e-6 * dial.W)) (a : ap 610 X) :
    vignette X = 1 := by
  simp only [vignette, Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
  rw [clip_one x.1.1, tap_zero, (s 605 (by norm_num)).one (court_zone x)
    (admits a (by norm_num))]
  · simp
  all_goals depths [l]

theorem vignette_bay (h : vignette X ≠ 0) : X ∈ bay := by
  simp only [vignette, Pi.mul_apply, Pi.sub_apply, Pi.one_apply] at h
  have l := clip_low (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  have r : Fuzzy (level X) (3e-6 * dial.W) := by
    by_contra k
    apply h
    rw [tap_one, sub_self, mul_zero, zero_mul] <;> depths [k]
  depths [l, r]

theorem vignette_wing (s : Shutters) (h : vignette X ≠ 0) : X ∈ wing := by
  have x := vignette_bay h
  exact ⟨x.1, by depths [x.2], (s _ (by norm_num)).aperture (right_ne_zero_of_mul h)⟩

section
variable [Warden.Entry] [Warden.RepairTheory]

theorem clip_tap : Tap cost clip :=
  (tapL (by depths [])).mono cost_to_draft

theorem vignette_tap (s : Shutters) : Tap cost vignette :=
  (clip_tap.mul ((tapW (by depths [])).compl.mono (by fare))).mul
    ((s _ (by norm_num)).toTap.mono (by fare))

end

/-! ## The last static edit -/

/-- Where we want matching with the prior plate target. -/
def Match (X : KV 4) : Prop :=
  Fuzzy (2e-6 * dial.W) (level X) ∨ ¬ ap 610 X

theorem match_of_vignette (s : Shutters) (x : X ∈ court) (h : vignette X ≠ 1) : Match X := by
  by_cases a : ap 610 X
  · left; by_contra l; exact h (vignette_one s x (by depths [l]) a)
  · exact Or.inr a

/-- Pin the new graph `g` in place (after averaging). -/
def pin (P : Plate K) (g : Fn K) : Plate K :=
  ⟨P.S, stain vignette P.H (Archive.avg g)⟩

/-- What suffices of the proposed endpoint energy. -/
structure Tie (P : Plate K) (g : Fn K) : Prop where
  stored : Stored P
  rest : Rest bay P
  paper : Paper g
  close {z : Pt K} : z.1 ∈ court → Scan z → Match z.1 →
    Price (fit z.1) (P.target z - g z)
  turn {z : Pt K} : z.1 ∈ court → Scan z → z.1 ∈ bay →
    ∀ θ, Price (fit z.1) (g (rot θ z) - g z)

variable {g : Fn K}

theorem pin_fixed (off : ∀ X ∈ U, vignette X = 0) : Fixed U (pin P g) P := by
  intro z _ x
  exact ⟨rfl, by change dye _ _ _ = _; rw [off z.1 x, dye_zero]⟩

theorem pin_wing (s : Shutters) : Fixed wingᶜ (pin P g) P :=
  pin_fixed fun _ h => of_not_not (fun e => h (vignette_wing s e))

namespace Tie

variable [IntegrationTheory] [GenericAPI.FubiniTheory] [GenericAPI.BoundTheory]
  [Warden.Entry] [Warden.RepairTheory] (t : Tie P g) (s : Shutters)
include t s

theorem stores : Stored (pin P g) :=
  t.stored.change (t.stored.paper.stain t.paper.avg (vignette_tap s))
    (t.stored.shade.stain t.paper.shade_avg (vignette_tap s))

variable [Theory] [ArcTheory]

theorem target_pin (h : z ∈ band) :
    (pin P g).target z = dye (vignette z.1) (P.target z) (Archive.avg g z) := by
  by_cases x : z.1 ∈ bay
  · rw [(t.stores s).still t.rest wide_bay h x, t.stored.still t.rest wide_bay h x]; rfl
  have l : ∀ X ∈ bayᶜ, vignette X = 0 :=
    fun _ k => of_not_not (fun e => k (vignette_bay e))
  rw [l _ x, dye_zero]
  exact (pin_fixed l).off (t.stores s) t.stored wide_bay zone_bay h x

theorem price (x : z.1 ∈ court) (h : Scan z) :
    Price (fit z.1) ((pin P g).target z - g z) := by
  rw [t.target_pin s h.band]
  by_cases a : vignette z.1 = 0
  · rw [a, dye_zero]
    exact t.close x h (match_of_vignette s x (a ▸ zero_ne_one))
  have q := t.paper.price_avg h.band (t.turn x h (vignette_bay a))
  by_cases b : vignette z.1 = 1
  · rw [b, dye_one]
    exact q
  exact dye_near ((vignette_tap s).price _) (t.close x h (match_of_vignette s x b)) q

end Tie

/-! ## Calibration at a pitch sample -/

open T.Glide
open scoped Matrix

abbrev ann := layout.ann
abbrev pocket := ann.pocketBand
abbrev view := ann.pocketChart
abbrev basis (u) := Geo.mer ann u false

variable {u v : KV 4}

def moveZ (θ : K) := θ * 3 / ann.pocketUnit

def around (t θ : K) :=
  slide (t / (ann.red * ann.pocketUnit)) (moveZ θ)

theorem around_zero (θ : K) : around 0 θ u = slide 0 (moveZ θ) u := by
  rw [around, zero_div]

theorem around_pocket (hu : u ∈ pocket) (t θ : K) :
    around t θ u ∈ pocket := by
  change ann.Wide (ann.atDepth (_ + 0))
  rwa [add_zero]

section
variable [Warden.Entry]

theorem level_view (hu : u ∈ pocket) : level (view u) = u 2 :=
  Door.level_chart regular hu

theorem moveZ_eq (θ : K) : moveZ θ * ann.pocketUnit / 3 = θ := by
  rw [moveZ, div_mul_cancel₀ _ regular.pocketUnit_pos.ne',
    mul_div_cancel_right₀ _ (by norm_num)]

theorem view_around (hu : u ∈ pocket) (t θ : K) :
    view (around t θ u) = turn t θ (view u) := by
  have e : ann.pocket (around t θ u) = slide t θ (ann.pocket u) := by
    ext i
    fin_cases i
    · change (_ + t/_) * _ * _ = _ * _ * _ + t
      rw [add_mul, add_mul, mul_assoc (t / _), mul_comm ann.pocketUnit ann.red,
        div_mul_cancel₀ _ (mul_ne_zero regular.red_pos.ne' regular.pocketUnit_pos.ne')]
    · change (_ + moveZ θ) * _ / 3 = _ * _ / 3 + θ
      rw [add_mul, add_div, moveZ_eq]
    · change ann.atDepth (_ + 0) = ann.atDepth (u 2) + 0
      rw [add_zero, add_zero]
    · change (u 3 + 0) / ann.a = u 3 / ann.a + 0
      rw [add_zero, add_zero]
  change ann.chart (ann.pocket _) = _
  rw [e, regular.chart_slide (show ann.pocket u ∈ ann.band from hu), turn, Rotate.Iso.pos_az_eq]
  rfl

variable [Geo.StaffTheory]

theorem staff (hu : u ∈ pocket) : Geo.Mer.Staff ann u false :=
  (Geo.StaffTheory.line regular).staff hu false

theorem basis_around (hu : u ∈ pocket) (t θ : K) :
    basis (around t θ u) = (Rotate.Iso.az t θ).m * basis u := by
  rw [basis, around, (staff hu).slide, moveZ_eq, Rotate.Iso.m_az, Rotate.Iso.azMat_eq_rotM]

theorem basis_turn (hu : u ∈ pocket) (hv : v ∈ pocket) {t θ}
    (e : turn t θ (view u) = view v) :
    (Rotate.Iso.az t θ).mᵀ * basis v = basis u := by
  have b : basis v = basis (around t θ u) :=
    (staff hv).deck (around_pocket hu t θ) ((view_around hu t θ).trans e).symm
  rw [b, basis_around hu, ← Matrix.mul_assoc, Rotate.Iso.orth, Matrix.one_mul]

end

theorem basis_pair [Warden.Entry] [Geo.StaffTheory] (hu : u ∈ pocket)
    (z : Pt K) (θ τ : K) :
    (basis (around 0 θ u))ᵀ *ᵥ ktx τ (rot θ z).2 = (basis u)ᵀ *ᵥ ktx τ z.2 := by
  have e : ktx τ (rigid 0 θ z).2 = (Rotate.Iso.az 0 θ).m *ᵥ ktx τ z.2 :=
    congrArg Prod.snd (Peel.hang_rigid 0 θ z τ)
  rw [← rigid_rot, e, basis_around hu, Matrix.transpose_mul, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, Rotate.Iso.orth, Matrix.mul_one]

theorem Scan.phi [FrontTheory] [T.Fill.Entry] [Warden.Entry]
    (h : Scan z) (x : z.1 ∈ zone) :
    0.00001 ≤ |Hall.pPhi z.1 z.2| ∧ Low 0 (Hall.pPhi z.1 z.2) :=
  (cone_test margin (zone_reef x) h.cone
    (add_le_add le_rfl (div_le_div_of_nonneg_right (by norm_num) margin.X_pos.le))
    h.unit).2

variable [Cast] [Hand] [NomNext] [TrayBed] [Warden.Next]
abbrev base := ground 0

theorem base_healthy (X) : Healthy (base X) := ground_paid.healthy 0 X

theorem base_width {w} (l : today.x * c 98 ≤ w) : UniformZ w base where
  lifts := ground_paid.width.lifts.comp ((LiftsOn.const 0).pair .id) (Set.mapsTo_univ ..)
  hol X := (ground_paid.width.hol (0,X)).comp ((Hol.const 0).pair .id) (fun _ h => by
    rw [disc_prod]; exact ⟨mem_disc_self, disc_anti l h⟩)

theorem base_cart (x : X ∈ zone) : base X = ann.gCart X := ground_cart _ x

theorem cart_healthy (x : X ∈ zone) : Healthy (ann.gCart X) :=
  base_cart x ▸ base_healthy X

theorem nominal_rot [Warden.Entry] (x : z.1 ∈ zone) (θ : K) :
    N base (rot θ z) = N base z := by
  rw [← rigid_rot]
  exact Peel.N_rigid (ground_rot _ _ _ x)

section
variable [Warden.Entry] [Geo.StaffTheory]

theorem setting (hu : u ∈ pocket) (x : view u ∈ zone) : E.Ark.Setting ann u :=
  ⟨staff hu, (cart_healthy x).price⟩

variable [Warden.LowTheory] [Foyer.FrameTheory] [ShellTheory] [T.Fill.Entry] [FrontTheory]

theorem Lens.calibrate {w r H} (f : Lens w r base H)
    (hu : u ∈ pocket) (eq : view u = z.1) (x : z.1 ∈ zone) (h : Scan z) :
    crossing ann u (Prize.read base H z) z.2 < 0 ∧
    ExactPrice 0 (crossing ann u (Prize.read base H z) z.2) := by
  have p : Low 0 (Hall.pPhi (view u) z.2) := by rw [eq]; exact (h.phi x).2
  have d : High 0 (-Prize.read base H z + OpticK.root (ann.gCart (view u)) z.2) := by
    rw [eq, ← base_cart x, neg_add_eq_sub]
    exact (f.high_read h.band).sub_symm
  have k := (mer_neg regular hu (cart_healthy (show view u ∈ zone from eq ▸ x)) h.band p d false).2
  rw [crossing, Matrix.mulVec_transpose]
  exact ⟨k.2, k.1⟩

end

/-! ## Input from the splicing construction -/

/-- Standard width and price for final aperture Hamiltonians. -/
abbrev tight := today.f * c 71
abbrev grant := Prism.pay today.year

def jet (H : FullFn K) (u : KV 4) :=
  E.Ark.note today ann u (atPoint H (view u))

/-- A tuned splice: the requested plate has already been made to fit
the target density at high price. -/
structure Wicket where
  bat : Bat plans
  P : Plate K
  A : FullFn K

structure Wicket.Clear (w : Wicket) : Prop where
  stored : Stored w.P
  rest : Rest bay w.P
  lens : Lens tight grant base w.A
  tilt {u : KV 4} : u ∈ pocket → view u ∈ court →
    E.Ark.Tilt today ann u (atPoint w.A (view u))
  jet {u : KV 4} : u ∈ pocket → view u ∈ court → w.bat.j 0 u = jet w.A u
  target {z : Pt K} : z.1 ∈ court → Scan z →
    Price (9.5 * aheadDay.year.P 2) (w.P.target z - Prize.read base w.A z)

/-- Packaged with the solved peel: now the energy comparison will
be available at both ends. -/
structure Etude where
  w : Wicket
  k : BedFn K
  L : FullFn K
  candle : Candle

namespace Etude
variable (s : Etude)

abbrev play : Play := ⟨plans, aheadDay, s.w.bat, s.k, s.L, s.candle⟩

structure Ready : Prop extends s.w.Clear where
  good : s.play.Good
  near (X : KV 4) : Price grant (s.k X - base X)
  push (a) : late a → Peel.Pushes (a 0) (a 1) s.k s.k

abbrev E := s.play.energy 1
abbrev draftPlate := pin s.w.P s.E
abbrev G := cut clip s.play.gen
abbrev carry (t : K) := s.draftPlate.carry s.G 1 t

def stop := s.carry 0
def phase : Family K := fun t => (s.carry t).S

structure Complete : Prop where
  stored : Stored s.stop
  fixed : Fixed wingᶜ s.stop s.w.P
  wax : Candle.Wax plans s.k s.candle s.stop s.phase
  aim {z : Pt K} : z.1 ∈ court → Scan z →
    Price (fit z.1) (s.stop.target z - Prize.read s.k s.L z)

namespace Ready
variable {s} (h : s.Ready)
include h

omit [TrayBed] [Warden.Next] in
theorem repeats {a} (ha : late a) : s.play.Repeats a :=
  ⟨ha, h.push a ha⟩

theorem lens_P : Lens tight grant base s.candle.P := by
  apply (h.good.lens_P.mono (by fare) (by fare) (by fare)).replace
  · exact base_healthy
  · exact base_width (by fare)
  · exact h.near

variable [Warden.LowTheory] [Foyer.FrameTheory] [ShellTheory]

theorem price_E (x : z.1 ∈ court) (hz : z ∈ band) :
    Price (fit z.1) (s.E z - Prize.read base s.candle.P z) := by
  rw [← h.good.lens_P.eq_read h.lens_P hz ((h.near z.1).high (by fare))]
  exact (h.good.end_price hz x).mono ((fit_le _).trans (by fare))

omit [TrayBed] [Warden.Next] in
theorem paper : Paper s.E where
  regular := ((h.good.lens Price.one).joint.regular 0).mono (by fare)
  like _ ha := h.good.like_energy (h.repeats ha) Price.one

section
variable [FrontTheory] [T.Fill.Entry] [Warden.Entry] [Geo.StaffTheory]
  [ArcTheory] [E.Ark.RootTheorem]

theorem close (x : z.1 ∈ court) (hz : Scan z) (m : Match z.1) :
    Price (fit z.1) (s.w.P.target z - s.E z) := by
  rcases z with ⟨X, ξ⟩
  obtain ⟨u, hu, rfl⟩ := Door.exists_pocket regular (zone_tube (court_zone x))
  refine ((h.target x hz).mono (fit_le _)).sub_trans
    (((h.price_E x hz.band).sub_trans ?_).sub_symm)
  have a := setting hu (court_zone x)
  refine (h.lens_P.compare_note h.lens hz.band hz.band rfl a a
    (h.good.tilt hu x) (h.tilt hu x) (fun _ => rfl)
    (h.lens_P.calibrate hu rfl (court_zone x) hz)
    (fee_ok (view u)) ?_).mono (fit_ok _)
  change Price _ (_ - jet s.w.A u)
  rw [← h.jet hu x]
  apply h.good.match_jet hu x
  change (Fuzzy (2e-6 * dial.W) (u 2) ∨ ¬ ap 610 (view u))
  rw [← level_view hu]; exact m

theorem axial (x : z.1 ∈ court) (hz : Scan z) (b : z.1 ∈ bay) (θ : K) :
    Price (fit z.1) (s.E (rot θ z) - s.E z) := by
  have r : (rot θ z).1 = turn 0 θ z.1 := (turn_zero_eq θ).symm
  have x' : (rot θ z).1 ∈ court := r.symm ▸ (through_turn _ _ _).court x
  have e : fit (rot θ z).1 = fit z.1 := by unfold fit; rw [r, level_turn]
  have p := h.price_E x' (rot_mem_band θ hz.band)
  rw [e] at p
  apply Price.sub_symm
  refine (h.price_E x hz.band).sub_trans (Price.sub_trans ?_ p.sub_symm)
  rcases z with ⟨X, ξ⟩
  obtain ⟨u, hu, rfl⟩ := Door.exists_pocket regular (zone_tube (court_zone x))
  let z : Pt K := (view u, ξ)
  let v := around 0 θ u
  have r' : (rot θ z).1 = view v := r.trans (view_around hu 0 θ).symm
  have x'' : view v ∈ court := r' ▸ x'
  have hv := around_pocket hu 0 θ
  refine (h.lens_P.compare_note h.lens_P hz.band (rot_mem_band θ hz.band)
    (nominal_rot (court_zone x) θ).symm
    (setting hu (court_zone x)) (setting hv (court_zone x''))
    (h.good.tilt hu x) ?_ (fun τ => (basis_pair hu z θ τ).symm)
    (h.lens_P.calibrate hu rfl (court_zone x) hz)
    (fee_ok (view u)) ?_).mono (fit_ok _)
  · rw [r']
    exact h.good.tilt hv x''
  · rw [r']
    dsimp only [v]
    rw [around_zero]
    exact h.good.axis_jet hu x (by rw [← level_view hu]; exact b.2) (moveZ θ)

theorem tie : Tie s.w.P s.E :=
  ⟨h.stored, h.rest, h.paper, h.close, h.axial⟩

end

/-! ## Playing the needle -/

variable [PeelTheory]

omit [TrayBed] [Warden.Next] in
theorem local_G : Local s.G wing := by
  intro t ht z hz x
  change clip z.1 * s.play.gen t z = 0
  by_cases e : clip z.1 = 0
  · rw [e, zero_mul]
  have l := clip_low e
  rw [h.good.quiet_gen ht hz l ?_, mul_zero]
  by_cases a : ap 610 z.1
  · right
    by_contra b
    apply x
    exact ⟨by depths [l, b], by depths [b], admits a (by norm_num)⟩
  · exact Or.inl a

variable [Warden.Entry] [Warden.RepairTheory]

omit [TrayBed] [Warden.Next] in
theorem record : Record s.G where
  stream := clip_tap.tint.cut_stream (h.good.stream_gen.mono (by fare) le_rfl)
  equiv _ ht _ ha := clip_tap.level.mask (h.good.like_gen (h.repeats ha) ht)

variable [FrontTheory] [T.Fill.Entry] [Geo.StaffTheory]
  [ArcTheory] [E.Ark.RootTheorem]
  [IntegrationTheory] [GenericAPI.FubiniTheory] [GenericAPI.BoundTheory]
  [CarryTheory] [Theory] (a : Shutters)
include a

omit [Theory] in
theorem stored_stop : Stored s.stop :=
  h.record.stores (h.tie.stores a) Price.zero

theorem fixed : Fixed wingᶜ s.stop s.w.P :=
  (h.record.fixed (h.tie.stores a) h.local_G wide_wing wing_zone Price.zero).trans (pin_wing a)

theorem aim (x : z.1 ∈ court) (hz : Scan z) :
    Price (fit z.1) (s.stop.target z - Prize.read s.k s.L z) := by
  apply h.good.run_price clip_tap.tint (h.tie.stores a).valid
    ((fit_le _).trans (by fare)) hz.unit
  · intro y hy
    have g := hz.moves (court_zone x) hy
    have k := (pass_phase hy.2).court x
    exact ⟨g.band, k, (g.phi (court_zone k)).1,
      Filter.mem_of_superset (disc_mem_nhdsZ cost)
        (fun _ hr => clip_one ((pass_phase hr).court k).1.1)⟩
  · intro y hy
    rw [← fit_move hy.2.fst]
    exact h.tie.price a ((pass_phase hy.2).court x) (hz.moves (court_zone x) hy)

omit [Theory] in
theorem wax : Candle.Wax plans s.k s.candle s.stop s.phase := by
  have bay' {z} (hz : z ∈ Candle.test plans) : z.1 ∈ bay := by depths [hz.2]
  have p := h.tie.stores a
  have r := h.record.carried p
  refine ⟨r.stream, ?_, ?_, ?_, rfl⟩
  · intro z hz
    exact (r.initial (band_subset_slit hz.1)).trans (h.rest z hz.1 (bay' hz))
  · intro z t hz ht
    exact (h.record.stores p ht).small hz.1 (zone_bay (bay' hz))
  · intro z t hz ht
    have d : dst (s.phase t) z ∈ disc cost z :=
      (((h.record.stores p ht).moor wide_bay zone_bay).dst hz.1 (bay' hz)).high (by fare)
    refine (r.ode ht (band_subset_slit hz.1)).trans ?_
    change clip (dst (s.phase t) z).1 * _ = _
    rw [clip_one ((pass_phase d).lower (by depths []) (by depths [hz.2])), one_mul]
    rfl

theorem complete : s.Complete :=
  ⟨h.stored_stop a, h.fixed a, h.wax a, h.aim a⟩

end Ready
end Etude

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Join
