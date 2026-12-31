module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AlgebraAndCalculusOfFatProfiles
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.KernelAndPeriodicPrimitive
public import OAI.Analysis.AsymptoticField.TwoSidedCutoffs
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.WideDefinition
import Mathlib.Topology.MetricSpace.Contracting
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PlayBand
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.Analysis.AsymptoticField.Representatives
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic

/-!
# Oscillatory primitive in the fat space

On profiles one IBP yields a contraction remainder. Neumann inversion
in the closed space of profiles gives an exact decomposition of the
sampled atom:
`fat = ∂q fat' + (fat and ordinary)`.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Fat

open Analysis.AsymptoticField Set Filter Topology HarmonicTransfer.Frame
open Compact TrigonometricField Circle
open scoped FastPack
attribute [-simp] norm_cpowN

variable [Scale]

variable {l : Line} {δ ε : ℚ} {F G : Field} {x : Pt}

/-! ## Circle convolution on fields -/

def conv (k : Kernel) (F : Field) : Field := build fatTile (op k F)

theorem field_on (F : Field) : On qSlab.dom F := ⟨qSlab.isOpen, F.reg⟩

theorem op_jet (k) (F : Field) (hx : x ∈ fatTile.dom) :
    JetBound fatTile.cap (op k F) x ‖F‖ :=
  (field_on F).jet k hx.1 (fun _ => F.jet ⟨hx.1, trivial⟩) _

theorem conv_apply (k F) (hx : x ∈ fatTile.dom) :
    conv k F x = op k F x :=
  build_apply ⟨((field_on F).on_op k).reg, _, fun _ => op_jet k F⟩ hx

theorem conv_sub (k F G) : conv k (F-G) = conv k F - conv k G := by
  ext x hx
  rw [conv_apply _ _ hx, TrigonometricField.sub_apply, conv_apply _ _ hx, conv_apply _ _ hx]
  exact (field_on F).op_sub (field_on G) k hx.1 _

theorem conv_near (k F) (hx : x ∈ fatTile.dom) :
    conv k F =ᶠ[𝓝 x] op k F := by
  filter_upwards [fatTile.isOpen.mem_nhds hx] with y hy using conv_apply k F hy

theorem conv_rate (k) {v} {r : Coord → ℝ} (hr : ∀ x, 0 < r x)
    (h : Rate v (r ∘ Prod.fst) F) : Rate v (r ∘ Prod.fst) (conv k F) := by
  obtain ⟨A, hA⟩ := h
  refine ⟨A, fun ⟨x, φ⟩ hx => ?_⟩
  obtain ⟨d, hd, e⟩ := exists_col_pos (inv_pos.mpr (hr x))
  have hj ψ : JetBound {d • v} F (x, ψ) A := by
    have hm : (x, ψ) ∈ fatTile.dom := ⟨hx.1, trivial⟩
    apply (rateAt_one_iff_cjet hm).mp
    simpa only [Function.comp_apply, e, inv_mul_cancel₀ (hr x).ne'] using (hA _ hm).smul_dir d
  have hp := (rateAt_one_iff_cjet hx).mpr
    (((field_on F).jet k hx.1 hj φ).congr (conv_near k F hx))
  simpa only [inv_smul_smul₀ hd.ne', norm_inv, e, inv_inv,
    mul_one, Function.comp_apply] using hp.smul_dir d⁻¹

theorem conv_cov (k) {x : Coord} (hx : x ∈ qSlab.dom) {c : 𝓒} {a : 𝓡}
    (h : ∀ φ, c * F (x, φ+a) = F (x, φ)) (φ) :
    c * conv k F (x, φ+a) = conv k F (x, φ) := by
  rw [conv_apply _ _ ⟨hx, trivial⟩, conv_apply _ _ ⟨hx, trivial⟩]
  exact (field_on F).op_cov k hx h φ

theorem Profile.kernel (h : Profile l δ F) (k) : Profile l δ (conv k F) where
  time := conv_rate k (fun _ => Width.wide.tRate_pos) h.time
  axial := conv_rate k (fun _ => one_pos) h.axial
  speed := conv_rate k (fun x => zSpan_pos (z x)) h.speed
  periodic x hx φ d hd := by
    rw [← one_mul (conv k F (x, φ+d))]
    exact conv_cov k hx (fun φ => (one_mul _).trans (h.periodic x hx φ d hd)) _
  cov x hx φ d hd := conv_cov k hx (fun φ => h.cov x hx φ d hd) _
  support x hx hn := by
    by_contra he
    have he' φ : F (x.1, φ) = 0 := not_not.mp (mt (h.support _ ⟨hx.1, trivial⟩) he)
    apply hn
    simp [conv_apply k F hx, op, he']

theorem wave_period : wave Circle.period = 1 := by simpa using wave_periodic 0

theorem Profile.per (h : Profile l δ F) {x : Coord} (hx : x ∈ qSlab.dom) :
    Function.Periodic (fun φ => F (x, φ)) Circle.period :=
  fun _ => h.periodic _ hx _ _ wave_period

theorem Profile.primitive (h : Profile l δ F) :
    dφ (conv saw F) = F - conv base F := by
  ext x hx
  rw [dφ, pd_germ hx (conv_near saw F hx), TrigonometricField.sub_apply, conv_apply _ _ hx]
  exact (field_on F).primitive hx.1 (h.per hx.1) _

/-! ## Denominator -/

private theorem tame_cinv : Tame (fun x => cinv B (z x)) := by
  have hp : 0 < B := by tfast
  refine .of_z _ (regular_cinv hp) (A := ‖B‖⁻¹) (fun a => ?_)
  rw [max_comm]
  exact (cjet_cinv hp a).mono (inv_anti₀ Zone.bp' (le_max_right ..))

/-- Inverse phase slope. -/
def tune (l : Line) (x : Coord) := (-l.ω)⁻¹ * (x.2*x.2) * cinv B (z x)

theorem tune_tame (l) : Tame (tune l) :=
  tame_mul (tame_mul (tame_const _) (tame_mul tame_q tame_q)) tame_cinv

theorem tune_cancel {x : Coord} (ht : Tube (activity l) x) :
    tune l x * (-l.ω * z x / x.2^2) = 1 := by
  have hw := norm_pos_iff.mp (one_pos.trans ht.active.one_lt)
  have hq := norm_pos_iff.mp (one_pos.trans_eq ht.active.norm_q.symm)
  have hz := ht.pos.ne'
  rw [tune, cinv_eq_of_lt (by tfast) ht.late.big]
  field_simp

theorem tune_norm {x : Coord} (ht : Tube (activity l) x) :
    ‖tune l x‖ ≤ ‖kd‖⁻¹ / zSpan (z x) := by
  rw [tune, cinv_eq_of_lt (by tfast) ht.late.big, ht.late.span]
  trop [ht.active.norm_ge, ht.active.norm_q]

/-- Periodic primitive times inverse slope. -/
def advance (l : Line) (F : Field) := conv saw F * fst (glaze (tune l))

theorem advance_sub (l F G) : advance l (F-G) = advance l F - advance l G := by
  rw [advance, advance, advance, conv_sub, sub_mul]

theorem Profile.adv (h : Profile l δ F) : Profile l δ (advance l F) :=
  (h.kernel saw).times (tune_tame l)

theorem advance_bound (h : Profile l δ F) (hx : x ∈ fatTile.dom) :
    ‖advance l F x‖ ≤ ‖kd‖⁻¹ * ‖F‖ / zSpan (z x.1) := by
  obtain he|he := eq_or_ne (advance l F x) 0
  · rw [he, norm_zero]; exact div_nonneg (by positivity) (zSpan_pos _).le
  rw [advance, mul_apply, conv_apply _ _ hx, fst_apply _ hx, (tune_tame _).eqn hx.1]
  trop [(op_jet saw F hx).norm, tune_norm (h.adv.support _ hx he), zSpan_pos (z x.1)]

theorem advance_gain (h : Profile l δ F) :
    ‖dq (advance l F)‖ ≤ ‖kd‖⁻¹ * ‖F‖ := by
  refine norm_le (fun x hx => ?_)
  have hu : RateAt eqSpeed (zSpan (z x.1)) (advance l F) x (‖kd‖⁻¹ * ‖F‖ / zSpan (z x.1)) :=
    h.adv.speed.promote okSpeed hx fun t _ hy => by
      simpa [eqSpeed, z_prod] using advance_bound h hy
  simpa only [div_mul_cancel₀ _ (zSpan_pos _).ne'] using hu.pd.val

theorem advance_phi (h : Profile l δ F) :
    dφ (advance l F) = (F - conv base F) * fst (glaze (tune l)) := by
  rw [dφ, advance, pd_mul, pd_fst_eq_zero _
    (show eφ.1 = 0 from rfl), mul_zero, add_zero, ← h.primitive]

/-! ## Fixed point -/

theorem closed_profile (l : Line) (δ) : IsClosed {F | Profile l δ F} := by
  refine isClosed_of_closure_subset fun F h => ?_
  have get {P : Field → Prop} (hc : IsClosed {G | P G}) (hp : ∀ G, Profile l δ G → P G) :
      P F :=
    closure_minimal (fun _ => hp _) hc h
  refine ⟨⟨?_, get (isClosed_rate (Panel.rate_tRate .wide)) (fun _ h => h.time),
    get (isClosed_rate (Panel.rate_z one_pos)) (fun _ h => h.axial),
    get (isClosed_rate okSpeed) (fun _ h => h.speed)⟩, ?_, ?_⟩
  · intro x hx hn
    by_contra he
    exact hn (get (isClosed_eq (continuous_apply x) continuous_const)
      (fun _ h => not_not.mp (mt (h.support x hx) he)))
  · intro x hx φ d hd
    exact get (isClosed_eq (continuous_apply _) (continuous_apply _))
      (fun _ h => h.periodic x hx φ d hd)
  · intro x hx φ d hd
    exact get (isClosed_eq (continuous_const.mul (continuous_apply _)) (continuous_apply _))
      (fun _ h => h.cov x hx φ d hd)

theorem Profile.solve (h : Profile l δ F) :
    ∃ G, Profile l δ G ∧ F = dq (advance l G) + G := by
  let f G := F - dq (advance l G)
  let s := {G | Profile l δ G}
  have hm : MapsTo f s s := fun G (hG : Profile l δ G) => h.sub (hG.adv.pd _)
  let k : NNReal := ⟨‖kd‖⁻¹, by positivity⟩
  have hc : ContractingWith k (MapsTo.restrict f s s hm) := by
    refine ⟨show ‖kd‖⁻¹ < 1 from by tfast, LipschitzWith.of_dist_le_mul ?_⟩
    rintro ⟨G, hG⟩ ⟨H, hH⟩
    change dist (F-_) (F-_) ≤ _ * dist G H
    rw [dist_sub_left, dist_eq_norm, dist_eq_norm, ← map_sub, ← advance_sub]
    exact advance_gain (Profile.sub hG hH)
  obtain ⟨G, hG, e, _⟩ := hc.exists_fixedPoint'
    (closed_profile l δ).isComplete hm h (edist_ne_top _ _)
  exact ⟨G, hG, sub_eq_iff_eq_add'.mp e⟩

theorem profile_identity (hh : Profile l δ G) (hx : x ∈ fatTile.dom) :
    dφ (advance l G) x * ((-l.ω * z x.1 / x.1.2^2 : 𝓡) : 𝓒) = (G - conv base G) x := by
  rw [advance_phi hh, mul_apply, fst_apply _ hx, (tune_tame _).eqn hx.1,
    mul_assoc, ← map_mul]
  obtain he|he := eq_or_ne ((G - conv base G) x) 0
  · rw [he, zero_mul]
  · rw [tune_cancel ((hh.sub (hh.kernel base)).support _ hx he), map_one, mul_one]

def Flat (F : Field) := ∀ p ∈ qSlab.dom, ∀ φ ψ, F (p, φ) = F (p, ψ)

theorem mean_flat (h : Profile l δ F) : Flat (conv base F) := by
  intro p hp φ ψ
  rw [conv_apply _ _ ⟨hp, trivial⟩, conv_apply _ _ ⟨hp, trivial⟩,
    (field_on F).op_base hp (h.per hp), (field_on F).op_base hp (h.per hp)]

theorem split (h : Profile l δ F) {f} (hf : Emits l δ ε F f) :
    ∃ g K, Fat g ∧ Profile l δ K ∧ Flat K ∧
      f = TrigonometricField.pd (0, 1) g + sample l δ ε K := by
  obtain ⟨G, hh, e⟩ := h.solve
  refine ⟨_, _, hh.adv.fat ε, hh.kernel base, mean_flat hh, ?_⟩
  ext y hy
  rw [TrigonometricField.add_apply, (hh.adv.emit ε).speed hy,
    hf.eval hy, ((hh.kernel base).emit ε).eval hy,
      eval, eval, ← mul_add, e, TrigonometricField.add_apply]
  have he := profile_identity hh (arg_mem l hy)
  change dφ _ _ * ((-l.ω * z y / y.2^2 : 𝓡) : 𝓒) = _ at he
  rw [he, TrigonometricField.sub_apply, add_assoc, sub_add_cancel]

/-! ## The average is ordinary -/

theorem Flat.integer (hs : Flat F) (h : Profile l δ F) (hx : x ∈ fatTile.dom)
    (he : F x ≠ 0) : (δ : 𝓡) = (⌊δ⌋ : 𝓡) := by
  have hw : wave (δ * Circle.period) = 1 := by
    apply mul_right_cancel₀ he
    convert h.cov x.1 hx.1 x.2 Circle.period wave_period using 1
    · exact congrArg (_ * ·) (hs _ hx.1 _ _)
    · rw [one_mul]
  rw [mul_comm, wave_two_pi_mul_eq_one] at hw
  refine le_antisymm ((cInt_lt_succ_iff hw (intCast_mem _ _)).mp ?_) ?_
  · exact_mod_cast Int.lt_floor_add_one δ
  · exact_mod_cast Int.floor_le δ

theorem slice_symbol (h : Profile l δ F) {i} (hi : Label.low i) :
    Symbol .wide i (slice 0 F) := by
  have hk := Width.κ_wide_low hi
  rw [← one_mul (slice 0 F), ← star_one (R := QFld), ← chirp_one hi.ω_eq]
  exact h.broad.symbol (fun _ _ => by simp [resonance, hk, hi.ω_eq])

theorem Flat.ordinary (hs : Flat F) (h : Profile l δ F) (ε) :
    Train.ordinary .wide (sample l δ ε F) := by
  let i := Label.shift ⌊δ⌋ ε
  refine ⟨_, CompactSym.single (slice_symbol h (show Label.low i from rfl)), ?_⟩
  change deckQ.play _ = _
  ext y hy
  have hx : (deckQ.base y, 0) ∈ fatTile.dom := ⟨deckQ.dom hy, trivial⟩
  rw [Deck.play_single, Deck.voice_apply _ _ _ hy, h.emit ε y hy,
    slice_apply F hx.2 hx.1, hs (deckQ.base y) hx.1 0 (l.phase ..)]
  obtain he|he := eq_or_ne (F (arg l y)) 0
  · unfold arg at he
    rw [he, mul_zero, mul_zero]
  · rw [hs.integer h (arg_mem l hy) he]; rfl

/-! ## Oscillatory primitives -/

variable {f : PhysQ}

theorem integrals (h : Fat f) :
    let g := TrigonometricField.pd (0, 1) f
    qBand.prim g = f ∧ qBand.upper g = -f ∧ qBand.total g = 0 := by
  dsimp only
  have lo := h.edge_zero (.inl rfl)
  have hi := h.edge_zero (.inr rfl)
  have aux {a b : PhysQ} (e : ∀ q ∈ qBand.dom, slice q a = slice q b) : a = b :=
    TrigonometricField.ext fun
      ⟨_, _⟩ hx => by rw [← slice_apply a hx.2 hx.1, e _ hx.2, slice_apply b hx.2 hx.1]
  refine ⟨aux ?_, aux ?_, ?_⟩
  · intro q hq
    rw [qBand.slice_prim _ hq, qBand.integ_vertical f qBand.lo_mem hq, lo, sub_zero]
  · intro q hq
    rw [qBand.slice_upper _ hq, qBand.integ_vertical f hq qBand.hi_mem, hi, zero_sub, map_neg]
  · rw [Band.total, qBand.integ_vertical f qBand.lo_mem qBand.hi_mem, hi, lo, sub_zero]

theorem integrate (hf : Fat f) :
    Train .wide (qBand.prim f) ∧ Train .wide (qBand.upper f) ∧
    ∃ g : Ypk, Packet.Macro .wide g ∧ g.playY = qBand.total f := by
  obtain ⟨l, δ, ε, F, h, he⟩ := hf
  obtain ⟨g, K, hg, hK, hs, rfl⟩ := split h he
  obtain ⟨p, hp, e⟩ := hs.ordinary hK ε
  obtain ⟨h1, h2, h3⟩ := integrals hg
  rw [← e, map_add, h1, ← Packet.playQ_loQ, map_add, h2, ← Packet.playQ_hiQ, map_add, h3, zero_add]
  exact ⟨Train.space.add_mem hg.train hp.loQ.train,
    Train.space.add_mem (Train.space.neg_mem hg.train) hp.hiQ.train,
    _, hp.intQ, Packet.playY_intQ p⟩

theorem prim (h : Fat f) : Train .wide (qBand.prim f) := (integrate h).1

theorem upper (h : Fat f) : Train .wide (qBand.upper f) := (integrate h).2.1

theorem total (h : Fat f) :
    ∃ g : Ypk, Packet.Macro .wide g ∧ g.playY = qBand.total f :=
  (integrate h).2.2

end HarmonicTransfer.Fat

end

end OAI.MathematicalPhysics.NavierStokes
