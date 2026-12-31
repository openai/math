module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Operator.Turn
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Operator.Energy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Operator.Podium
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIQuartic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# The full quartic and its symmetries

We have the recipe `formula_of_soft` for the ordered-pair extension,
from passing the exact angular kernel to the zoom field. We develop
it here into the properties needed for ADS qpack.

* `KernelTheory`. We get the two foldings from swap and mirror symmetries.
* `QuarticTheory`. The vector contraction formula is convenient for global
  properties of the resonant operator. Symmetries by compact rotations
  are particularly transparent using the metaplectic covariance of
  `Podium`.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Operator

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped ZoomCalc.ZMove
section

open ZoomCalc Mixer
open scoped ComplexConjugate

variable [Zoom]

/-! ## Project and double -/

variable {p m n : ℝ} {X R : Type} [Reps X R] {s : Set X}
variable {x y z w : WallOsc}

section
open scoped ZoomCalc.ZMove.Side
variable [IntegrationTheory] [GenericTheory]

theorem arc_tone {x : K → WallOsc} (hx : Arc x) (sx : ∀ t ∈ delta, SoftZ (x t)) :
    Arc (fun t => tone (x t)) := by
  intro z
  unfold tone
  refine arc_integralZ_finite (fun _ _ => (Arc.const _).mul (hx _)) ?_
  intro t ht
  zmove [(sx t ht).lifts, phase_eq_spC, free_spC.lifts] ; zside

theorem lift_tone {x : X → WallOsc} (hx : LiftPacket x s) :
    LiftPacket (fun t => tone (x t)) s := by
  apply LiftsOn.integralZ_finite
  zmove [hx, phase_eq_spC, free_spC.lifts] ; zside

theorem band_tone (hx : Band p x) : Band p (tone x) := by
  apply phaseBand_integralZ (x := fun t z => KC.phase (4*t) * x (KSpin.phase t z))
  · exact fun t _ => ((kOrth_phase t).band_comp hx).const_smul (KC.phase (4*t))
  · zmove [hx.lifts, phase_eq_spC, free_spC.lifts] ; zside
  · exact ⟨_, circleZ.compact_set, Set.Subset.rfl, fun _ _ _ h _ => h⟩

theorem soft_tone : SoftZ x → SoftZ (tone x)
  | ⟨_, h⟩ => (band_tone h).softZ

theorem price_tone (hx : SoftZ x) (px : Price m x) : Price m (tone x) := by
  intro z
  apply price_circleZ
  · zmove [hx.lifts, phase_eq_spC, free_spC.lifts]; zside
  · intro t _
    zprice [px.apply (KSpin.phase t z)]

variable [SchAPI] [BridgeTheory] [RenderIntegrationTheory]

theorem pos_tone (hx : SoftZ x) : Pos (tone x) := ⟨soft_tone hx, tone_chiral hx⟩

theorem tone_symm (hx : SoftZ x) (hy : SoftZ y) : kip2 (tone x) y = kip2 x (tone y) :=
  tone_symm_of_soft hx hy (soft_tone hx) (soft_tone hy)

end

/-- Embed the positive oscillator, first projecting to the positive charge space. -/
def inLeg (x : WallOsc) : Rad := double (tone x)

def halve (u : Rad) : WallOsc :=
  (K.sqrt 2)⁻¹ • ((fun z => u z 0) + fun z => u (KSpin.flip z) 1)

/-- Adjoint of the embedding. -/
def outLeg (u : Rad) : WallOsc :=
  tone (halve u)

variable {u v : Rad}

theorem band_halve (hu : Band p u) : Band p (halve u) :=
  ((hu.apply 0).add (kOrth_flip.band_comp (hu.apply 1))).const_smul (K.sqrt 2)⁻¹

theorem soft_halve : SoftZ u → SoftZ (halve u)
  | ⟨_, h⟩ => (band_halve h).softZ

theorem price_halve (hu : Price m u) : Price m (halve u) := by
  intro z
  simp only [halve, Pi.smul_apply, Pi.add_apply]
  zprice [(hu.apply z).apply 0, (hu.apply (KSpin.flip z)).apply 1]

section
variable [IntegrationTheory] [GenericTheory]

theorem arc_in {x : K → WallOsc} (hx : Arc x) (sx : ∀ t ∈ delta, SoftZ (x t)) :
    Arc (fun t => inLeg (x t)) := arc_double (arc_tone hx sx)

theorem lift_in {x : X → WallOsc} (hx : LiftPacket x s) :
    LiftPacket (fun t => inLeg (x t)) s := lifts_double (lift_tone hx)

theorem band_in (hx : Band p x) : Band p (inLeg x) := band_double (band_tone hx)

theorem soft_in (hx : SoftZ x) : SoftZ (inLeg x) := soft_double (soft_tone hx)

theorem price_in (hx : SoftZ x) (px : Price m x) : Price m (inLeg x) :=
  price_double (price_tone hx px)

theorem arc_out {u : K → Rad} (hu : Arc u) (su : ∀ t ∈ delta, SoftZ (u t)) :
    Arc (fun t => outLeg (u t)) :=
  arc_tone (x := fun t => halve (u t))
    (fun _ => (Arc.const _).smul ((hu _ 0).add (hu _ 1)))
    (fun t ht => soft_halve (su t ht))

theorem lift_out {u : X → Rad} (hu : LiftPacket u s) :
    LiftPacket (fun t => outLeg (u t)) s :=
  lift_tone (x := fun t => halve (u t))
    ((LiftsOn.const _).smul ((hu.apply 0).add
      ((hu.evalJoint (.fst .id) ((LiftsOn.id.snd).linear kOrth_flip.linear.mk')
        (fun _ => id)).apply 1)))

theorem band_out (hu : Band p u) : Band p (outLeg u) :=
  band_tone (band_halve hu)

theorem price_out (hu : SoftZ u) (pu : Price m u) : Price m (outLeg u) :=
  price_tone (soft_halve hu) (price_halve pu)

section
variable [SchAPI] [BridgeTheory] [RenderIntegrationTheory]

theorem pos_out (hu : SoftZ u) : Pos (outLeg u) :=
  pos_tone (soft_halve hu)

theorem legs_kip [LinChangeTheory] (hx : SoftZ x) (hu : SoftZ u) :
    kip2 x (outLeg u) = kip2 (inLeg x) u := by
  have h := kOrth_flip.kip2_comp (soft_tone hx)
    (kOrth_flip.soft_comp (hu.apply 1))
  rw [outLeg, ← tone_symm hx (soft_halve hu), halve, kip2_real_right, kip2_add_right,
     kip2_pi (inLeg x), Fin.sum_univ_two]
  simp only [Function.comp_def, KSpin.flip_flip] at h
  rw [← h, smul_add, ← kip2_real_left, ← kip2_real_left]
  rfl

end

end

/-! ## Symmetries and folding -/

theorem soft_pairS (hu : SoftZ u) (hv : SoftZ v) : SoftZ (pairS u v) := by
  rw [pairS_eq]
  exact ((soft_pair hu hv).add (soft_pair hv hu)).const_smul (2:KC)⁻¹

variable {a b : Twin}

section
variable [MixerTheory] {c : K}

theorem swap_legs (hu : SoftZ u) (hv : SoftZ v) (hb : SoftZ b) (hs : twSwap b = b) :
    koKip c (pair u v) b = koKip c (pair v u) b := by
  rw [← ko_laws.swap (soft_pair hu hv) hb, twSwap_pair, hs]

theorem sym_left (hu : SoftZ u) (hv : SoftZ v) (hb : SoftZ b) (hs : twSwap b = b) :
    koKip c (pairS u v) b = koKip c (pair u v) b := by
  rw [pairS_eq]
  have l := ko_laws.lin_left hb c
  have su := soft_pair hu hv
  have sv := soft_pair hv hu
  rw [l.smul (show SoftZ (_ + _) from su.add sv), l.add su sv, swap_legs hv hu hb hs]
  rw [smul_eq_mul]; ring

theorem sym_right (hu : SoftZ u) (hv : SoftZ v) (hb : SoftZ b) (hs : twSwap b = b) :
    koKip c b (pairS u v) = koKip c b (pair u v) := by
  rw [← ko_laws.hermitian (soft_pairS hu hv) hb,
    sym_left hu hv hb hs, ko_laws.hermitian (soft_pair hu hv) hb]

end

def root : KC := K.sqrt 2

theorem sq_root : root ^ 2 = 2 := by
  rw [root, ← KC.ofK_pow, K.sq_sqrt zero_le_two]; norm_num

theorem root_ne : root ≠ 0 := by
  intro e
  have := sq_root; rw [e] at this; norm_num at this

@[simp] theorem conj_root : conj root = root := by simp [root]

theorem root_cancel (u : Rad) : root • (K.sqrt 2)⁻¹ • u = u := by
  change algebraMap K KC _ • _ = _
  rw [IsScalarTower.algebraMap_smul, smul_inv_smul₀ (K.sqrt_pos.mpr (by norm_num)).ne']

theorem root_inst (q t : K) (v : Rad) :
    root • double (inst q t v) = pre q t v + mirror (pre q t v) := by
  rw [double_inst, root_cancel]

theorem mirror_bra : mirRight (pairS (double z) (double w)) = pairS (double z) (double w) := by
  simp only [pairS_eq, linear_mirRight.map_add, linear_mirRight.map_smul,
    mirRight_pair, mirror_double]

theorem twice_pairS (u v : Rad) : (2:KC) • pairS u v = pair u v + pair v u := by
  rw [pairS_eq, smul_inv_smul₀ (by norm_num)]

theorem expand_one (q t : K) (u v : Rad) :
    let f := pre q t u
    (2*root) • pairS (double (inst q t u)) v =
      pair f v + pair (mirror f) v + pair v f + pair v (mirror f) := by
  dsimp only
  rw [mul_comm, mul_smul, twice_pairS, smul_add, ← pair_smul_left,
    ← pair_smul_right root v, root_inst, pair_add_left, pair_add_right, ← add_assoc]

section
variable [InstallTheory] {t s' : K}

theorem expand_pre (q : K) (ht : 0 < t) (r : K) (hs : 0 < s')
    (hz : SoftZ z) (hw : SoftZ w) :
    prePair q t r s' (instAdj q t z) (instAdj r s' w) =
      (2:KC) • pair (double z) (double w) := by
  rw [prePair, double_eq_pre hz q ht, double_eq_pre hw r hs,
    ← sq_root, sq, mul_smul, ← pair_smul_right, ← pair_smul_left, root_cancel, root_cancel]

variable [MixerTheory] {c : K}

theorem fold_right (hu : SoftZ u) (q : K) (ht : 0 < t) (hv : SoftZ v)
    (hb : SoftZ b) (h : mirRight b = b) :
    koKip c (pair u (double (inst q t v))) b = root * koKip c (pair u (pre q t v)) b := by
  have l := ko_laws.lin_left hb c
  have s := soft_double ((install q ht).soft hv)
  have p := soft_pre hv q ht
  have e := ko_laws.reflect (soft_pair hu p) hb c
  rw [mirRight_pair, h] at e
  apply mul_left_cancel₀ root_ne
  rw [← mul_assoc, ← sq, sq_root, ← smul_eq_mul, ← l.smul (soft_pair hu s),
    ← pair_smul_right, root_inst, pair_add_right,
    l.add (soft_pair hu p) (soft_pair hu (soft_mirror p)), e, two_mul]

theorem fold_left (q : K) (ht : 0 < t) (hu : SoftZ u) (hv : SoftZ v)
    (hb : SoftZ b) (h : mirRight b = b) (hs : twSwap b = b) :
    koKip c (pair (double (inst q t u)) v) b = root * koKip c (pair (pre q t u) v) b := by
  rw [swap_legs (soft_double ((install q ht).soft hu)) hv hb hs,
    fold_right hv q ht hu hb h, swap_legs hv (soft_pre hu q ht) hb hs]

end

/-! ## The formula -/

theorem soft_chord [IntegrationTheory] [GenericTheory] (hx : SoftZ x) (hy : SoftZ y) :
    SoftZ (chord x y) := soft_pairS (soft_in hx) (soft_in hy)

section
variable [SecNorm] [OptNorm] [Tree.Quartet]

def key : K := K.real shift

theorem price_key : Price 0 key := .real _

variable [IntegrationTheory] [GenericTheory] [BridgeTheory] [SchAPI]
  [TransferTheory] [RenderIntegrationTheory] [MixerTheory]

theorem formula (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z) (hw : SoftZ w) :
    B x y z w = koKip key (chord x y) (chord z w) := by
  have ha := soft_chord hx hy
  apply formula_of_soft hx hy hz hw ha (soft_chord hz hw)
  intro θ φ τ ψ
  rw [rotation_laws.both]
  exact (rotation_laws.compressed _).soft ((rotation_laws.compressed _).soft ha _ _) _ _

theorem formula_pos (hx : Pos x) (hy : Pos y) (hz : Pos z) (hw : Pos w) :
    B x y z w = koKip key (pair (double x) (double y)) (pairS (double z) (double w)) := by
  rw [formula hx.1 hy.1 hz.1 hw.1, chord, chord,
    tone_fix hx.2, tone_fix hy.2, tone_fix hz.2, tone_fix hw.2]
  exact sym_left (soft_double hx.1) (soft_double hy.1)
    (soft_pairS (soft_double hz.1) (soft_double hw.1)) (twSwap_twSym _)

theorem kernel [InstallTheory] : Kernel key where
  price := price_key
  formula := formula_pos
  one q t ht q' t' ht' _ _ hu hu' _ _ hy hy' := by
    have pos := (install q' ht').pos hu'
    have sy := soft_double hy.1
    have sb := soft_pairS (soft_double pos.1) (soft_double hy'.1)
    have l := ko_laws.anti_right (soft_pair (soft_pre hu.1 q ht) sy) key
    dsimp only
    rw [formula_pos ((install q ht).pos hu) hy pos hy',
      fold_left q ht hu.1 sy sb mirror_bra (twSwap_twSym _),
      ← expand_one, l.smul sb, map_mul, map_ofNat, conj_root, smul_eq_mul, mul_assoc]
  two q t ht r d hd u v hu hv z w hz hw := by
    have sy := (install r hd).pos hv
    have sz := soft_double hz.1
    have sw := soft_double hw.1
    have sb := soft_pairS sz sw
    have sp := soft_pre hu.1 q ht
    have l := ko_laws.anti_right (soft_pair sp (soft_pre hv.1 r hd)) key
    dsimp only
    rw [formula_pos ((install q ht).pos hu) sy hz hw,
      fold_left q ht hu.1 (soft_double sy.1) sb mirror_bra (twSwap_twSym _),
      fold_right sp r hd hv.1 sb mirror_bra]
    have e := l.smul sb 2
    rw [twice_pairS, l.add (soft_pair sz sw) (soft_pair sw sz), map_ofNat, smul_eq_mul] at e
    rw [← mul_assoc root, ← sq, sq_root, ← e, mul_add,
      expand_pre q ht r hd hz.1 hw.1, expand_pre q ht r hd hw.1 hz.1,
      prePair, l.smul (soft_pair sz sw), l.smul (soft_pair sw sz), map_ofNat]
    rfl

end

/-! ## The vector contraction -/

section
variable [IntegrationTheory] [GenericTheory]

theorem band_chord (hx : Band p x) (hy : Band p y) :
    Band p (chord x y) := by
  rw [chord, pairS_eq]
  exact ((band_pair (band_in hx) (band_in hy)).add
    (band_pair (band_in hy) (band_in hx))).const_smul (2:KC)⁻¹

theorem price_chord (hx : SoftZ x) (hy : SoftZ y)
    (px : Price m x) (py : Price n y) : Price (m+n) (chord x y) := by
  rw [chord, pairS_eq, ← inLeg, ← inLeg]
  have X := price_in hx px
  have Y := price_in hy py
  -- Complex scalar on arrays
  intro z i j
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  zprice [(((price_pair X Y).apply z).apply i).apply j,
    (((price_pair Y X).apply z).apply i).apply j]

theorem arc_chord {x y : K → WallOsc} (hx : Arc x) (hy : Arc y)
    (sx : ∀ t ∈ delta, SoftZ (x t)) (sy : ∀ t ∈ delta, SoftZ (y t)) :
    Arc (fun t => chord (x t) (y t)) := by
  have u := arc_in hx sx
  have v := arc_in hy sy
  simp only [chord, pairS_eq]
  exact fun z => (Arc.const (2:KC)⁻¹).smul' (((arc_pair u v).apply z).add ((arc_pair v u).apply z))

theorem lift_chord {x y : X → WallOsc} (hx : LiftPacket x s) (hy : LiftPacket y s) :
    LiftPacket (fun t => chord (x t) (y t)) s := by
  have u := lift_in hx
  have v := lift_in hy
  simp only [chord, pairS_eq]
  exact (LiftsOn.const (2:KC)⁻¹).csmul ((lifts_pair u v).add (lifts_pair v u))

end

theorem chord_comm (x y : WallOsc) : chord x y = chord y x := pairS_comm ..

theorem price_contraction [IntegrationTheory] [KIPTheory] (ha : Band p a) (hu : Band p u)
    (pa : Price m a) (pu : Price n u) : Price (m+n-8*p) (contract a u) := by
  have e := ((ha.price_knorm2 pa).mul (hu.price_knorm2 pu)).of_le (knorm2_nonneg _)
    (knorm2_contract_le ha.softZ.integrableZ hu.softZ.integrableZ)
  apply ((band_contract ha hu.softZ).price_of_price_knorm2 e).mono
  have d : Nat.card (Cart.Index Duo) = Nat.card (Cart.Index Sp) + Nat.card (Cart.Index Sp) :=
    Nat.card_sum
  rw [d, card_index_pi_k, Nat.card_eq_fintype_card, Fintype.card_fin]; norm_num; linarith

variable [SecNorm] [OptNorm] [Tree.Quartet]

def vector (x y z : WallOsc) : WallOsc :=
  outLeg (contract (koTwin key (chord x y)) (inLeg z))

variable [IntegrationTheory] [GenericTheory] [BridgeTheory] [SchAPI]
  [TransferTheory] [RenderIntegrationTheory] [MixerTheory]
  [LinChangeTheory] [KIPTheory]

theorem vector_spec (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z) :
    Pos (vector x y z) ∧ ∀ w, SoftZ w → kip2 w (vector x y z) = B x y z w := by
  have c := soft_chord hx hy
  have u := soft_in hz
  obtain ⟨_, h⟩ := ko_laws.soft c key
  have f := (band_contract h u).softZ
  refine ⟨pos_out f, fun w hw => ?_⟩
  have v := soft_in hw
  rw [vector, legs_kip hw f, kip2_contract_eq h.lifts v.integrableZ u.integrableZ,
    ko_laws.kip c (soft_pair v u), formula hx hy hz hw, chord_comm z]
  exact (sym_right v u c (twSwap_twSym _)).symm

theorem spec (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z) :
    Pos (G3 x y z) ∧ ∀ w, SoftZ w → kip2 w (G3 x y z) = B x y z w :=
  Classical.epsilon_spec (show ∃ g, Pos g ∧ ∀ w, SoftZ w → kip2 w g = B x y z w from
    ⟨_, vector_spec hx hy hz⟩)

theorem vec_eq (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z) :
    G3 x y z = vector x y z :=
  let ⟨hx₁, e⟩ := spec hx hy hz
  let ⟨hx₂, f⟩ := vector_spec hx hy hz
  hx₁.1.kip2_ext hx₂.1 (fun _ hw => (e _ hw).trans (f _ hw).symm)

theorem soft (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z) :
    SoftZ (G3 x y z) := (spec hx hy hz).1.1

theorem kip_B (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z) (hw : SoftZ w) :
    kip2 w (G3 x y z) = B x y z w :=
  (spec hx hy hz).2 w hw

theorem band (hp : 0 ≤ p) (hx : Band p x) (hy : Band p y) (hz : Band p z) :
    Band p (G3 x y z) := by
  rw [vec_eq hx.softZ hy.softZ hz.softZ]
  exact band_out (band_contract (ko_laws.band hp (band_chord hx hy) key) (soft_in hz.softZ))

theorem price (hp : 0 ≤ p) (hx : Band p x) (hy : Band p y) (hz : Band p z)
    {q : ℝ} (px : Price m x) (py : Price n y) (pz : Price q z) :
    Price (m+n+q-100*p) (G3 x y z) := by
  have h := ko_laws.band hp (band_chord hx hy) key
  have u := band_in hz
  rw [vec_eq hx.softZ hy.softZ hz.softZ]
  exact (price_out (band_contract h u.softZ).softZ (price_contraction h u
    (ko_laws.price hp (band_chord hx hy) price_key (price_chord hx.softZ hy.softZ px py))
    (price_in hz.softZ pz))).mono (by linarith)

theorem arc {x y z : K → WallOsc}
    (hx : ∀ t ∈ delta, Band p (x t))
    (hy : ∀ t ∈ delta, Band p (y t))
    (hz : ∀ t ∈ delta, Band p (z t))
    (ax : Arc x) (ay : Arc y) (az : Arc z) :
    Arc (fun t => G3 (x t) (y t) (z t)) := by
  have c t ht := band_chord (hx t ht) (hy t ht)
  have k t ht := ko_laws.soft (c t ht).softZ key
  have u t ht := soft_in (hz t ht).softZ
  refine Arc.congr (f := fun t => vector (x t) (y t) (z t)) ?_
    (fun t ht => (vec_eq (hx t ht).softZ (hy t ht).softZ (hz t ht).softZ).symm)
  refine arc_out (arc_contract
    (ko_laws.arc c (arc_chord ax ay (fun t ht => (hx t ht).softZ)
      (fun t ht => (hy t ht).softZ)) key)
    (arc_in az (fun t ht => (hz t ht).softZ))
    (fun t ht => (k t ht).integrableZ)
    (fun t ht => (u t ht).integrableZ)) ?_
  intro t ht
  obtain ⟨_, h⟩ := k t ht
  exact (band_contract h (u t ht)).softZ

theorem lifts {x y z : X → WallOsc}
    (hx : ∀ t ∈ s, Band p (x t))
    (hy : ∀ t ∈ s, Band p (y t))
    (hz : ∀ t ∈ s, Band p (z t))
    (lx : LiftPacket x s) (ly : LiftPacket y s) (lz : LiftPacket z s) :
    LiftPacket (fun t => G3 (x t) (y t) (z t)) s := by
  have h : LiftPacket (fun t => vector (x t) (y t) (z t)) s :=
    lift_out (lifts_contract (ko_laws.lifts
      (fun t ht => band_chord (hx t ht) (hy t ht)) (lift_chord lx ly) key)
      (lift_in lz) (fun t ht => (band_in (hz t ht)).support))
  exact h.congr (fun ⟨t, v⟩ ht =>
    congrFun (vec_eq (hx t ht).softZ (hy t ht).softZ (hz t ht).softZ).symm v)

omit [LinChangeTheory] [KIPTheory] in
theorem conjugate (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z) (hw : SoftZ w) :
    conj (B x y z w) = B z w x y := by
  rw [formula hx hy hz hw, formula hz hw hx hy]
  exact ko_laws.hermitian (soft_chord hx hy) (soft_chord hz hw) _

theorem exchange (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z) :
    G3 x y z = G3 y x z := by
  rw [vec_eq hx hy hz, vec_eq hy hx hz, vector, chord_comm]; rfl

theorem left_kip (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z) (hw : SoftZ w) :
    kip2 w (G3 x y z) = kip2 (G3 z w y) x := by
  rw [exchange hx hy hz, kip_B hy hx hz hw, ← kip2_conj_symm,
    kip_B hz hw hy hx, conjugate hz hw hy hx]

theorem right_kip (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z) (hw : SoftZ w) :
    kip2 w (G3 x y z) = kip2 z (G3 x y w) := by
  rw [left_kip hx hy hz hw, left_kip hx hy hw hz, exchange hz hw hy]

theorem left_lin (hy : SoftZ y) (hz : SoftZ z) :
    CLinOn SoftZ (fun x => G3 x y z) where
  zero := (soft .zero hy hz).kip2_ext .zero (fun _ hw => by
    rw [left_kip .zero hy hz hw, ← Pi.zero_def, kip2_zero_right, kip2_zero_right])
  combo {x u} hx hu c d := by
    have v : SoftZ (c • x + d • u) := (hx.const_smul c).add (hu.const_smul d)
    refine (soft v hy hz).kip2_ext ?_ (fun _ hw => ?_)
    · exact ((soft hx hy hz).const_smul c).add ((soft hu hy hz).const_smul d)
    · rw [left_kip v hy hz hw]
      simp only [kip2_add_right, kip2_smul_right, left_kip hx hy hz hw, left_kip hu hy hz hw]

theorem anti (hx : SoftZ x) (hy : SoftZ y) :
    CAntiOn SoftZ (G3 x y) where
  zero := (soft hx hy .zero).kip2_ext .zero (fun _ hw => by
    rw [right_kip hx hy .zero hw, ← Pi.zero_def, kip2_zero_left, kip2_zero_right])
  combo {z u} hz hu c d := by
    have v : SoftZ (c • z + d • u) := (hz.const_smul c).add (hu.const_smul d)
    refine (soft hx hy v).kip2_ext ?_ (fun _ hw => ?_)
    · exact ((soft hx hy hz).const_smul (conj c)).add ((soft hx hy hu).const_smul (conj d))
    · rw [right_kip hx hy v hw]
      simp only [kip2_add_left, kip2_smul_left, kip2_add_right, kip2_smul_right,
        right_kip hx hy hz hw, right_kip hx hy hu hw]

theorem phase_G (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z) (t : K) :
    let c := KC.phase t
    G3 (c • x) (c • y) (c • z) = c • G3 x y z := by
  have x' : SoftZ (KC.phase t • x) := hx.const_smul (KC.phase t)
  have y' : SoftZ (KC.phase t • y) := hy.const_smul (KC.phase t)
  dsimp only
  rw [(anti x' y').smul hz, (left_lin y' hz).smul hx, exchange hx y' hz,
    (left_lin hx hz).smul hy, exchange hy hx hz,
    smul_smul, KC.conj_phase, ← KC.phase_add, neg_add_cancel, KC.phase_zero, one_smul]

end

/-! ## Covariance -/

section

open ZoomCalc Mixer
open scoped ComplexConjugate

variable [Zoom]
variable {x y z w : WallOsc}

/-- Transport preserving both moments also preserves the quartic. -/
theorem Mover.ko [MixerTheory] [KIPTheory] [PhaseTheory] [IntegrationTheory] [LinChangeTheory]
    {M T} (hm : Mover M T) (h : ∀ d, Keeps M d) {a b : Twin}
    (ha : SoftZ a) (hb : SoftZ b) (c : K) :
    koKip c (T a) (T b) = koKip c a b := by
  have e (θ φ τ ψ) : raw (T a) (T b) θ φ τ ψ = raw a b θ φ τ ψ := by
    have s := (rotation_laws.compressed false).soft ha θ φ
    rw [raw, raw, rotation_laws.both, rotation_laws.both,
      ← hm.comm ha (h _), ← hm.comm s (h _),
      hm.kip hb ((rotation_laws.compressed true).soft s τ ψ)]
  have k : mixShell (T a) (T b) = mixShell a b := by funext; simp only [mixShell, e]
  rw [koKip, koKip, hm.kip hb ha, k]

structure Symmetry (M : Zond → Zond) : Prop where
  unitary : KUnitary M
  phase (θ : K) (Z) : M (twPhase θ Z) = twPhase θ (M Z)
  flip (Z) : M (twFlip Z) = twFlip (M Z)

theorem symmetry_rot (q : K) : Symmetry (twRot q) :=
  ⟨kUnitary_twRot q, fun θ => (uniPhase θ).phaseRot (q/2), uniFlip.phaseRot (q/2)⟩

theorem symmetry_spin (r : KS3) : Symmetry (wallSpin r) where
  unitary := uniWallSpin r
  phase θ Z := by
    obtain ⟨Z, rfl⟩ := uniWall.bijective.2 Z
    rw [wallSpin_wall, twPhase_twWall, twPhase_twWall, wallSpin_wall]
    simp only [twSpin, twPhase, spin_phase]
  flip := wallSpin_flip r

namespace Symmetry
variable {M : Zond → Zond} (h : Symmetry M)
include h

theorem inv : Symmetry (Function.invFun M) where
  unitary := h.unitary.invFun
  phase θ Z := by
    have e := Function.rightInverse_invFun h.unitary.bijective.2
    exact h.unitary.bijective.1 (by rw [e, h.phase, e])
  flip Z := by
    have e := Function.rightInverse_invFun h.unitary.bijective.2
    exact h.unitary.bijective.1 (by rw [e, h.flip, e])

variable [RotateTheory]

theorem pos (hx : Pos x) : Pos (kRotate M x) :=
  Charge.rotate (j := 0) hx h.unitary (fun θ Z => (h.phase θ Z).symm)

theorem cancel (hx : SoftZ x) :
    kRotate M (kRotate (Function.invFun M) x) = x :=
  hx.kRotate_cancel h.inv.unitary (Function.rightInverse_invFun h.unitary.bijective.2)

theorem kflip (hx : SoftZ x) : wflip (kRotate M x) = kRotate M (wflip x) := by
  rw [flip_rotate hx, flip_rotate (hx.kRotate h.unitary),
    ← hx.kRotate_comp h.unitary uniFlip, ← hx.kRotate_comp uniFlip h.unitary,
    show M ∘ twFlip = twFlip ∘ M from funext h.flip]

variable [IntegrationTheory] [GenericTheory] [BridgeTheory] [SchAPI]
  [RenderIntegrationTheory] [KIPTheory]

theorem ktone (hx : SoftZ x) : tone (kRotate M x) = kRotate M (tone x) := by
  have s := hx.kRotate h.unitary
  have p := pos_tone s
  have q := h.pos (pos_tone hx)
  apply p.1.kip2_ext q.1
  intro w hw
  have b := h.inv.pos (pos_tone hw)
  rw [← tone_symm hw s, ← show tone (kRotate M (tone x)) = _ from tone_fix q.2,
    ← tone_symm hw q.1, ← h.cancel (soft_tone hw),
    b.1.kip2_kRotate hx h.unitary, b.1.kip2_kRotate (soft_tone hx) h.unitary,
    ← tone_symm b.1 hx, tone_fix b.2]

theorem leg (hx : SoftZ x) (i : Fin 2) :
    (fun z => inLeg (kRotate M x) z i) =
      KC.phase 0 • kRotate M (fun z => inLeg x z i) := by
  have e (x : WallOsc) :
      kRotate M ((K.sqrt 2)⁻¹ • x) = (K.sqrt 2)⁻¹ • kRotate M x :=
    map_smul ((kRotateLinear M).restrictScalars K) _ _
  rw [inLeg, h.ktone hx, KC.phase_zero, one_smul]
  fin_cases i
  · exact (e _).symm
  · change (K.sqrt 2)⁻¹ • wflip (kRotate M _) = _
    rw [h.kflip (soft_tone hx), ← e]
    rfl

variable [PhaseTheory] [LinChangeTheory] [ElemTheory]

theorem pair_transport (hx : SoftZ x) (hy : SoftZ y) :
    fly M M (0+0) (chord x y) = chord (kRotate M x) (kRotate M y) := by
  have sx := soft_in hx
  have sy := soft_in hy
  have p := (mover_fly h.unitary h.unitary (0+0)).op
  have g : SoftZ (pair (inLeg x) (inLeg y) + pair (inLeg y) (inLeg x)) :=
    (soft_pair sx sy).add (soft_pair sy sx)
  simp only [chord, ← inLeg.eq_def, pairS_eq]
  rw [p.map_smul g, p.map_add (soft_pair sx sy) (soft_pair sy sx),
    fly_pair h.unitary h.unitary sx sy (h.leg hx) (h.leg hy),
    fly_pair h.unitary h.unitary sy sx (h.leg hy) (h.leg hx)]

variable [SecNorm] [OptNorm] [Tree.Quartet] [TransferTheory] [MixerTheory]

theorem covariance (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z) :
    G3 (kRotate M x) (kRotate M y) (kRotate M z) = kRotate M (G3 x y z) := by
  have u := h.unitary
  have a := hx.kRotate u
  have b := hy.kRotate u
  have c := hz.kRotate u
  apply (soft a b c).kip2_ext ((soft hx hy hz).kRotate u)
  intro w hw
  have d := hw.kRotate h.inv.unitary
  rw [← h.cancel hw, d.kip2_kRotate (soft hx hy hz) u, kip_B hx hy hz d,
    kip_B a b c (d.kRotate u), formula hx hy hz d, formula a b c (d.kRotate u),
    ← h.pair_transport hx hy, ← h.pair_transport hz d]
  exact (mover_fly u u _).ko (keeps_both u.sympl h.phase h.flip)
    (soft_chord hx hy) (soft_chord hz d) _

end Symmetry

section
variable [RotateTheory] [IntegrationTheory] [GenericTheory] [BridgeTheory] [SchAPI]
  [RenderIntegrationTheory] [KIPTheory] [PhaseTheory] [LinChangeTheory] [ElemTheory]
  [SecNorm] [OptNorm] [Tree.Quartet] [TransferTheory] [MixerTheory]

theorem spin_G (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z) (r : KS3) :
    G3 (wspin r x) (wspin r y) (wspin r z) = wspin r (G3 x y z) := by
  rw [wspin, kJump_eq]
  exact (symmetry_spin r).covariance hx hy hz

theorem parity_G (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z) :
    G3 (winvert x) (winvert y) (winvert z) = winvert (G3 x y z) := by
  rw [winvert, kJump_eq]
  exact (symmetry_rot _).covariance hx hy hz

theorem time_G (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z) (q : K) :
    G3 (wtime q x) (wtime q y) (wtime q z) = wtime q (G3 x y z) := by
  have h := symmetry_rot q
  have u := h.unitary
  simp only [wtime, kJump_eq]
  exact (phase_G (hx.kRotate u) (hy.kRotate u) (hz.kRotate u) q).trans
    (congrArg (KC.phase q • ·) (h.covariance hx hy hz))

end

/-! ## Infinitesimal symmetries -/

theorem axes_add [ArcTheory] {f : K × K × K → KC}
    (hf : HolAt f 0) {d : K} {x y z w : KC}
    (hx : HasDifZ (fun t => f (t, 0, 0)) 0 d x)
    (hy : HasDifZ (fun t => f (0, t, 0)) 0 d y)
    (hz : HasDifZ (fun t => f (0, 0, t)) 0 d z)
    (hw : HasDifZ (fun t => f (t, t, t)) 0 d w) :
    w = x+y+z := by
  have h₁ : difZ f 0 (d, 0, 0) = x := (hx.congr_line (.of_forall fun _ => by simp)).difZ
  have h₂ : difZ f 0 (0, d, 0) = y := (hy.congr_line (.of_forall fun _ => by simp)).difZ
  have h₃ : difZ f 0 (0, 0, d) = z := (hz.congr_line (.of_forall fun _ => by simp)).difZ
  have h : difZ f 0 (d, d, d) = w := (hw.congr_line (.of_forall fun _ => by simp)).difZ
  rw [← h, ← h₁, ← h₂, ← h₃, ← hf.difZ_dir_add, ← hf.difZ_dir_add]
  simp

structure Flow (F : K → WallOsc → WallOsc) (A : WallOsc → WallOsc) (c : KC) : Prop where
  tight (t : K) : OscTight (F t)
  zero {x : WallOsc} : SoftZ x → F 0 x = x
  soft {x : WallOsc} : SoftZ x → SoftZ (A x)
  conj_c : conj c = -c
  ne : c ≠ 0
  regular {p : ℝ} (hp : 0 ≤ p) : ∃ r : ℝ, ∀ {x}, Band p x →
      ∀ g : K → K, Arc g → (∀ t ∈ delta, High r (g t)) →
        Arc (fun t => F (g t) x)
  dif_point {x : WallOsc} (hx : SoftZ x) (v : Sp) :
    HasDifZ (fun t => F t x v) 0 1 (c * A x v)

namespace Flow

variable {F : K → WallOsc → WallOsc} {A : WallOsc → WallOsc} {c : KC}
variable [IntegrationTheory] [KIPTheory]

theorem dif_test (h : Flow F A c) (hx : SoftZ x) (hw : SoftZ w) :
    HasDifZ (fun t => kip2 w (F t x)) 0 1 (c * kip2 w (A x)) := by
  obtain ⟨p, hp, bx⟩ := ((Filter.eventually_ge_atTop 0).and hx.bands).exists
  obtain ⟨r, l⟩ := h.regular hp
  let g (t : K) := t * mon r
  have ax := l bx g (Arc.id.mul (.const _)) (fun t ht =>
    by simpa [g] using (mem_delta.mp ht).mul_price (Price.mon r))
  let d := (mon r)⁻¹
  have e (t : K) : g (0+t • d) = 0+t • (1:K) := by simp [g, d, (mon_pos r).ne']
  have e₁ : (fun v => difZ (fun t => F (g t) x v) 0 d) = c • A x :=
    funext fun v => ((h.dif_point hx v).congr_line (.of_forall fun t => by rw [e])).difZ
  rw [← kip2_smul_right, ← e₁]
  exact (hasDifZ_kip2_right_arc hw ax (fun _ _ => (h.tight _).soft hx)
    zero_mem_delta d).congr_line (.of_forall fun t => by rw [e])

theorem dif_test_left (h : Flow F A c) (hx : SoftZ x) (hw : SoftZ w) :
    HasDifZ (fun t => kip2 (F t x) w) 0 1 (-(c * kip2 (A x) w)) := by
  have d : HasDifZ (fun t => conj (kip2 w (F t x))) 0 1 (conj (c * kip2 w (A x))) :=
    (h.dif_test hx hw).linear (starLinearEquiv K).toLinearMap
  simpa only [map_mul, h.conj_c, kip2_conj_symm, neg_mul] using d

variable [ArcTheory] [GenericTheory] [BridgeTheory] [SchAPI] [TransferTheory]
  [RenderIntegrationTheory] [MixerTheory] [LinChangeTheory] [SecNorm] [OptNorm] [Tree.Quartet]

omit [ArcTheory] in
theorem dif_G (h : Flow F A c) (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z) (hw : SoftZ w) :
    HasDifZ (fun t => kip2 w (G3 (F t x) y z)) 0 1 (c * kip2 w (G3 (A x) y z)) := by
  simp_rw [fun t => left_kip ((h.tight t).soft hx) hy hz hw,
    left_kip (h.soft hx) hy hz hw]
  exact h.dif_test hx (Operator.soft hz hw hy)

theorem identity (h : Flow F A c) (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z)
    (eq : ∀ t, G3 (F t x) (F t y) (F t z) = F t (G3 x y z)) :
    A (G3 x y z) = G3 (A x) y z + G3 x (A y) z - G3 x y (A z) := by
  have hs := Operator.soft hx hy hz
  refine (h.soft hs).kip2_ext ?_ (fun w hw => ?_)
  · exact ((Operator.soft (h.soft hx) hy hz).add
      (Operator.soft hx (h.soft hy) hz)).sub (Operator.soft hx hy (h.soft hz))
  let f (g : K × K × K) := kip2 w (G3 (F g.1 x) (F g.2.1 y) (F g.2.2 z))
  have hol : HolAt f 0 := by
    obtain ⟨p, hp, bx, by', bz⟩ := ((Filter.eventually_ge_atTop 0).and
      (hx.bands.and (hy.bands.and hz.bands))).exists
    obtain ⟨r, l⟩ := h.regular hp
    refine ⟨r, fun g ag dg => ?_⟩
    have d t (ht : t ∈ delta) : High r (g t) := by simpa using mem_disc.mp (dg ht)
    refine arc_kip2 (.const _) (arc
      (fun _ _ => (h.tight _).band hp bx) (fun _ _ => (h.tight _).band hp by')
      (fun _ _ => (h.tight _).band hp bz)
      (l bx _ ag.fst (fun t ht => (d t ht).fst))
      (l by' _ ag.snd.fst (fun t ht => (d t ht).snd.fst))
      (l bz _ ag.snd.snd (fun t ht => (d t ht).snd.snd)))
      (fun _ _ => hw.integrableZ) ?_
    exact fun _ _ => (Operator.soft ((h.tight _).soft hx) ((h.tight _).soft hy)
      ((h.tight _).soft hz)).integrableZ
  apply mul_left_cancel₀ h.ne
  rw [kip2_sub_right, kip2_add_right, mul_sub, mul_add, sub_eq_add_neg]
  apply axes_add (d := 1) hol
  · simp only [f, h.zero hy, h.zero hz]
    exact h.dif_G hx hy hz hw
  · simp only [f, h.zero hx, h.zero hz]
    simp_rw [fun t => exchange hx ((h.tight t).soft hy) hz,
      exchange hx (h.soft hy) hz]
    exact h.dif_G hy hx hz hw
  · simp only [f, h.zero hx, h.zero hy]
    simp_rw [fun t => right_kip hx hy ((h.tight t).soft hz) hw,
      right_kip hx hy (h.soft hz) hw]
    exact h.dif_test_left hz (Operator.soft hx hy hw)
  · simp only [f, eq]
    exact h.dif_test hs hw

end Flow

theorem flow_time [InstallTheory] [RotateTheory] [ElemTheory] [ArcTheory] [KIPTheory] :
    Flow wtime wEnergy KC.I where
  tight := osc_laws.time
  zero := SoftZ.wtime_zero
  soft := osc_laws.energy.soft
  conj_c := by simp
  ne := KC.I_ne_zero
  regular {p} hp := ⟨2*p, fun hx _ ag dg =>
    arc_wtime ag (.const _) hp (fun _ _ => hx)
      (fun t ht => (dg t ht).price.sub (dg 0 zero_mem_delta).price)⟩
  dif_point hx v := by simpa [hx.wtime_zero] using hx.hasDifZ_wtime v 0 1

theorem arc_polar [ElemTheory] {g : K → K} (ag : Arc g)
    (pg : ∀ t ∈ delta, Price 0 (g t - g 0)) (u : KS2) :
    Arc (fun t => KS3.polar (g t) u) := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    change Arc (fun t => (KS3.polar (g t) u).z)
    simp only [KS3.z_polar]
    exact ag.cos pg
  | cast i =>
    change Arc (fun t => (KS3.polar (g t) u).xyz i)
    simp only [KS3.xyz_polar]
    exact (ag.sin pg).mul (.const _)

theorem price_polar {a b : K} {p : ℝ} (h : Price p (a-b)) (u : KS2) :
    Price p ((KS3.polar a u).1 - (KS3.polar b u).1) := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    change Price p ((KS3.polar a u).z - (KS3.polar b u).z)
    rw [KS3.z_polar, KS3.z_polar]
    exact h.cos_sub
  | cast i =>
    change Price p ((KS3.polar a u).xyz i - (KS3.polar b u).xyz i)
    simp only [KS3.xyz_polar, Pi.smul_apply, smul_eq_mul, ← sub_mul]
    have e : Price 0 u.1 := KSph.price_zero u
    zprice [h.sin_sub, e.apply i]

theorem flow_spin [InstallTheory] [ElemTheory] (v : Fin 3 → K) :
    Flow (fun t => wspin (KS3.exp ((t/2) • v))) (wAng v) (-KC.I) where
  tight _ := osc_laws.spin _
  zero hx := by rw [zero_div, zero_smul, KS3.exp_zero, osc_laws.wspin_one hx]
  soft := (osc_laws.ang v).soft
  conj_c := by simp
  ne := neg_ne_zero.mpr KC.I_ne_zero
  regular {p} hp := by
    obtain ⟨m, h⟩ := exists_price (krad v)
    refine ⟨2*p+1-m, fun hx g ag dg => ?_⟩
    let s t := g t / 2 * krad v
    have ps t (ht : t ∈ delta) : Price (2*p+1) (s t - s 0) := by
      unfold s
      zprice [(dg t ht).price, (dg 0 zero_mem_delta).price, h]
    simp only [KS3.exp_smul]
    apply osc_laws.arc_wspin hp (fun _ _ => hx) _ _ (.const _)
    · exact fun t ht => (price_polar (ps t ht) _).high (by linarith)
    · exact arc_polar (g := s) (by unfold s; zmove [ag])
        (fun t ht => (ps t ht).mono (by linarith)) _
  dif_point hx z := (osc_laws.hasDifZ_wspin hx v).apply z

end

open ZoomCalc

/-- The folded angular kernel formulas. -/
theorem kernelTheory [SecNorm] [OptNorm] [Tree.Quartet]
    [IntegrationTheory] [GenericTheory] [BridgeTheory] [SchAPI]
    [TransferTheory] [RenderIntegrationTheory] [MixerTheory] [InstallTheory] :
    KernelTheory where
  kernel := ⟨_, kernel⟩

/-- Global properties of the quartic. -/
theorem quarticTheory [RotateTheory] [IntegrationTheory] [GenericTheory] [BridgeTheory] [SchAPI]
    [RenderIntegrationTheory] [KIPTheory] [PhaseTheory] [LinChangeTheory] [ElemTheory]
    [SecNorm] [OptNorm] [Tree.Quartet] [TransferTheory] [MixerTheory]
    [InstallTheory] [ArcTheory] :
    QuarticTheory where
  reads_B := reads_action
  kip2_G3 := kip_B
  B_conj := conjugate
  G3_lin_left := left_lin
  G3_anti := anti
  G3_swap := exchange
  G3_pos hx hy hz := (spec hx hy hz).1
  band_G3 hp _ _ _ := band hp
  price_G3 hp _ _ _ hx hy hz _ _ _ := price hp hx hy hz
  arc_G3 := arc
  lifts_G3 := lifts
  G3_wtime := time_G
  G3_wspin := spin_G
  G3_winvert := parity_G
  wEnergy_G3 hx hy hz := flow_time.identity hx hy hz (time_G hx hy hz)
  wAng_G3 hx hy hz v := (flow_spin v).identity hx hy hz (fun _ => spin_G hx hy hz _)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.Operator.kernelTheory
  SmoothBranching.ADS.Pack.Operator.quarticTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Operator
