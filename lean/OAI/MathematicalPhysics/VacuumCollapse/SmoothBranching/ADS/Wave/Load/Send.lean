module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Load.Board
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.KAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoRaysWallAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIWall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.RaysPhaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneLinearAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineFitLink
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIWallMotion
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Sending a bank to the wall

`sendLaws`: the rendering law extends from the oscillator to the gravitational
field, hence also the wall tensor. Check admissibility of the *real* trace as
a signal at each label: at a single positive shot it is the complex trace row,
and at a negative shot its conjugate (which has precisely the reversed carrier).
Also linearity and injectivity. And the intertwining laws for the infinitesimal
clock, spin, phase and detuning actions (`actionLaws`).

Includes solidity of the tender (admissible signal) space.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Load

set_option autoImplicit false

@[expose] public section

noncomputable section

open Echo Lab Pack ZoomCalc
open scoped ComplexConjugate
variable [Request] [Design] [Block] [Loom]
variable {P : Plan} {k : ℝ}

/-! ## Tender -/

omit [Request] [Design] [Block] [Loom] in
private theorem mirror {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A] {a b : A}
    (h : ∀ p, ∃ c, Price p (a-c) ∧ Price p (b-c)) : a = b := by
  refine sub_eq_zero.mp (PriceGroup.sep fun p => ?_)
  obtain ⟨_, ha, hb⟩ := h p
  simpa only [sub_sub_sub_cancel_right] using ha.sub hb

private theorem close {u : WallTen} (f : P.Face k u)
    (h : ∀ p, ∃ v, P.Tender k v ∧ ∀ θ x, Price p (u θ x - v θ x)) :
    P.Tender k u := by
  refine ⟨f, f.smoothW, ?_, ?_, ?_, ?_⟩
  · intro θ x
    refine ⟨Matrix.IsSymm.ext fun i j => mirror fun p => ?_,
      PriceGroup.sep fun p => ?_, PriceGroup.sep fun p => ?_⟩
    · obtain ⟨v, hv, e⟩ := h p
      refine ⟨v θ x i j, ?_, e θ x i j⟩
      rw [← (hv.signal.atf θ x).1.apply]
      exact e θ x j i
    · obtain ⟨r, hr⟩ := exists_price (x.2 : Fin 3 → K)
      obtain ⟨v, hv, e⟩ := h (p-r)
      simpa only [sub_add_cancel, Matrix.sub_mulVec, (hv.signal.atf θ x).2.1, sub_zero] using
        (e θ x).mulVec hr
    · obtain ⟨v, hv, e⟩ := h p
      have : Price p (u θ x - v θ x).trace := Price.sum fun i _ => e θ x i i
      rwa [Matrix.trace_sub, (hv.signal.atf θ x).2.2, sub_zero] at this
  · intro θ t x
    refine mirror fun p => ?_
    obtain ⟨v, hv, e⟩ := h p
    refine ⟨_, e θ _, ?_⟩
    rw [hv.signal.odd, neg_sub_neg]
    exact (e _ _).sub_symm
  · intro θ t x
    refine mirror fun p => ?_
    obtain ⟨v, hv, e⟩ := h p
    refine ⟨_, e _ _, ?_⟩
    rw [hv.signal.deck]
    exact e _ _
  · intro θ t x
    refine mirror fun p => ?_
    obtain ⟨v, hv, e⟩ := h p
    refine ⟨_, e _ _, ?_⟩
    rw [hv.signal.invt]
    exact e _ _

section
variable [Plan.Face.Foundation]

theorem tender (hp : P.Valid k) : Solid (P.Tender k) where
  zero := ⟨.zero, .zero⟩
  add h g := ⟨h.face.add g.face, h.signal.add g.signal⟩
  smul h a := ⟨h.face.const_smul a, h.signal.smul a⟩
  priced h := h.face.exists_price
  closed u huv := close (.limit hp fun p => by
    obtain ⟨v, hv, e⟩ := huv p; exact ⟨v, hv.face, e.sub_symm⟩) huv

theorem tenderLaws (hp : P.Valid k) : TenderLaws P k := by
  have h := tender hp
  refine ⟨h.zero, h.add, h.sub, h.neg, h.smul, h.priced, fun hu e => h.closed fun p => ?_⟩
  obtain ⟨n, hn⟩ := (e p).exists
  exact ⟨_, hu n, hn.sub_symm⟩

end

/-! ## Working in a present cell -/

section
variable {X : Bank} {i : Site} {w : Word} {U : ℝ}

theorem tierSmall (hp : P.Valid k) : 0 < P.p ∧ P.p ≤ 2 := by
  constructor <;> zprice [hp.tier.1, hp.tier.2]

namespace Here

variable (h : Here P k i U)
include h

theorem root : ExactPrice (U/2) (P.g.u i).sqrt := h.exact.sqrt h.pos.le
theorem narrowP : Narrow (10^20 * P.p) U (P.g.u i) :=
  ⟨h.pos, h.exact, by zprice [h.lower, (tierSmall h.valid).2]⟩
theorem narrow2 : Narrow (10^20 * 2) U (P.g.u i) :=
  ⟨h.pos, h.exact, by zprice [h.lower]⟩

theorem ready : (P.c i).Ready (P.useExt i) P.p :=
  (h.valid.grid _ h.active).ready h.valid.tier inf_le_right

theorem rad2 [FitTheory] (hx : P.Cargo X) (w) : RadBand 2 (X i w) :=
  ((hx.tight.site i).rad h.ready w).mono (tierSmall h.valid).2

end Here

/-! ## Rendering -/

local notation "Mat" => Matrix (Fin 3) (Fin 3)

private theorem through
    {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Module KC A] [Module KC B] [IsScalarTower K KC A] [IsScalarTower K KC B]
    (L : A →ₗ[KC] B) (b) (θ) :
    L (Phase.render b θ) = Phase.render (fun i w => L (b i w)) θ := by
  let l := L.restrictScalars K
  exact (map_integralZ _ _ l).trans (integralZ_congr fun i _ =>
    (map_integralZ _ _ l).trans (integralZ_congr fun w _ => L.map_smul _ _))

section

variable [FitTheory] [InstallTheory] [KIPTheory] [TT.KTheory]

theorem grav_input (hp : P.Valid k) (hx : P.Cargo X) (x) :
    Phase.Input (fun i w => kGraviton (P.g.board X i w) x) := by
  refine input hx (.matrix fun j l => ?_) (fun i w h => by
    rw [board_zero _ _ h, TT.KTheory.graviton_zero]; rfl)
  obtain ⟨y, hy, t⟩ := TT.KTheory.tester k x j l
  exact (kip_input hp hx hy).lifts.congr fun _ _ =>
    (t _ (board_band hp hx _ _)).symm

variable [IntegrationTheory] [GenericTheory] [TorusTheory]

theorem grav_render (hp : P.Valid k) (hx : P.Cargo X) (θ x) :
    kGraviton (P.g.wave X θ) x =
      Phase.render (fun i w => kGraviton (P.g.board X i w) x) θ := by
  ext j l : 1
  obtain ⟨y, hy, t⟩ := TT.KTheory.tester k x j l
  rw [t _ (wave_band hp hx θ), kip_render hp hx hy]
  refine Eq.trans ?_ (through (Matrix.entryLinearMap KC KC j l) _ _).symm
  exact congrArg (Phase.render · θ) (funext₂ fun i w => (t _ (board_band hp hx i w)).symm)

theorem wall_render (hp : P.Valid k) (hx : P.Cargo X) (θ x) :
    Grav.kWall (P.g.wave X θ) x =
      Phase.render (fun i w => Grav.kWall (P.g.board X i w) x) θ := by
  simp only [Grav.kWall, TT.kTrace, grav_render hp hx]
  exact through
    { toFun := fun A : Mat KC => (2/3 : KC) • atf x.2.val A
      map_add' := fun A B => by rw [atf_add, smul_add]
      map_smul' := fun c A => by rw [atf_smul, smul_comm _ c]; rfl } _ _

end

variable {T R : Type} [Reps T R] {F : Family T} {a : ℝ} {x : T → Bank}

/-- A complex wall row. -/
def pane (P : Plan) (X : Bank) (i : Site) (w : Word) : WallFn :=
  Grav.kWall (P.g.board X i w)

def slug (P : Plan) (X : Bank) (i : Site) : Bank :=
  (P.g.u i).sqrt • X

theorem pane_mark (P : Plan) (X : Bank) (i w) :
    pane P X i w = mark (P.g.q i) (P.g.u i) (slug P X i i w) := by
  rw [pane, Grid.board, ← inst_real]
  rfl

section

variable [WallTheory]

theorem pane_zero (h : X i w = 0) : pane P X i w = 0 := by
  rw [pane_mark, slug, Pi.smul_apply, Pi.smul_apply, h, smul_zero, mark_zero]

variable [FitTheory]

omit [WallTheory] in
theorem slug_cargo (hp : P.Valid k) (hx : P.Cargo X) (i) : P.Cargo (slug P X i) :=
  (cargo_solid hp).smul hx _

theorem pane_joint (hf : F.Route) (hx : F.Sails a x) :
    LiftPacket (fun p => pane (F.plan p.1) (x p.1) p.2.1 p.2.2) (Row.dom F) := by
  refine Row.lifts_dom hf (fun p hp e =>
    pane_zero (congrFun ((hx.cargo _ hp.1).absent _ e) _)) ?_
  simp only [pane_mark]
  refine lifts_mark (U := F.k) ?_
    (fun p hp => rad (slug_cargo (hf.plan _ hp.1.1) (hx.cargo _ hp.1.1) _) _ _)
    (Row.here_q hf) (Row.here_u hf) ?_
  · intro p hp
    obtain ⟨U, h⟩ := here (hf.plan _ hp.1.1) hp.2
    exact ⟨h.pos, h.exact.price.mono (by zprice [h.lower, h.upper]), h.valid.reg.lower _⟩
  · exact ((Row.here_u hf).sqrt.comp (.fst .id) (fun _ h => h)).smul (Row.here_entry hx)

omit [FitTheory] [WallTheory] in
private theorem slice {f : T → Site → Word → WallFn}
    (l : LiftPacket (fun p => f p.1 p.2.1 p.2.2) (Row.dom F)) {t} (ht : t ∈ F.dom) (y) :
    LiftsOn (Function.uncurry (fun i w => f t i w y)) {p | IntWord p.2} :=
  l.comp (.pair (.pair (.const t) .id) (.const y)) fun _ h => ⟨ht, h⟩

private theorem pane_input_family (hf : F.Route) (hx : F.Sails a x) {t}
    (ht : t ∈ F.dom) (y) :
    Phase.Input (fun i w => pane (F.plan t) (x t) i w y) := by
  refine input (hx.cargo t ht) ?_ ?_
  · exact slice (f := fun t => pane (F.plan t) (x t)) (pane_joint hf hx) ht y
  · intro i w h
    rw [pane_zero h]
    rfl

theorem pane_input (hp : P.Valid k) (hx : P.Cargo X) (y) :
    Phase.Input (fun i w => pane P X i w y) := by
  obtain ⟨_, s⟩ := sails hp hx
  exact pane_input_family (Family.route_singleton.mpr hp) s (Set.mem_univ ()) y

end

def glow : Mat KC →ₗ[K] Mat K where
  toFun a := (2 : K) • a.map KC.re
  map_add' a b := by
    ext
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.add_apply, KC.add_re, smul_add]
  map_smul' c a := by
    ext
    simp only [Matrix.smul_apply, Matrix.map_apply, KC.smul_re, RingHom.id_apply]
    exact smul_comm _ c _

abbrev dues (k : ℝ) := 10^22*k

theorem send_glow (P : Plan) (X : Bank) (θ y) :
    P.g.send X θ y = glow (Grav.kWall (P.g.wave X θ) y) := rfl

section

variable [FitTheory] [InstallTheory] [TorusTheory] [TT.KTheory]

theorem send_price (hp : P.Valid k) (hx : P.Cargo X) (p : Price a X) :
    Price (a - dues k) (P.g.send X) := by
  intro θ y i j
  have h := TT.KTheory.price_wall (by zprice [hp.lower]) (wave_band hp hx θ)
    (wave_price hp hx p θ) y i j
  change Price _ (2 * (Grav.kWall (P.g.wave X θ) y i j).re)
  zprice [hp.lower, h.re]

theorem send_link (hp : P.Valid k) : Solid.Link P.Cargo P.g.send where
  add {X Y} hx hy := by
    funext θ y
    have e : P.g.wave (X+Y) θ = P.g.wave X θ + P.g.wave Y θ :=
      congrFun ((waveMap P.g).map_add X Y) θ
    simp only [Pi.add_apply, send_glow, e, TT.KTheory.wall_add (wave_pos hp hx θ).1
      (wave_pos hp hy θ).1, map_add]
  smul {X} hx c := by
    funext θ y
    let b := algebraMap K KC c
    have e : P.g.wave (c • X) θ = b • P.g.wave X θ := by
      rw [← algebraMap_smul KC c X]
      exact congrFun ((waveMap P.g).map_smul b X) θ
    simp only [Pi.smul_apply, send_glow]
    rw [e, TT.KTheory.wall_smul _ (wave_pos hp hx θ).1]
    rw [Pi.smul_apply, algebraMap_smul, map_smul]
  cost := ⟨-dues k, fun h p => (send_price hp h p).mono (by rw [sub_eq_add_neg])⟩

variable [IntegrationTheory] [GenericTheory] [KIPTheory]

theorem send_render (hp : P.Valid k) (hx : P.Cargo X) (θ y) :
    P.g.send X θ y = glow (Phase.render (fun i w => pane P X i w y) θ) := by
  rw [send_glow, wall_render hp hx]; rfl

variable [WallTheory]

theorem charted (hp : P.Valid k) (hx : P.Cargo X) : Charted P k X where
  lifts := board_lifts hp hx
  pos := board_pos hp hx
  band i w :=
    have h : k ≤ loss k := by zprice [hp.lower]
    (board_band hp hx i w).mono h h
  price h := (board_price hp hx h).mono (by zprice [hp.lower])
  zero := board_zero _ _
  wave_input := wave_input hp hx
  wave_render := wave_render _ _
  kip_input := kip_input hp hx
  kip_render := kip_render hp hx
  grav_input := grav_input hp hx
  grav_render := grav_render hp hx
  wall_input := pane_input hp hx
  wall_render := wall_render hp hx

theorem send_joint (hf : F.Route) (hx : F.Sails a x) :
    JointW (fun t => (F.plan t).g.send (x t)) F.dom :=
  ((lifts_render_joint (f := fun t => pane (F.plan t) (x t))
    (fun _ ht => pane_input_family hf hx ht) (pane_joint hf hx)).linear glow).congr
    fun _ h => (send_render (hf.plan _ h.1) (hx.cargo _ h.1) _ _).symm

end

private theorem joint_lifts {Λ : T → WallTen} (h : JointW Λ F.dom) {t} (ht : t ∈ F.dom) :
    Lifts (Function.uncurry (Λ t)) :=
  h.comp (.pair (.const t) .id) fun _ m => ⟨ht, m⟩

/-! ## Phase coefficients -/

def pick (Λ : WallTen) (i : Site) (w : Word) : WallFn :=
  signalCoeff (Phase.single i w) Λ

theorem Elsewhere.neg {l} (h : Elsewhere l) : Elsewhere (-l) := by
  rintro ⟨i, w, hw, e⟩
  exact h ⟨i, -w, hw.neg, by rw [Phase.single_neg, ← e, neg_neg]⟩

section

variable [TorusTheory]

private theorem glow_coeff {Λ : WallTen} (y) (f : Phase → Mat KC)
    (e : ∀ θ, Λ θ y = glow (f θ)) (l i j) :
    signalCoeff l Λ y i j =
      Phase.coeff f l i j + conj (Phase.coeff f (-l) i j) := by
  have a (θ) : (Λ θ y i j : KC) = f θ i j + conj (f θ i j) := by
    rw [e]
    change ((2 * (f θ i j).re : K) : KC) = _
    ext <;> simp [two_mul]
  have b (ν) : Phase.coeff (fun θ => f θ i j) ν = Phase.coeff f ν i j :=
    (Phase.map_coeff _ _ (Matrix.entryLinearMap KC KC i j)).symm
  simp only [signalCoeff, Matrix.of_apply, a, Phase.coeff_add, Phase.coeff_conj, b]

variable [FitTheory] [InstallTheory] [TT.KTheory]
variable [IntegrationTheory] [GenericTheory] [KIPTheory] [WallTheory]

theorem pick_send (hp : P.Valid k) (hx : P.Cargo X) (i) (hw : IntWord w) :
    pick (P.g.send X) i w = pane P X i w + wconj (pane P X i (-w)) := by
  ext y j k : 2
  have h := pane_input hp hx y
  rw [pick, glow_coeff y _ (fun _ => send_render hp hx _ y),
    ← Phase.single_neg, h.coeff_render_single i hw, h.coeff_render_single i hw.neg]
  rfl

theorem send_else (hp : P.Valid k) (hx : P.Cargo X) {l : Phase} (hl : l.Label)
    (he : Elsewhere l) :
    signalCoeff l (P.g.send X) = 0 := by
  ext y j k : 2
  have h := pane_input hp hx y
  rw [glow_coeff y _ (fun _ => send_render hp hx _ y),
    coeff_else h hl he, coeff_else h hl.neg he.neg]
  simp

end

/-! ## Signed carriers -/

abbrev Ribbon (P : Plan) (i : Site) (w : Word) : WallFn → Prop :=
  MarkTube (P.g.q i) (P.g.u i) P.p ((P.c i).row false w) ((P.c i).row (P.useExt i) w)

def conjCell : KC →ₗ[K] KC where
  toFun := conj
  map_add' := map_add conj
  map_smul' c z := by simp [KC.smul_def]

def conjPanel : Mat KC →ₗ[K] Mat KC where
  toFun := fun m => m.map conj
  map_add' _ _ := Matrix.ext fun _ _ => conjCell.map_add _ _
  map_smul' _ _ := Matrix.ext fun _ _ => conjCell.map_smul _ _

private theorem fiber_conj {C : Canopy} {q u : K} {p : ℝ} {b : Bool} {f}
    (h : WallTube q u p (C.row b w) f) :
    WallTube q u p (C.row b (-w)) (fun t x => conj (f t x)) where
  lifts := h.lifts.conj
  support t φ z hn := by
    have s := h.support t φ z fun e => hn ((congrArg conj e).trans (map_zero _))
    rw [Canopy.neg_row_F, Canopy.neg_row_tau, neg_mul, neg_div, neg_mul]
    exact ⟨s.1.neg, s.2.neg⟩
  hol x := by
    refine ((h.hol x).linear conjCell).congr ?_
    intro y _
    simp only [conjCell, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, map_mul, KC.conj_phase,
      Canopy.neg_row_F, Canopy.neg_row_G, neg_div, neg_mul, neg_sub_neg, neg_sub]
    rfl

theorem ribbon_conj {f} (h : Ribbon P i w f) : Ribbon P i (-w) (wconj f) where
  periodic t v _ hn := congrArg conjPanel (h.periodic t v hn)
  parity t v := (congrArg conjPanel (h.parity t v)).trans (map_neg _ _)
  atf x := by
    obtain ⟨s, e⟩ := h.atf x
    refine ⟨s.map conj, ?_⟩
    let n := algebraMap K KC ∘ x.2.val
    have hn : conj ∘ n = n := funext fun _ => KC.conj_ofK _
    change ((f x).map conj).mulVec n = 0
    rw [← hn]
    funext j
    rw [← RingHom.map_mulVec, e]
    exact map_zero _
  tube j l := by
    obtain ⟨_, _, a, b, e⟩ := h.tube j l
    exact ⟨_, _, fiber_conj a, fiber_conj b, funext₂ fun t x =>
      (congrArg conj (congrFun (congrFun e t) x)).trans (map_add _ _ _)⟩

theorem odd_iff [TorusTheory] (hw : IntWord w) : OddWord w ↔ UnevenWord w := by
  rw [← Phase.red_single (i := 0), (Phase.label_single.mpr hw).red_iff]
  exact not_congr Phase.single_wave_deck_one

theorem odd_neg [TorusTheory] (h : OddWord w) : OddWord (-w) := by
  rw [← Phase.red_single (i := 0), Phase.Red, Phase.single_neg, Phase.neg_wave]
  rw [show (Phase.single 0 w).wave Phase.deck = -1 from Phase.red_single.mpr h, inv_neg_one]

theorem Here.split (h : Here P k i U) (s : (P.c i).Shot w) :
    (P.c i).Positive w ∨ (P.c i).Positive (-w) :=
  (h.valid.grid i h.active).basic.pos_or_neg s

theorem negative {C : Canopy} (s : C.Positive w) : ¬ C.Positive (-w) := by
  rintro ⟨_, h⟩
  rw [Canopy.neg_F] at h
  exact (neg_neg_of_pos s.2).not_gt h

theorem Here.packets [WallTheory] (h : Here P k i U) (s : (P.c i).Positive w) :
    MarkPackets (P.g.q i) (P.g.u i) P.p U ((P.c i).row false w)
      ((P.c i).row (P.useExt i) w) :=
  mark_packets _ (tierSmall h.valid).1 h.narrowP (h.ready.rowPair s)

/-! ## Admissibility -/

omit [Loom] in
theorem conj_zero : wconj 0 = 0 :=
  funext fun _ => map_zero conjPanel

private def Visible (P : Plan) (i : Site) (w : Word) (f : WallFn) : Prop :=
  P.g.u i ≠ 0 ∧ (P.c i).Shot w ∧ OddWord w ∧ Ribbon P i w f ∧ wEven f

variable [TorusTheory]

private theorem Visible.rev {f} (h : Visible P i w f) : Visible P i (-w) (wconj f) :=
  let ⟨hi, s, o, r, e⟩ := h
  ⟨hi, s.neg, odd_neg o, ribbon_conj r, fun t x => congrArg conjPanel (e t x)⟩

variable [FitTheory] [WallTheory]
variable (hp : P.Valid k) (hx : P.Cargo X)
include hp hx

private theorem pane_visible (hz : X i w ≠ 0) :
    Visible P i w (pane P X i w) := by
  have hi := (entry hx hz).1
  obtain ⟨U, h⟩ := here hp hi
  have s := (hx.tight.site i).shot hz
  have o := (hx.tight.site i).odd hz
  have m := h.packets s
  have y := (slug_cargo hp hx i).tight.site i
  rw [pane_mark]
  exact ⟨hi, s.1, (odd_iff s.1.1.int).mpr o, m.mark_tube (y.tube w),
    (m.mark_even (y.tube w)).mpr (y.flip w)⟩

variable [InstallTheory] [TT.KTheory] [IntegrationTheory] [GenericTheory] [KIPTheory]

theorem pick_send_pos (s : (P.c i).Positive w) :
    pick (P.g.send X) i w = pane P X i w := by
  have z : X i (-w) = 0 := not_ne_iff.mp (mt (hx.tight.site i).shot (negative s))
  rw [pick_send hp hx i s.1.1.int, pane_zero z, conj_zero, add_zero]

private theorem pick_send_visible (hw : IntWord w) (hn : pick (P.g.send X) i w ≠ 0) :
    Visible P i w (pick (P.g.send X) i w) := by
  by_cases hz : X i w = 0
  · rw [pick_send hp hx i hw, pane_zero hz, zero_add] at hn ⊢
    have h : X i (-w) ≠ 0 := fun z => hn (by rw [pane_zero z, conj_zero])
    simpa only [neg_neg] using (pane_visible hp hx h).rev
  rw [pick_send_pos hp hx ((hx.tight.site i).shot hz)]
  exact pane_visible hp hx hz

private theorem slug_eq (s : (P.c i).Positive w) (hi : P.g.u i ≠ 0) :
    markInv (P.g.q i) (P.g.u i) (pick (P.g.send X) i w) = slug P X i i w := by
  obtain ⟨_, h⟩ := here hp hi
  rw [pick_send_pos hp hx s, pane_mark]
  exact (h.packets s).inv_mark (((slug_cargo hp hx i).tight.site i).tube w)

theorem send_inj {Y} (hy : P.Cargo Y) (e : P.g.send X = P.g.send Y) : X = Y := by
  funext i w
  by_cases hi : P.g.u i = 0
  · rw [hx.absent i hi, hy.absent i hi]
  by_cases s : (P.c i).Positive w
  · obtain ⟨_, h⟩ := here hp hi
    refine smul_right_injective _ h.root.ne_zero ?_
    change slug P X i i w = slug P Y i i w
    rw [← slug_eq hp hx s hi, e, slug_eq hp hy s hi]
  rw [not_ne_iff.mp (mt (hx.tight.site i).shot s), not_ne_iff.mp (mt (hy.tight.site i).shot s)]

variable [FaceWallTheory]

theorem send : P.Tender k (P.g.send X) := by
  obtain ⟨_, s⟩ := sails hp hx
  refine (Plan.Signal.of_signalCoeff hp ?_ ?_ ?_ ?_
    (send_price hp hx (s.price () (Set.mem_univ _)))).tender
  · exact fun x θ l hl => congrArg (Grav.kWallReal · x) (wave_per _ _ θ l hl)
  · exact joint_lifts (send_joint (Family.route_singleton.mpr hp) s) (Set.mem_univ ())
  · intro x
    simp only [send_render hp hx]
    exact ((Phase.order_render _).map glow).spectral
  · intro l hl hn
    obtain ⟨i, w, hw, rfl⟩ := not_not.mp (fun he => hn (send_else hp hx hl he))
    obtain ⟨hi, s', o, rest⟩ := pick_send_visible hp hx hw hn
    exact ⟨i, w, hi, s', o, rfl, rest⟩

omit hx in
theorem sendLaws : SendLaws P k where
  charted := charted hp
  wave := waving hp
  wave_price h p := (wave_price hp h p).mono (by zprice [hp.lower])
  send hx := send hp hx
  send_price h p := (send_price hp h p).mono (by zprice [hp.lower])
  send_zero := (send_link hp).zero (cargo_solid hp)
  send_add := (send_link hp).add
  send_sub := (send_link hp).sub (cargo_solid hp)
  send_neg := (send_link hp).neg
  send_smul := (send_link hp).smul
  send_inj hx hy := send_inj hp hx hy

end

/-! ## Infinitesimal actions -/

variable [FitTheory] {X : Bank}

private theorem phase_speed (hx : P.Cargo X) (φ) :
    HasDifZ (fun t : K => Bank.phase (t • φ) X) 0 1 (Bank.rPhase φ X) := by
  have rot (ψ) := hx.plain.rotation.hasDifZ_exp 0 ψ
  simp only [smul_zero, KS3.exp_zero, Bank.act_one] at rot
  have z : Bank.rPhase 0 X = 0 := by
    funext i w
    change (KC.I * ((0 : Word) ⬝ᵥ w : K)) • _ = 0
    rw [zero_dotProduct, KC.ofK_zero, mul_zero, zero_smul]
  have h := (rot 0).difZ
  simp only [smul_zero, z, add_zero] at h
  rw [(HasDifZ.const _).difZ] at h
  simpa only [← h, zero_add] using rot φ

variable [InstallTheory] [TorusTheory] [TT.KTheory]

private theorem slide (hp : P.Valid k) (hx : P.Cargo X) (φ) :
    P.g.send (Bank.rPhase φ X) = dPhase φ (P.g.send X) := by
  funext θ y
  refine (HasDifZ.difZ (f := fun z => P.g.send X z y) (x := θ) (v := φ) ?_).symm
  intro p
  have sol := cargo_solid hp
  have L := send_link hp
  obtain ⟨r, hr⟩ := phase_speed hx φ (p + dues k)
  refine ⟨r, fun t ht hn => ?_⟩
  have e := hr t ht hn
  rw [smul_eq_mul, mul_one, zero_add] at e
  have pt := hx.retain.phase (t • φ)
  have p0 := hx.retain.phase ((0 : K) • φ)
  have d := sol.sub pt p0
  have s := sol.smul d t⁻¹
  have v := hx.retain.freq φ
  have b := send_price hp (sol.sub s v) e
  rw [add_sub_cancel_right, L.sub sol s v, L.smul d, L.sub sol pt p0] at b
  have shift (u) : P.g.send (Bank.phase u X) θ = P.g.send X (θ+u) :=
    congrArg Grav.kWallReal (wave_phase ..)
  simpa only [Pi.sub_apply, Pi.smul_apply, shift, zero_smul, add_zero] using b θ y

variable [WallMotionTheory] [IntegrationTheory] [GenericTheory] [KIPTheory]

private theorem minus_clock (hp : P.Valid k) (hx : P.Cargo X) :
    P.g.send (Bank.rTime P.g X) = -wTime (P.g.send X) := by
  rw [← neg_eq_iff_eq_neg, ← (send_link hp).neg (hx.retain.time hp.reg)]
  funext θ y
  change Grav.kWallReal ((waveMap P.g (-_)) θ) y = _
  rw [map_neg, Pi.neg_apply]
  change Grav.kWallReal (-P.g.wave _ _) y = _
  rw [wave_time hp hx θ, ← neg_smul]
  exact kWallReal_energy (wave_pos hp hx θ).1 y

private theorem minus_turn (hp : P.Valid k) (hx : P.Cargo X) (b) :
    P.g.send (Bank.rTurn b X) = -wAxle b (P.g.send X) := by
  rw [← neg_eq_iff_eq_neg, ← (send_link hp).neg (hx.retain.spin b)]
  funext θ y
  change Grav.kWallReal ((waveMap P.g (-_)) θ) y = _
  rw [map_neg, Pi.neg_apply]
  change Grav.kWallReal (-P.g.wave _ _) y = _
  rw [wave_turn hp hx b θ, ← neg_smul, neg_neg]
  exact kWallReal_ang (wave_pos hp hx θ).1 b y

theorem actionLaws (hp : P.Valid k) : ActionLaws P where
  send_rTime := minus_clock hp
  send_rPhase := slide hp
  send_rTurn := minus_turn hp
  detune hx σ :=
    have s := cargo_solid hp
    s.add (s.sub (s.smul (hx.retain.time hp.reg) _) (hx.retain.spin σ.Ω)) (hx.retain.freq σ.ν)
  send_detune hx σ := by
    have s := cargo_solid hp
    have L := send_link hp
    have a := hx.retain.time hp.reg
    have b := s.smul a σ.d0
    have c := hx.retain.spin σ.Ω
    rw [Bank.detune, L.add (s.sub b c) (hx.retain.freq _), L.sub s b c, L.smul a,
      minus_clock hp hx, minus_turn hp hx, slide hp hx, smul_neg, neg_smul, sub_neg_eq_add]
  wave_kg := wave_kg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Load
