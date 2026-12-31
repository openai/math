module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseActionAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTorusTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanShell
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Wrap.RadiationCup
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CanvasDeliver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.PictureTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.TidyTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneLinearAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseActionFGTheory

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Trim
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseDetuneSlide
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Radio bench tests

Parts of BoxTheory.

* Get payload and station data for use in a high band.
* Wall test: on a variation not driving the wall, being clean is
  equivalent to just vanishing first and second coefficients and
  tracefree cubic.
* Service: fit surgery; getting charges; impulse and patch.

# Packet permanence

Pass packets and single legs through the field equation. We
get a simple module closure statement: batch scalars are an
additive group; multiply them by stable scalars; then all
linearized polynomial operations with state coefficients
stable give batch outputs. The polynomial bookkeeping already
done with losses works for this too: a comparison at cost
zero will say "equal, stable"; a comparison at cost one says
"difference of batch type".

Division to convert to the actual source density is automatic
for batch operations at the wall if we know smoothness there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Wrap

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

section

open ZoomCalc Ext Wave Wave.Lab Kin Kiosk
open scoped Matrix FastAdd

-- These proofs are for assembling the final theory; don't optimize
-- instance lists within a group.

set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Loom]

/-! ## Wall test -/

theorem wall_shell (t : K) (w : KS2) : ktx t w.val ∈ shell 1 1 := by
  have hw : krad w.val = 1 := by
    exact (sq_eq_sq₀ (krad_nonneg _) zero_le_one).mp (by rw [krad_sq, one_pow]; exact w.property)
  simp [shell]
  change krad (ksp _) = _
  simpa using hw

section Wall
variable [ArcTheory] [ElemTheory] [GenericTheory] [TorusTheory]
variable [ADS.Cal.ZoomTheory] [Collar.Theory]

theorem clean_iff {σ R g h} (hg : FitG σ R g) (hz : dDrive σ h = 0) :
    CleanVar σ.ν g h ↔ coef 1 h = 0 ∧ coef 2 h = 0 ∧
      ∀ θ x, EE.pair (coef 0 g θ x)⁻¹ (coef 3 h θ x) = 0 := by
  have h0 := (Brush.inert_zero_iff hg.pos _).mp hz
  have hw (θ t) (w : KS2) : FG.wall (stamp σ.ν h θ) t w.val = 0 := by
    rw [← FG.coef_zero, coef_stamp]
    exact congrFun (congrFun h0 _) (t,w)
  have Test (θ t) (w : KS2) :
      let φ := θ + t • σ.ν
      FG.CleanVar (stamp σ.ν g θ) (stamp σ.ν h θ) t w.val ↔
        coef 1 h φ (t,w) = 0 ∧ coef 2 h φ (t,w) = 0 ∧
        EE.pair (coef 0 g φ (t,w))⁻¹ (coef 3 h φ (t,w)) = 0 := by
    obtain ⟨r,hr,hrad⟩ := hg.radial
    have hx := wall_shell t w
    have hrad' : FG.Radial (stamp σ.ν g θ) (ktx t w.val) :=
      hrad _ _ ⟨hr.2.le.trans hx.1,hx.2⟩
    let G := stamp σ.ν g θ
    let H := stamp σ.ν h θ
    have ez : FG.dTarget (FG.wall G) (FG.wall H) t w.val = 0 := by
      refine FG.dTarget_zero w.property
        (FG.nice_wall (hg.wall_smooth.nice_stamp _ _ hx)) ?_
        (.of_forall fun s n hn => hw θ s ⟨n, hn⟩)
      rw [hrad'.det_wall w.property]
      exact hg.det _ _ ⟨hg.radii.2.le.trans hx.1,hx.2⟩
    have ee : EE.pair (EE.linInv (FG.wall G t w.val)⁻¹ (FG.wall H t w.val))
        (FG.coef 3 G t w.val) = 0 := by
      dsimp only [H]
      rw [hw θ t w]
      simp [EE.linInv, EE.raise, EE.pair]
    dsimp only [G, H] at ez ee
    constructor
    · rintro ⟨a,b,c⟩
      rw [ee, add_zero, ← FG.coef_zero] at c
      exact ⟨a,b.trans ez,c⟩
    · rintro ⟨a,b,c⟩
      exact ⟨a, b.trans ez.symm, by rw [ee, add_zero, ← FG.coef_zero]; exact c⟩
  constructor
  · intro hh
    have A (φ) (x : K × KS2) := (Test (φ - x.1 • σ.ν) x.1 x.2).mp (hh _ _ _)
    simp only [sub_add_cancel, Prod.mk.eta] at A
    exact ⟨funext fun p => funext fun x => (A p x).1,
      funext fun p => funext fun x => (A p x).2.1, fun p x => (A p x).2.2⟩
  · rintro ⟨a,b,c⟩ θ t w
    exact (Test θ t w).mpr ⟨by rw [a]; rfl, by rw [b]; rfl, c _ _⟩

variable [LinearTheory] [KShellTheory]

/-- Fit variation from just its wall jet. -/
theorem taWall {σ g} {h : Burden}
    (hg : FitG σ gate g) (hn : NeatB ftn h)
    (hrad : ∃ u ∈ Set.Ioo gate 1, radialVar h.1 u)
    (h0 : coef 0 h.1 = 0) (h1 : coef 1 h.1 = 0) (h2 : coef 2 h.1 = 0)
    (h3 : ∀ θ x, EE.pair (coef 0 g θ x)⁻¹ (coef 3 h.1 θ x) = 0) :
    FitH σ gate h.1 ∧ CleanVar σ.ν g h.1 ∧ dDrive σ h.1 = 0 := by
  have hz : dDrive σ h.1 = 0 := (Brush.inert_zero_iff hg.pos _).mpr h0
  have hzero : FitH σ gate 0 := .zero hg.pos hg.radii.1 hg.radii.2
  refine ⟨⟨hn.smooth, hg.radii, hg.pos, hn.symm, hn.deck, hn.invt, hrad, h1, ?_, ?_⟩,
    (clean_iff hg hz).mpr ⟨h1,h2,h3⟩, hz⟩
  · rw [hz, ← dDrive_zero σ]
    exact hzero.atf
  · rw [hz, ← dDrive_zero σ]
    exact hzero.odd

theorem taOff {σ g r} {h : Burden} (hg : FitG σ gate g) (hn : NeatB ftn h)
    (hr : r < 1) (off : ∀ θ x, x ∈ shell r 1 → h.1 θ x = 0) :
    FitH σ gate h.1 ∧ CleanVar σ.ν g h.1 ∧ dDrive σ h.1 = 0 ∧ dmom σ g h.1 = 0 := by
  obtain ⟨u,hlo,hhi⟩ := exists_between (max_lt hr hg.radii.2)
  rw [max_lt_iff] at hlo
  have hz (θ x) (hx : x ∈ shell u 1) := off θ x ⟨hlo.1.le.trans hx.1,hx.2⟩
  have rd : radialVar h.1 u := by
    intro θ x hx
    rw [FG.RadialVar, hz _ _ hx, Matrix.zero_mulVec]
  have sync : Synced Eq h.1 0 u 1 :=
    synced_eq (hg.radii.1.trans hlo.2.le) hhi
      (hn.smooth.mono fun _ hx => ⟨hlo.2.le.trans hx.1,hx.2⟩) .zero (fun θ x => hz θ x)
  have ec (n) : coef n h.1 = coef n 0 := funext fun _ => sync.coef n rfl
  have c (n) := (ec n).trans (coef_linear n).zero
  obtain ⟨hf,hc,hz⟩ := taWall hg hn ⟨u,⟨hlo.2,hhi⟩,rd⟩ (c 0) (c 1) (c 2)
    (by rw [c]; simp [EE.pair])
  refine ⟨hf,hc,hz,?_⟩
  rw [← (dmom_linear σ g).zero]
  unfold dmom
  rw [hz, dDrive_zero, ec]

theorem frame0 (w : KS2) : Price 0 (Collar.frame 0 w.val) := by
  have hw := KSph.price_iff.mp (KSph.price_zero w)
  have hp : Price 0 (Collar.proj w.val) :=
    Price.one.sub (fun i j => (hw i).mul_at_unit (hw j))
  rw [Collar.frame, show Collar.rad (0 : K) = 1 by norm_num [Collar.rad],
    show Collar.slope (0 : K) = -1 by norm_num [Collar.slope], one_smul, neg_one_smul]
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [Collar.block_zero, Collar.block_succ, Collar.put_zero, Collar.put_succ]
  · exact Price.zero
  · exact hw _
  · exact (hw _).neg
  · exact hp _ _

theorem wall_fee {σ : Speed} {v} {h : LabTen} (hs : High 0 σ)
    (hh : ∀ θ x, x ∈ shell 1 1 → Price v (h θ x)) (θ x) :
    Price v (dDrive σ h θ x) := by
  have pf (w : KS2) (t) : Price v (FG.pack (h θ) 0 t w.val) := by
    have he : Collar.pt 0 t w.val = ktx t w.val := by
      rw [Collar.pt, show Collar.rad (0 : K) = 1 by norm_num [Collar.rad], one_smul]; rfl
    rw [FG.pack]
    rw [he, show Collar.co (0 : K) = 1 by simp [Collar.co], one_pow, one_smul]
    change Price _ ((Collar.frame 0 w.val)ᵀ * _ * Collar.frame 0 w.val)
    zprice [frame0 w, hh θ _ (wall_shell t w)]
  have pg : Price v (coef 0 h θ x) := by
    rw [coef, FG.coef_zero]
    exact fun i j => pf x.2 x.1 i.succ j.succ
  dsimp only [dDrive, inert]
  zprice [pg,(Echo.Trim.wCo_crate hs x.2).inv.price]

/-! ## Station tests -/

variable [Tidy] [Solo] [Feedback] [Portal]
variable [SoloTheory] [PictureTheory] [TidyTheory] [CollarTheory] [PayloadTheory]
variable [HearTheory] [HearReelTheory]

namespace Tests

variable {R : Radio} (hr : R.OK)
include hr

theorem cast : Cast R.q R.k R.P R.reg R.baton R.act :=
  (SoloTheory.soloed hr.enabled).cast

theorem axes : R.baton.Q = R.Q := (cast hr).axes

theorem picture : Picture R.q R.range 13 R.reg R.baton R.act := by
  rw [Radio.range, ← axes hr]
  exact (cast hr).picture

theorem valid : R.range.Valid 13 := (picture hr).valid

theorem quiet : Quiet R.panel R.σ R.Q R.state R.χ := by
  rw [← axes hr]
  exact (SoloTheory.soloed hr.enabled).quiet

theorem payload : Payload R.stage R.reg R.g R.q := by
  have h := hr.enabled.payload hr.ceiling hr.present hr.primary hr.era (quiet hr).axes.1
    (by change Price _ (R.Q - R.Q); rw [sub_self]; exact Price.zero)
  rw [SoloTheory.grow_eq] at h
  exact h

theorem det (θ x) : x ∈ shell gate 1 → ExactPrice 0 (R.g θ x).det :=
  (SoloTheory.soloed hr.enabled).det θ x

theorem full : R.range.Full 13 0 R.g := (picture hr).full

theorem speed : High 0 R.σ :=
  hr.enabled.speed.high (by price [])

theorem single : (R.range.single R.σ).Valid 13 := (valid hr).valid_single (speed hr).price

omit hr in theorem mass : Hear.Mass ftn := Or.inl rfl

theorem rhoD {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B]
    {v} {H : TField A} (hf : R.range.Full 13 v H) (i) :
    R.range.Full 13 (v - s 409) (fun θ x => rhoDisk x • D R.σ.ν i H θ x) := by
  have hk : 2 * R.k ≤ s 409 := by price [hr.ceiling]
  have hw : R.q.width ≤ s 409 := by price [hr.enabled.worthy.width_hi]
  exact ((hf.field_single (valid hr) mass R.σ).rhoD
    (single hr) mass hk (fun _ => hw) i).eval (single hr) mass () trivial

theorem lapse : Price (lumen/4) (Screen.lapse R.reg - 1) :=
  (TidyTheory.response hr.enabled.toBaseDoor).lapse_diff.mono (by price [hr.ceiling])

theorem omega : Price 0 R.baton.omega :=
  (cast hr).scale.price.mono (by price [])

theorem near : Cost (lumen / 4) (R.station - restPair R.q) := by
  obtain ⟨a,b⟩ := PictureTheory.pilot hr.enabled.worthy (picture hr) (lapse hr) (omega hr)
  rw [axes hr] at a
  refine ⟨fun x hx => a x ⟨hx.1,?_⟩, fun p => b p.1 p.2⟩
  zprice +sign [hx.1,hx.2]

theorem clear : Reliable R.q cycle R.station ∧ Yaw R.P.p R.station ∧
    ∀ t, R.Clear t (Hear.scanWidth R.P t) := by
  have a := (full hr).mantle.inner (valid hr)
  obtain ⟨_,b,y,scan⟩ := (valid hr).knows_cabin_iff.mp (picture hr).knows
  refine ⟨⟨(quiet hr).wide, ⟨a.cost, b⟩,
    fun x hx => ((near hr).bulk x hx).high (by price [])⟩,
    ⟨a.yaw,y⟩, fun t => ⟨⟨a.scan t,scan t⟩, ?_⟩⟩
  obtain ⟨mf,ch,_⟩ := hr.enabled.present _ rfl
  have D : disc (life + Hear.scanWidth R.P t) (ftn*t) ⊆ Hear.timeDisc R.P (ftn*t) := by
    intro y hy
    have hh : y / ftn ∈ disc (Hear.scanWidth R.P t) t := by
      change High _ (_ - _)
      rw [div_sub' mass_pos.ne']
      zprice [show High (life + Hear.scanWidth R.P t) (y-ftn*t) from hy]
    have h' := ((valid hr).scan_disc _ _).mp hh
    rwa [mul_div_cancel₀ _ mass_pos.ne'] at h'
  refine ⟨(ch.wide _).mono (fun y hy => Or.inl (D hy)), ?_⟩
  intro M e i
  cases show some R.marks = some M from e
  exact ((mf.ticks_sync i).wide _).mono fun y hy => Or.inl (D hy)

theorem lower (t) : -life ≤ Hear.scanWidth R.P t := by
  have S := hr.enabled.valid.strip
  have h := S.bound (ftn*t)
  unfold Echo.Box.cap at h
  have hv : Price 0 (R.P.s.L (ftn*t)) := by zprice +sign [h,S.pos (ftn*t)]
  unfold Hear.scanWidth
  price [hr.enabled.valid.tier.1, EReal.toReal_nonneg (price_iff_valZ.mp hv)]

theorem clear_low (t) : R.Clear t (s 410 - life) := by
  have h := (clear hr).2.2 t
  have le : Hear.scanWidth R.P t ≤ s 410 - life := by
    calc
      _ ≤ 2*R.k - life := (valid hr).scanWidth_le t
      _ ≤ _ := by price [hr.ceiling]
  exact ⟨h.scan.mono le, sig_mono h.sig le⟩

theorem ledger : Ledger R.panel R.σ R.Q R.state :=
  CollarTheory.ledger (quiet hr).toInside

theorem fixed_zero : R.Fixed 0 := by
  refine ⟨(ledger hr).tangent_zero, ?_, (dmom_linear _ _).zero,dDrive_zero _⟩
  intro θ x _
  exact Matrix.zero_mulVec _

theorem fixed_add {h k} (a : R.Fixed h) (b : R.Fixed k) : R.Fixed (h+k) := by
  have c : Tangent R.panel _ _ _ h := a.tangent
  have d : Tangent R.panel _ _ _ k := b.tangent
  refine ⟨(ledger hr).tangent_add c d, ?_, ?_, ?_⟩
  · intro θ x hx
    rw [FG.RadialVar, Prod.fst_add, Pi.add_apply, Pi.add_apply, Matrix.add_mulVec]
    rw [a.radial θ x hx, b.radial θ x hx, add_zero]
  · rw [Prod.fst_add, (dmom_linear _ _).add c.fit.wall_smooth d.fit.wall_smooth,
      a.mom, b.mom, add_zero]
  · rw [Prod.fst_add, dDrive_add, a.drive,b.drive,add_zero]

theorem tested
    (inv : R.range.Full 13 0 (fun θ x => (R.g θ x)⁻¹))
    (vol : R.range.Full 13 0 (fun θ => EE.Spot.vol (R.g θ)))
    (expand : ∀ {T : BandSpec} {H}, T.OK → Parcel R.stage T H → Parcel R.stage T (R.spread H)) :
    R.Tested where
  axes := axes hr
  cast := cast hr
  picture := picture hr
  valid := valid hr
  quiet := quiet hr
  payload := payload hr
  stage := (payload hr).ready
  full := full hr
  knows := (picture hr).knows
  det := det hr
  inv := inv
  vol := vol
  rhoD i := by simpa only [zero_sub] using rhoD hr (full hr) i
  expand := expand
  lapse := lapse hr
  omega := omega hr
  reliable := (clear hr).1
  near := near hr
  yaw := (clear hr).2.1
  clear := clear_low hr
  clear' := (clear hr).2.2
  lower := lower hr
  clean_iff hz := clean_iff (quiet hr).fit hz
  price_drive hh := wall_fee (speed hr) hh
  fixed_zero := fixed_zero hr
  fixed_add := fixed_add hr

end Tests
end Wall

/-! ## Unrolling parity -/

theorem parity_eq : AxK.parityM = mirDisk := by
  rw [AxK.parityM, keta, mirDisk, Matrix.diagonal_neg]
  congr 1
  funext i
  cases i using Fin.cases <;> simp

variable [BridgeTheory]

theorem inv_mir {Q} (seat : Seating ftn Q) :
    mirDisk * (cabinMat Q)⁻¹ = (cabinMat Q)⁻¹ * mirDisk := by
  rw [(transfer seat).cabin_inv, mirDisk]
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
  have e (k : Fin 3) : AxK.dt k.succ = 0 := by fin_cases k <;> rfl
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [e]

theorem boxed_unroll {S : Stage} {T : BandSpec} (H : Handling S T)
    (seat : Seating ftn S.Q) {g : Inn} (hg : CompactF S T g) (sym : SymF g)
    (ev : EvenF g) (sh : ShortF 3.9 g) :
    Boxed S T (unroll S.Q g,0) := by
  have mem {x} (hx : x ∈ shell gate 1) (hy : AxK.srad x ≤ 2*ftn) :
      toCabin ftn S.Q x ∈ cabin := ((transfer seat).cabin_mem x).mpr ⟨hx.1,kspr x ▸ hy⟩
  refine H.make (H.parcel_unroll hg sh) H.zero.compact ?_ ?_ H.zero.neat.evenK
  · intro θ x hx
    dsimp
    rw [unroll]
    split
    · rename_i e
      apply Matrix.IsSymm.smul
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose,(sym _ (mem hx e)).eq, mul_assoc]
    · exact rfl
  · intro θ t x hx
    have cab : toCabin ftn S.Q (ktx t (-x)) =
        AxK.parity (toCabin ftn S.Q (ktx t x)) := by
      simp [(transfer seat).toCabin_eq, AxK.parity, Matrix.mulVec_neg]
    have z : kZ (ktx t (-x)) = kZ (ktx t x) := by
      unfold kZ KSph.factor; simp [show ∀ p, space p = ksp p from fun _ => rfl]
    have r : AxK.srad (ktx t (-x)) = AxK.srad (ktx t x) := by
      simp [kspr]
    have tr := congrArg Matrix.transpose (inv_mir seat)
    rw [Matrix.transpose_mul, Matrix.transpose_mul,
      show mirDiskᵀ = mirDisk from Matrix.diagonal_transpose _] at tr
    dsimp only
    simp only [unroll,z,r,cab]
    split
    · rename_i e
      rw [ev _ (mem hx e), parity_eq, Matrix.mul_smul, Matrix.smul_mul]
      simp only [← mul_assoc]
      rw [tr]
      simp only [mul_assoc]
      rw [inv_mir seat]
    · rw [mul_zero, zero_mul]

/-! ## Service -/

variable [Tidy] [Solo] [Feedback]

structure Bench (R : Radio) (T : BandSpec) : Prop where
  ok : R.OK
  band : T.OK
  lower : T.lower
  test : R.Tested
  useBox : Handling R.stage T

variable [BraceTheory] [TimeTestTheory] [CollarTheory] [RelayTheory] [WidthTheory]

namespace Bench
open scoped KArith

variable {R : Radio} {T : BandSpec} (B : Bench R T) {h : Burden}
include B

theorem ledger : Ledger R.panel R.σ R.Q R.state :=
  CollarTheory.ledger B.test.quiet.toInside

theorem cabinOps : CabinOps ftn R.Q :=
  cabin_ops B.ledger.seating CollarTheory.cabin_room

theorem console : Console R.panel R.station :=
  RelayTheory.console B.test.quiet.toInside.ready

theorem shape : R.q.Shape :=
  B.ok.enabled.worthy.toGood.toShape

theorem scan (t) : Scan t (s 410 - life) R.station := (B.test.clear t).scan

theorem sig (t) : SigScan R.panel R.χ t (s 410 - life) := (B.test.clear t).sig

theorem p : 0 ≤ R.stage.P.p :=
  le_trans (by norm_num) B.ok.enabled.valid.tier.1

theorem braceOps : BraceOps R.q cycle :=
  BraceTheory.ops B.shape (div_pos K.pi_pos mass_pos)

theorem atCabin (hh : Boxed R.stage T h) :
    DBraceAt R.q cycle R.station (here R.Q h) :=
  B.braceOps.lin B.test.reliable (B.useBox.wide hh)

theorem even (hh : Boxed R.stage T h) : EvenPair (here R.Q h) :=
  (B.cabinOps.dome (g := h.1) (a := h.2) hh.neat).2

theorem film (hh : Boxed R.stage T h) : Film R.stage T (here R.Q h) :=
  ⟨B.useBox.inner hh, hh.compact⟩

theorem filmF (hh : Boxed R.stage T h) : Film R.stage T (innerB ftn R.Q h) :=
  ⟨B.useBox.innerF hh, hh.compact⟩

theorem braceFilm (hh : Boxed R.stage T h) : Film R.stage T (R.brace h) :=
  Wrap.brace B.band B.lower (B.atCabin hh) B.scan (B.film hh) rfl B.shape.width B.p B.test.yaw

theorem boxed_fix (hh : Boxed R.stage T h) : Boxed R.stage T (R.fix h) := by
  have d := B.atCabin hh
  refine boxed_unroll B.useBox B.ledger.seating (B.braceFilm hh).bulk d.wide.sym
    (d.even B.ledger.even (B.even hh)).bulk ?_
  intro x hx hx'
  dsimp only [Radio.brace, dBrace, Pi.neg_apply]
  rw [BraceTheory.wing_short _ x hx (le_trans (by norm_num) hx'), neg_zero]

theorem inner_fix (h) : Same (here R.Q (R.fix h)) ((R.brace h).1, 0) :=
  ⟨fun x hx => B.useBox.inner_unroll (R.brace h).1 x hx, rfl⟩

omit B in theorem here_add (Q) (h k : Burden) :
    here Q (h+k) = here Q h + here Q k := by
  refine Prod.ext (funext fun x => ?_) rfl
  simp only [here, dome, Prod.fst_add, Kin.inner, Pi.add_apply, mul_add, add_mul, smul_add]

theorem fits_fix (h : Burden) : R.Fits (h + R.fix h) := by
  rw [Radio.Fits, here_add]
  intro t n
  rw [Prod.fst_add, Prod.snd_add, Pi.add_apply, (B.inner_fix h).1 (WidthTheory.face_mem t n),
    show (here R.Q (R.fix h)).2 = 0 from rfl, add_zero]
  exact B.braceOps.dfits R.station (here R.Q h) t n

theorem scan_rest (t) : Scan t (s 410 - life) (restPair R.q) := by
  refine ⟨fun y hy => ?_, fun n => Hol.const (Knob.point n stand)⟩
  have e : (fun u => (restPair R.q).1 (ktx u y)) = fun _ => R.q.g (ktx t y) := by
    funext u
    have hh := (B.shape.toric _ (.inl hy.1)).time (u-t)
    simpa [AxK.shiftT, restPair] using hh
  rw [e]
  exact .const _

@[expose] def kick (R : Radio) (h : Burden) :=
  dImpulse R.panel R.station R.χ (here R.Q h)

theorem step (hh : Boxed R.stage T h) :
    Differential R.panel R.station R.χ (here R.Q h) :=
  B.console.differential B.test.quiet.tone (B.useBox.wide hh)

theorem boxed_kick (hh : Boxed R.stage T h) :
    Boxed R.stage T (scale R.σ • outerB ftn R.Q (kick R h)) := by
  have d := B.step hh
  have sh : ShortF 3.9 (kick R h).1 := by
    intro x hx hx'
    refine d.short x hx (le_trans ?_ hx')
    change 3 + mon R.q.width ≤ _
    have hlt : mon R.q.width < 0.9 := by zprice +sign [B.ok.enabled.worthy.width_lo]
    karith [hlt]
  have film := differential B.band B.lower rfl B.p B.scan B.sig B.test.yaw d (B.film hh)
  refine B.useBox.smul ⟨B.useBox.outerF film.bulk sh, film.screen, B.cabinOps.outward
    d.wide.neat (d.even B.ledger.even (B.even hh)) sh (by norm_num)⟩ _

omit B in theorem op_eq (R : Radio) (h : Burden) :
    R.op h = R.bare h + scale R.σ • outerB ftn R.Q (kick R h) := rfl

theorem neat_op (ht : R.Tangent h) : NeatB ftn (R.op h) :=
  (B.ledger.residual B.test.quiet.tone).dLoad_neat ht

theorem neat_bare (hh : Boxed R.stage T h) (ht : R.Tangent h) :
    NeatB ftn (R.bare h) := by
  rw [eq_sub_of_add_eq (op_eq R h).symm]
  exact (burden_ops mass_pos CollarTheory.cabin_room).neat_sub
    (B.neat_op ht) (B.boxed_kick hh).neat

theorem cost {u} (hw : Weak u h) : Cost u (here R.Q h) := by
  have tr := transfer B.ledger.seating
  refine ⟨fun y hy => ?_, hw.screen⟩
  have hx := (tr.lab_mem y).mpr hy
  have hz := local_z (Cup.cabin_radius hx)
  dsimp only [here, dome, Kin.inner]
  zprice [hz,tr.cabin_price.1,hw.bulk 0 _ (Cup.sub hx)]

theorem tiny {v} (hh : Boxed R.stage T h) (hw : Weak (v-10*life) h) :
    Weak (v+life) (R.op h - R.bare h) := by
  have hc : Cost (PierceCost + (v - 10*life) - postage) (kick R h) :=
    (B.step hh).cost (B.ok.enabled.present _ rfl).2.2 (B.cost hw)
  have scale_fee : Price (-(2 * life)) (scale R.σ) := by
    unfold scale
    zprice [(Speed.price_iff.mp B.ok.enabled.speed).1]
  rw [op_eq, add_sub_cancel_left]
  constructor
  · intro θ x hx
    have tr := transfer B.ledger.seating
    rw [Prod.smul_fst, Pi.smul_apply, Pi.smul_apply]
    dsimp only [outerB, outerF]
    split
    · rename_i e
      have hx' : x ∈ cabinShell ftn := ⟨hx.1,kspr x ▸ e⟩
      zprice [scale_fee, hc.bulk _ ((tr.cabin_mem x).mpr hx'),
        local_z (Cup.cabin_radius hx'), tr.cabin_price.1]
    · rw [smul_zero]; exact Price.zero
  · intro p
    change Price _ (scale R.σ • readK (kick R h).2 p)
    zprice [scale_fee, hc.screen p]

variable [ArcTheory] [ElemTheory] [GenericTheory] [TorusTheory] [ADS.Cal.ZoomTheory]
  [Collar.Theory] [LinearTheory] [KShellTheory]

theorem service
    (res : ∀ h : Burden, Boxed R.stage T h → R.Tangent h → NeatB ftn (R.bare h) →
      Parcel R.stage T (linRes R.σ.ν R.g h.1)) :
    R.Service T := by
  have bare {h} (hh : Boxed R.stage T h) (ht : R.Tangent h) :
      Boxed R.stage T (R.bare h) := by
    have hn := B.neat_bare hh ht
    exact ⟨res h hh ht hn, (B.braceFilm hh).screen, hn⟩
  refine ⟨B.boxed_fix, B.inner_fix,B.fits_fix,?_,bare,?_,B.tiny,?_,?_,?_⟩
  · intro h r hh fit hr off
    obtain ⟨hf,hc,d,m⟩ := taOff B.test.quiet.fit hh.neat hr off
    exact ⟨⟨hf,hc,hh.neat,fit,B.useBox.wide hh⟩,m,d⟩
  · intro h hh ht
    rw [op_eq]
    exact B.useBox.add (bare hh ht) (B.boxed_kick hh)
  · intro f hf
    exact charges B.band B.lower
      (B.braceOps.lin B.test.reliable (B.useBox.wideF hf)) B.scan (B.filmF hf) B.shape.width
  · intro f hf
    exact charges B.band B.lower
      (B.braceOps.lin B.braceOps.rest (B.useBox.wideF hf)) B.scan_rest (B.filmF hf) B.shape.width
  · intro D want hc
    have hf := repair B.band B.lower rfl B.p B.scan B.sig B.test.yaw (B.console.repair want) hc
    exact ⟨hf.bulk,hf.screen⟩

end Bench

end

section

open ZoomCalc Ext Wave Wave.Lab Kin WAction
open scoped Matrix

/-! ## One ring -/

section
variable {A : Type} [CommRing A]

@[expose] def stable (P : AddSubgroup A) (x : A) : Prop :=
  ∀ y, y ∈ P → x*y ∈ P

@[expose] def board [Algebra ℚ A] (P : AddSubgroup A) (h : stable P EE.half) :
    EE.Rel A A where
  r n a b := (n = 0 → a = b ∧ stable P a) ∧ (n ≤ 1 → a - b ∈ P)
  mono e pq := ⟨fun l => e.1 (by omega), fun l => e.2 (pq.trans l)⟩
  add x y := by
    refine ⟨fun l => ⟨by rw [(x.1 l).1,(y.1 l).1], ?_⟩, fun l => ?_⟩
    · intro z hz; rw [add_mul]
      exact P.add_mem ((x.1 l).2 z hz) ((y.1 l).2 z hz)
    · rw [add_sub_add_comm]; exact P.add_mem (x.2 l) (y.2 l)
  neg x := by
    refine ⟨fun l => ⟨by rw [(x.1 l).1],?_⟩,fun l => ?_⟩
    · intro z hz; rw [neg_mul]; exact P.neg_mem ((x.1 l).2 _ hz)
    · rw [neg_sub_neg, ← neg_sub]; exact P.neg_mem (x.2 l)
  zero := ⟨fun _ => ⟨rfl,fun _ _ => by simp⟩,fun _ => by simp⟩
  one := ⟨fun _ => ⟨rfl,fun _ hy => by simpa using hy⟩,fun _ => by simp⟩
  half := ⟨fun _ => ⟨rfl,h⟩,fun _ => by simp⟩
  mul {p q a b c d} x y := by
    constructor
    · intro l
      obtain ⟨hx,hx'⟩ := x.1 (by omega)
      obtain ⟨hy,hy'⟩ := y.1 (by omega)
      refine ⟨by rw [hx,hy],fun z hz => ?_⟩
      rw [mul_assoc]; exact hx' _ (hy' z hz)
    · intro l
      rcases show p = 0 ∨ q = 0 by omega with e|e
      · rw [← (x.1 e).1, ← mul_sub]
        exact (x.1 e).2 _ (y.2 (by omega))
      · rw [← (y.1 e).1, ← sub_mul,mul_comm]
        exact (y.1 e).2 _ (x.2 (by omega))

variable [Algebra ℚ A] {P : AddSubgroup A} {h : stable P EE.half}

theorem board_zero {x : A} (hx : stable P x) : (board P h).r 0 x x :=
  ⟨fun _ => ⟨rfl,hx⟩,fun _ => by simp⟩
theorem board_one {x : A} : (board P h).r 1 x 0 ↔ x ∈ P := by
  simp [board]

end

/-! ## Scalar fields -/

variable [Request] [Design] [Block] [Loom]

namespace Line

variable (ν : Phase)

abbrev I := Fin 4

@[expose] def sheet (g : LabTen) (a b : I) : TField K := fun θ x => g θ x a b

@[expose] def j (g : LabTen) : Raw.MJ I (TField K) :=
  (Matrix.of (sheet g),
    fun i => Matrix.of (fun a b => D ν i (sheet g a b)),
    fun i j => Matrix.of (fun a b => D ν i (D ν j (sheet g a b))))

@[expose] def z : TField K := fun _ => kZ

@[expose] def wt : Raw.MJ I (TField K) → Raw.MJ I (TField K) :=
  Raw.weight z (fun i => D ν i z) (Matrix.of (fun i j => D ν i (D ν j z)))

@[expose] def state (g : LabTen) : Raw.State I (TField K) :=
  (wt ν (j ν g), Matrix.of (sheet (fun θ x => (g θ x)⁻¹)), fun θ => EE.Spot.vol (g θ))

variable (θ : Phase) (x : KV 4)

/-- Evaluation with stamp already applied. -/
@[expose] def ev : TField K →+* K where
  toFun f := stamp ν f θ x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem jet_pt (g : LabTen) :
    (EE.Rel.graph (ev ν θ x)).jet 0 0 (j ν g) (jet (stamp ν g θ) x) := by
  refine ⟨fun _ _ => rfl, fun i a b => ?_, fun i j a b => ?_⟩
  · change stamp ν (D ν i (sheet g a b)) θ x = _
    rw [stamp_D]; rfl
  · change stamp ν (D ν i (D ν j (sheet g a b))) θ x = _
    rw [stamp_D,stamp_D]; rfl

theorem wt_pt (g : LabTen) :
    (EE.Rel.graph (ev ν θ x)).jet 0 0 (wt ν (j ν g)) (wjet kZ (stamp ν g θ) x) := by
  refine EE.Rel.weight _ (q := 0) ?_ (fun i => ?_) (fun i j => ?_) (jet_pt ν θ x g)
  · rfl
  · change stamp ν (D ν i z) θ x = _
    rw [stamp_D]; rfl
  · change stamp ν (D ν i (D ν j z)) θ x = _
    rw [stamp_D,stamp_D]; rfl

theorem state_pt (g : LabTen) :
    (EE.Rel.graph (ev ν θ x)).state 0 0 (state ν g)
      (data kZ (EE.Spot.vol (stamp ν g θ)) (stamp ν g θ) x) :=
  ⟨wt_pt ν θ x g, fun _ _ => rfl,rfl⟩

theorem dS_pt (g h : LabTen) (a b : I) :
    sheet (Lab.dS ν g h) a b = Raw.dT .den (state ν g) (wt ν (j ν h)) a b := by
  funext p x
  have e := EE.Rel.dT _ .den (state_pt ν (p-x 0 • ν) x g) (wt_pt ν (p-x 0 • ν) x h) a b
  change Raw.dT _ (state ν g) _ _ _ (p-x 0 • ν + x 0 • ν) x = _ at e
  rw [sub_add_cancel] at e
  exact e.symm

end Line

/-! ## Stable coefficients -/

section
variable [Tidy] [Solo]

structure Stock (R : Radio) : Prop where
  ok : R.OK
  stage : R.stage.OK
  valid : R.range.Valid 13
  full : R.range.Full 13 0 R.g
  inv : R.range.Full 13 0 (fun θ x => (R.g θ x)⁻¹)
  vol : R.range.Full 13 0 (fun θ => EE.Spot.vol (R.g θ))

namespace Stock

variable {R : Radio}

theorem from_test [Kiosk.Feedback] (hr : R.OK) (test : R.Tested) : Stock R :=
  ⟨hr,test.stage,test.valid,test.full,test.inv,test.vol⟩

-- Internal lemmas with common instances

set_option linter.unusedSectionVars false

variable [ParcelTheory] [HearTheory] [Portal] [PayloadTheory]

variable (S : Stock R)
include S

theorem single : (R.range.single R.σ).Valid 13 :=
  S.valid.valid_single (S.ok.enabled.speed.mono (by price []))

section
variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B]

omit S in theorem mass : Hear.Mass ftn := Or.inl rfl

theorem singleton {v} {f : TField A} :
    (R.range.single R.σ).Full 13 v (fun _ => f) ↔ R.range.Full 13 v f :=
  ⟨fun h => h.eval S.single mass () trivial,
    fun h => h.field_single S.valid mass R.σ⟩

theorem z : R.range.Full 13 0 Line.z :=
  S.singleton.mp (Scope.FieldOK.zCoord S.single mass)

theorem diff {v} {f : TField A} (hf : R.range.Full 13 v f) (i) :
    R.range.Full 13 (-life + (0 + (v - s 409))) (D R.σ.ν i f) := by
  have hk : 2 * R.k ≤ s 409 := by price [S.ok.ceiling]
  have hw : R.q.width ≤ s 409 := by price [S.ok.enabled.worthy.width_hi]
  have hd := (S.singleton.mpr hf).rhoD S.single mass hk (fun _ => hw) i
  have h₀ := (Scope.FieldOK.mass_ratio S.single mass).smul hd S.single mass
  have hm := Scope.FieldOK.const S.single mass (show Price (-life) ftn⁻¹ by zprice [])
  refine S.singleton.mp ((hm.smul h₀ S.single mass).congr S.single mass ?_)
  intro _ _ θ x hx
  rw [smul_smul _ (rhoDisk x), div_mul_cancel₀ _ hx.1.1.ne', inv_smul_smul₀ mass_pos.ne']
  rfl

theorem sheet {v} {g : LabTen} (hg : R.range.Full 13 v g) (a b) :
    R.range.Full 13 v (Line.sheet g a b) :=
  let L : KMat 4 4 →ₗ[K] K := ⟨⟨fun m => m a b, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  S.singleton.mp ((S.singleton.mpr hg).linear S.single mass L (fun _ hp => hp a b))

theorem linseed {v} {f : TField A} (hf : R.range.Full 13 v f) :
    Linseed R.stage f :=
  PayloadTheory.linseed hf S.valid S.ok.ceiling S.stage

end

variable {T : BandSpec} (ht : T.OK) (o : Option Echo.Rays.Dir)
include ht

@[expose] def pile : AddSubgroup (TField K) where
  carrier := {f | Batch R.stage T o f}
  add_mem' h k := Batch.add h k S.stage ht
  neg_mem' h := Batch.neg h S.stage ht
  zero_mem' := Batch.zero S.stage ht

@[expose] def chart : EE.Rel (TField K) (TField K) :=
  board (S.pile ht o) (fun _ hy => Batch.const_smul hy S.stage ht (EE.half : K))

theorem slow {v f} (hf : R.range.Full 13 v f) :
    (S.chart ht o).r 0 f f :=
  board_zero (fun _ hy => Batch.smul hy (S.linseed hf) S.stage ht)

theorem fast {f} : (S.chart ht o).r 1 f 0 ↔ Batch R.stage T o f := board_one

theorem weighted {p h k} (hh : (S.chart ht o).jet 0 p h k) :
    (S.chart ht o).jet 0 p (Line.wt R.σ.ν h) (Line.wt R.σ.ν k) :=
  EE.Rel.weight _ (S.slow ht o S.z)
    (fun i => S.slow ht o (S.diff S.z i))
    (fun i j => S.slow ht o (S.diff (S.diff S.z j) i)) hh

theorem state :
    (S.chart ht o).state 0 0 (Line.state R.σ.ν R.g) (Line.state R.σ.ν R.g) := by
  refine ⟨S.weighted ht o ?_, fun a b => S.slow ht o (S.sheet S.inv a b), S.slow ht o S.vol⟩
  exact ⟨fun a b => S.slow ht o (S.sheet S.full a b),
    fun i a b => S.slow ht o (S.diff (S.sheet S.full a b) i),
    fun i j a b => S.slow ht o (S.diff (S.diff (S.sheet S.full a b) j) i)⟩

variable {o} {h : LabTen}

theorem jet (hh : Batch R.stage T o h) :
    (S.chart ht o).jet 0 1 (Line.j R.σ.ν h) 0 := by
  have e := hh.entry S.stage ht
  exact ⟨fun a b => (S.fast ht o).mpr (e a b),
    fun i a b => (S.fast ht o).mpr ((e a b).D S.stage ht i),
    fun i j a b => (S.fast ht o).mpr (((e a b).D S.stage ht j).D S.stage ht i)⟩

theorem dS (hh : Batch R.stage T o h) : Batch R.stage T o (Lab.dS R.σ.ν R.g h) := by
  refine Batch.matrix S.stage ht (fun a b => (S.fast ht o).mp ?_)
  change (S.chart ht o).r 1 (Line.sheet (Lab.dS _ _ _) a b) 0
  rw [Line.dS_pt]
  have e := S.weighted ht o (S.jet ht hh)
  rw [show Line.wt R.σ.ν 0 = 0 from (Raw.weight_linear _ _ _).map_zero] at e
  have y := (S.chart ht o).dT .den (S.state ht o) e
  rw [(Raw.dT_linear _ _).map_zero] at y
  exact y a b

theorem spread (hh : Batch R.stage T o h) : Batch R.stage T o (R.spread h) := by
  have lin := S.linseed S.inv
  have lift := ((hh.linseed lin S.stage ht (LinearMap.mul K _).flip).linseed lin S.stage ht
    (LinearMap.mul K _))
  refine (((lift.mul_rho_inv S.stage ht).mul_rho_inv S.stage ht).smul
    (S.linseed S.vol) S.stage ht |>.const_smul S.stage ht 2).congr (fun θ x _ => ?_)
  dsimp only [Radio.spread, EE.raise]
  simp only [smul_smul,← mul_assoc]
  rw [div_eq_mul_inv,pow_two,mul_inv_rev,← mul_assoc]
  rfl

end Stock
end

/-! ## Wall costs in the actual equation -/

theorem linRes_off (ν : Phase) (g h : LabTen) (θ x) (hx : kZ x ≠ 0) :
    linRes ν g h θ x = (kZ x ^ 4)⁻¹ • Lab.dS ν g h θ x := by
  unfold linRes stamped₂ unstamp FG.dres
  dsimp only
  exact FG.stripM_of_ne hx

theorem smooth_space {F : LabTen} {U} (h : SmoothT F U) (θ x) (hx : x ∈ U) :
    HolAt (F θ) x := by
  obtain ⟨r, hr⟩ := h.smooth
  refine ⟨r, (hr.hol (θ,x) ⟨trivial,hx⟩).comp (f := fun y => (θ,y))
    (fun _ a _ => ⟨.const θ,a⟩) (fun y e => ?_)⟩
  change High r ((θ,y)-(θ,x))
  refine high_prod_iff.mpr ⟨?_,e⟩
  change High _ (θ-θ); rw [sub_self]; exact High.zero

variable [ArcTheory]
omit [Loom] in
theorem hzloc (x : KV 4) : HolAt kZ x := by
  have h : HolAt (fun y => space y ⬝ᵥ space y) x :=
    ⟨0,fun _ ha _ => Arc.sum (fun i _ => (ha.ksp i).mul (ha.ksp i))⟩
  exact ((HolAt.const 2).div ((HolAt.const 1).add h)
    (by rw [← krad_sq]; zprice +sign [])).sub (.const 1)

variable [ParcelTheory]

/-- No singularity cost given wall smoothness. The identity holds globally. -/
theorem rinse {S : Stage} {T : BandSpec} (C : Cup S T) {o} {F G : LabTen}
    (hf : Batch S T o F) (hg : ∀ θ x, x ∈ shell 1 1 → HolAt (G θ) x)
    (d : ℕ) (off : ∀ θ x, kZ x ≠ 0 → G θ x = (kZ x ^ d)⁻¹ • F θ x) :
    F = (fun θ x => (kZ x ^ d) • G θ x) ∧ Batch S T o G := by
  let g (n : ℕ) : LabTen := fun θ x => (kZ x ^ n) • G θ x
  have hol n θ x (hx : x ∈ shell 1 1) : HolAt (g n θ) x :=
    ((hzloc x).pow n).smul (hg θ x hx)
  have agree θ x (hx : kZ x ≠ 0) : F θ x = g d θ x := by
    dsimp [g]; rw [off _ _ hx, smul_inv_smul₀ (pow_ne_zero _ hx)]
  have e : F = g d := by
    funext θ x
    by_cases h : kZ x = 0
    · have hx : x ∈ shell gate 1 := by
        have hx := zero_wall.mp h
        exact ⟨hx.symm ▸ (show gate ≤ 1 by zprice +sign []),hx.le⟩
      by_contra ne
      obtain ⟨v,hv⟩ := exists_exact (sub_ne_zero.mpr ne)
      have hp : Price (v+1) (F θ x - g d θ x) := by
        refine closes (F := fun x => F θ x - g d θ x) (fun t n => ?_) ?_ _ hx
        · refine (C.parcel_tip (hf.parcel C.stage C.band) θ t n).sub ?_
          have sp : HolAt (spigot t n) 0 :=
            ⟨0,fun _ a _ => .ktx (.const t) (((Arc.const 1).add a).smul (.const n.val))⟩
          exact (hol d θ _ (by simp [shell,spigot_length])).comp sp
        · intro y _ hy; rw [agree θ y hy,sub_self]; exact Price.zero
      zprice [hp,hv]
    · exact agree _ _ h
  have iter (n) : Batch S T o (g n) → Batch S T o G := by
    induction n with
    | zero => simp [g]
    | succ n ih =>
      intro h
      refine ih (Batch.of_z ?_ C.stage C.band (hol n))
      exact h.congr (fun θ x _ => by dsimp [g]; rw [pow_succ', mul_smul])
  exact ⟨e,iter d (e ▸ hf)⟩

variable [Tidy] [Solo] [Portal] [HearTheory] [PayloadTheory] {R : Radio}

theorem Stock.res {T o} (S : Stock R) (ht : T.OK) {h : LabTen}
    (hh : Batch R.stage T o h)
    (sm : SmoothT (linRes R.σ.ν R.g h) (shell gate 1)) :
    (Lab.dS R.σ.ν R.g h = fun θ x => (kZ x ^ 4) • linRes R.σ.ν R.g h θ x) ∧
      Batch R.stage T o (linRes R.σ.ν R.g h) :=
  rinse ⟨S.stage, ht,mass_pos,S.valid.axes⟩ (S.dS ht hh)
    (fun θ x hx => smooth_space sm θ x ⟨le_trans (by zprice +sign []) hx.1,hx.2⟩)
    4 (linRes_off _ _ _)

/-! ## Assembly -/

variable [Kiosk.Feedback] [ElemTheory] [GenericTheory] [TorusTheory] [Cal.ZoomTheory]
  [Collar.Theory] [LinearTheory] [KShellTheory] [SoloTheory] [PictureTheory] [TidyTheory]
  [CollarTheory] [HearReelTheory] [BridgeTheory] [GlyphTheory] [WidthTheory]
  [IntegrationTheory] [TimeTheory] [KmanTheory] [BraceTheory] [TimeTestTheory] [RelayTheory]

theorem makeBoxTheory : BoxTheory := by
  have test {R : Radio} (hr : R.OK) : R.Tested := by
    obtain ⟨inv,vol⟩ : R.range.Full 13 0 (fun θ x => (R.g θ x)⁻¹) ∧
        R.range.Full 13 0 (fun θ => EE.Spot.vol (R.g θ)) := by
      rw [Radio.range, ← Tests.axes hr]
      exact ⟨(SoloTheory.soloed hr.enabled).inv,(SoloTheory.soloed hr.enabled).vol⟩
    have st : Stock R :=
      ⟨hr,(Tests.payload hr).ready,Tests.valid hr,Tests.full hr,inv,vol⟩
    exact Tests.tested hr inv vol (fun ht hh => st.spread ht hh.batch)
  refine ⟨weighing, fun hs ht hd => Cup.handling ⟨hs,ht,mass_pos,hs.good.ortho,hd⟩,
    test, ?_⟩
  intro R T hr ht lo
  have st := Stock.from_test hr (test hr)
  have bench : Bench R T :=
    ⟨hr,ht,lo,test hr,Cup.handling ⟨st.stage,ht,mass_pos,st.valid.axes⟩⟩
  exact bench.service fun _ hh _ hn => (st.res ht hh.parcel.batch hn.smooth).2

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Pulse.Wrap.makeBoxTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Wrap
