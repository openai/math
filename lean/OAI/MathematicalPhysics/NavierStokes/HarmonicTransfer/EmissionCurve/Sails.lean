module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.Solve
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.RestoringAngularDependence
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.VacuumColumns


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.EmissionCurve

open Analysis.AsymptoticField Set FiberEquations
open scoped FastPack

open Air (Key)

variable [Scale]

/-! Budget predicates for quantitative jump bounds on packets. -/

namespace Shoal
variable [EmissionCurve]
variable {b : Tile (𝓡 × 𝓡)}

/-- Packet budget on a single coefficient; the angular carrier is
free at angular width one, and we need not separate an angular
derivative term. -/
structure PktBudget [Params] (f : Pair (Packet b)) (i : Label) (l F : TrigonometricField b)
    (t : 𝓡) (U : Set 𝓡) (X M : ℝ) : Prop where
  widths : Range U X 1
  jump : (f.1 i).ZPeriodic per
  part0 : l.ZPeriodic per
  partX : F.ZPeriodic per
  eqn : f.2 i = l + TrigonometricField.pd (0, 1) F
  jet_jump (x) : JetBound (U ×ˢ rad X) (f.1 i) (t, x) M
  jet0 (x) : JetBound (U ×ˢ rad X) l (t, x) M
  jetX (x) : JetBound (U ×ˢ rad X) F (t, x) (‖r x‖ * M)

structure PktBound (a : Air (Packet b.sky)) (i : Label) (q : (𝓡 × 𝓡) × 𝓡)
    (U : Set 𝓡) (X M V : ℝ) : Prop where
  φ : JetBound ((U ×ˢ rad X) ×ˢ rad base) (a.φ i) q M
  v : a.v.All fun g : Packet b.sky => JetBound ((U ×ˢ rad X) ×ˢ rad base) (g i) q V

end Shoal

open Shoal

/-! ## Construction -/

variable {τ ξ : Tile 𝓡}
local notation "b" => (τ.prod ξ)
local notation "c" => Tile.prod b Tile.angular
open Deck (direct)

/-- Apply a linear map of two fields coefficient by coefficient. -/
private def zip (L : Pair (TrigonometricField c) →L[𝓒] TrigonometricField (b).sky) :
    Pair (Packet c) →L[𝓒] Packet (b).sky :=
  (Pack.map (L.comp (.inl ..))).coprod (Pack.map (L.comp (.inr ..)))

private lemma zip_apply (L : Pair (TrigonometricField c) →L[𝓒] TrigonometricField (b).sky)
    (f : Pair (Packet c)) (i) :
    zip L f i = L (f.1 i, f.2 i) := by
  change L (f.1 i, 0) + L (0, f.2 i) = _
  rw [← map_add]
  exact congrArg L (Prod.ext (add_zero _) (zero_add _))

/-- Input coefficient with its angular phase, as a field. -/
def PktSolver.row (f : Pair (Packet b)) (i : Label) : Pair (TrigonometricField c) :=
  ((direct b).voice i (f.1 i), (direct b).voice i (f.2 i))

private lemma neutral :
    (b).sky.Maps (c).sky (fun y => ((y.1, 0), y.2)) :=
  .prodMk (.prodMk .fst (.const trivial)) .snd

variable [EmissionCurve]

/-- Branches of packet jump solution on the collar. Input (potential jump,
flux jump), implicitly periodized. We solve on each coefficient with its
angular phase, taking the phase back off by reading at angle zero. -/
@[no_expose] def solvePkt (s : Side) : Pair (Packet b) →L[𝓒] Air (Packet (b).sky) :=
  let fan := (direct b).tracks
  Key.bundle fun w =>
    (zip ((TrigonometricField.pull neutral).comp (w.pick.comp (solve s)))).comp (fan.prodMap fan)

namespace PktSolver

private lemma to_field (s) (f : Pair (Packet b)) (i) (w : Key) :
    w.get (solvePkt s f) i = TrigonometricField.pull neutral (w.get (solve s (row f i))) := by
  rw [solvePkt, Key.get_bundle, ContinuousLinearMap.comp_apply, zip_apply]
  rfl

omit [EmissionCurve] in
lemma mode (i : Label) (f : TrigonometricField b) :
    TrigonometricField.Mode ea ((direct b).voice i f) (Label.m i) :=
  (direct b).voice_mode rfl rfl rfl i f

lemma at_zero (s) (f : Pair (Packet b)) (w : Key) (i)
    {y} (hy : y ∈ (b).sky.dom) :
    w.get (solvePkt s f) i y =
      w.get (solve s (row f i)) ((y.1, 0), y.2) := by
  rw [to_field, TrigonometricField.pull_apply _ _ hy]

variable [Params] [Props] [Admits ξ]

/-- Solving for one coefficient. Covariance of the field solver lets us
restore the phase at any angle. -/
lemma coeff (s) (f : Pair (Packet b)) (w : Key) (i)
    {y} (hy : y ∈ (b).sky.dom) (a) :
    wave (Label.m i * a) * w.get (solvePkt s f) i y =
      w.get (solve s (row f i)) ((y.1, a), y.2) := by
  have hm := JumpSolver.mode s (f := row f i) (mode i _) (mode i _)
  have e : ((y.1, 0), y.2) + a • (ea, 0) = ((y.1, a), y.2) :=
    Prod.ext (Prod.ext (by simp [ea]) (by simp [ea])) (by simp)
  rw [at_zero s f w i hy, ← e]
  exact (w.all hm _ ⟨⟨hy.1, trivial⟩, hy.2⟩ a (by rw [e]; exact ⟨⟨hy.1, trivial⟩, hy.2⟩)).symm

lemma coeff_air (s) (f : Pair (Packet b)) (i)
    {y} (hy : y ∈ (b).sky.dom) (a) :
    (solvePkt s f).via (fun g => wave (Label.m i * a) * g i y) =
      (solve s (row f i)).via (TrigonometricField.ev ((y.1, a), y.2)) := by
  apply Key.ext
  intro w
  rw [Key.via, Key.via]
  exact coeff s f w i hy a

/-- Summing over coefficients. -/
theorem eval (s) (f : Pair (Packet b)) {t} (ht : t ∈ τ.dom)
    (x a h) (hh : ‖h‖ < Column.reach) :
    (solvePkt s f).via (Packet.eval ((t, x), h) a) =
      (solve s (Packet.restore f.1, Packet.restore f.2)).via
        (TrigonometricField.ev (((t, x), a), h)) := by
  have sum : HasSum (row f) (Packet.restore f.1, Packet.restore f.2) :=
    ((direct b).hasSum_play _).prodMk ((direct b).hasSum_play _)
  have hy : ((t, x), h) ∈ (b).sky.dom := ⟨⟨ht, Admits.mem ξ _⟩, hh⟩
  apply Key.ext
  intro w
  rw [Key.via, Key.via]
  have hs := Packet.hasSum_eval ((t, x), h) a (w.get (solvePkt s f))
  simp_rw [coeff s f w _ hy] at hs
  exact hs.unique (((sum.mapL (solve s)).mapL w.pick).mapL (TrigonometricField.evL (((t, x), a), h)))

/-! ## Basic properties -/

omit [EmissionCurve] [Params] [Props] [Admits ξ] in
lemma row_star (f : Pair (Packet b)) (i) : row (star f) i = star (row f (-i)) := by
  have h (g : Packet b) :
      (direct b).voice i (star g i) = star ((direct b).voice (-i) (g (-i))) := by
    rw [Pack.star_apply, ← Deck.voice_star, neg_neg]
  exact Prod.ext (h f.1) (h f.2)

theorem solve_star (s) (f : Pair (Packet b)) :
    solvePkt s (star f) = star (solvePkt s f) := by
  refine Key.ext fun w => Pack.ext fun i => ?_
  rw [← Key.star_get, Pack.star_apply, to_field, to_field,
    row_star, JumpSolver.solve_star, ← Key.star_get, TrigonometricField.pull_star]

theorem periodic (s) (f : Pair (Packet b)) :
    (solvePkt s f).All (Packet.ZPeriodic per) := by
  refine Key.all_of_get fun w i => ?_
  rw [to_field]
  exact TrigonometricField.Periodic.pull (w.all (JumpSolver.rounds s (row f i))).1 _ (fun _ _ _ =>
    Prod.ext (Prod.ext rfl (by simp [Frame.ez_prod])) rfl)

/-- Time-local, label-local vanishing. -/
theorem vanish (s) (f : Pair (Packet b)) {i t} (ht : t ∈ τ.dom)
    (hj : ∀ x, f.1 i (t, x) = 0) (hd : ∀ x, f.2 i (t, x) = 0)
    (x h) (hh : ‖h‖ < Column.reach) :
    (solvePkt s f).All fun g : Packet (b).sky => g i ((t, x), h) = 0 := by
  have eqn (g : TrigonometricField b) (hg : ∀ x, g (t, x) = 0) (x a) :
      (direct b).voice i g ((t, x), a) = 0 := by
    rw [Deck.direct_apply _ _ (show ((t, x), a) ∈ (c).dom from
      ⟨⟨ht, Admits.mem ξ _⟩, trivial⟩)]
    exact mul_eq_zero_of_right _ (hg x)
  have e := solve_congr (f := row f i) (g := (0 : Pair (TrigonometricField c)))
    s ht ht (eqn _ hj) (eqn _ hd) x 0 hh
  rw [map_zero] at e
  refine Key.all_of_get fun w => ?_
  have hy : ((t, x), h) ∈ (b).sky.dom := ⟨⟨ht, Admits.mem ξ _⟩, hh⟩
  rw [at_zero s f w i hy]
  have eqw := w.eq_via e
  rw [Key.zero] at eqw
  exact eqw

/-! ## Estimates -/

section
omit [Params] [Props] [Admits ξ]

lemma rounds (i : Label) {g : TrigonometricField b} (hg : g.ZPeriodic per) :
    Rounds ((direct b).voice i g) := by
  constructor
  · refine (direct b).voice_periodic ?_ rfl i ?_
    · change (per • (Frame.ez : (𝓡 × 𝓡) × 𝓡)).2 = _
      simp [Frame.ez_prod]
    · exact hg
  · exact (mode i g).trig.turn (by simp [ea])

omit [EmissionCurve]

private lemma dx (i : Label) (g : TrigonometricField b) :
    (direct b).voice i (TrigonometricField.pd (0, 1) g) =
      TrigonometricField.pd ex ((direct b).voice i g) := by
  simpa only [Packet.pd_single, Deck.play_single] using
    (direct b).play_pd (v := ex) (u := (0, 1)) rfl rfl rfl (Pack.single i g)

private lemma jet (i : Label) {g : TrigonometricField b} {z} (hz : z ∈ (c).dom)
    {B : Set (𝓡 × 𝓡)} {M}
    (hg : JetBound B g z.1 M) :
    JetBound (B ×ˢ rad 1) ((direct b).voice i g) z M :=
  (direct b).voiceJet (D' := B) (fun _ h => h.1) (fun _ h => h.2)
    (fun _ _ => norm_zero.trans_le zero_le_one) hz i hg

end

omit [Props] in
private lemma budget {f : Pair (Packet b)} {i l F t U X M}
    (hf : PktBudget f i l F t U X M) (ht : t ∈ τ.dom) :
    Budget (row f i) ((direct b).voice i l) ((direct b).voice i F) 0 t U X 1 M := by
  have hm (x a) : ((t, x), a) ∈ (c).dom := ⟨⟨ht, Admits.mem ξ _⟩, trivial⟩
  refine ⟨hf.widths, rounds i hf.jump, rounds i hf.part0, rounds i hf.partX, ?_, ?_,
    fun x a => jet i (hm x a) (hf.jet_jump x),
    fun x a => jet i (hm x a) (hf.jet0 x),
    fun x a => jet i (hm x a) (hf.jetX x), ?_⟩
  · exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · change (direct b).voice i (f.2 i) = _
    rw [map_zero, add_zero, hf.eqn, map_add, dx]
  · exact fun x _ => (JetBound.const 0).mono (norm_zero.trans_le (hf.jet0 x).nonneg)

omit [Params] [Props] [Admits ξ] in
private lemma restrict (s) (f : Pair (Packet b)) (w : Key) (i)
    {y} (hy : y ∈ (b).sky.dom) {U X M}
    (h : JetBound (box U X 1 ×ˢ rad base) ⇑(w.get (solve s (row f i))) ((y.1, 0), y.2) M) :
    JetBound ((U ×ˢ rad X) ×ˢ rad base) ⇑(w.get (solvePkt s f) i) y M := by
  let L : ((𝓡 × 𝓡) × 𝓡) →L[𝓡] ((𝓡 × 𝓡) × 𝓡) × 𝓡 :=
    .prod (.prod (.fst ..) 0) (.snd ..)
  exact (h.comp_linear (x := y) L (fun _ hv =>
    ⟨⟨hv.1, norm_zero.trans_le zero_le_one⟩, hv.2⟩)).congr
      (Filter.Eventually.mono ((b).sky.isOpen.mem_nhds hy) (fun _ hz => at_zero s f w i hz))

theorem sky_bound (s) {f : Pair (Packet b)} {i l F t U X M}
    (hf : PktBudget f i l F t U X M) (ht : t ∈ τ.dom)
    (x h) (hh : ‖h‖ < Column.reach) :
    PktBound (solvePkt s f) i ((t, x), h) U X M (M / min X ‖r x‖) := by
  have hy : ((t, x), h) ∈ (b).sky.dom := ⟨⟨ht, Admits.mem ξ _⟩, hh⟩
  have hb := JumpSolver.sky_bound s (budget hf ht) ht x 0 h hh
  rw [scale, mul_one] at hb
  exact ⟨restrict s f .pot i hy hb.φ, Key.v_all.mpr fun w hw =>
    restrict s f w i hy (Key.v_all.mp hb.v w hw)⟩

/-! ## Jump formulas and vacuum equations -/

omit [Params] [Props] [Admits ξ] [EmissionCurve] in
private lemma restore_zero (g : Packet b) (i) {z} (hz : z ∈ (b).dom) :
    (direct b).voice i (g i) (z, 0) = g i z := by
  rw [Deck.direct_apply _ _ (show (z, (0 : 𝓡)) ∈ (c).dom from ⟨hz, trivial⟩)]
  simp

theorem potential_jump {f : Pair (Packet b)}
    (hj : Packet.ZPeriodic per f.1) :
    (columnP b).tr (solvePkt .outer f).φ - (columnP b).tr (solvePkt .inner f).φ = f.1 := by
  refine Pack.ext fun i => TrigonometricField.ext fun z hz => ?_
  have hz' : (z, 0) ∈ (c).dom := ⟨hz, trivial⟩
  have e (s) :
      (columnP b).tr (solvePkt s f).φ i z =
      (columnF c).tr (solve s (row f i)).φ (z, 0) := by
    unfold columnP columnF
    rw [Column.pkt_tr _ _ _ _ hz, Column.fld_tr _ _ _ _ hz']
    exact at_zero s f .pot i (show (z, 0) ∈ (b).sky.dom from ⟨hz, Column.height_zero⟩)
  rw [Pack.sub_apply, TrigonometricField.sub_apply, e, e, ← TrigonometricField.sub_apply]
  rw [JumpSolver.potential_jump (f := row f i) (rounds i (hj i))]
  exact restore_zero f.1 i hz

private lemma fromReal (s) (f : Pair (Packet b)) (i) {t} (ht : t ∈ τ.dom)
    {y : AsymptoticVector3} (hy : ‖y 2‖ < Column.reach) {u} (hu : u ∈ parts) :
    FromReal (fun z => (modeSlice (solvePkt s f) i t z).via u) y := by
  refine ⟨_, _, JumpSolver.shore_harm s (row f i) hu ht hy, ?_⟩
  filter_upwards [((continuous_apply 2).norm.tendsto y) (gt_mem_nhds hy)] with z hz
  dsimp only [modeSlice, shore]
  have hy' : ((t, z 0), z 2) ∈ (b).sky.dom := ⟨⟨ht, Admits.mem ..⟩, hz⟩
  rw [coeff_air s f i hy', Air.cyl, Trip.cyl_cart]
  rfl

theorem vacuum (s) (f : Pair (Packet b)) :
    (columnP b).Vacuum (b).dom (wall b) (solvePkt s f) := by
  have := Admits.fits τ ξ
  exact Bridge.pkt_vacuum subset_rfl (fun i _ _ h hy =>
    ⟨fromReal s f i h.1 hy cre_mem, fromReal s f i h.1 hy cim_mem⟩)

/-- The height-zero flux read two ways, by reading velocity two ways
via `coeff_air`, then using the flux formula. -/
private lemma n_eq (s) (f : Pair (Packet b)) (i)
    {t x} (hz : (t, x) ∈ (b).dom) :
    (columnP b).N (wall b) (solvePkt s f).v i (t, x) =
      (columnF c).N (surface c) (solve s (row f i)).v ((t, x), 0) := by
  have := Admits.fits τ ξ
  let v := (solvePkt s f).v
  let w := (solve s (row f i)).v
  refine parts_ext fun u _ => ?_
  have hv : v.via (fun g => u (wave (Label.m i * 0) * g i ((t, x), 0))) =
      w.via (fun g => u (g (((t, x), 0), 0))) :=
    congrArg (fun a => a.v.via u)
      (coeff_air s f i (show ((t, x), 0) ∈ (b).sky.dom from ⟨hz, Column.height_zero⟩) 0)
  let y := Trip.cart 0 (w.via (fun g => u (g (((t, x), 0), 0))))
  have hy : _ = Trip.cyl 0 y := (Trip.cyl_cart ..).symm
  have hp := Bridge.pkt_N u v i 0 y hz (hv.trans hy)
  rw [mul_zero, wave_zero, one_mul] at hp
  exact hp.trans (Bridge.fld_N u w y
    (show ((t, x), 0) ∈ (c).dom from ⟨hz, trivial⟩) hy).symm

theorem flux_jump {f : Pair (Packet b)}
    (hd : Packet.ZPeriodic per f.2) :
    (columnP b).N (wall b) (solvePkt .outer f).v - (columnP b).N (wall b) (solvePkt .inner f).v =
      f.2 := by
  refine Pack.ext fun i => TrigonometricField.ext ?_
  rintro ⟨t, x⟩ hz
  rw [Pack.sub_apply, TrigonometricField.sub_apply,
    n_eq _ _ _ hz, n_eq _ _ _ hz, ← TrigonometricField.sub_apply]
  rw [JumpSolver.flux_jump (f := row f i) (rounds i (hd i))]
  exact restore_zero f.2 i hz

end PktSolver

end HarmonicTransfer.EmissionCurve

end

end OAI.MathematicalPhysics.NavierStokes
