module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Score
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Ink
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Spike
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Two-scale coefficient estimates ([V] M3)

From a good `Score`, set up linearization data (the “notes” of the score),
in raw profiles on the band. Aim: the
`Gear` requirements for WKB iteration. Estimates here in line/wisp
notation (`Ink`); in `Receipt` we verify differential identities
and deliver the data in the algebra of germs.

Independent circle variable θ. Background metric `g = slow + k⁻¹V`
(k carrier); derivatives `∂ᵢ + k φᵢ ∂θ`, where φ is the gradient of
the patched phase. Set up `jet`, the jet with the twice-fast term
`k φᵢ φⱼ ∂θ² V` removed. Linearizing the local residual there gives
principal coefficients `A` and lower-order coefficients `reg`. To get
the actual coefficients we'll have to add a singular potential.

* Jet entries have bounded splits (lines with family order 0
  and positive conormal order). Compare with θ-independent
  `slowJet`: differences are wisps, gain family order 1/8, even
  1+1/8 for the zeroth jet.
* Thus by smooth composition: `reg` has bounded splits and
  θ-derivative gains 1/8. `A` likewise, but θ-derivative gains
  1+1/8; also the extra conormal estimate `A_edge` from `hinge`.
* `β`: metric derivative of principal symbol on φ. `blemish`:
  localized eikonal defect (principal symbol on φ). For the latter
  gain family order 1 at a cost of only one conormal power,
  thanks to `Score.Good.beam` (eikonal estimate for slow) and
  enough conormal decay on the difference.
* Finally `key`: localized inverse of `chasm`, twice the mixed
  symbol at the reference metric (one φ and one gradient of
  launch phase). Gains a conormal power.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set Filter
open scoped Topology

open ER Pinned.Germ Filter.Germ

namespace Ink

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev θ : Ix := .inr ()
abbrev xi (i : Fin 4) : Ix := .inl (.inr i)

abbrev spin (f : Point → E) := pd θ f
abbrev xp (i : Fin 4) (f : Point → E) := pd (xi i) f

variable {B : Book} {p q r m n l : ℝ} {f g : ℋ (Point → E)}

lemma Wisp.spin (h : Wisp B f p m) : Wisp B (spin f) p m := by
  simpa only [Book.charge, sub_zero] using h.pd θ

lemma Line.xp (h : Line B f p m) (i : Fin 4) :
    Line B (xp i f) p (m-B.wt i) := h.pd _

lemma Wisp.xp (h : Wisp B f p m) (i : Fin 4) :
    Wisp B (xp i f) p (m-B.wt i) := h.pd _

lemma Wisp.diff_xp (d : Wisp B (f-g) p m) (hf : Line B f q n) (hg : Line B g r l)
    (i : Fin 4) : Wisp B (Ink.xp i f - Ink.xp i g) p (m-B.wt i) := d.pd_diff hf hg _

def Stone {A : Type} (f : Point → A) := ∀ (x : Base) (t u : ℝ), f (x, t) = f (x, u)

lemma Stone.xp {f : Point → E} (h : Stone f) (i : Fin 4) : Stone (xp i f) := by
  intro x t u
  have e : (fun y => f (y + (0, t-u))) = f := by
    funext ⟨x, v⟩
    simp only [Prod.mk_add_mk, add_zero]
    exact h _ _ _
  have a := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := (x, u)) (0, t-u)
  rw [e] at a
  simp only [Prod.mk_add_mk, add_zero, add_sub_cancel] at a
  unfold Ink.xp StableAttractors.pd
  rw [a]

lemma Stone.spin {f : Point → E} (h : Stone f) : spin f = 0 := by
  funext ⟨x, t⟩
  exact no_spin (h x) t

lemma Wisp.tick (d : Wisp B (f-g) p m) (hf : Line B f q n) (hg : Line B g r l)
    (s : ∀ [Cur], Stone g) : Wisp B (Ink.spin f) p m := by
  have a := d.pd_diff hf hg θ
  simp only [Book.charge, sub_zero] at a
  refine a.congr (Ev.all fun _ => ?_)
  change Ink.spin f _ = (Ink.spin f - Ink.spin g) _
  rw [s.spin, sub_zero]

lemma Wisp.scale (d : Wisp B f p m) {s : ℋ ℝ} (h : ordinary.Dom s (B.ε q)) :
    Wisp B (fun y => s • f y) (p+q) m :=
  d.pair (ContinuousLinearMap.lsmul ℝ ℝ).flip (Back.const h).line le_rfl

lemma Wisp.smul (h : Wisp B f p m) {r : ℋ (Point → ℝ)} (s : Wisp B r q n) :
    Wisp B (fun y => r y • f y) (p+q) (m+n) :=
  h.op (ContinuousLinearMap.lsmul ℝ ℝ).flip s

lemma Line.recover (h : Line B (f-g) p m) (hg : Line B g q m) (le : q ≤ p) :
    Line B f q m :=
  ((h.weaken le le_rfl).add hg).congr (Ev.all fun _ => (sub_add_cancel ..).symm)

end Ink

open Ink
open ER.Spike

namespace Score

def pos (y : Point) := y.1.2
def both (y : Point) := (pos y, y.2)

section
variable (B : Score) [Cur]

def φ (y : Point) := grad4 B.Φ (pos y)
def V := B.f.V ∘ both
def hum := spin B.V

/-- Metric entry. -/
def g (y : Point) := B.f.slow (pos y) + B.K.val⁻¹ • B.V y

/-- First derivative entry. -/
def p (i : Fin 4) (y : Point) := xp i B.g y + B.φ y i • B.hum y

/-- Regular part of the second derivative. -/
def q (i j : Fin 4) (y : Point) := xp i (B.p j) y + B.φ y i • xp j B.hum y

/-- Jet without the most singular term. -/
def jet (y : Point) : Inp ℝ :=
  Inp.mk (B.g y) (fun i => B.p i y) (fun i j => B.q i j y) (B.ice.data (pos y))

/-- Jet of the slow metric. -/
def slowJet (y : Point) : Inp ℝ :=
  let G := B.f.slow ∘ pos
  Inp.mk (G y) (fun i => xp i G y) (fun i j => xp i (xp j G) y) (B.ice.data (pos y))

def A (y : Point) := sympat (B.g y)
def reg (i : Option (Fin 4)) (n m : IdS) (y : Point) :=
  - (B.jet y).eCoeff.low i n m

/-- Contracted variation of the principal matrix, in metric direction m. -/
def β (m : IdS) (y : Point) :=
  (fderiv ℝ sympat (B.g y) (Pi.single m 1)).bil (B.φ y) (B.φ y)

lemma stone_slow : Stone B.slowJet := by
  let G := B.f.slow ∘ pos
  have h : Stone G := fun _ _ _ => rfl
  intro x t u
  simp only [slowJet]
  congr 1
  · exact funext fun i => h.xp i x t u
  · exact funext fun i => funext fun j => (h.xp j).xp i x t u

end

section Lifts
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Score}
  {y : ℋ Point} {s : ℋ ℝ}

lemma both_lift {f : ℋ (X 4 × ℝ → E)}
    (h : ordinary.Sym ⊤ f (both y) (B.fees y.1) s) :
    ordinary.Sym ⊤ (f ∘ both) y (B.cost y) s := by
  let σ : Ix → Option (Fin 4 ⊕ Unit) :=
    Sum.elim (Sum.elim (fun _ => none) (some ∘ Sum.inl)) (some ∘ Sum.inr)
  have ax : AxisMap σ both :=
    AxisMap.of_linear (((ContinuousLinearMap.snd ℝ ℝ (X 4)).comp (.fst ℝ Base ℝ)).prod
      (.snd ℝ Base ℝ)) (by rintro ((_ | _) | _) <;> rfl)
  refine Gauge.Sym.pullAxes (g := f) (A := both) h σ (Ev.all ax) ?_ (fun _ _ _ => trivial)
  rintro ((_ | _) | _) j e <;> cases e
  · exact .refl
  · simp only [fees, Sum.elim_inr, Book.cost, Book.charge, neg_zero, Real.rpow_zero]
    exact .refl

lemma pos_lift {f : ℋ (X 4 → E)}
    (h : ordinary.Sym ⊤ f (pos y) (B.fee y.1) s) :
    ordinary.Sym ⊤ (f ∘ pos) y (B.cost y) s :=
  both_lift (f := fun z => f z.1) h.liftLeft

end Lifts

variable {B : Score} {area : Set (X 4)} {L : ℋ (Wave.LinearEq IdS)}
  {r : Burst} {tr : Bool} {k : ℕ∞} (h : B.Good area L r tr k)
local notation "ℬ" => (B.toBook)
local notation "m₀" => (B.level)

namespace Good

include h

lemma base_line : Line ℬ (B.g₀ ∘ pos) 0 (m₀+4) :=
  of_split (f := B.g₀ ∘ Prod.snd) (by simp only [Book.ε_zero]; exact h.base)

lemma drift_line :
    Line ℬ (B.f.slow ∘ pos - B.g₀ ∘ pos) (1/8) (m₀+4) :=
  of_split (f := (B.f.slow - B.g₀) ∘ Prod.snd) h.slow

lemma slow_line : Line ℬ (B.f.slow ∘ pos) 0 (m₀+4) :=
  h.drift_line.recover h.base_line (by norm_num)

lemma ice_line : Line ℬ (B.ice.data ∘ pos) 0 (m₀+4) :=
  of_split (f := B.ice.data ∘ Prod.snd) (by simp only [Book.ε_zero]; exact h.ice)

lemma ψ_line : Line ℬ (B.ψ ∘ Prod.fst) 0 (m₀+2) :=
  of_split (by simp only [Book.ε_zero]; exact h.geom.split)

lemma χ_wisp : Wisp ℬ (B.χ ∘ pos) 0 0 :=
  ⟨fun y hy => by simpa using pos_lift (y := y) (h.phase _ hy).2,
    h.low.mono fun u _ hy l => (u _ ⟨hy, l⟩).2.2, Ev.all fun _ _ _ _ _ => rfl⟩

lemma Φ_low :
    Ev (∀ y ∈ B.core ∩ B.low, B.Φ =ᶠ[𝓝 y.2] 0) := by
  evt [h.low, B.valid.core, B.valid.low] with u s t
  intro y hy
  filter_upwards [(continuous_const (y := y.1) |>.prodMk continuous_id').continuousAt
    ((s.inter t).mem_nhds hy)] with x hx
  exact (u _ hx).2.1

lemma uc_phase (y : ℋ Base) (hy : Ev (y ∈ B.core)) : UCAt ⊤ B.Φ y.2 := by
  by_cases l : Ev (y ∈ B.low)
  · exact (UCAt.const 0).congr (by evt [h.Φ_low, hy, l] with u hy l; exact u _ ⟨hy, l⟩)
  · exact (h.phase _ (hy.and (Ev.not_iff.mpr l))).1.uc

lemma φ_wisp (i : Fin 4) : Wisp ℬ (fun y => B.φ y i) 0 (-B.wt i) := by
  refine ⟨fun y hy => ?_, ?_, Ev.all fun _ _ _ _ _ => rfl⟩
  · have u := pos_lift (y := y) ((h.phase _ hy).1.pd (l := ⊤) i le_top)
    simp only [size, Book.ε_zero, one_mul] at *
    exact u
  · evt [h.Φ_low] with u
    intro y hy l
    change pd i B.Φ y.1.2 = 0
    simp [StableAttractors.pd, (u _ ⟨hy, l⟩).fderiv_eq]

lemma V_still : Ev (∀ y ∈ B.core, y ∈ B.still → ∀ t : ℝ, B.V (y, t) = 0) :=
  h.still.mono fun u y hy s => interior_subset ((u y hy).mp s)

lemma V_wisp : Wisp ℬ B.V (1/8) (m₀+4) := by
  refine ⟨fun y hy => both_lift (h.fast _ hy y.2), ?_, ?_⟩
  · evt [h.V_still, h.low] with s l
    exact fun _ hy t => s _ hy (l _ ⟨hy, t⟩).1 _
  · evt [h.V_still, h.periodic] with s p
    rintro x hx t d (rfl | d)
    · exact p _ _
    · rw [s x hx d, s x hx d]

lemma hum_wisp : Wisp ℬ B.hum (1/8) (m₀+4) := h.V_wisp.spin

lemma g_fast : Wisp ℬ (B.g - B.f.slow ∘ pos) (1+1/8) (m₀+4) := by
  have k : ordinary.Dom B.K.val⁻¹ (B.ε 1) := by
    refine Gauge.Dom.of_le (Ev.all ?_)
    intro
    rw [Book.ε, Real.rpow_neg B.K.pos.le, Real.rpow_one, Real.norm_eq_abs]
  rw [add_comm]
  exact (h.V_wisp.scale k).congr (Ev.all fun _ => by simp [Score.g])

lemma g_drift : Line ℬ (B.g - B.g₀ ∘ pos) (1/8) (m₀+4) :=
  ((h.g_fast.line.weaken (by norm_num) le_rfl).add h.drift_line).congr
    (Ev.all fun _ => by simp)

lemma g_line : Line ℬ B.g 0 (m₀+4) :=
  h.g_drift.recover h.base_line (by norm_num)

lemma slow_first (i : Fin 4) :
    Line ℬ (xp i (B.f.slow ∘ pos)) 0 (m₀+3) :=
  (h.slow_line.xp i).weaken le_rfl (by ledger)

lemma p_fast (i : Fin 4) :
    Wisp ℬ (B.p i - xp i (B.f.slow ∘ pos)) (1/8) (m₀+3) := by
  refine (((h.g_fast.diff_xp h.g_line h.slow_line i).weaken (by ledger) (by ledger)).add
    ((h.hum_wisp.smul (h.φ_wisp i)).weaken (by ledger) (by ledger))).congr ?_
  exact Ev.all fun _ => by simp [Score.p, add_sub_right_comm]

lemma p_line (i : Fin 4) : Line ℬ (B.p i) 0 (m₀+3) :=
  (h.p_fast i).line.recover (h.slow_first i) (by ledger)

lemma slow_second (i j : Fin 4) :
    Line ℬ (xp i (xp j (B.f.slow ∘ pos))) 0 (m₀+2) :=
  ((h.slow_first j).xp i).weaken le_rfl (by ledger)

lemma q_fast (i j : Fin 4) :
    Wisp ℬ (B.q i j - xp i (xp j (B.f.slow ∘ pos))) (1/8) (m₀+2) := by
  refine ((((h.p_fast j).diff_xp (h.p_line j) (h.slow_first j) i).weaken le_rfl (by ledger)).add
    (((h.hum_wisp.xp j).smul (h.φ_wisp i)).weaken (by ledger) (by ledger))).congr ?_
  exact Ev.all fun _ => by simp [Score.q, add_sub_right_comm]

lemma slowJet_line : Line ℬ B.slowJet 0 (m₀+2) := by
  apply Line.pi
  rintro (a | ⟨i, a⟩ | ⟨i, j, a⟩ | b)
  · exact (h.slow_line.apply a).weaken le_rfl (by ledger)
  · exact ((h.slow_first i).apply a).weaken le_rfl (by ledger)
  · exact (h.slow_second i j).apply a
  · exact (h.ice_line.apply b).weaken le_rfl (by ledger)

lemma jet_fast : Wisp ℬ (B.jet - B.slowJet) (1/8) (m₀+2) := by
  apply Wisp.pi
  rintro (a | ⟨i, a⟩ | ⟨i, j, a⟩ | b)
  · exact (h.g_fast.apply a).weaken (by ledger) (by ledger)
  · exact ((h.p_fast i).apply a).weaken le_rfl (by ledger)
  · exact (h.q_fast i j).apply a
  · exact Wisp.zero.congr (Ev.all fun _ => sub_self _)

lemma jet_line : Line ℬ B.jet 0 (m₀+2) :=
  h.jet_fast.line.recover h.slowJet_line (by ledger)

end Good

def temp := {v : Ten ℝ | Temporal (unpack v)}
def room := {j : Inp ℝ | j.g ∈ temp}

lemma temp_open : IsOpen temp :=
  isOpen_iff_mem_nhds.mpr fun _ => temporal_eventually

lemma continuous_g : Continuous (fun j : Inp ℝ => j.g) :=
  continuous_pi fun _ => continuous_apply _

lemma room_open : IsOpen room := temp_open.preimage continuous_g

lemma sympat_smooth : COn ⊤ sympat temp :=
  fun _ => Spike.smooth

lemma small_cv {w : ℋ (Ten ℝ)} (d : ordinary.Dom w (B.ε (1/8))) : Cv w 0 :=
  d.cv_zero <| (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/8)).comp
    (tendsto_atTop.2 B.K.large)

lemma jet_lift {j : ℋ (Point → Inp ℝ)} (d : Line ℬ j 0 (m₀+2))
    (l : Lands ℬ (fun y => (j y).g) temp) : Lands ℬ j room := by
  intro y hy
  have v := d.val (by ledger) hy
  simp only [Book.ε_zero] at v
  obtain ⟨a, h⟩ := v.exists_cv
  obtain ⟨_, p, c⟩ := l y hy
  cases tendsto_nhds_unique (continuous_g.continuousAt.tendsto.comp h) c
  exact ⟨_, p, h⟩

namespace Good
include h

lemma base_lands : Lands ℬ (B.g₀ ∘ pos) temp :=
  fun y hy => let ⟨_, c, t⟩ := h.temporal y.1 hy; ⟨_, t, c⟩

lemma drift_lands {v : ℋ (Point → Ten ℝ)} (d : Line ℬ (v-B.g₀ ∘ pos) (1/8) (m₀+4)) :
    Lands ℬ v temp := by
  intro y hy
  obtain ⟨_, t, c⟩ := h.base_lands y hy
  have u := Tendsto.add (small_cv (d.val (by ledger) hy)) c
  exact ⟨_, t, by simpa using u⟩

lemma g_lands : Lands ℬ B.g temp := h.drift_lands h.g_drift
lemma slow_lands : Lands ℬ (B.f.slow ∘ pos) temp := h.drift_lands h.drift_line

lemma g_temp : Ev (∀ y ∈ B.page.area, Temporal (unpack (B.g y))) :=
  Ev.forall_imp.mpr fun y hy => let ⟨_, t, c⟩ := h.g_lands y hy; c (temp_open.mem_nhds t)

lemma base_temp : Ev (∀ y ∈ B.page.area, Temporal (unpack (B.g₀ (pos y)))) :=
  Ev.forall_imp.mpr fun y hy => let ⟨_, t, c⟩ := h.base_lands y hy; c (temp_open.mem_nhds t)

lemma slow_temp : Ev (∀ y ∈ B.page.area, Temporal (unpack (B.f.slow (pos y)))) :=
  Ev.forall_imp.mpr fun y hy => let ⟨_, t, c⟩ := h.slow_lands y hy; c (temp_open.mem_nhds t)

lemma jet_lands : Lands ℬ B.jet room := jet_lift h.jet_line h.g_lands
lemma slowJet_lands : Lands ℬ B.slowJet room := jet_lift h.slowJet_line h.slow_lands

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : Ten ℝ → E}

lemma g_smooth (c : COn ⊤ f temp) : Line ℬ (f ∘ B.g) 0 (m₀+4) :=
  h.g_line.smooth (by ledger) h.g_lands temp_open c

lemma slow_smooth (c : COn ⊤ f temp) : Line ℬ (f ∘ B.f.slow ∘ pos) 0 (m₀+4) :=
  h.slow_line.smooth (by ledger) h.slow_lands temp_open c

lemma g_smooth_fast (c : COn ⊤ f temp) :
    Wisp ℬ (f ∘ B.g - f ∘ B.f.slow ∘ pos) (1+1/8) (m₀+4) :=
  h.g_fast.compare h.g_line h.slow_line (by ledger) h.g_lands h.slow_lands temp_open c

lemma jet_smooth {f : Inp ℝ → E} (c : COn ⊤ f room) :
    Line ℬ (f ∘ B.jet) 0 (m₀+2) :=
  h.jet_line.smooth (by ledger) h.jet_lands room_open c

lemma jet_tick {f : Inp ℝ → E} (c : COn ⊤ f room) :
    Wisp ℬ (spin (f ∘ B.jet)) (1/8) (m₀+2) :=
  (h.jet_fast.compare h.jet_line h.slowJet_line (by ledger) h.jet_lands h.slowJet_lands
    room_open c).tick (h.jet_smooth c)
      (h.slowJet_line.smooth (by ledger) h.slowJet_lands room_open c)
      (fun x t u => congrArg f (B.stone_slow x t u))

end

omit h in
lemma reg_smooth (i n m) : COn ⊤ (fun z : Inp ℝ => -z.eCoeff.low i n m) room := by
  intro j hj
  have u := (Inp.eCoeff_cAt (j := j) hj).snd
  exact (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp u i) n) m).neg

lemma reg_line (i n m) : Line ℬ (B.reg i n m) 0 (m₀+2) := h.jet_smooth (reg_smooth i n m)

lemma reg_tick (i n m) : Wisp ℬ (spin (B.reg i n m)) (1/8) (m₀+2) :=
  h.jet_tick (reg_smooth i n m)

lemma principal_line : Line ℬ (B.principal ∘ pos) 0 (m₀+4) :=
  h.base_line.smooth (by ledger) h.base_lands temp_open sympat_smooth

lemma A_line : Line ℬ B.A 0 (m₀+4) := h.g_smooth sympat_smooth

lemma A_near : Line ℬ (B.A - B.principal ∘ pos) (1/8) (m₀+4) :=
  h.g_drift.compare h.g_line h.base_line (by ledger) h.g_lands h.base_lands temp_open sympat_smooth

lemma A_fast : Wisp ℬ (B.A - sympat ∘ B.f.slow ∘ pos) (1+1/8) (m₀+4) :=
  h.g_smooth_fast sympat_smooth

lemma A_tick (i j) : Wisp ℬ (spin (fun y => B.A y i j)) (1+1/8) (m₀+4) :=
  ((h.A_fast.apply i).apply j).tick ((h.A_line.apply i).apply j)
    (((h.slow_smooth sympat_smooth).apply i).apply j) (fun _ _ _ => rfl)

lemma A_edge (i j) : Edge ℬ (fun y => B.A y i j) 0 (B.wt i+B.wt j-1) := by
  have z : Edge ℬ (fun y => sympat (B.f.slow (pos y)) i j) 0 (B.wt i+B.wt j-1) := by
    intro y hy
    simp only [size, Book.ε_zero, one_mul]
    exact pos_lift (h.hinge y.1 hy i j)
  refine ((((h.A_fast.apply i).apply j).edge.weaken (by ledger) (by ledger)).add z).congr ?_
  exact Ev.all fun _ => by simp

end Good

def contract (B : Score) [Cur] (f : Point → Mat 4) (y : Point) :=
  (f y).bil (B.φ y) (B.φ y)

def dg (m : IdS) (z : Ten ℝ) := fderiv ℝ sympat z (Pi.single m 1)

lemma dg_smooth (m : IdS) : COn ⊤ (dg m) temp :=
  fun z hz => ((sympat_smooth z hz).fderiv_right (by simp)).clm_apply contDiffAt_const

lemma contract_sub (B : Score) [Cur] (f g : Point → Mat 4) :
    B.contract f - B.contract g = B.contract (f-g) := by
  funext y; exact (Mat.sub_bil ..).symm

namespace Good
include h

lemma contract_line {f : ℋ (Point → Mat 4)} (hf : Line ℬ f 0 (m₀+4)) :
    Wisp ℬ (B.contract f) 0 (-2) := by
  unfold contract Mat.bil
  refine Wisp.sum _ (fun i => Wisp.sum _ (fun j => ?_))
  have t := (h.φ_wisp i).pair (ContinuousLinearMap.mul ℝ ℝ).flip
    ((hf.apply i).apply j) (by ledger)
  exact (t.op (ContinuousLinearMap.mul ℝ ℝ) (h.φ_wisp j)).weaken (by ledger) (by ledger)

lemma contract_fast {f g : ℋ (Point → Mat 4)} (hf : Wisp ℬ (f-g) (1+1/8) (m₀+4)) :
    Wisp ℬ (B.contract f - B.contract g) (1+1/8) (m₀+2) := by
  simp only [contract_sub]
  unfold contract Mat.bil
  refine Wisp.sum _ (fun i => Wisp.sum _ (fun j => ?_))
  have t := ((hf.apply i).apply j).op (ContinuousLinearMap.mul ℝ ℝ) (h.φ_wisp i)
  exact (t.op (ContinuousLinearMap.mul ℝ ℝ) (h.φ_wisp j)).weaken (by ledger) (by ledger)

lemma β_wisp (m) : Wisp ℬ (B.β m) 0 (-2) :=
  h.contract_line (h.g_smooth (dg_smooth m))

lemma β_tick (m) : Wisp ℬ (spin (B.β m)) (1+1/8) (m₀+2) :=
  (h.contract_fast (h.g_smooth_fast (dg_smooth m))).tick (h.β_wisp m).line
    (h.contract_line (h.slow_smooth (dg_smooth m))).line (fun _ _ _ => rfl)

end Good

/-- Localized eikonal symbol of the full metric jet. -/
def blemish (B : Score) [Cur] (y : Point) :=
  B.χ (pos y) * B.contract B.A y

lemma norm_smooth : COn ⊤ normalizer temp := by
  intro z (t : Temporal (unpack z))
  exact normalizer_cAt t.lorentz.det (by rw [invTen_unpack]; exact t.inv_zero_neg.ne)

lemma pos_continuous : Continuous pos := continuous_fst.snd

namespace Good
include h

lemma slow_eik (y : ℋ Point) (hy : Ev (y.1 ∈ B.tail))
    (hs : Ev (pos y ∈ tsupport B.χ)) :
    ordinary.Sym ⊤ (B.contract (sympat ∘ B.f.slow ∘ pos)) y (B.cost y)
      (size ℬ 1 (-1) y) := by
  obtain ⟨e, _, d, _⟩ := h.beam _ (hy.and hs)
  have d' : ordinary.Sym ⊤ (B.f.eik ∘ pos) y (B.cost y) (size ℬ 1 (-1) y) := by
    refine (pos_lift (y := y) d).mono (Gauge.Dom.of_le ?_)
    evt [Book.scale hy] with s
    rw [size, Real.rpow_neg s.1.le, Real.rpow_one, div_eq_mul_inv, Real.norm_eq_abs]
  have u := (h.slow_smooth norm_smooth).edge (by ledger) |>.zero_sym hy |>.mul d'
  simp only [one_mul] at u
  refine u.congr ?_
  evt [e, Book.on hy, h.slow_temp, B.page.area_open] with e hy t o
  filter_upwards [o.mem_nhds hy, pos_continuous.continuousAt.eventually e.eventuallyEq_nhds] with y hy e'
  have a : B.φ y = grad4 B.f.Φ (pos y) :=
    funext fun i => by simp [Score.φ, grad4, StableAttractors.pd, e'.fderiv_eq]
  simp [contract, a, sympat_norm (t _ hy), Focus.Image.eik, invTen_unpack]

lemma blemish_wisp : Wisp ℬ B.blemish 1 (-1) := by
  have w := h.χ_wisp.op (ContinuousLinearMap.mul ℝ ℝ) (h.contract_line h.A_line)
  refine ⟨fun y hy => ?_, w.low, w.fixed⟩
  by_cases hs : Ev (pos y ∈ tsupport B.χ)
  · have d := h.slow_eik y hy hs
    have c := (h.contract_fast h.A_fast).edge.weaken (q := 1) (n := -1)
      (by ledger) (by ledger) _ hy
    have a : ordinary.Sym ⊤ (B.contract B.A) y (B.cost y) (size ℬ 1 (-1) y) :=
      (c.add d).congr (Ev.all (EventuallyEq.of_eq <| funext fun _ => by simp))
    have z := (h.χ_wisp.edge.zero_sym hy).mul a
    simp only [one_mul] at z
    exact z
  · refine Gauge.Sym.zero.congr ?_
    evt [Ev.not_iff.mpr hs] with hn
    filter_upwards [pos_continuous.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp hn)]
      with y e
    simp [blemish, e]

end Good

/-- Twice the mixed phase symbol (original phase derivative represented
as a derivative in `x`, holding the extra slice time fixed). -/
def chasm (B : Score) [Cur] (y : Point) :=
  2 * (B.principal (pos y)).bil (B.φ y)
    (fun j => xp j (B.ψ ∘ Prod.fst) y)

def key (B : Score) [Cur] (y : Point) := B.χ (pos y) / B.chasm y

lemma key_stone (B : Score) [Cur] : Stone B.key := by
  have s : Stone (B.ψ ∘ Prod.fst) := fun _ _ _ => rfl
  intro x t u
  unfold key chasm
  simp only [s.xp _ x t u]
  rfl

namespace Good
include h

lemma chasm_wisp : Wisp ℬ B.chasm 0 (-1) := by
  have u : Wisp ℬ (fun y => (B.principal (pos y)).bil (B.φ y)
      (fun j => xp j (B.ψ ∘ Prod.fst) y)) 0 (-1) := by
    unfold Mat.bil
    refine Wisp.sum _ fun i => Wisp.sum _ fun j => ?_
    have t := (h.φ_wisp i).pair (ContinuousLinearMap.mul ℝ ℝ).flip
      ((h.principal_line.apply i).apply j) (by ledger)
    exact (t.pair (ContinuousLinearMap.mul ℝ ℝ) (h.ψ_line.xp j) (by ledger)).weaken
      (by ledger) (by ledger)
  exact u.clm (ContinuousLinearMap.mul ℝ ℝ 2)

lemma chasm_eq :
    Ev (∀ y ∈ B.page.area, B.chasm y =
      2 * (B.principal (pos y)).bil (B.φ y) (B.ride.dψ y.1)) := by
  refine Ev.forall_imp.mpr fun y hy => ?_
  evt [(h.ψ_line.uc hy).diff le_top] with d
  unfold chasm
  congr 2
  exact funext fun j => pd_inl (.inr j) d

lemma chasm_lower (y : ℋ Point) (hy : Ev (y.1 ∈ B.tail)) (hs : Ev (pos y ∈ tsupport B.χ)) :
    ordinary.Dom (size ℬ 0 (-1) y) ‖B.chasm y‖ ∧ Ev (B.chasm y ≠ 0) := by
  have d : ordinary.Dom (1 : ℋ ℝ) (B.rad y.1 * (B.principal (pos y)).bil (B.φ y) (B.ride.dψ y.1)) :=
    (h.beam _ (hy.and hs)).2.1
  have d' := (show ordinary.Dom (size ℬ 0 (-1) y) _ from .refl).mul d
  simp only [mul_one] at d'
  have e := d'.trans (b := ‖B.chasm y‖) (Gauge.Dom.of_le (by
    evt [h.chasm_eq, Book.on hy, Book.scale hy] with e t s
    rw [size, Book.ε_zero, one_mul, Real.rpow_neg s.1.le, Real.rpow_one,
      inv_mul_cancel_left₀ s.1.ne', e _ t, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (by norm_num)))
  refine ⟨e, ?_⟩
  obtain ⟨_, e⟩ := e
  evt [e, Book.scale hy] with e s
  intro z
  simp only [size, Book.ε_zero, one_mul, Real.norm_eq_abs, z, norm_zero, abs_zero, mul_zero,
    abs_nonpos_iff] at e
  exact (Real.rpow_pos_of_pos s.1 _).ne' e

lemma key_wisp : Wisp ℬ B.key 0 1 := by
  refine ⟨fun y hy => ?_, ?_, Ev.all fun _ _ _ _ _ => B.key_stone _ _ _⟩
  · by_cases hs : Ev (pos y ∈ tsupport B.χ)
    · obtain ⟨d, e⟩ := h.chasm_lower _ hy hs
      refine ((h.χ_wisp.edge.zero_sym hy).div (h.chasm_wisp.edge _ hy) d e).mono
        (Gauge.Dom.of_le ?_)
      evt [Book.scale hy] with s
      simp [size, Real.rpow_neg s.1.le]
    · refine Gauge.Sym.zero.congr ?_
      evt [Ev.not_iff.mpr hs] with hn
      filter_upwards [pos_continuous.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp hn)]
        with y e
      simp [key, e]
  · evt [h.low] with l
    intro y hy t
    have a : B.χ (pos y) = 0 := (l _ ⟨hy, t⟩).2.2
    simp [key, a]

lemma active {x : ℋ Base} (hx : Ev (x ∈ B.core)) (n : Ev (x ∉ B.still)) :
    Ev (x ∈ B.tail ∧ x.2 ∈ tsupport B.χ) := by
  evt [hx, n, h.low, h.one] with hx n l o
  exact ⟨⟨hx, fun u => n (l _ ⟨hx, u⟩).1⟩,
    subset_tsupport _ (by simp [o _ hx n])⟩

lemma key_mul :
    Ev (∀ y ∈ B.page.area, y.1 ∉ B.still → B.key y * B.chasm y = 1) := by
  refine Ev.forall_imp.mpr fun y hy => Ev.imp_iff.mpr fun n => ?_
  obtain ⟨t, hs⟩ := Ev.and_iff.mp (h.active hy n)
  evt [(h.chasm_lower y t hs).2, h.one, hy, n] with d o hy n
  simp [key, pos, o _ hy n, d]

end Good

end Score

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned
