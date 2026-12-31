module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tile.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Chain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hull.KSep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KPulse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Thermal grammar in a witness slice

Proofs towards `Tile.Theory`. Set up at one slice of the grammar.
We prove the Fourier and spill rules and the closure rules, including
passage through earlier edges. Tilted views (including the lease rule)
are treated separately.

A helpful point here: to infer grammar membership by Fourier synthesis,
we can show the individual modes are admitted using the synthetic
carrier at a fixed index. We don't need joint lifting of the carrier
across the frequencies: what we sum is made from actual coefficients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tile.Scene

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped RealArith
open DSL ZoomCalc ZoomCalc.KC

variable [Zoom] {t : Tune} {σ β ρ : Type} {N : ℕ}

local notation "Sheets" => Sheet β t.key ρ

/-- Working slice. -/
structure Cove (S : Scene β ρ) (p : t.Seat .pen)
    (r : ℝ) (A : Ground β ρ → Prop)
    (g : β → (ρ → K) → K4 → Wing.M4)
    (L : ℝ) (V : Sheets → Prop) : Prop extends S.Ready r A g where
  lower : 0 ≤ L
  upper : L ≤ S.gear.cap
  crew : Crew A V
  common : ∃ w, ∀ ⦃C⦄, V C → ∀ b, UniformZ w (C b)
  free {C} : V C → Sheet.Free (Set.Iic p.tile) C
  opened {C} : V C → S.Opened r C
  base {R} : A R → S.Opened (t := t) r (Ground.inert R)

variable {S : Scene β ρ} {p : t.Seat .pen} {r L : ℝ} {A : Ground β ρ → Prop}
variable {g : β → (ρ → K) → K4 → Wing.M4} {V : Sheet β t.key ρ → Prop}

theorem Input.cove {D : Set (MI σ)} {E G} {L : Ticket t.Color N → ℝ}
    (i : S.Input p r D E G L A g) (q) {d} (hd : d ∈ D) :
    S.Cove p r A g (L q) (G q d) := by
  obtain ⟨w, h⟩ := i.uniform
  have s := i.theory.sound q
  rw [p.post_tile] at s
  have zero := s.down.zero
  refine ⟨i.ready, i.lower q, i.upper q, ?_, ⟨w, fun _ => h hd⟩,
    s.free hd, i.opened hd, fun f => i.opened zero (i.base f)⟩
  have c := s.crew hd (fun _ => h hd)
  exact ⟨c.toStable,
    fun f => c.mul (i.theory.mono (fun _ => Fin.zero_le _) zero (i.base f)),
    c.dx, c.hol⟩

/-! ## Marks and carrier -/

open Stave (Bright)

theorem markClose {x y : K} (h : High 0 (y-x)) {c d : ℝ} (hc : K.real c ≤ x) (hd : d < c) :
    K.real d ≤ y := by
  have pos := sub_pos.mpr (K.real_strictMono hd)
  have pr := Price.real ((c-d)⁻¹)
  rw [map_inv₀, map_sub] at pr
  have low := pr.inv (inv_ne_zero pos.ne')
  rw [neg_zero, inv_inv] at low
  have e := h.abs_lt low
  rw [abs_of_pos pos] at e
  linarith [(abs_lt.mp e).1]

theorem brightClose {x y : K} (h : High 0 (y-x)) : Bright y ↔ Bright x := by
  have aux {x y : K} (h : High 0 (y-x)) : Bright x → Bright y := by
    rintro ⟨c, p, hc⟩
    exact ⟨_, half_pos p, markClose h hc (half_lt_self p)⟩
  exact ⟨aux (neg_sub y x ▸ h.neg), aux h⟩

theorem markSmall {x : K} (h : x ∈ Set.Icc (0 : K) 1) : Price 0 x :=
  Price.one.of_le h.1 h.2

theorem brightOne : Bright (1 : K) := ⟨1, one_pos, (map_one _).le⟩

theorem markHigh {m : Mast} {x} (h : m.Afloat x) : Bright (m.mark x) :=
  ⟨1/2, by norm_num, h _ (by norm_num)⟩

theorem flareAfloat [ChartTheory] {m : Mast} {x} (h : m.Afloat x) :
    flare 1 (m.mark x) = 1 := by
  have := h (1/2) (by norm_num)
  rw [map_div₀, map_one, map_ofNat] at this
  exact flare_one (by rw [pow_one]; linarith)

local macro "fee " c:term:max "[" args:term,* "]" : tactic => do
  let premises := #[← `(($c).lower), ← `(($c).upper), ← `(($c).valid.cap_le),
    ← `(($c).price), ← `(($c).gap), ← `(($c).valid.offset_nonneg),
    ← `(($c).valid.offset_le)] ++ args.getElems
  `(tactic| rarith [$premises,*])

namespace Cove

variable (c : S.Cove p r A g L V)
include c

variable {k : Dial} {b : β} {v : ρ → K} {x : K4}

theorem width : r ≤ 2 * S.gear.pitch := by fee c []

theorem freq (s : Small L k) : S.gear.Freq (k 0) :=
  ⟨cartInt_k.mp (cartInt_pi.mp s.lattice _), (s.price.apply _).mono (neg_le_neg c.upper)⟩

theorem skip {C} (h : V C) (b) : Clocks.Skip p.tile (C b) :=
  c.free h b _ Set.self_mem_Iic

theorem flag (a : (S.mast b v).Afloat x) : (S.stave b v).sail.flag x = 1 :=
  ((c.mast b).legal v).flag (markHigh a)

theorem tiled (a : (S.mast b v).Afloat x) : S.gear.tiled = true := by
  have f := c.flag a
  cases h : S.gear.tiled
  case true => rfl
  rw [(((c.stave b).legal v).sail.untiled h).1, Pi.zero_apply] at f
  exact (zero_ne_one f).elim

theorem phase (a : (S.mast b v).Afloat x) :
    ∃ f, S.Phase b v x r f ∧
      ∀ y ∈ disc r x, ∀ k, S.gear.Freq k → (S.mast b v).tile k y = wave (k * f y) := by
  obtain ⟨q, h, d⟩ := ((c.mast b).legal v).phase (markHigh a)
  have e := disc_anti c.price (x := x)
  exact ⟨q, ⟨h.mono e, fun _ hy => (d _ (e hy)).1⟩, fun _ hy => (d _ (e hy)).2⟩

theorem character (a : (S.mast b v).Afloat x) :
    ∃ z, ∀ k, S.gear.Freq k → (S.mast b v).tile k x = wave (k * z) := by
  obtain ⟨f, -, h⟩ := c.phase a
  exact ⟨_, h _ mem_disc_self⟩

variable [Finite ρ] [ArcTheory] {C : Sheet β t.key ρ}

theorem floats {v' y} (hy : (v', y) ∈ disc r (v, x)) :
    (S.mast b v').Afloat y ↔ (S.mast b v).Afloat x := by
  have aux {m m' : Mast} {x y} (h : High 0 (m'.mark y - m.mark x)) (a : m.Afloat x) :
      m'.Afloat y := by
    intro d hd
    obtain ⟨e, g, p⟩ := exists_between hd
    exact markClose h (a e p) g
  have h : High 0 ((S.mast b v').mark y - (S.mast b v).mark x) :=
    ((c.mast b).mark.hol (v, x)).mapsTo_disc
      (fun z _ => markSmall (((c.mast b).legal z.1).mark z.2)) (disc_anti c.price hy)
  exact ⟨aux (by rw [← neg_sub]; exact h.neg), aux h⟩

theorem afloat {y} (hy : y ∈ disc r x) :
    (S.mast b v).Afloat y ↔ (S.mast b v).Afloat x :=
  c.floats (by rw [disc_prod]; exact ⟨mem_disc_self, hy⟩)

theorem dark (h : S.Floats C) (a : ¬ (S.mast b v).Afloat x) (θ) :
    Set.EqOn (C b) 0 (disc r (θ, v, x)) := by
  rw [disc_prod]
  rintro ⟨θ', v', y⟩ hy
  exact not_ne_iff.mp fun g => a ((c.floats hy.2).mp (h g))

theorem afloat_uniform (h : V C) (f : S.Floats C) (b) : UniformZ r (C b) := by
  refine ⟨c.crew.good h b, ?_⟩
  rintro ⟨θ, v, x⟩
  by_cases a : (S.mast b v).Afloat x
  · exact c.opened h _ _ _ _ (.inl a)
  · exact (Hol.const _).congr (c.dark f a θ).symm

end Cove

/-- Spatial multiplier. -/
def cloak (S : Scene β ρ) (k : Dial) : Sheets :=
  fun b z => (S.mast b z.2.1).tile (k 0) z.2.2

theorem waveDial (k t : Dial) : waveZ k t = wave (k 0 * t 0) := by
  rw [waveZ, pairZ_pi, Fin.sum_univ_one, pairZ_k]

namespace Cove

variable (c : S.Cove p r A g L V)
include c

variable {k : Dial}

theorem cloakGood (s : Small L k) : Hull.Good (S.cloak (t := t) k) :=
  fun b => ((c.mast b).tile (c.freq s)).lifts.comp LiftsOn.id.snd (Set.mapsTo_univ ..)

set_option backward.isDefEq.respectTransparency.types false in
theorem carrierGood (s : Small L k) : Hull.Good (S.carrier p k) := by
  intro b
  unfold carrier; simp only [waveDial]
  have proj : Lifts (fun z : Site t.key ρ => z.1) := LiftsOn.id.fst
  have d := (proj.apply p.tile).apply 0
  exact (c.cloakGood s b).mul (.wave (.mul (.const _) d))

set_option backward.isDefEq.respectTransparency.types false in
theorem carrierUniform [ElemTheory] (s : Small L k) (b) :
    UniformZ (2*S.gear.pitch) (S.carrier p k b) := by
  refine ⟨c.carrierGood s b, fun z => ?_⟩
  unfold carrier; simp only [waveDial]
  apply Hol.mul
  · refine (((c.mast b).tile (c.freq s)).hol z.2).comp Hol.id.snd ?_
    rw [disc_prod]
    exact fun _ h => disc_anti (by fee c []) h.2
  · refine (hol_wave (k 0 * z.1 p.tile 0)).comp
      (.mul (.const _) ((Hol.id.fst.apply p.tile).apply _)) ?_
    intro y hy
    change High 0 (k 0 * _ - _)
    rw [← mul_sub]
    exact ((s.price.apply _).mul_high ((((show High _ (y-z) from hy).fst).apply _).apply _)).mono
      (by fee c [])

/-! ## Thermal hull -/

variable {C Y : Sheet β t.key ρ}

theorem inert (h : V C) : S.thermal p L V C :=
  Hull.mem (.inl h) (c.crew.good h)

theorem atomGood (s : Small L k) (h : V C) : Hull.Good (C * S.carrier p k) :=
  fun b => (c.crew.good h b).mul (c.carrierGood s b)

theorem atom (s : Small L k) (h : V C) (f : S.Floats C) :
    S.thermal p L V (C * S.carrier p k) :=
  Hull.mem (.inr ⟨_, _, s, h, f, rfl⟩) (c.atomGood s h)

end Cove

variable {Y : Sheet β t.key ρ} {k : Dial}

theorem stable [HullTheory] [Finite ρ] : Hull.Stable (S.thermal p L V) :=
  Hull.stable

theorem melt (y : S.thermal p L V Y) {P} (b : Hull.Stable P)
    (i : ∀ C, V C → P C)
    (a : ∀ k C, Small L k → V C → S.Floats C → P (C * S.carrier p k)) : P Y := by
  apply Hull.elim y b
  rintro _ (h|⟨k, C, s, h, f, rfl⟩) -
  · exact i _ h
  · exact a _ _ s h f

theorem thermal_mono {M W} (w : L ≤ M) (inc : ∀ C, V C → W C)
    (y : S.thermal p L V Y) : S.thermal p M W Y := by
  refine Hull.mono y ?_
  rintro _ (h|⟨k, C, s, h, f, rfl⟩)
  · exact .inl (inc _ h)
  · exact .inr ⟨_, _, { s with price := s.price.mono (neg_le_neg w) }, inc _ h, f, rfl⟩

section
variable [Finite ρ] [HullTheory]

theorem same (y : S.thermal p L V Y) {b b' z z'}
    (i : ∀ C, V C → C b z = C b' z')
    (a : ∀ k C, Small L k → V C → S.Floats C →
      (C * S.carrier p k) b z = (C * S.carrier p k) b' z') : Y b z = Y b' z' := by
  refine (Hull.elim y (Hull.stable_eqAt ..) ?_).2
  rintro _ (h|⟨k, C, s, h, f, rfl⟩) g
  · exact ⟨g, i _ h⟩
  · exact ⟨g, a _ _ s h f⟩

namespace Cove

variable (c : S.Cove p r A g L V)
include c

theorem agree {a b : β × (ρ → K)} {x} (h : (S.mast a.1 a.2).Afloat x →
    (S.mast b.1 b.2).Afloat x → ∀ k, S.gear.Freq k →
      (S.mast a.1 a.2).tile k x = (S.mast b.1 b.2).tile k x)
    (v : Agree V a b x) : Agree (S.thermal p L V) a b x := by
  intro Y y θ
  refine same y (fun _ f => v f _) ?_
  intro k C s g f
  have e := v g θ
  simp only [Pi.mul_apply, e, carrier]
  by_cases n : C b.1 (θ, b.2, x) = 0
  · rw [n, zero_mul, zero_mul]
  · rw [h (f (e.trans_ne n)) (f n) _ (c.freq s)]

theorem cool (y : S.thermal p L V Y) : Sheet.Free (Set.Iio p.tile) Y := by
  intro b i hi θ t x
  change i < p.tile at hi
  refine same y (fun _ h => c.free h b _ (Set.mem_Iic.mpr hi.le) θ t x) ?_
  intro k C s h _
  simp only [Pi.mul_apply, c.free h b _ (Set.mem_Iic.mpr hi.le) θ t x,
    carrier, Function.update_of_ne hi.ne']

set_option backward.isDefEq.respectTransparency.types false in
theorem wrap (y : S.thermal p L V Y) : S.Wrap p Y where
  cyclic := by
    rintro b ⟨θ, x⟩ t z hz
    unfold focus
    refine same y (fun C h => (c.skip h b θ (t+z) x).trans (c.skip h b θ t x).symm) ?_
    intro k C s h _
    simp only [Pi.mul_apply, c.skip h b θ (t+z) x, c.skip h b θ t x, carrier,
      Function.update_self, periodicZ_waveZ s.lattice t z hz]
  skip u b θ t x := by
    refine same y (fun _ h => c.skip h b θ t x) ?_
    intro k C s h f
    have n : C b (θ, x) = 0 := by
      by_contra e
      rw [c.tiled (f e)] at u
      contradiction
    simp only [Pi.mul_apply, c.skip h b θ t x, n, zero_mul]

end Cove
end

/-! ## Fourier rules -/

variable {C : Sheet β t.key ρ}

set_option backward.isDefEq.respectTransparency.types false in
theorem liftsTile {X R : Type} [Reps X R] {U : Set X}
    {f : X → Clocks t.key} {t' : X → Dial} (p : t.Seat .pen)
    (h : LiftsOn f U) (a : LiftsOn t' U) :
    LiftsOn (fun x => Function.update (f x) p.tile (t' x)) U := by
  apply LiftsOn.pi
  intro j
  by_cases e : j = p.tile
  · subst j; simpa only [Function.update_self]
  · simpa only [Function.update_of_ne e] using h.apply j

set_option backward.isDefEq.respectTransparency.types false in
theorem arcTile {f : K → Clocks t.key} {t' : K → Dial} (p : t.Seat .pen)
    (h : Arc f) (a : Arc t') : Arc (fun x => Function.update (f x) p.tile (t' x)) := by
  intro j
  by_cases e : j = p.tile
  · subst j; simpa only [Function.update_self]
  · simpa only [Function.update_of_ne e] using h.apply j

theorem liftFocus (p : t.Seat .pen) (y : Hull.Good Y) (b z) :
    Lifts (focus p Y b z) :=
  (y b).comp ((liftsTile p (.const _) .id).pair (.const _)) (Set.mapsTo_univ ..)

theorem waveDialLift {X R : Type} [Reps X R] {U : Set X} {f t : X → Dial}
    (h : LiftsOn f U) (a : LiftsOn t U) : LiftsOn (fun x => waveZ (f x) (t x)) U := by
  simp only [waveDial]
  exact ((h.apply 0).mul (a.apply 0)).wave

section
variable [Finite ρ] [HullTheory] [IntegrationTheory]
variable (p : t.Seat .pen)

theorem normalJoint :
    Hull.IsNormal (fun (Y : Sheets) b (z : Site t.key ρ × Dial) =>
      coeff p Y z.2 b z.1) := by
  unfold coeff focus
  simp only [fourierCoeffZ_apply, smul_eq_mul]
  exact Hull.normal_kernel unitZ id
    (fun _ => waveDialLift (.neg LiftsOn.id.fst.snd) LiftsOn.id.snd)
    (fun _ => (liftsTile p LiftsOn.id.fst.fst.fst LiftsOn.id.snd).pair LiftsOn.id.fst.fst.snd)

theorem normalCoeff (k) : Hull.IsNormal (fun Y : Sheets => coeff p Y k) :=
  (normalJoint p).then (Hull.normal_pull id
    (fun _ => (LiftsOn.id (A := Site t.key ρ)).pair (.const k)))
end

theorem negSmall (s : Small L k) : Small L (-k) :=
  ⟨s.lattice.neg, neg_ne_zero.mpr s.ne, s.price.neg⟩

namespace Cove

variable (c : S.Cove p r A g L V)
include c

open scoped Classical

theorem cloak_cancel (s : Small L k) (f : S.Floats C) :
    C * S.cloak k * S.cloak (-k) = C := by
  funext b z
  simp only [Pi.mul_apply, cloak]
  by_cases n : C b z = 0
  · rw [n, zero_mul, zero_mul]
  · obtain ⟨w, h⟩ := c.character (f n)
    rw [h _ (c.freq s), h _ (c.freq (negSmall s)), mul_assoc, ← wave_add]
    simp

set_option backward.isDefEq.respectTransparency.types false in
theorem focusAtom (h : V C) (k b z u) :
    focus p (C * S.carrier p k) b z u = waveZ k u • (C * S.cloak k : Sheets) b z := by
  simp only [focus, Pi.mul_apply, c.skip h b z.1 u z.2, carrier, cloak,
    Function.update_self, smul_eq_mul]
  rw [← mul_assoc, mul_comm _ (waveZ _ _)]

variable [FourierTheory]

theorem coeffInert (h : V C) (a : CartInt k) :
    coeff p C k = if k = 0 then C else 0 := by
  funext b z
  have e : focus p C b z = fun _ => C b z := funext fun _ => c.skip h b ..
  rw [coeff, e, fourierCoeffZ_const _ a]
  split <;> rfl

theorem coeffAtom {l} (s : Small L l) (h : V C) (a : CartInt k) :
    coeff p (C * S.carrier p l) k = if k = l then C * S.cloak l else 0 := by
  funext b z
  rw [coeff, funext (c.focusAtom h l b z), fourierCoeffZ_waveZ_smul _ s.lattice a]
  split <;> rfl

theorem meanInert (h : V C) : mean p C = C := by
  rw [← coeff_zero, c.coeffInert h .zero, ite_eq_left rfl]

theorem meanAtom (s : Small L k) (h : V C) : mean p (C * S.carrier p k) = 0 := by
  rw [← coeff_zero, c.coeffAtom s h .zero, ite_eq_right s.ne.symm]

variable [Finite ρ] [HullTheory] [IntegrationTheory]

theorem meanV (y : S.thermal p L V Y) : V (mean p Y) := by
  rw [← coeff_zero]
  refine Hull.mapElim y c.crew.toStable (normalCoeff p _) ?_
  rintro _ (h|⟨k, C, s, h, f, rfl⟩) -
  · rw [coeff_zero, c.meanInert h]
    exact h
  · rw [coeff_zero, c.meanAtom s h]
    exact c.crew.zero

theorem coeffNonzero (y : S.thermal p L V Y) (l : CartInt k) (n : k ≠ 0)
    {P} (b : Hull.Stable P)
    (a : ∀ C, Small L k → V C → S.Floats C → P (C * S.cloak k)) :
    P (coeff p Y k) := by
  refine Hull.mapElim y b (normalCoeff p _) ?_
  rintro _ (h|⟨i, C, s, h, f, rfl⟩) -
  · rw [c.coeffInert h l, ite_eq_right n]; exact b.zero
  · rw [c.coeffAtom s h l]
    split
    · subst i; exact a _ s h f
    · exact b.zero

theorem modes (y : S.thermal p L V Y) : S.Modes p L V Y := by
  intro k l n nz
  have s : Small L k := by
    by_contra no
    exact nz (c.coeffNonzero y l n Hull.stable_eq_zero (fun _ s => (no s).elim))
  have f : S.Floats (coeff p Y k) := by
    intro b z h
    by_contra no
    refine h (c.coeffNonzero y l n (Hull.stable_zeroAt b z) ?_).2
    intro C _ u f
    refine ⟨fun i => (c.crew.good u i).mul (c.cloakGood s i), ?_⟩
    have e : C b z = 0 := not_ne_iff.mp fun g => no (f g)
    simp [e]
  refine ⟨s.price, coeff p Y k * S.cloak (-k), ?_, fun _ _ h =>
    f (left_ne_zero_of_mul h), ?_⟩
  · refine (c.coeffNonzero y l n
      (Hull.stable_good.comap c.crew.toStable (Hull.normal_mul' (c.cloakGood (negSmall s)))) ?_).2
    intro C _ u f
    exact ⟨fun i => (c.crew.good u i).mul (c.cloakGood s i),
      (c.cloak_cancel s f).symm ▸ u⟩
  · have e := c.cloak_cancel (negSmall s) f
    rw [neg_neg] at e
    exact fun b z => congrFun (congrFun e.symm b) z

theorem excess (y : S.thermal p L V Y) {P} (b : Hull.Stable P)
    (a : ∀ k C, Small L k → V C → S.Floats C → P (C * S.carrier p k)) :
    P (Y - mean p Y) := by
  have idc : Hull.IsNormal (fun y : Sheets => y) :=
    Hull.normal_pull id (fun _ => LiftsOn.id)
  rw [← coeff_zero]
  refine Hull.mapElim (T := fun f => f - coeff p f 0) y b (idc.sub (normalCoeff p _)) ?_
  rintro _ (h|⟨k, C, s, h, f, rfl⟩) -
  · rw [coeff_zero, c.meanInert h, sub_self]
    exact b.zero
  · rw [coeff_zero, c.meanAtom s h, sub_zero]
    exact a _ _ s h f

theorem spill (y : S.thermal p L V Y) : S.Floats (Y - mean p Y) := by
  intro b z n
  by_contra h
  refine n (c.excess y (Hull.stable_zeroAt b z) ?_).2
  intro k C s u f
  exact ⟨c.atomGood s u, not_ne_iff.mp fun g => h (f (left_ne_zero_of_mul g))⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem decode [Hull.SepTheory] :
    S.thermal p L V Y ↔ Hull.Good Y ∧ Cyclic p Y ∧ V (mean p Y) ∧ S.Modes p L V Y := by
  refine ⟨fun y => ⟨Hull.good y, (c.wrap y).cyclic, c.meanV y, c.modes y⟩, ?_⟩
  rintro ⟨y, cy, m, a⟩
  let F := fun b z k => waveZ k (z.1 p.tile) * coeff p Y k b z
  have pr b z k (l : CartInt k) (n : coeff p Y k b z ≠ 0) : Price (-L) k := by
    by_cases e : k = 0
    · subst k; exact .zero
    exact (a l e (fun f => n (by rw [f];rfl))).1
  have eq : Y = fun b z => ∫ᶻ k, F b z k ∂gridZ := by
    funext b z
    have g := synthZ_fourierCoeffZ (liftFocus p y b z) (cy b z) ⟨_, pr b z⟩
    have e := congrFun g.symm (z.1 p.tile)
    rw [synthZ_apply, focus, Function.update_eq_self] at e
    exact e
  rw [eq]
  refine stable.lattice ?_ (fun b _ => ⟨_, fun z _ k l n =>
    pr b z k l (right_ne_zero_of_mul n)⟩) ?_
  · intro b
    apply LiftsOn.mul (waveDialLift LiftsOn.id.snd (LiftsOn.id.fst.fst.apply p.tile))
    exact ((normalJoint p).good y b).mono (Set.subset_univ _)
  · intro k l
    unfold F
    by_cases n : k = 0
    · subst k
      simpa [coeff_zero] using c.inert m
    by_cases e : coeff p Y k = 0
    · simp only [e, Pi.zero_apply, mul_zero]
      exact stable.zero
    obtain ⟨d, C, h, f, r⟩ := a l n e
    convert c.atom ⟨l, n, d⟩ h f using 1
    funext b z
    rw [r, mul_comm, mul_assoc]
    rfl

end Cove

/-! ## Removing the oscillation -/

namespace Cove

variable (c : S.Cove p r A g L V)
include c

variable [Finite ρ] [ArcTheory]
variable {b : β} {v : ρ → K} {x : K4} {w : ℝ} {f : K4 → K}

theorem removed (s : Small L k) (h : V C) (F : S.Floats C)
    (u : r ≤ w) (ph : S.Phase b v x w f) (θ) :
    Hol (fun y => wave (-k 0 * f y) * (C * S.cloak k : Sheets) b (θ, v, y))
      (disc w x) := by
  by_cases a : (S.mast b v).Afloat x
  · obtain ⟨g, q, e⟩ := c.phase a
    refine ((Hol.const (wave (k 0 * (g x-f x)))).mul
      (((c.afloat_uniform h F b).hol (θ, v, x)).comp
       ((Hol.const θ).pair ((Hol.const v).pair Hol.id)) ?_)).congr ?_
    · intro y hy
      rw [disc_prod, disc_prod]
      exact ⟨mem_disc_self, mem_disc_self, disc_anti u hy⟩
    · intro y hy
      have t := disc_anti u hy
      have d : g y - f y = g x - f x := by
        refine eq_of_price fun _ => ((q.hol.mono (disc_anti u)).sub ph.hol).price_sub_disc_of_dir
          ?_ hy mem_disc_self
        intro z hz
        have qz := disc_anti u hz
        rw [(q.hol.at_disc qz).difZ_sub (ph.hol.at_disc hz), q.dif z qz, ph.dif z hz, sub_self]
        exact .zero
      simp only [Pi.mul_apply, cloak]
      rw [e y t _ (c.freq s), ← d, mul_sub, sub_eq_add_neg, ← neg_mul, wave_add]
      ac_rfl
  · apply (Hol.const 0).congr
    intro y hy
    have n : C b (θ, v, y) = 0 := not_ne_iff.mp fun g =>
      a ((c.afloat (disc_anti u hy)).mp (F g))
    simp [n]

variable [HullTheory] [IntegrationTheory] [FourierTheory]

theorem peel (y : S.thermal p L V Y) (l : CartInt k) (n : k ≠ 0)
    (u : r ≤ w) (ph : S.Phase b v x w f) (θ) :
    Hol (fun z => wave (-k 0 * f z) * coeff p Y k b (θ, v, z)) (disc w x) := by
  by_cases e : coeff p Y k = 0
  · simp only [e, Pi.zero_apply, mul_zero]
    exact .const _
  obtain ⟨d, C, h, F, a⟩ := c.modes y l n e
  rw [show coeff p Y k = C * S.cloak k from funext fun _ => funext (a _)]
  exact c.removed ⟨l, n, d⟩ h F u ph θ

theorem peeltime (y : S.thermal p L V Y)
    (u : r ≤ w) (ph : S.Phase b v x w f) (θ t₀) :
    Hol (fun z => focus p (Y - mean p Y) b (θ, v, z) (fun _ => t₀ - f z))
      (disc w x) := by
  intro g a m
  have atile : Arc (fun t => (fun _ => t₀ - f (g t) : Dial)) :=
    fun _ => (Arc.const _).sub (ph.hol a m)
  refine (c.excess y (Hull.stable_arc b ((arcTile p (.const θ) atile).pair
    ((Arc.const v).pair a))) ?_).2
  intro k C s h F
  refine ⟨c.atomGood s h,
    ((Arc.const (wave (k 0*t₀))).mul (c.removed s h F u ph θ a m)).congr ?_⟩
  intro t _
  change _ = focus p (C * S.carrier p k) b (θ, v, g t) (fun _ => t₀ - f (g t))
  rw [c.focusAtom h, waveDial]
  rw [mul_sub, sub_eq_add_neg, ← neg_mul, wave_add, smul_eq_mul, mul_assoc]

end Cove

/-! ## Regularity and closure -/

theorem relax {X R : Type} [Sub X] [Prices X] [Arcs X] [Reps X R] {f : X → KC}
    {w} (h : UniformZ r f) (e : r ≤ w) : UniformZ w f :=
  ⟨h.lifts, fun x => (h.hol x).mono (disc_anti e)⟩

namespace Cove

variable (c : S.Cove p r A g L V)
include c

variable [Finite ρ] [ArcTheory] [ElemTheory]

theorem atomUniform (s : Small L k) (h : V C) (f : S.Floats C) (b) :
    UniformZ (2 * S.gear.pitch) ((C * S.carrier p k : Sheets) b) :=
  ⟨c.atomGood s h b, fun z =>
    ((relax (c.afloat_uniform h f b) c.width).hol z).mul ((c.carrierUniform s b).hol z)⟩

variable [HullTheory]

theorem uniform [FourierTheory] [IntegrationTheory] (y : S.thermal p L V Y) :
    ∀ b, UniformZ (2 * S.gear.pitch) ((Y - mean p Y) b) :=
  c.excess y (Hull.stable_uniform _) (fun _ _ => c.atomUniform)

theorem warmth : ∃ w, ∀ Y, S.thermal p L V Y → ∀ b, UniformZ w (Y b) := by
  obtain ⟨w, h⟩ := c.common
  exact ⟨_, fun Y y => melt y (Hull.stable_uniform _)
    (fun _ f b => relax (h f b) (le_max_left ..))
    (fun _ _ s h f b => relax (c.atomUniform s h f b) (le_max_right ..))⟩

end Cove

open Filter

theorem dxZero {b θ v x} (h : ∀ᶠ y in nhdsZ x, Y b (θ, v, y) = 0) (i) :
    Sheet.dx i Y b (θ, v, x) = 0 :=
  (difZ_congr (g := fun _ => 0) h _).trans (difZ_const ..)

def wind (S : Scene β ρ) (i : Fin 4) : Ground β ρ := fun b z =>
  flare 1 ((S.mast b z.1).mark z.2) * (S.stave b z.1).sail.freq z.2 i

namespace Cove

variable (c : S.Cove p r A g L V)
include c

variable [ArcTheory] [ElemTheory] [ChartTheory]

theorem difCarrier (s : Small L k) {b v x} (a : (S.mast b v).Afloat x) (θ i) :
    HasDifZ (fun y => S.carrier p k b (θ, v, y)) x (Pi.single i 1)
      (I * (2 * (K.pi : KC)) * k 0 * S.wind i b (v, x) * S.carrier p k b (θ, v, x)) := by
  obtain ⟨g, q, e⟩ := c.phase a
  have d := (q.hol.at_disc mem_disc_self).hasDifZ (Pi.single i 1)
  rw [q.dif _ mem_disc_self, dotProduct_single, mul_one] at d
  have h := (((HasDifZ.const (k 0)).mul d).wave).mul (.const (waveZ k (θ p.tile)))
  rw [zero_mul, zero_add, mul_zero, add_zero, ofK_mul] at h
  simp only [carrier, wind]
  rw [flareAfloat a, one_mul, e x mem_disc_self _ (c.freq s)]
  refine HasDifZ.congr (f := fun y => wave (k 0 * g y) * waveZ k (θ p.tile)) ?_ ?_
  · convert! h using 1
    ac_rfl
  · filter_upwards [disc_mem_nhdsZ r] with y hy
    rw [e y hy _ (c.freq s)]

variable [Finite ρ]

theorem dxAtom (s : Small L k) (h : V C) (f : S.Floats C) (i) :
    S.thermal p L V (Sheet.dx i (C * S.carrier p k)) := by
  let t : KC := I * (2 * K.pi) * k 0
  let D := Sheet.dx i C + t • ((S.wind i).inert * C)
  have dc : V D :=
    c.crew.add (c.crew.dx h i) (c.crew.smul _ (c.crew.mul (c.stocked.freq 1 i) h))
  have dark {b v x θ} (a : ¬ (S.mast b v).Afloat x) :
      D b (θ, v, x) = 0 ∧ Sheet.dx i (C * S.carrier p k) b (θ, v, x) = 0 := by
    have d y (hy : y ∈ disc r x) : C b (θ, v, y) = 0 :=
      not_ne_iff.mp fun g => a ((c.afloat hy).mp (f g))
    constructor
    · have z := dxZero (Y := C)
        (show ∀ᶠ y in nhdsZ x, C b (θ, v, y) = 0 from
          mem_of_superset (disc_mem_nhdsZ r) (fun y => d y)) i
      simp [D, z, d x mem_disc_self]
    · refine dxZero ?_ _
      filter_upwards [disc_mem_nhdsZ r] with y hy
      simp [d y hy]
  have DF : S.Floats D := by
    rintro b ⟨θ, v, x⟩ n
    exact of_not_not fun a => n (dark a).1
  convert! c.atom s dc DF using 1
  funext b ⟨θ, v, x⟩
  simp only [Pi.mul_apply]
  by_cases a : (S.mast b v).Afloat x
  · have g : Hol (fun y => C b (θ, v, y)) (disc r x) :=
      ((c.afloat_uniform h f b).hol (θ, v, x)).comp
        ((Hol.const θ).pair ((Hol.const v).pair Hol.id))
        (fun _ hy => by rw [disc_prod, disc_prod]; exact ⟨mem_disc_self, mem_disc_self, hy⟩)
    refine ((g.at_disc mem_disc_self).hasDifZ _ |>.mul
      (c.difCarrier s a θ i)).difZ.trans ?_
    change Sheet.dx i C b (θ, v, x) * _ + C b _ * (t * _ * _) =
      (Sheet.dx i C b (θ, v, x) + t * (S.wind i b (v, x) * C b (θ, v, x))) * _
    rw [add_mul]
    congr 1
    ac_rfl
  · rw [(dark a).2, (dark a).1, zero_mul]

theorem team [HullTheory] : Crew A (S.thermal p L V) where
  toStable := stable
  mul {G Y} h y := by
    have good : Hull.Good (G.inert (ι := t.key)) :=
      fun b => (c.basis.good h b).comp LiftsOn.id.snd (Set.mapsTo_univ ..)
    refine Hull.mapElim y stable (Hull.normal_mul good) ?_
    rintro _ (v|⟨k, C, s, v, f, rfl⟩) -
    · exact c.inert (c.crew.mul h v)
    · rw [← mul_assoc]
      exact c.atom s (c.crew.mul h v) (fun _ _ n => f (right_ne_zero_of_mul n))
  dx y i := by
    obtain ⟨_, w⟩ := c.warmth
    refine Hull.mapElimOn y stable (Sheet.normalOn_dx stable w i) ?_
    rintro _ (v|⟨k, C, s, v, f, rfl⟩) -
    · exact c.inert (c.crew.dx v i)
    · exact c.dxAtom s v f i
  hol y b z :=
    let ⟨_, w⟩ := c.warmth
    ⟨_, (w _ y b).hol z⟩

end Cove

set_option backward.isDefEq.respectTransparency.types false in
/-- Product rule to a target cove. -/
theorem Cove.product [Finite ρ] [HullTheory]
    (c : S.Cove p r A g L V) {V₁ V₂ X}
    (m : ∀ X Y, V₁ X → V₂ Y → V (X * Y))
    (x : S.thermal p L V₁ X) (y : S.thermal p L V₂ Y) :
    S.thermal p L V (X * Y) := by
  apply Hull.mulElim x y stable
  rintro X Y (u|⟨k, C, s, u, f, rfl⟩) (v|⟨l, D, t', v, g, rfl⟩) - -
  · exact c.inert (m _ _ u v)
  · rw [← mul_assoc]
    exact c.atom t' (m _ _ u v) (fun _ _ n => g (right_ne_zero_of_mul n))
  · rw [mul_right_comm]
    exact c.atom s (m _ _ u v) (fun _ _ n => f (left_ne_zero_of_mul n))
  · rw [mul_mul_mul_comm]
    have M := m _ _ u v
    by_cases e : k+l = 0
    · convert! c.inert M using 1
      funext b z
      by_cases n : C b z = 0
      · simp [n]
      obtain ⟨w, h⟩ := c.character (f n)
      simp only [Pi.mul_apply, carrier]
      rw [h _ (c.freq s), h _ (c.freq t'), mul_mul_mul_comm (wave _),
        ← wave_add, ← add_mul, ← Pi.add_apply, ← waveZ_add_left, e]
      simp
    · have a : Small L (k+l) := ⟨s.lattice.add t'.lattice, e, s.price.add t'.price⟩
      convert! c.atom a M (fun _ _ n => f (left_ne_zero_of_mul n)) using 1
      funext b z
      by_cases n : C b z = 0
      · simp [n]
      obtain ⟨w, h⟩ := c.character (f n)
      simp only [Pi.mul_apply, carrier]
      rw [h _ (c.freq s), h _ (c.freq t'), h _ (c.freq a),
        mul_mul_mul_comm (wave _), ← wave_add, ← add_mul, ← waveZ_add_left]
      rfl

namespace Input

variable [Finite ρ] [HullTheory]
variable {D : Set (MI σ)} {E : t.Color → Set (Sheet β t.key ρ → Sheet β t.key ρ)}
variable {G : Ticket t.Color N → Grammar σ β t.key ρ} {L : Ticket t.Color N → ℝ}
variable (i : S.Input p r D E G L A g)
include i

theorem warmSound [ArcTheory] [ElemTheory] [ChartTheory] (q) :
    Sound D (Set.Iio p.tile) (S.heat p (L q) (G q)) where
  down := (i.theory.sound q).down
  stable _ := stable
  one := (i.cove q (i.theory.sound q).down.zero).inert (i.theory.sound q).one
  mul hd := (i.cove q hd).product (fun _ _ => (i.theory.sound q).mul hd)
  cut := isLowerSet_Iio _
  free hd y := (i.cove q hd).cool y
  dx hd y := (i.cove q hd).team.dx y

theorem link [IntegrationTheory] [FourierTheory] (q) :
    Link D (Set.Iio p.tile) p.packet.post (S.heat p (L q) (G q)) (G q) := by
  rw [p.post_tile]
  have ins : insert p.tile (Set.Iio p.tile) = Set.Iic p.tile :=
    Set.ext fun x => le_iff_eq_or_lt.symm
  have b {d Y} (hd : d ∈ D) (y : S.heat p (L q) (G q) d Y) :
      G q d (Sheet.before (Set.Iic p.tile) Y) := by
    rw [← ins, Sheet.before_insert Y le_rfl,
      ((i.cove q hd).cool y).before_eq]
    exact (i.cove q hd).meanV y
  refine ⟨Set.Iio_subset_Iic_self, fun hd => (i.cove q hd).inert, b, ?_⟩
  intro u d f _ l h hd y
  by_cases e : p.tile ∈ u
  · rw [h.antisymm (by rw [← ins]; exact Set.insert_subset e l)]
    exact (i.cove q hd).inert (b hd y)
  · have u' : u = Set.Iio p.tile := by
      refine Set.Subset.antisymm (fun x xm => ?_) l
      exact lt_of_le_of_ne (Set.mem_Iic.mp (h xm)) (fun a => e (a ▸ xm))
    rw [u', ((i.cove q hd).cool y).before_eq]
    exact y

end Input

/-! ## Movement

Fix one earlier palette. Split an atom according to ride or fast.
On ride one commutes the edge with the carrier; on fast one uses pulse
transmission on a support subspace (for which the speed probes work).
-/

theorem pullScalar {I J : Type} [Reps I J] (μ : MeasureZ I) (f : I → KC) (z : KC) :
    z * integralZ μ f = ∫ᶻ x, z * f x ∂μ :=
  map_integralZ μ f (LinearMap.mulLeft K z)

def Couple (c : Chart K) (x y : K4) : Prop :=
  ∃ a z : Coord K, a.1 = z.1 ∧ Bright (c.light a) ∧ Bright (c.light z) ∧
    c.pos a = x ∧ c.pos z = y

theorem moveScalar [ChartTheory] (m : Move) {e : Ruling} (l : e.chart.Legal)
    {X Y : K4 → KC} {x z} (h : ∀ y, Couple e.chart x y → Y y = z * X y) :
    m.op e Y x = z * m.op e X x := by
  simp only [Move.op, Chart.push]
  by_cases n : flare m.root (e.chart.pad x) = 0
  · rw [n, zero_mul, zero_mul, mul_zero]
  rw [mul_left_comm z, Finset.mul_sum _ _ z]
  apply congrArg (_ * ·)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm z]
  by_cases a : e.chart.share j x = 0
  · simp [a]
  have p : Visible (e.chart.pad x) := ⟨_, n⟩
  have jx := (l.share j x).1.lt_of_ne (Ne.symm a)
  apply congrArg (_ * ·)
  simp only [Move.onChart, Move.slope, ChirpPair.edge]
  rw [pullScalar]
  refine integralZ_congr' fun y _ => ?_
  rw [mul_left_comm z, mul_left_comm z]
  apply congrArg (_ * ·)
  apply mul_eq_mul_left_iff.mpr
  refine or_iff_not_imp_right.mpr fun n' =>
    h _ ⟨e.chart.back j x, e.warp.unbend ((e.chart.back j x).1, y), rfl, ?_,
      visible_iff.mp ⟨_, left_ne_zero_of_mul n'⟩,
      l.pos_back p.pos jx, rfl⟩
  rw [l.light_back p.pos jx]
  exact visible_iff.mp p

structure Shore (S : Scene β ρ) (p : t.Seat .pen)
    (r : ℝ) (A : Ground β ρ → Prop) (g : β → (ρ → K) → K4 → Wing.M4)
    (L : ℝ) (V : Sheets → Prop)
    (P : Palette β ρ) (R : β → (ρ → K) → K4 → K) (w η c H : ℝ) : Prop
    extends S.Cove p r A g L V where
  quality : P.Quality w η c
  install : ∃ W, P.band ≤ W ∧ P.Installed W A
  feeW : w ≤ r
  feeη : η ≤ r
  band : P.band ≤ r
  bandwidth : P.band ≤ H
  against : Mast.Against A S.gear (fun b v => (S.stave b v).sail)
    S.mast H P.chart P.velocity R

def rudder (R : β → (ρ → K) → K4 → K) : Ground β ρ :=
  fun b z => R b z.1 z.2

namespace Shore

variable {P : Palette β ρ} {R : β → (ρ → K) → K4 → K} {w η c H : ℝ}
variable (h : S.Shore p r A g L V P R w η c H)
include h

variable [ChartTheory]

theorem haul (f : S.Floats C) {b v x y θ}
    (cpl : Couple (P.chart b v) x y)
    (a : R b v y ≠ 0) (n : C b (θ, v, y) ≠ 0) :
    (S.mast b v).Haul (P.chart b v) (R b v) x y := by
  refine ⟨f n, ?_, cpl⟩
  obtain ⟨_, z, _, _, light, _, rfl⟩ := cpl
  have pad := ((h.quality.chart b).legal v).pad_at (visible_iff.mpr light).pos
  exact (h.against.decide (pad.symm ▸ light) (markHigh (f n))).resolve_left a

/-- Ride part: twist moves the character out to the root of the edge. -/
theorem rider (s : Small L k) (v : V C) (f : S.Floats C) (m : Move)
    (moves : ∀ X, V X → V (P.apply m X)) :
    S.thermal p L V (P.apply m ((rudder R).inert * C * S.carrier p k)) := by
  obtain ⟨F, G, dF, dG, e⟩ := h.against.twist (h.freq s)
  let D : Sheets := Ground.inert F * ((rudder R).inert * C)
  let E := Ground.inert G * P.apply m D
  have vd : V D := h.crew.mul dF (h.crew.mul h.against.coeff v)
  have ve : V E := h.crew.mul dG (moves _ vd)
  have fe : S.Floats E := by
    rintro b ⟨θ, v, x⟩ n
    by_contra a
    have l : (P.rule b v).chart.Legal := (h.quality.chart b).legal v
    have p := right_ne_zero_of_mul n
    apply p
    unfold Palette.apply
    rw [moveScalar m l (X := 0) (z := 0), zero_mul]
    intro y cy
    simp only [D, Pi.mul_apply, Ground.inert, rudder, zero_mul]
    by_cases u : R b v y = 0
    · simp [u]
    by_cases z : C b (θ, v, y) = 0
    · simp [z]
    exact (a (h.against.holds (h.haul f cy u z)).1).elim
  convert! h.atom s ve fe using 1
  funext b ⟨θ, v, x⟩
  simp only [Palette.apply, E, Pi.mul_apply]
  rw [mul_right_comm _ _ (S.carrier p k b (θ, v, x))]
  have l : (P.rule b v).chart.Legal := (h.quality.chart b).legal v
  refine moveScalar m l fun y cy => ?_
  simp only [D, Pi.mul_apply, Ground.inert, rudder, carrier]
  by_cases u : R b v y = 0
  · simp [u]
  by_cases z : C b (θ, v, y) = 0
  · simp [z]
  rw [e (h.haul f cy u z)]
  ac_rfl

end Shore

def Zone (S : Scene β ρ) (P : Palette β ρ) (R : β → (ρ → K) → K4 → K)
    (b : β) (v : ρ → K) (x : K4) : Prop :=
  (S.mast b v).Afloat x ∧ (Visible ((P.chart b v).pad x) → R b v x = 0)

/-- Vanishing outside the zone. -/
def Burst (S : Scene β ρ) (P : Palette β ρ) (R : β → (ρ → K) → K4 → K)
    (Y : Sheets) : Prop :=
  ∀ ⦃b z⦄, Y b z ≠ 0 → S.Zone P R b z.2.1 z.2.2

variable {P : Palette β ρ} {R : β → (ρ → K) → K4 → K}

/-- Fast subspace. -/
def flotilla (S : Scene β ρ) (p : t.Seat .pen) (L : ℝ) (V : Sheets → Prop) (P : Palette β ρ)
    (R : β → (ρ → K) → K4 → K) (Y : Sheets) : Prop :=
  S.thermal p L V Y ∧ S.Burst P R Y

namespace Shore
variable {w η c H : ℝ}
variable (h : S.Shore p r A g L V P R w η c H)
include h

variable [ChartTheory] [Finite ρ] [ArcTheory]
variable {b : β} {v : ρ → K}

/-- On the visible overlap the rudder takes values 0 and 1 only, hence is
constant within the disc. -/
theorem outside {x} (n : ¬ S.Zone P R b v x) {y}
    (u : y ∈ disc r x) : ¬ S.Zone P R b v y := by
  intro z
  have a := (h.afloat u).mp z.1
  refine n ⟨a, fun p₀ => ?_⟩
  have bright := visible_iff.mp p₀
  have q := (h.quality.vision.chart b).rich v
  have bp t (ut : t ∈ disc r x) : Bright ((P.chart b v).pad t) :=
    (brightClose ((q.pad_reg.hol x).mapsTo_disc
      (fun t _ => markSmall (q.pad t)) (disc_anti h.feeW ut))).mpr bright
  have bin t ut := h.against.decide (bp t ut) (markHigh ((h.afloat ut).mpr a))
  have e := z.2 (visible_iff.mpr (bp y u))
  have G : Hol (fun t => (R b v t : KC)) (disc r x) :=
    (h.base h.against.coeff b 0 v x (.inl a)).comp
      ((Hol.const 0).pair ((Hol.const v).pair Hol.id))
      (fun _ ut => by rw [disc_prod, disc_prod]; exact ⟨mem_disc_self, mem_disc_self, ut⟩)
  have d := G.mapsTo_disc (p := 0)
    (fun t ut => by rcases bin t ut with r|r <;> simp [r, Price.zero, Price.one]) u
  refine (bin x mem_disc_self).resolve_right fun f => ?_
  change High 0 ((R b v y : KC) - (R b v x : KC)) at d
  rw [e, f, ofK_zero, ofK_one, zero_sub] at d
  have hn := Price.one.inv (one_ne_zero (α := KC))
  rw [neg_zero, inv_one] at hn
  have dh := d.neg
  rw [neg_neg] at dh
  exact (dh.lt hn).false

theorem swift [HullTheory] [ElemTheory] : Crew A (S.flotilla p L V P R) where
  toStable := by
    -- Indexed intersection.
    let I := {u : β × Site t.key ρ // ¬ S.Zone P R u.1 u.2.2.1 u.2.2.2}
    refine (h.team.toStable.and_forall
      (fun u : I => Hull.stable_zeroAt u.1.1 u.1.2)).congr fun _ =>
      and_congr_right fun y => ⟨?_, ?_⟩
    · exact fun r b z n => of_not_not fun h => n (r ⟨(b, z), h⟩).2
    · exact fun f u => ⟨Hull.good y, not_ne_iff.mp fun n => u.2 (f n)⟩
  hol y := h.team.hol y.1
  mul c y := ⟨h.team.mul c y.1, fun _ _ n => y.2 (right_ne_zero_of_mul n)⟩
  dx y i := by
    refine ⟨h.team.dx y.1 i, ?_⟩
    rintro b ⟨θ, v, x⟩ n
    refine of_not_not fun f => n (dxZero ?_ _)
    filter_upwards [disc_mem_nhdsZ r] with z u
    exact not_ne_iff.mp fun g => h.outside f u (y.2 g)

omit h [Finite ρ] [ChartTheory] in
-- On the microscopic disc, the wave of the nonlinear remainder is analytic.
theorem residual [ElemTheory] {z : K} {B : K → K} {q a d : ℝ}
    (w : Hol B (disc q z)) (pr : ∀ y ∈ disc q z, Price d (difZ B y 1))
    (qa : q ≤ a) (e : 0 < d+a-q+a) :
    Hol (fun y => wave (B y - difZ B z 1 * (y-z))) (disc a z) := by
  let f := fun y => B y - difZ B z 1 * (y-z)
  have g : Hol f (disc a z) :=
    (w.mono (disc_anti qa)).sub ((Hol.const _).mul (Hol.id.sub (.const _)))
  have small y (u : y ∈ disc a z) : Price (d+a-q) (difZ f y 1) := by
    have v := disc_anti qa u
    have D := (((w.at_disc v).hasDifZ 1).sub
      ((HasDifZ.const (difZ B z 1)).mul (HasDifZ.id.sub (.const z)))).difZ
    rw [zero_mul, sub_zero, mul_one, zero_add] at D
    rw [show difZ f y 1 = _ from D]
    exact (w.hol_difZ_const (.disc ..) 1).price_sub_disc pr v mem_disc_self
      (High.price u)
  refine (hol_wave (f z)).comp g (fun y u => ?_)
  apply Price.high _ e
  rw [add_comm _ a]
  refine g.price_sub_disc_of_dir (fun x v => ?_) u mem_disc_self
  rw [(g.at_disc v).difZ_eq_smul]
  exact (High.price u).smul (small _ v)

omit h
open Pulse
def track (P : Palette β ρ) (b : β) (v : ρ → K) (l : Launch K) (z : K) : K4 :=
  (P.chart b v).pos ((P.warp b v).unbend (l, z))

def rate (S : Scene β ρ) (P : Palette β ρ) (k : Dial) (b : β) (v : ρ → K) (x : K4) : K :=
  k 0 * (S.stave b v).sail.speed (P.velocity b v) x

variable {l : Launch K}
include h

/-- Short ruling segment at an earlier palette. -/
theorem short {z} (e : Visible (light P b v l z)) :
    Hol (track P b v l) (disc (8*r) z) ∧
      ∀ y ∈ disc (8*r) z, Visible (light P b v l y) ∧
        Visible ((P.chart b v).pad (track P b v l y)) ∧
        track P b v l y ∈ disc r (track P b v l z) ∧
        difZ (track P b v l) y 1 = P.velocity b v (track P b v l y) := by
  have c := h.quality.vision.chart b
  have q := c.rich v
  have o := h.quality.vision.warp b
  let a := fun y => (P.warp b v).unbend (l, y)
  have near {y} (u : y ∈ disc (8*r) z) :
      (v, a y) ∈ disc (r+η) (v, a z) := by
    refine o.maps_unbend (by fee h [h.quality.fee]) (v, l, z)
      (show (v, l, y) ∈ disc _ _ from ?_)
    rw [disc_prod, disc_prod]
    exact ⟨mem_disc_self, mem_disc_self, disc_anti (by fee h [h.feeW, h.feeη]) u⟩
  have m : Set.MapsTo a (disc (8*r) z) (disc w (a z)) :=
    fun _ u => disc_anti (by fee h [h.feeW, h.quality.fee]) (High.snd (near u))
  constructor
  · refine (q.pos.hol (a z)).comp (show Hol a _ from ?_) m
    exact ((o.unbend.hol (v, l, z)).comp
      ((Hol.const _).pair ((Hol.const _).pair Hol.id))
      (fun _ u => by rw [disc_prod, disc_prod]; exact ⟨mem_disc_self, mem_disc_self,
        disc_anti (by fee h [h.feeW]) u⟩)).snd
  intro y u
  have v' : Visible ((P.chart b v).light (a y)) := visible_iff.mpr
    ((brightClose ((q.light_reg.hol _).mapsTo_disc
      (fun t _ => markSmall (q.light t)) (m u))).mpr (visible_iff.mp e))
  refine ⟨v', (q.pad_at v'.pos).symm ▸ v',
    High.snd (c.maps_embark h.feeW e (near u)), ?_⟩
  have d := h.quality.vision.velocity_dif v'.pos
  dsimp only at d
  rw [show (P.warp b v).slope (a y) = y from (o.rich v).slope_aff _ _] at d
  exact d

omit h [Finite ρ] [ChartTheory] [ArcTheory] in
theorem kLow (s : Small L k) : Low 0 (k 0) := by
  have i := cartInt_k.mp (cartInt_pi.mp s.lattice 0)
  have z := cartInt_k.mp .zero
  have n : k 0 ≠ 0 := fun e => s.ne (funext (Fin.forall_fin_one.mpr e))
  have one := Price.one.inv (one_ne_zero (α := K))
  rw [inv_one, neg_zero] at one
  apply one.of_abs_le
  rw [_root_.abs_one]
  rcases n.lt_or_gt with a|a
  · rw [abs_of_neg a]; linarith [i.add_one_le z a]
  · rw [abs_of_pos a]; simpa using z.add_one_le i a

variable [ElemTheory]
local notation "rad" => (3*S.gear.pitch/4)
local notation "gap'" => (9*S.gear.pitch/10)

theorem beat (s : Small L k) (m : V C) (f : S.Burst P R C)
    {z} (e : Visible (light P b v l z)) (θ) :
    Beat rad gap' (rate S P k b v (track P b v l z)) (fun δ =>
      (Action.carrier t.key).act (-(rate S P k b v (track P b v l z) * δ))
        (C * S.carrier p k) b (θ, v, track P b v l (z+δ))) := by
  simp only [Action.act_carrier, Pi.mul_apply]
  let y := track P b v l
  obtain ⟨T, d⟩ := h.short e
  have pad := (d z mem_disc_self).2.1
  have near : Set.MapsTo (fun δ => z+δ) (disc rad 0) (disc rad z) := by
    intro δ u
    simpa [disc] using u
  have narrow : disc rad z ⊆ disc (8*r) z := disc_anti (by fee h [])
  by_cases n : ¬ S.Zone P R b v (y z)
  · right
    intro δ u
    have a := h.outside n (d _ (narrow (near u))).2.2.1
    have t : C b (θ, v, track P b v l (z+δ)) = 0 :=
      not_ne_iff.mp fun g => a (f g)
    beta_reduce
    rw [t, zero_mul, mul_zero]
  obtain ⟨a, r0⟩ := not_not.mp n
  left
  refine ⟨((kLow s).mul (h.against.low (visible_iff.mp pad)
    (markHigh a) (r0 pad))).mono (by fee h []), ?_⟩
  obtain ⟨q, Q, pe⟩ := h.phase a
  have ty : Set.MapsTo y (disc (8*r) z) (disc r (y z)) := fun _ u => (d _ u).2.2.1
  have o : Hol (fun t => q (y t)) (disc (8*r) z) := Q.hol.comp T ty
  let B t := k 0 * q (y t)
  have bo : Hol B (disc (8*r) z) := (Hol.const _).mul o
  have db t (u : t ∈ disc (8*r) z) :
      difZ B t 1 = rate S P k b v (y t) := by
    have g := ((HasDifZ.const (k 0)).mul ((o.at_disc u).hasDifZ 1)).difZ
    rw [zero_mul, zero_add, (Q.hol.at_disc (ty u)).difZ_comp (T.at_disc u), Q.dif _ (ty u),
      (d _ u).2.2.2] at g
    exact g
  have pd t (u : t ∈ disc (8*r) z) : Price (-S.gear.pitch - 4*r) (difZ B t 1) := by
    rw [db t u]
    have p := h.quality.vision.velocity_price (d _ u).2.1.pos
    have bl : Bright ((S.stave b v).sail.flag (y t)) := by
      rw [h.flag ((h.afloat (ty u)).mpr a)]
      exact brightOne
    have q := ((h.stave b).legal v).sail.freq bl
    unfold rate Sail.speed dotProduct
    refine ((s.price.apply 0).mul (.sum (fun i _ => (q.apply i).mul (p.apply i)))).mono ?_
    fee h [h.feeW, h.feeη]
  have cb : Hol (fun t => C b (θ, v, y t)) (disc rad z) :=
    ((h.opened m b θ v (y z) (.inl a)).comp
      ((Hol.const θ).pair ((Hol.const v).pair T))
      (fun _ u => by
        rw [disc_prod, disc_prod]; exact ⟨mem_disc_self, mem_disc_self, ty u⟩)).mono narrow
  have W := residual (a := rad) bo pd (by fee h []) (by fee h [])
  refine (((cb.mul W).mul (.const (waveZ k (θ p.tile)))).comp
    ((Hol.const z).add Hol.id) near).congr ?_
  intro δ u
  dsimp only [carrier]
  rw [db z mem_disc_self, add_sub_cancel_left, sub_eq_add_neg, wave_add,
    pe _ (ty (narrow (near u))) _ (h.freq s)]
  dsimp only [B, y]
  ac_rfl

variable [HullTheory] [PulseTheory]

/-- For speed probing on the fast subspace, the extra factors in the test
hypothesis are one wherever required. -/
theorem micro (s : Small L k) (m : V C) (f : S.Burst P R C) :
    Micro (Action.carrier t.key) rad gap' P
      (S.flotilla p L V P R) (C * S.carrier p k) := by
  intro n
  refine ⟨fun b z => rate S P k b z.2.1 z.2.2, ?_, ?_, ?_, ?_⟩
  · intro b
    have fr := (h.stave b).freq.lifts
    have u := h.quality.vision.velocity_lifts b
    have d : Lifts (Function.uncurry (rate S P k b)) :=
      (LiftsOn.const (k 0)).mul (.sum (s := Finset.univ) (fun i _ => (fr.apply i).mul (u.apply i)))
    exact d.comp LiftsOn.id.snd (Set.mapsTo_univ ..)
  · intros; rw [Action.shift_carrier]
  · intro ζ m a sup _ F Y
    have t := h.against.probe (n+1) (m/k 0) (relax a h.bandwidth) (by
      intro x n
      by_contra r
      obtain ⟨lo, hi⟩ := sup x r
      exact n.not_ge (abs_le.mpr ⟨(show (-2 : K) ≤ 1/2 by norm_num).trans lo, hi⟩))
    convert! h.swift.mul t Y using 1
    funext b ⟨θ, v, x⟩
    simp only [Pi.mul_apply, Ground.inert]
    by_cases z : F b (θ, v, x) = 0
    · simp [z]
    by_cases u : flare (n+1) ((P.chart b v).pad x) = 0
    · simp [u]
    have zx : S.Zone P R b v x := Y.2 z
    have t' : ∀ n, flare (n+1) ((S.mast b v).mark x) = 1 := by
      intro n
      induction n with
      | zero => exact flareAfloat zx.1
      | succ i ih => exact flare_next (ih.trans_ne one_ne_zero)
    rw [zx.2 ⟨_, u⟩, ofK_zero, sub_zero, mul_one, t', mul_one, rate, div_div_eq_mul_div]
    rw [mul_comm (k 0)]
  · intro b v l
    exact .inr ⟨cheap h.quality (by fee h [h.feeW]) (by fee h [h.feeW, h.band]) b v l,
      fun _ n => h.beat s m f ⟨_, n⟩⟩

theorem fast {op} (e : op ∈ P.edges) (s : Small L k) (m : V C) (f : S.Burst P R C) :
    S.thermal p L V (op (C * S.carrier p k)) := by
  obtain ⟨_, b, i⟩ := h.install
  exact (transmit h.quality h.basis i b h.swift
    ⟨h.atom s m (fun _ _ n => (f n).1), fun _ _ n => f (left_ne_zero_of_mul n)⟩
    (rotate_carrier h.swift.toStable) (signal_carrier _) (h.micro s m f)
    (by fee h [h.band]) e).1

theorem move {op} (e : op ∈ P.edges) (m : ∀ C, V C → V (op C)) (y : S.thermal p L V Y) :
    S.thermal p L V (op Y) := by
  have n := h.quality.vision.normal_edge e
  refine Hull.mapElim y stable n ?_
  rintro _ (v|⟨k, C, s, v, f, rfl⟩) -
  · exact h.inert (m _ v)
  let D : Sheets := (rudder R).inert * C
  have d : V D := h.crew.mul h.against.coeff v
  have F : S.Burst P R (C - D) := by
    rintro b ⟨θ, v, x⟩ ne
    simp only [D, Pi.sub_apply, Pi.mul_apply, Ground.inert, rudder] at ne
    have a : C b (θ, v, x) ≠ 0 := fun z => ne (by rw [z, mul_zero, sub_self])
    refine ⟨f a, fun light => (h.against.decide (visible_iff.mp light)
      (markHigh (f a))).resolve_right ?_⟩
    intro u
    exact ne (by rw [show R b v x = 1 from u, ofK_one, one_mul, sub_self])
  have u := h.crew.sub v d
  rw [← sub_add_cancel C D, add_mul,
    n.map_add (h.atomGood s u) (h.atomGood s d)
      (by rw [← add_mul, sub_add_cancel]; exact h.atomGood s v)]
  refine stable.add (h.fast e s u F) ?_
  obtain ⟨m', _, rfl⟩ := e
  exact h.rider s v f m' m

end Shore

variable [Finite ρ] [ArcTheory] [ElemTheory] [ChartTheory] [HullTheory] [PulseTheory]

theorem Cove.move (c : S.Cove p r A g L V) {op}
    (e : S.Earlier r A g op) (m : ∀ C, V C → V (op C)) (y : S.thermal p L V Y) :
    S.thermal p L V (op Y) := by
  obtain ⟨P, e, b, ⟨_, _, _, w, η, _, q⟩, i, _, u, a⟩ := e
  obtain ⟨_, a⟩ := a.mast
  exact Shore.move ⟨c, q, i, w, η, b, u, a⟩ e m y

/-- After spending a ticket, the edge's color is active, so that we can
work in one slice for the move argument. -/
theorem Input.heat {D : Set (MI σ)} {E G} {L : Ticket t.Color N → ℝ}
    (i : S.Input p r D E G L A g) :
    DSL.Theory D (Set.Iio p.tile) E (fun q => S.heat p (L q) (G q)) := by
  have mono {q q' d f} (l : q ≤ q') (hd : d ∈ D) :
      S.heat p (L q) (G q) d f → S.heat p (L q') (G q') d f :=
    thermal_mono (i.mono l) (fun _ => i.theory.mono l hd)
  refine ⟨i.warmSound, mono, ?_⟩
  intro q c _ d f en op hd y
  exact mono (Ticket.step_le q c) hd ((i.cove _ hd).move (i.earlier op)
    (fun _ => i.theory.edge_active en.active_step op hd) y)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tile.Scene
