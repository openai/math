module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Incident.Signal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Pixel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SendGlyph
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff

/-!
# Modulated glyphs

How the theory of a signal on ordinary tests feeds into the actual
singleton fields of a pixel.

* `stamp`: test for a slot, in positive convention, with modulation
  exponential.
* `Link`: hypothesis that the fields have this signal description
  modulo negligible.
* `crest`: derivatives of the test after taking out the modulation,
  at the label. Symbol order and plot on paths.
* `Link.read`: get the recording (1-jet, carrier removed).
* `Link.single`, `Link.path`: approximate the field itself with
  total phase removed (carrier plus modulation), via the table
  on these crests.

`Dirty` constructs the link.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Incident

set_option autoImplicit false
set_option synthInstance.maxSize 512

noncomputable section

open scoped Price

open Fifth Fifth.Canon ER
open Filter Topology
open scoped ContDiff Accelerate FastAdditive

/-! ## Signs -/

def dir (s : Bool) : ℝ := if s then 1 else -1

lemma ex_add (s t : ℝ) : ex (s+t) = ex s * ex t := by
  rw [ex, Complex.ofReal_add, mul_add, Complex.exp_add]; rfl

lemma ex_star (s : ℝ) : ex (-s) = star (ex s) := by
  simp [ex, ← Complex.exp_conj]

lemma turn_ex (b : Bool) (s : ℝ) : turn b (ex s) = ex (dir b * s) := by
  cases b <;> simp [dir, turn, ex_star]

lemma ex_zero : ex 0 = 1 := by simp [ex]

lemma norm_ex (s : ℝ) : ‖ex s‖ = 1 := by simp [ex]

def turnL (s : Bool) : Ten ℂ →L[ℝ] Ten ℂ :=
  if s then .id ℝ _ else (starL' ℝ).toContinuousLinearMap

lemma turnL_apply (s : Bool) (T : Ten ℂ) : turnL s T = turn s T := by cases s <;> rfl

lemma turn_twice (s : Bool) (T : Ten ℂ) : turn s (turn s T) = T := by
  cases s <;> simp [turn]

lemma turn_smul (s : Bool) (z : ℂ) (T : Ten ℂ) :
    turn s (z • T) = turn s z • turn s T := by
  cases s <;> simp [turn]

lemma turn_sub (s : Bool) (T U : Ten ℂ) :
    turn s (T - U) = turn s T - turn s U := by cases s <;> simp [turn]

variable {x : ℋ (X 4)}

lemma turn_bd (s : ℋ Bool) {a : ℝ} {T : ℋ (Ten ℂ)} (h : K.Bd a T) :
    K.Bd a (turn s T) :=
  h.mono_left (.all (by intro; cases s <;> simp [turn]))

lemma ex_bd (f : ℋ ℝ) : K.Bd 0 (ex f) :=
  (K.const_bd (1 : ℂ)).mono_left (.all (by intro; rw [norm_ex, norm_one]))

lemma turn_sym (s : ℋ Bool) {d a : ℝ} {F : ℋ CT} (h : K.Sym d a F x) :
    K.Sym d a (fun y => turn s (F y)) x := by
  obtain ⟨b, hb⟩ := Ev.exists_const s
  refine (h.clm (turnL b)).congr ?_
  evt [hb]
  exact Eventually.of_forall fun _ => by simp only [hb, turnL_apply]

/-! ## Positive convention -/

variable [Epoch]

abbrev thread (P : Pixel) (i : Slot) : Fibre := P.base.loom.beam i.1

section
variable [Cur]

abbrev sign (P : Pixel) (i : Slot) := P.polar.pos i
abbrev mesh (P : Pixel) (i : Slot) := printY (thread P i)
abbrev stamp (P : Pixel) (i : Slot) := illuminate P.spot i.1 i.2

def phase (P : Pixel) (i : Slot) (Y : X 3) : ℝ :=
  (if i.2 then dir (sign P i) * P.L else 0) * P.beta i.1 Y

def ripple (P : Pixel) (i : Slot) (x : X 4) :=
  ex (-phase P i (mesh P i x))

end

lemma stamp_eq [Cur] (P : Pixel) (i : Slot) (Y : X 3) :
    stamp P i Y = ex (phase P i Y) * turn (sign P i) (P.payload i Y) := by
  unfold stamp
  rw [Pixel.illuminate]
  let q := if i.2 then P.L * P.beta i.1 Y else 0
  have hp : P.polar.program P.payload i Y = ex q * P.payload i Y := by
    by_cases h : i.2 = true <;> simp [q, h, Polar.program, ex_zero, Pixel.polar]
  have he : phase P i Y = dir (sign P i) * q := by
    by_cases h : i.2 = true <;> simp [phase, h, q, mul_assoc]
  rw [he, ← turn_ex]
  change turn (sign P i) (_ : Glyph) Y = _
  cases sign P i <;> simp [turn, hp]

lemma stamp_atom [Cur] (P : Pixel) (j : Bool) :
    stamp P (j, true) = (P.atom j).p := by
  simp [stamp, illuminate, Spot.glyph, Pixel.spot]

abbrev pulse [Cur] (n : ℤ) (v : Low) (P : Pixel) (i : Slot) : Lamp :=
  ⟨thread P i, i.2, n, v⟩

/-- Positive carrier. -/
def hum [Cur] (P : Pixel) (i : Slot) (x : X 4) :=
  ex (K.val * (P.polar.eye i.1).phi x)

def pulseWave [Cur] (n : ℤ) (v : Low) (P : Pixel) (i : Slot) (x : X 4) : Ten ℂ :=
  K.val⁻¹ • turn (sign P i)
    (hum P i x • (pulse n v P i).out (stamp P i) x)

/-- Identification of singleton coefficients with the signal. -/
structure Link (c : Tint) (P : ℋ Pixel) (n : ℋ ℤ) (v : ℋ Low) (U : ℋ Burst) (r B : ℝ) :
    Prop where
  ok : Pixel.Valid P c
  lamp (i : Slot) : Lamp.OK (pulse n v P i) c.h r B
  coarse (i : Slot) (x : ℋ (X 4)) (hx : World x) :
    K.Sym 1 8500 (U.stripped P.polar {i}) x
  error (i : Slot) (x : ℋ (X 4)) (hx : World x) :
    K.Negl (U.wave {i} x - pulseWave n v P i x)

lemma hum_sign [Cur] (P : Pixel) (i : Slot) (x : X 4) :
    turn (sign P i) (hum P i x) = ex (P.polar.carrier i x) := by
  rw [hum, turn_ex, sign, ← mul_assoc, Polar.carrier]
  cases P.polar.pos i <;> simp [dir]

lemma apply_carrier [Cur] (n : ℤ) (v : Low) (P : Pixel) (i : Slot) (x : X 4) :
    ex (-P.polar.carrier i x) • pulseWave n v P i x =
      K.val⁻¹ • turn (sign P i) ((pulse n v P i).out (stamp P i) x) := by
  rw [pulseWave, turn_smul, hum_sign, smul_comm, smul_smul, ← ex_add,
    neg_add_cancel, ex_zero, one_smul]

lemma peel [Cur] (P : Pixel) (i : Slot) (U : Burst) (x : X 4) :
    U.stripped P.polar {i} x =
      K.val⁻¹ • turn (sign P i) (ripple P i x • turn (sign P i) (U.face P.polar i x)) := by
  have eq : turn (sign P i) (ripple P i x) =
      ex (-(if i.2 then P.polar.modPhase i.1 x else 0)) := by
    rw [ripple, turn_ex, phase]
    cases i.2 <;> cases sign P i <;>
      simp [dir, Polar.modPhase] <;> rfl
  rw [turn_smul, turn_twice, eq, Burst.stripped, Polar.phase, Finset.sum_singleton, neg_add_rev,
    ex_add, mul_smul, smul_comm K.val⁻¹, Burst.face, mul_smul, Complex.coe_smul,
    inv_smul_smul₀ K.pos.ne']

/-! ## Jets stripped of the modulation -/

def crest [Cur] (P : Pixel) (i : Slot) (w : List (Fin 3)) (Y : X 3) : ℂ :=
  ex (-phase P i Y) * pds w (stamp P i) Y

lemma crest_nil [Cur] (P : Pixel) (i : Slot) (Y : X 3) :
    crest P i [] Y = turn (sign P i) (P.payload i Y) := by
  rw [crest, pds_nil, stamp_eq, ← mul_assoc, ← ex_add, neg_add_cancel, ex_zero, one_mul]

/-! ## Price checks -/

variable {P : ℋ Pixel} {c : Tint}

lemma thread_valid (h : Pixel.Valid P c) (i : Slot) : Ev (thread P i ∈ fibres) :=
  h.ready.loom.mono fun hl => beam_mem_fibres.mpr hl

lemma atom_valid (h : Pixel.Valid P c) (j : Bool) :
    FlashAtom.Valid c (P.spot.fastDir j) (spotY P.spot j) (P.atom j) :=
  h.ready.atom j _ (.all (Multiset.mem_singleton.mpr rfl))

variable [Ladder]

lemma slow (c : Tint) : z ≤ c.h := by cases c <;> dsimp only [Tint.h, Tint.r] <;> price
lemma gap (c : Tint) : c.h ≤ c.x := by cases c <;> dsimp only [Tint.h, Tint.r, Tint.x] <;> price
lemma fast (c : Tint) : c.x ≤ p := by cases c <;> dsimp only [Tint.x] <;> price

lemma beside (hx : World x) {y : ℋ (X 4)} (hy : K.Bd (-1) (y-x)) : World y :=
  Ret.nearby hx hy (by price)

lemma cost (h : Pixel.Valid P c) (i : Slot) (Y : ℋ (X 3)) :
    K.Sym c.h 0 (P.payload i) Y := by
  rcases i with ⟨j, _ | _⟩
  · have hb := Send.bias_good (s := P.base) (b := j) Y
    rw [neg_zero] at hb
    exact hb.kcost (by cases c <;> dsimp only [Tint.h, Tint.r] <;> price)
  · exact h.cost j Y

lemma stamp_good (h : Pixel.Valid P c) (i : Slot) :
    Glyph.Good p 0 (stamp P i) := by
  have g : Glyph.Good p (-1000) (stamp P i) := by
    rcases i with ⟨j, _ | _⟩
    · exact Send.bias_good.mono (by price) (by price)
    · simp only [stamp_atom]
      exact ((atom_valid h j).good h.ready).mono (fast c) le_rfl
  refine g.renew (fun y => ?_)
  rw [neg_zero]
  refine (cost h i y).kval.mono_left (.all ?_)
  intro
  change ‖stamp P i y‖ ≤ _
  rw [stamp_eq, norm_mul, norm_ex, one_mul]
  cases sign P i <;> simp [turn]

lemma stamp_top (h : Pixel.Valid P c) (i : Slot) :
    Glyph.Good flashTop 0 (stamp P i) :=
  (stamp_good h i).mono (by unfold flashTop; price) le_rfl

/-! ## Symbol calculus -/

lemma mesh_reg (h : Pixel.Valid P c) (i : Slot) (hx : World x) :
    K.Wander c.h (-c.h) (mesh P i) x :=
  ((h.ok.eye i.1).Y_reg _ hx).kpay (slow c) (by price)

omit [Ladder] in
lemma factor_bd (h : Pixel.Valid P c) (i : Slot) :
    K.Bd c.x (if i.2 then dir (sign P i) * P.L else 0) :=
  h.ok.freq.bd.mono_left (.all (by intro; cases i.2 <;> cases sign P i <;>
    simp [dir, Pixel.polar]))

omit [Ladder] in
lemma phase_reg (h : Pixel.Valid P c) (i : Slot) (hx : World x) :
    K.Wander c.h (c.x + -c.h) (phase P i) (mesh P i x) :=
  (h.ok.drift i.1 x hx).ksmul (factor_bd h i)

lemma phase_sym (h : Pixel.Valid P c) (i : Slot) (hx : World x) :
    K.Sym c.h c.x (phase P i) (mesh P i x) :=
  ((phase_reg h i hx).kmono (by price only [slow c])).ksym
    (((factor_bd h i).mul (h.beta i.1 x hx)).mono (by price))

lemma crest_cons (h : Pixel.Valid P c) (i : Slot) (hx : World x)
    (w : List (Fin 3)) (j : Fin 3) :
    Ev (crest P i (j :: w) =ᶠ[𝓝 (mesh P i x)] fun Y =>
        pd j (crest P i w) Y + (Complex.I * pd j (phase P i) Y) * crest P i w Y) := by
  evt [(phase_reg h i hx).uc 1 le_top,
    ((stamp_good h i (mesh P i x)).kpds w).uc 1 le_top] with hp hd
  have hp := ((PD.leaf (i := j) hp).neg.ofReal.const_mul (a := Complex.I)).cexp
  filter_upwards [(hp.mul (.leaf hd)).ev] with Y h
  unfold crest ex
  rw [pds_cons, h, Complex.ofReal_neg (pd j _ _)]
  ring

lemma crest_reg (h : Pixel.Valid P c) (i : Slot) (hx : World x)
    (w : List (Fin 3)) :
    K.Sym c.h (c.x * w.length) (crest P i w) (mesh P i x) := by
  induction w with
  | nil =>
    obtain ⟨b, hb⟩ := Ev.exists_const (sign P i)
    have s : K.Sym c.h 0 (fun Y => turn b (P.payload i Y)) (mesh P i x) := by
      cases b
      · exact (cost h i _).clm Complex.conjCLE.toContinuousLinearMap
      · exact cost h i _
    rw [List.length_nil, Nat.cast_zero, mul_zero]
    refine s.congr ?_
    evt [hb]
    exact Eventually.of_forall fun Y => by rw [crest_nil, hb]
  | cons j w ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    apply Gauge.Sym.congr _ (crest_cons h i hx w j)
    apply Gauge.Sym.add ((ih.kpd j).kmono (by price only [gap c]))
    exact (((Gauge.Sym.kfixed Complex.I).kmul
      (((phase_reg h i hx).kpd j).clm Complex.ofRealCLM)).kmul ih).kmono (by price)

/-! ## Polar curves -/

section
open scoped Est
variable {k : PlotKind} {P : ℋ (ℝ → Pixel)}
    (h : ∀ t : ℋ ℝ, K.PlotDom k t → Pixel.Valid (P t) c)
    (hp : Pixel.Path k P)

include hp

omit [Ladder] in
lemma path_thread (i : Slot) {t : ℋ ℝ} (ht : K.PlotDom k t) :
    Ev (thread (P t) i = thread (P 1) i) :=
  (hp.same t ht).mono fun h => congrArg (fun s : Spot => s.loom.beam i.1) h.1

omit [Ladder] in
lemma path_sign (i : Slot) :
    ∃ b, ∀ t : ℋ ℝ, K.PlotDom k t → Ev (sign (P t) i = b) := by
  obtain ⟨b, hb⟩ := Ev.exists_const (sign (P 1) i)
  refine ⟨b, fun t ht => ?_⟩
  evt [hp.polar.same t ht, hb] with e hb
  rw [← hb, sign, Polar.pos, e.2]
  rfl

omit [Ladder] in
lemma path_phase (i : Slot) (hx : World x) :
    K.Plot k (fun t => phase (P t) i (mesh (P t) i x)) := by
  obtain ⟨b, hb⟩ := path_sign hp i
  refine .mul ?_ (hp.beta i.1 x hx)
  by_cases hi : i.2 = true
  · simp only [hi, ite_true]
    apply Scale.Plot.mul _ hp.polar.freq
    exact (K.plot_const k (dir b)).congr fun t ht => (hb t ht).mono fun e => by rw [e]
  · simp only [ite_eq_right hi]
    exact K.plot_const k _

include h

variable [Optics]

/-- Plot label derivatives via spacetime derivatives of the composites. -/
lemma path_pd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Slot) {F : ℋ (ℝ → X 3 → E)} {B : ℝ}
    (hs : ∀ t : ℋ ℝ, K.PlotDom k t → ∀ y : ℋ (X 4), World y →
      K.Sym c.h B (F t) (mesh (P t) i y))
    (hp₀ : ∀ y : ℋ (X 4), World y → K.Plot k (fun t => F t (mesh (P t) i y)))
    (hx : World x) (j : Fin 3) :
    K.Plot k (fun t => pd j (F t) (mesh (P t) i x)) := by
  have cp (l : Fin 4) := Scale.plot_local_pds (fs := fun t y => F t (mesh (P t) i y)) (m := k)
    (fun t ht y hy => (mesh_reg (h t ht) i (beside hx hy.bd)).kthen
      (hs t ht _ (beside hx hy.bd)))
    (fun y hy => hp₀ _ (beside hx hy.bd)) [l]
  have row := SightKit.point (thread_valid (h 1 .one) i) hx
  have sz (l : Fin 4) : K.Bd 0 (labelRows (thread (P 1) i) x j l) := by
    est; exact row.rows_sym.kval
  refine (Scale.Plot.sum Finset.univ (fun l _ =>
    (Scale.Plot.const_bd (sz l)).smul (cp l))).congr ?_
  intro t ht
  evt [row.rows_left, path_thread hp i ht,
      (mesh_reg (h t ht) i hx).uc.diff le_top,
      (hs t ht _ hx).uc.diff le_top] with hr he hf hg
  rw [← he] at hr ⊢
  have id (m : Fin 3) :
      ∑ l, labelRows (thread (P t) i) x j l *
        Axes.coord m (pd l (mesh (P t) i) x) =
        if j = m then 1 else 0 :=
    congrArg (fun A => A j m) hr
  simp only [pds_cons, pds_nil, pd_comp _ hg hf, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, id]
  simp

lemma path_crest (i : Slot) (hx : World x) (w : List (Fin 3)) :
    K.Plot k (fun t => crest (P t) i w (mesh (P t) i x)) := by
  induction w generalizing x with
  | nil =>
    obtain ⟨b, hb⟩ := path_sign hp i
    have p : K.Plot k (fun t => (P t).payload i (mesh (P t) i x)) := by
      rcases i with ⟨j, _ | _⟩
      · let i : Slot := (j, false)
        refine (Scale.Plot.const_bd (cost (h 1 .one) i (mesh (P 1) i x)).kval).congr ?_
        intro t ht
        evt [hp.same t ht] with e
        change bias (P 1).base j _ = bias (P t).base j _
        simp only [mesh, thread, e.1, i]
      · exact hp.amp j x hx
    have p : K.Plot k (fun t => turn b ((P t).payload i (mesh (P t) i x))) := by
      cases b
      · exact p.map Complex.conjCLE.toContinuousLinearMap
      · exact p
    refine p.congr fun t ht => (hb t ht).mono fun e => by rw [crest_nil, e]
  | cons j w ih =>
    have a := path_pd h hp i (fun t ht _ hy => crest_reg (h t ht) i hy w)
      (fun _ => ih) hx j
    have b := path_pd h hp i (fun t ht _ hy => phase_sym (h t ht) i hy)
      (fun _ => path_phase hp i) hx j
    refine (a.add (((K.plot_const k Complex.I).mul (b.map Complex.ofRealCLM)).mul
      (ih hx))).congr ?_
    exact fun t ht => (crest_cons (h t ht) i hx w j).mono fun e => e.self_of_nhds.symm

end

/-! ## Carrier estimates -/

variable {i : Slot}

lemma carrier_wander (h : Pixel.Valid P c) (hx : World x) :
    K.Wander 1 0 (P.polar.carrier i) x := by
  have s : K.Bd 1 (if P.polar.pos i then K.val else -K.val) :=
    K.val_mag.bd.mono_left (.all (by intro; cases P.polar.pos i <;> simp))
  exact ((((h.ok.eye i.1).phi_reg _ hx).kpay (by price : z ≤ 1)
    (by price : -z + z ≤ -1 + 1)).ksmul s).kmono (by price)

lemma phase_wander (h : Pixel.Valid P c) (hx : World x) :
    K.Wander 1 0 (P.polar.phase {i}) x := by
  have g : K.Wander 1 0 (P.polar.modPhase i.1) x :=
    (((mesh_reg h i hx).kthenD (h.ok.drift i.1 _ hx)).ksmul h.ok.freq.bd).kpay
      (by price only [fast c, gap c]) (by price only [fast c])
  unfold Polar.phase
  simp only [Finset.sum_singleton]
  apply Gauge.Drift.add (carrier_wander h hx)
  by_cases hi : i.2 = true
  · simp only [hi, ite_true]; exact g
  · simp only [ite_eq_right hi]; exact .const _

/-! ## Localization -/

/-- Slot blank near the label. -/
def Blank (P : ℋ Pixel) (i : Slot) (x : ℋ (X 4)) : Prop :=
  ∀ Y : ℋ (X 3), K.Bd (-0.7*m) (Y - mesh P i x) → K.Negl (stamp P i Y)

lemma blank_exists (h : Pixel.Valid P c) (hh : ¬ Pixel.Hit P x) :
    ∃ i, Blank P i x := by
  obtain ⟨j, hj⟩ := not_forall.mp hh
  refine ⟨(j, true), fun Y hY => ?_⟩
  simp only [stamp_atom]
  exact (atom_valid h j).support Y fun hb =>
    hj ((hb.sub (hY.mono (by price))).congr (.all (sub_sub_sub_cancel_left ..)))

omit [Ladder] in
lemma Blank.step (hb : Blank P i x) {y : ℋ (X 4)}
    (hy : K.Bd (-0.7*m) (mesh P i y - mesh P i x)) :
    Blank P i y :=
  fun _ hY => hb _ ((hY.add hy).congr (.all (sub_add_sub_cancel ..)))

omit [Ladder] in
lemma atV_blank (h : Pixel.Valid P c) (hx : World x) (hb : Blank P i x)
    {w : ℋ ℝ} (hw : K.Bd (-0.8*l) w) :
    Blank P i ((P.polar.eye i.1).atV x w) := by
  refine hb.step (Scale.Bd.zero.congr ?_)
  evt [(h.ok.eye i.1).right_inv x hx w hw] with he
  exact (sub_eq_zero.mpr (congrArg Prod.fst he)).symm

variable [Optics]

lemma beside_blank (h : Pixel.Valid P c) (hx : World x) (hb : Blank P i x)
    {y : ℋ (X 4)} (hy : K.Bd (-1) (y-x)) :
    Blank P i y :=
  hb.step (((wide hx).label_step (thread_valid h i) (by price) hy).mono
    (by price))

lemma mute (h : Pixel.Valid P c) {U : ℋ Burst} {B : ℝ}
    (hw : ∀ y : ℋ (X 4), World y → K.Sym 1 B (U.wave {i}) y)
    (hb : ∀ y : ℋ (X 4), World y → Blank P i y → K.Negl (U.wave {i} y))
    (hx : World x) (ha : Blank P i x) :
    Burst.Mute P.polar U i x := by
  intro v hv w k
  let y : ℋ (X 4) := (P.polar.eye i.1).atV x v
  have hy := (h.ok.eye i.1).closed _ hx _ hv
  have s : K.Sym 1 (k-w.length) (U.wave {i}) y :=
    Ret.renew (fun _ hz => hw _ (beside hy hz))
      (fun _ hz => hb _ (beside hy hz)
        (beside_blank h hy (atV_blank h hx ha hv) hz) _)
  exact (s.kword w).mono (by price)

/-! ## Consequences of identification -/

namespace Link

variable {n : ℋ ℤ} {v : ℋ Low} {U : ℋ Burst} {r B : ℝ} (h : Link c P n v U r B)
include h

omit [Optics] in
lemma wave (i : Slot) (hx : World x) :
    K.Sym 1 8500 (U.wave {i}) x := by
  refine ((phase_wander (i := i) h.ok hx).kcis.ksmul₀ (h.coarse i x hx)).congr ?_
  evt []
  exact Eventually.of_forall fun y => by
    change _ = ex _ • _
    rw [Burst.stripped, smul_smul, ← ex_add, add_neg_cancel, ex_zero, one_smul]

lemma out (i : Slot) (hx : World x) :
    K.Sym 1 B ((pulse n v P i).out (stamp P i)) x := by
  simpa only [sub_zero] using
    ((h.lamp i).broad.sym (stamp_top h.ok i) (wide hx)).kcost (by unfold flashTop; price)

lemma blank (hx : World x) (ha : Blank P i x) :
    K.Negl (U.wave {i} x) := by
  have hz := (h.lamp i).broad.zero_val (stamp_top h.ok i) (wide hx) ha
  intro k
  have g : K.Bd k (pulseWave n v P i x) :=
    (K.val_mag.inv.bd.smul (turn_bd _ ((ex_bd _).smul (hz (k+1))))).mono (by price)
  exact ((h.error i _ hx k).add g).congr (.all (sub_add_cancel ..))

lemma mute (hx : World x) (ha : Blank P i x) : Burst.Mute P.polar U i x :=
  Incident.mute h.ok (fun _ => h.wave i) (fun _ => h.blank) hx ha

omit [Optics] in
lemma face (i : Slot) (hx : World x) :
    K.Sym 1 8501 (U.face P.polar i) x :=
  ((((Gauge.Sym.kconst K.val_mag.bd).clm Complex.ofRealCLM).kmul
    (carrier_wander h.ok hx).neg.kcis).ksmul (h.wave i hx)).kmono (by price)

omit [Optics] in
lemma face_error (i : Slot) (hx : World x) :
    K.Negl (turn (sign P i) (U.face P.polar i x) -
      (pulse n v P i).out (stamp P i) x) := by
  intro k
  refine ((turn_bd (sign P i) (K.val_mag.bd.smul
    ((carrier_wander (i := i) h.ok hx).neg.kcis.kval.smul
      (h.error i _ hx (k-1))))).mono (by price)).congr ?_
  evt []
  change turn _ (_ • (ex _ • _)) = _
  rw [smul_sub, smul_sub, apply_carrier, smul_smul, mul_inv_cancel₀ K.pos.ne', one_smul,
    Burst.face, mul_smul, Complex.coe_smul, turn_sub, turn_twice]

lemma read (i : Slot) (hx : World x) :
    K.Negl (turn (sign P i) (faceJet (U.face P.polar i) x) -
      (pulse n v P i).observe (stamp P i) x) := by
  refine (jet_equal (d := 1)
    (fun _ hy => turn_sym _ (h.face i (beside hx hy)))
    (fun _ hy => h.out i (beside hx hy))
    (fun _ hy => h.face_error i (beside hx hy))).congr ?_
  evt [jet_clm (h.face i hx) (turnL (sign P i))] with he
  simp only [turnL_apply] at he
  rw [he]
  cases sign P i <;> rfl

/-! ## Full symbol order via the output table -/

omit h [Epoch] [Ladder] [Optics] in
lemma deep (a b : ℝ) {t : ℝ} (ht : 0 < t) : ∃ N : ℕ, a - t*(N+1) ≤ b := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((a-b)/t)
  exact ⟨N, by price only [ht, (div_lt_iff₀ ht).mp hN]⟩

def series [Cur] (N : ℕ) (n : ℤ) (v : Low) (P : Pixel) (i : Slot) (x : X 4) :=
  ∑ j ∈ Finset.range (N+1), ∑ α : Word j,
    crest P i (List.ofFn α) (mesh P i x) • (pulse n v P i).coef j α x none

def approx [Cur] (N : ℕ) (n : ℤ) (v : Low) (P : Pixel) (i : Slot) (x : X 4) :=
  K.val⁻¹ • turn (sign P i) (series N n v P i x)

-- Accelerating error, directly for the actual field thanks to `read`.

lemma tail (hx : World x) (i : Slot) {b : ℝ} {N : ℕ}
    (hb : B + flashTop - 0.1*m*(N+1) ≤ b) :
    K.Bd b (U.stripped P.polar {i} x - approx N n v P i x) := by
  have t := ((h.lamp i).truncate N (wide hx) (stamp_good h.ok i)).mono hb
  have d := ((h.read i hx b).add t).congr (.all (sub_add_sub_cancel ..))
  have s : K.Bd 0 (ripple P i x) := ex_bd _
  refine ((K.val_mag.inv.bd.smul (turn_bd (sign P i) (s.smul (Scale.Bd.coord d none)))).mono
    (by price)).congr ?_
  evt []
  rw [peel, approx, Pi.sub_apply, smul_sub, turn_sub, smul_sub]
  simp only [trunc, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, smul_smul]
  cases sign P i <;> rfl

lemma approx_reg (hx : World x) (N : ℕ) (i : Slot) :
    K.Sym c.h (-1 + (B + flashTop)) (approx N n v P i) x := by
  apply (Gauge.Sym.kconst K.val_mag.inv.bd).ksmul
  apply turn_sym
  refine .sum _ fun j _ => .sum _ fun α _ =>
    (((mesh_reg h.ok i hx).kthen (crest_reg h.ok i hx _)).ksmul
      (((h.lamp i).table (wide hx) α).apply none)).kmono ?_
  rw [List.length_ofFn]
  price only [mul_le_mul_of_nonneg_right (show c.x ≤ 0.12*m by price only [fast c])
    (Nat.cast_nonneg j)]

lemma single (i : Slot) (hx : World x) :
    K.Sym c.h (-1 + (B+flashTop)) (U.stripped P.polar {i}) x := by
  have hd : c.h ≤ 1 := by price only [gap c, fast c]
  refine Ret.sym_of_approx (fun _ hy => h.coarse i _ (beside hx hy)) (fun k => ?_)
  obtain ⟨N, hN⟩ := deep (B+flashTop) k (show 0 < 0.1*m by price)
  refine ⟨_, -1+(B+flashTop), h.approx_reg hx N i, fun _ hy => ?_⟩
  exact ⟨(h.approx_reg (beside hx hy) N i).kcost hd, h.tail (beside hx hy) i hN⟩

omit h in
lemma path {k : PlotKind} {P : ℋ (ℝ → Pixel)} {U : ℋ (ℝ → Burst)}
    (g : ∀ t : ℋ ℝ, K.PlotDom k t → Link c (P t) n v (U t) r B)
    (hp : Pixel.Path k P) (i : Slot) (hx : World x) :
    K.Plot k (fun t => (U t).stripped (P t).polar {i} x) := by
  obtain ⟨b, hb⟩ := path_sign hp i
  apply Scale.Plot.of_approx
  intro a
  obtain ⟨N, hN⟩ := deep (B+flashTop) a (show 0 < 0.1*m by price)
  refine ⟨(fun t => approx N n v (P t) i x), ?_, fun t ht => (g t ht).tail hx i hN⟩
  have sp : K.Plot k (fun t => series N n v (P t) i x) := by
    refine .sum _ fun j _ => .sum _ fun α _ =>
      .smul (path_crest (fun t ht => (g t ht).ok) hp i hx _) ?_
    have s := ((g 1 .one).lamp i).table (wide hx) α
    refine (Scale.Plot.const_bd (s.apply none).kval).congr ?_
    intro t ht
    evt [path_thread hp i ht] with e
    unfold pulse; rw [e]
  unfold approx
  apply Scale.Plot.smul (.const_bd K.val_mag.inv.bd)
  refine (sp.map (turnL b)).congr fun t ht => (hb t ht).mono fun e => by rw [turnL_apply, e]

end Link

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Incident
