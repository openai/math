module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Low
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Device
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Device -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Green -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Incident -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbolAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewrite

-- internal

/-!
# Through the inner focus: response ([V] K5–6)

Assemble Incident (action and kernel calculation for a `Trial` on low columns)
and Green (cutoff/flux estimates). `Low.second_zero` proves vanishing
outgoing second-harmonic radiation via spectral balance. `Low.scatter` proves
Lorenz and the device law for changed third-column amplitude.

* Linear calculus of radiation tests, for reading gauge through a secular
  correction. No assumption that the correction is small; `ClearTone.lab`
  uses that *its derivatives* are better.
* Incident agreement `Trial.agrees`; second radiation `Trial.second_none`.
* Under the full `Trial.Cubic` hypotheses:
  * Instantiate Incident's Meter at each branch (dephased price bounds;
    first column from Herglotz, second from data).
  * Consequences: `gauge` (second column; by uniqueness) and `clean`
    (action divergence flux limits).
  * Third-column data as `ClearTone`; Green limit for the action readout.
  * Gauge has no secular correction (its partner would be linear gauge on
    first column, zero). So Green limit on gauge gives Lorenz on outgoing
    variation amplitude.
  * `ready` to settle the action.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic

set_option autoImplicit false
noncomputable section

-- begin internal

section
open scoped Dominance Est PD
open Filter MeasureTheory ER
open scoped Accelerate Real EstAuto
open Low (label)

attribute [local est_unfold] Ray.S
attribute [local est] cast_bd conj_bd re_bd im_bd

section
open scoped BdRewrite

variable {ξ : X 3} {y : X 3 → ℝ} {a h : Profile3} {u f : Line} {r : Ray} {σ : ℝ}

/-! ## Reading through linear operations

At each branch we can take linear combinations and, under a stronger
demodulated bound for the residue, also differentiate the secular test
once. In particular we can test linearized gauge.
-/

namespace Listen

lemma add (ha : Listen r σ y f a) (hb : Listen r σ y u h) :
    Listen r σ y (fun v x => f v x + u v x) (fun d => a d + h d) := by
  refine ⟨ha.quiet.add hb.quiet, (ha.note.add hb.note).congr ?_⟩
  evt []; unfold changeOf; ring

lemma mul (c : ℂ) (ha : Listen r σ y f a) :
    Listen r σ y (fun v x => c * f v x) (fun d => c * a d) := by
  constructor
  · dominance only [ha.quiet]
  · unfold changeOf
    conv =>
      arg 3; ext
      rw [mul_left_comm _ c, mul_left_comm (send σ) c, mul_left_comm (carrier ..) c, ← mul_sub,
          ← mul_sub, ← changeOf]
    dominance only [ha.note]

lemma congr (h : Listen r σ y f a) {A}
    (hf : ∀ v, Ev (f v r.x = u v r.x)) (ha : Ev (a (label σ r.x) = A (label σ r.x))) :
    Listen r σ y u A := by
  refine ⟨h.quiet.congr (hf false), h.note.congr ?_⟩
  evt [hf false, hf true, ha] with h₀ h₁ ha
  unfold changeOf; rw [h₀, h₁, ha]

end Listen

/-- Relative reading: keep the linear secular partner with the same
observation coefficient across all terms. -/
def Reads (r : Ray) (σ : ℝ) (y b db : X 3 → ℝ) (f u : Line) (a : Profile3) :=
  Listen r σ y (residue b db f u) a

namespace Reads

variable {b db : X 3 → ℝ} {F U : Line} {A : Profile3}

lemma congr (h : Reads r σ y b db f u a)
    (ef : ∀ v x, f v x = F v x) (eu : ∀ v x, u v x = U v x) (ea : ∀ d, a d = A d) :
    Reads r σ y b db F U A :=
  (show f = F from funext fun v => funext (ef v)) ▸
  (show u = U from funext fun v => funext (eu v)) ▸ funext ea ▸ h

lemma pure (h : Reads r σ y b db f u a) (eu : ∀ v x, u v x = 0) :
    Listen r σ y f a := by
  unfold Reads residue at h
  simpa [eu] using h

lemma zero : Reads r σ y b db (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) := by
  unfold Reads residue
  constructor <;> simp [changeOf] <;> exact .zero

lemma add (ha : Reads r σ y b db f u a) (hb : Reads r σ y b db F U A) :
    Reads r σ y b db (fun v x => f v x + F v x) (fun v x => u v x + U v x)
      (fun d => a d + A d) := by
  unfold Reads
  convert Listen.add ha hb using 1
  funext v x; unfold residue; split <;> ring

lemma mul (ha : Reads r σ y b db f u a) (c : ℂ) :
    Reads r σ y b db (fun v x => c * f v x) (fun v x => c * u v x)
      (fun d => c * a d) := by
  unfold Reads
  convert Listen.mul c ha using 1
  funext v x; unfold residue; split <;> ring

lemma sub (ha : Reads r σ y b db f u a) (hb : Reads r σ y b db F U A) :
    Reads r σ y b db (fun v x => f v x - F v x) (fun v x => u v x - U v x)
      (fun d => a d - A d) := by
  simpa [sub_eq_add_neg] using ha.add (hb.mul (-1))

lemma sum {ι : Type} [Fintype ι] {f u : ι → Line} {a : ι → Profile3}
    (h : ∀ i, Reads r σ y b db (f i) (u i) (a i)) :
    Reads r σ y b db (fun v x => ∑ i, f i v x) (fun v x => ∑ i, u i v x)
      (fun d => ∑ i, a i d) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i _ hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

lemma read {ι : Type} {f u : Bool → X 3 → ι → ℂ} {a : X 3 → ι → ℂ}
    (h : ∀ i, Reads r σ y b db (fun v x => f v x i) (fun v x => u v x i) (fun d => a d i))
    (s : Rank ι) :
    Reads r σ y b db (fun v x => read s (f v x)) (fun v x => read s (u v x))
      (fun d => read s (a d)) := by
  by_cases e : s.2 = true
  · simp only [Quartic.read, ite_eq_left e]
    exact (h _).add (h _)
  · simp only [Quartic.read, ite_eq_right e]
    exact (h _).sub (h _)

lemma lorenz {f u : Bool → X 3 → Four (Ten ℂ)} {a : X 3 → Four (Ten ℂ)}
    (h : ∀ i j, Reads r σ y b db (fun v x => f v x i j) (fun v x => u v x i j)
      (fun d => a d i j)) (t i) :
    Reads r σ y b db (fun v x => Raw.lorenz t (f v x) i) (fun v x => Raw.lorenz t (u v x) i)
      (fun d => Raw.lorenz t (a d) i) :=
  sum fun _ => sum fun _ => ((h _ _).sub ((h _ _).mul _)).mul _

end Reads

/-- Two stronger conditions on the demodulated residue, permitting differentiation. -/
structure ClearTone (r : Ray) (σ : ℝ) (y : X 3 → ℝ) (f : Line) (a : Profile3) : Prop where
  base : Packed r 1 σ (1/8) (f false)
  var : r.S (-7/8) (fun x => remove 1 σ x * changeOf σ y f x - send σ * a (label σ x))

lemma ClearTone.listen (h : ClearTone r σ y f a) : Listen r σ y f a :=
  ⟨h.base.value.mono (by norm_num), (restore_bd h.var.kval).mono (by norm_num)⟩

lemma ClearTone.variation (h : ClearTone r σ y f a) (e : Branch ξ r σ)
    (hy : COn ⊤ y (shell 3)) (ha : COn ⊤ a (shell 3)) :
    Packed r 1 σ (1/8) (f true) := by
  have g := e.sky ha
  set A : Profile3 := fun x => send σ * a (label σ x)
  have ah : r.S 0 A := by unfold Ray.S A; est
  constructor
  have eq (x) :
      remove 1 σ x * f true x = (remove 1 σ x * changeOf σ y f x - A x) + A x +
        Complex.I * y (label σ x) * (remove 1 σ x * f false x) := by unfold changeOf; ring
  have hv : r.S (-7/8) (fun x => remove 1 σ x * changeOf σ y f x - A x) := h.var
  simp only [Ray.S, eq]
  est [e.sky hy, h.base.symbol]

lemma ClearTone.diff (h : ClearTone r σ y f a) (e : Branch ξ r σ)
    (hy : COn ⊤ y (shell 3)) (ha : COn ⊤ a (shell 3)) (i) :
    Listen r σ y (fun v => pd i (f v)) (fun d => -Complex.I * d i * a d) := by
  refine ⟨(h.base.pd_value i).mono (by norm_num), ?_⟩
  unfold changeOf
  bdrew [(h.variation e hy ha).diff i, h.base.diff i] only [(e.sky hy).kval]
  have hi : r.K.Bd 0 (-Complex.I * label σ r.x i) := by est [(r.labelling σ).kval]
  apply ((hi.mul h.listen.note).mono (by norm_num)).congr
  evt []
  unfold changeOf; push_cast; ring

variable {b db : X 3 → ℝ}

def increment (c dc : X 3 → ℝ) (u : Line) : Line := fun v x =>
  Complex.I * c x * u v x + if v then Complex.I * dc x * u false x else 0

lemma increment_listen {c dc : X 3 → ℝ}
    (wu : Wave ξ y h u) (e : Branch ξ r σ)
    (hc : r.K.Bd (1/8) (c r.x)) (hd : r.K.Bd (-7/8) (dc r.x)) :
    Listen r σ y (increment c dc u) (fun _ => 0) := by
  constructor
  · simp only [increment, Bool.false_eq_true, ↓reduceIte, add_zero]
    est [wu.value r false]
  · have eq (x) :
        changeOf σ y (increment c dc u) x =
          Complex.I * c x * changeOf σ y u x + Complex.I * dc x * u false x := by
      simp only [changeOf, increment, ↓reduceIte, Bool.false_eq_true, add_zero]; ring
    simp only [eq, mul_zero, sub_zero]
    est [wu.value r false, wu.change_bd e]

/-- Differentiate, with the same secular slope applied after differentiation.
Derivatives falling on the slope are covered by `increment_listen`. -/
lemma ClearTone.lab (t : ClearTone r σ y (residue b db f u) a)
    (e : Branch ξ r σ) (wu : Wave ξ y h u)
    (hb : r.S (9/8) b) (hd : r.S (1/8) db)
    (hf : ∀ v x, CAt ⊤ (f v) x) (ha : COn ⊤ a (shell 3))
    {g} (hg : Temporal (unpack g)) (i) :
    Reads r σ y b db (fun v => lab g i 1 (f v)) (fun v => lab g i 1 (u v))
      (fun d => Complex.I * cq g d i * a d) := by
  have hbase : Reads r σ y b db f u a := t.listen
  have deriv (j) : Reads r σ y b db (fun v => pd j (f v)) (fun v => pd j (u v))
      (fun d => -Complex.I * d j * a d) := by
    refine ((t.diff e wu.phase ha j).add (increment_listen (c := pd j b) (dc := pd j db)
      wu e ((hb.kpd j).kval.mono (by norm_num)) ((hd.kpd j).kval.mono (by norm_num)))).congr
      (fun v => ?_) (Ev.all (add_zero _))
    evt [hb.uc.ev_one le_top, hd.uc.ev_one le_top] with hb hd
    have := wu.reg
    unfold residue increment
    cases v <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> pdiff <;> ring
  unfold Quartic.lab
  push_cast
  refine (((hbase.mul _).mul _).add (Reads.sum fun j => (deriv j).mul _)).congr
    (fun _ _ => rfl) (fun _ _ => rfl) (fun d => ?_)
  rw [cq_eq hg, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
  exact congrArg₂ (·+·) (by ring) (Finset.sum_congr rfl fun _ _ => by ring)

end

/-! ## Through-focus response -/

open Chord Finset Trial Channel

lemma hel_zero {f : Poly} {k : Key} (h : (helmOp f).cf k = 0) (x) :
    hel k.k (f.cf k).val x = 0 := by
  rw [cf_helmOp] at h
  simpa [Smooth.box_val] using congrArg (fun g => Smooth.val g x) h

variable {ξ : X 3} {A : Low.Amp}

lemma Cap.component (h : Low.Cap ξ A) (i) : Cap ξ (fun d => A d i) :=
  ⟨fun d hd => by est [h.smooth d hd], fun d hd hv => by rw [h.loc d hd hv]; rfl⟩

lemma Cap.read (h : ∀ i, Cap ξ (fun d => A d i)) (s : Exc) :
    Cap ξ (fun d => read s (A d)) := by
  constructor
  · intro d hd
    unfold Quartic.read
    split
    · exact ((h _).smooth d hd).add ((h _).smooth d hd)
    · exact ((h _).smooth d hd).sub ((h _).smooth d hd)
  · intro d hd hv
    simp [Quartic.read, fun i => (h i).loc d hd hv]

namespace Trial

variable (t : Trial)

def invite (e : Bool) (a : Profile3) : Profile3 :=
  if e then probe t.z a else a

lemma invite_cap {a} (h : Cap ξ a) (e) : Cap ξ (t.invite e a) := by
  cases e
  · exact h
  · exact h.probe t.z_smooth

lemma V_wave (i e) :
    Wave t.d₀ t.y (t.invite e (fun d => t.H d i)) (line pos1 e (t.V i)) := by
  refine ⟨t.y_smooth, t.invite_cap (.component t.leading.radiation i) _,
    fun v => (t.V_pos v e i).congr (fun d => ?_) (fun _ => rfl)⟩
  change t.vol d v e * (Complex.I / (2 * π) * t.H d i) = _
  cases e <;> simp only [vol, trem, voice, pitch, invite, probe, Bool.false_eq_true, ↓reduceIte] <;> ring

lemma read_mul (s : Exc) (c : ℂ) (x : Ten ℂ) :
    read s (fun i => c * x i) = c * read s x := read_smul s c x

lemma lead_wave (s e) :
    Wave t.d₀ t.y (t.invite e (fun d => read s (t.H d))) (t.lead s e) := by
  refine ⟨t.y_smooth, t.invite_cap (Cap.read (Cap.component t.leading.radiation) s) _,
    fun v => ?_⟩
  refine (Plays.read (fun i => (t.V_wave i e).plays v) s).congr (fun d => ?_)
    (fun x => (line_read ..).symm)
  cases e <;> simp [voice, pitch, invite, probe, read_mul]

/-! ### Incident agreement by uniqueness -/

lemma out_eq (σ) (x : X 3) (i) :
    Low.out σ A x i = send σ * A (label σ x) i := by
  by_cases h : σ = -1
  · simp [Low.out, Low.label, send, h]
  · simp [Low.out, send, h]

lemma far_eq (n k v σ x i) :
    Low.far t.M n k v σ x i = remove k σ x * Low.field t.M n k v x i := by
  simp [Low.far, remove, Complex.real_smul, mul_assoc]

lemma u_line (i v x) :
    line pos1 false (t.U i) v x =
    if v ≤ t.var then Low.field t.M 1 1 v x i else 0 := by
  simpa only [δ_key] using! t.col_read (t := key pos1 v false)
    (by change 1 ≠ 0; decide) (show 1 ≤ _ by exact Nat.le_trans (by decide) t.two)
    ⟨rfl, rfl⟩ x i

lemma u_far (i v σ x) (hv : v ≤ t.var) :
    Low.far t.M 1 1 v σ x i = remove 1 σ x * line pos1 false (t.U i) v x := by
  simp [t.u_line, hv, t.far_eq]

variable {r : Ray} {σ : ℝ}

lemma u_radiation (e : Branch t.d₀ r σ) (i v) :
    r.K.Bd (-15/8) (line pos1 false (t.U i) v r.x -
      carrier 1 σ r.x * (σ * pitch t.y (fun d => t.H d i) v (label σ r.x))) := by
  by_cases hv : v ≤ t.var
  · have h := (e.far (t.leading.error σ e.sign v hv)).kval
    have hi := h.coord i
    refine (restore_bd (p := -1+1/8) ?_).mono (by norm_num)
    apply hi.congr; evt []
    rw [← t.u_far _ _ _ _ hv]
    cases v
    · simp [pitch, trem, Complex.real_smul]
    · simp [pitch, trem, Complex.real_smul, Run.y, Bool.eq_true_of_true_le hv]
  · simp only [t.u_line, ite_eq_right hv]
    cases v
    · simp at hv
    · have evar : t.var = false := Bool.eq_false_iff.mpr fun he => hv he.ge
      simp [pitch, trem, Run.y, evar]
      exact .zero

lemma first_match (i) : line pos1 false (t.U i) = line pos1 false (t.V i) := by
  have hV : helmOp (t.V i) = 0 := by simpa [t.V_linear] using (t.P_helm t.V i).symm
  funext v
  have : line pos1 false (t.U i - t.V i) v = 0 := by
    apply extinct (line_reg _ _ _ _) (hel_zero (by simp [t.helm_U, hV])) (-15/8) (by norm_num)
      (by intro; norm_num)
    intro r
    obtain ⟨s, e⟩ := branch t.d₀ r
    apply ((t.u_radiation e i v).sub ((t.V_wave i false).radiation e v)).congr
    evt []
    simp [line, invite]
  simpa [line, sub_eq_zero] using this

lemma agrees : t.Agrees :=
  t.agrees_of_pos fun i x v => congrFun (congrFun (t.first_match i) v) x

lemma U_wave (i) :
    Wave t.d₀ t.y (fun d => t.H d i) (line pos1 false (t.U i)) := by
  rw [t.first_match]; exact t.V_wave i false

/-! ### The vanishing second radiation coefficient -/

lemma Y_field (s : Channel) (v) (hv : v ≤ t.var) (i x) :
    line s.index false (t.Y i) v x = Low.field t.M 2 s.k v x i := by
  have h := t.col_read (t := key s.index v false) (by simp) (by simpa using t.two) ⟨rfl, rfl⟩ x i
  simpa only [δ_key, ite_eq_left hv, n_index, k_index] using! h

lemma Y_far (v) (hv : v ≤ t.var) (σ i x) :
    Low.far t.M 2 2 v σ x i = remove 2 σ x * line plus.index false (t.Y i) v x := by
  simp [t.Y_field plus v hv, t.far_eq, k]

lemma symbol_read {p} {f : IdS → Profile3}
    (hf : ∀ i, r.S p (f i)) (s : Exc) :
    r.S p (fun x => read s (fun i => f i x)) := by
  unfold Quartic.read Ray.S; split
  · exact (hf _).add (hf _)
  · exact (hf _).sub (hf _)

lemma read_transfer {p} {f a : IdS → Profile3} (s : Exc)
    (hf : ∀ i, r.S p (fun x => remove 2 σ x * f i x - send σ * a i x)) :
    r.S p (fun x => remove 2 σ x * read s (fun i => f i x) -
        send σ * read s (fun i => a i x)) := by
  convert symbol_read hf s using 1
  funext _ x; unfold read; split <;> ring

lemma second_out (s : Exc) (hr : Low.Second t.M t.var t.d₀ A) :
    Out2 t.d₀ (t.second s plus t.var) (fun d => read s (A d)) := by
  refine ⟨Cap.read (Cap.component hr.radiation) s, ?_⟩
  intro r σ e
  change r.S _ (fun x => remove 2 σ x * line plus.index false (read s t.Y) t.var x -
    send σ * read s (A (label σ x)))
  simp only [line_read]
  apply read_transfer; intro i
  rw [show (-7/8 : ℝ) = -1+1/8 by norm_num]
  refine ((e.far (hr.error σ e.sign)).apply i).congr ?_
  evt []
  apply Filter.Eventually.of_forall; intro x
  dsimp only
  rw [Pi.sub_apply, t.Y_far _ le_rfl, out_eq]

/-- Balance + outgoing flux ⇒ vanishing radiation.
Choose a reading—one of the scalarizations in the device calculation—
giving twice the desired component. -/
lemma second_none (hr : Low.Second t.M t.var t.d₀ A) : ∀ d ∈ shell 3, A d = 0 := by
  intro d hd
  funext i
  let s : Exc := ((i, i), true)
  have ho := t.second_out s hr
  have hf : ∀ x, CAt ⊤ (t.second s plus t.var) x := line_reg _ _ _ _
  have hu := Cut.helm plus hf (t.second_spec t.agrees s plus t.var)
    (fun r => (ho.value r).mono (by norm_num)) (fun r j => (ho.diff r j).mono (by norm_num))
  have := ho.zero hf (t.balanced t.agrees _ _ _ hu) d hd
  change A d i + A d i = 0 at this
  simpa using this

/-! ### Estimates under cubic hypotheses -/

structure Cubic (A : Low.Amp) : Prop where
  deg : 3 ≤ t.n
  varies : t.var = true
  far : Low.Third t.M t.d₀ t.y A

/-- Price exponents available directly from second-column asymptotics,
before phase correction and relaxing to `price`. Here `d=1` for a gradient
and `d=0` for a value. -/
def raw (d : ℤ) (s : Channel) (v : Bool) : ℝ :=
  match s with
  | plus => -15/8
  | minus =>
    if v then (if 0 < d then -15/8 else -7/8)
    else (if 0 < d then -7/8 else 1/8)

lemma raw_le (d s v) : raw d s v ≤ price d (key s.index v false) := by
  have ee : (key s.index v false).e = 0 := rfl
  have ev : (key s.index v false).v = bit v := rfl
  simp only [price, feeIndex, k_index, n_index, ee, ev]
  cases s
  · cases v <;> norm_num [raw, k, bit]
  · by_cases h : 0 < d <;> cases v <;> norm_num [raw, k, bit, h]

namespace Cubic

variable {t} (c : t.Cubic A)
include c

lemma ok (v) : v ≤ t.var := by rw [c.varies]; cases v <;> decide

lemma cost (s : Channel) (v i) (r : Ray) :
    r.K.Bd (raw 0 s v) (line s.index false (t.Y i) v r.x) ∧
    ∀ j, r.K.Bd (raw 1 s v) (pd j (line s.index false (t.Y i) v) r.x) := by
  cases s with
  | plus =>
    obtain ⟨σ, e⟩ := branch t.d₀ r
    have h : Packed r 2 σ (-1+1/8) (line plus.index false (t.Y i) v) := by
      constructor
      simpa only [t.Y_far _ (c.ok v)] using (e.far (c.far.second v σ e.sign)).apply i
    exact ⟨h.value.mono (by norm_num [raw]), fun j => (h.pd_value j).mono (by norm_num [raw])⟩
  | minus =>
    rw [funext (t.Y_field minus v (c.ok v) i)]
    have h : r.S (raw 0 minus v) (fun x => Low.field t.M 2 0 v x i) := by
      cases v
      · exact (r.all_far c.far.mean).apply i
      · rw [show raw 0 minus true = -1+1/8 by norm_num [raw]]
        exact (r.all_far c.far.variation).apply i
    exact ⟨h.kval, fun j => (h.kpd j).kval.mono (by cases v <;> norm_num [raw])⟩

lemma second_cost (b s v) (r : Ray) :
    r.K.Bd (raw 0 s v) (t.second b s v r.x) ∧
    ∀ j, r.K.Bd (raw 1 s v) (pd j (t.second b s v) r.x) := by
  rw [show t.second b s v = _ from funext (line_read s.index false b t.Y v)]
  have h (i) := line_reg s.index false (t.Y i) v
  simp only [read]
  have value (i) := (c.cost s v i r).1
  have grad (i j) := (c.cost s v i r).2 j
  split <;> constructor
  · exact (value _).add (value _)
  · intro; pdiff; exact (grad _ _).add (grad _ _)
  · exact (value _).sub (value _)
  · intro; pdiff; exact (grad _ _).sub (grad _ _)

end Cubic

/-! ### Feeding far-field prices into the action -/

def meter (r : Ray) (σ : ℝ) : Meter where
  y x := t.y (label σ x)
  B p f := r.K.Bd p (f r.x)
  mono h v := v.mono h
  zero _ := .zero
  const _ := by dominance only
  add := fun h g => h.add g
  mul := fun h g => h.mul g
  star := fun h => conj_bd h

lemma pays (d p e f) (v : Bool) :
    (t.meter r σ).Pays d (key p v e) f ↔
      r.K.Bd (price d (key p v e))
        (line p e f v r.x - if v then
          Complex.I * (key p v e).k * t.y (label σ r.x) * line p e f false r.x else 0) := by
  cases v <;> rfl

lemma pays_one (d e f) (p : PM) (n : ℕ)
    (hn : p.1.val + p.2.val = n) (hk : (p.1.val : ℤ) - p.2.val = 1) :
    (∀ v, (t.meter r σ).Pays d (key p v e) f) ↔
      r.K.Bd (n / 16 - 1) (line p e f false r.x) ∧
      r.K.Bd (n / 16 - 1 - 1/2) (changeOf σ t.y (line p e f) r.x) := by
  have k (v) : (key p v e).k = 1 := hk
  have c (v) : (key p v e).n = n := hn
  have a (v) : (key p v e).v = bit v := rfl
  simp [Bool.forall_bool, pays, k, c, price, feeIndex, a, bit, changeOf]

lemma wave_pays (d e f) {a} (hf : Wave t.d₀ t.y a (line pos1 e f))
    (h : Branch t.d₀ r σ) (v : Bool) :
    (t.meter r σ).Pays d (key pos1 v e) f := by
  exact (t.pays_one d e f pos1 1 rfl rfl).mpr
    ⟨(hf.value r false).mono (by norm_num), (hf.change_bd h).mono (by norm_num)⟩ v

lemma factor_smooth (i) : COn ⊤ (fun d => Complex.I * cq t.g d i) (shell 3) := by
  intro d hd; simp_rw [cq_eq t.solved.temporal]; est

lemma D_line (f i p e v) :
    line p e (t.frame.D i f) v = lab t.g i (key p v e).k (line p e f v) :=
  t.lab_D ..

lemma D_wave (i e f) {a} (hf : Wave t.d₀ t.y a (line pos1 e f)) :
    Wave t.d₀ t.y (fun d => Complex.I * cq t.g d i * a d) (line pos1 e (t.frame.D i f)) := by
  refine ⟨hf.phase, hf.cap.scale (t.factor_smooth i), fun v => ?_⟩
  rw [t.D_line, k_pos1]
  refine ((hf.plays v).lab t.solved.temporal i).congr (fun d => ?_) (fun _ => rfl)
  unfold voice pitch; ring

lemma V_decay (h : Branch t.d₀ r σ) :
    (t.meter r σ).Decay t.frame t.V :=
  ⟨fun i => Meter.first (t.V_pitch i) fun v e => t.wave_pays _ _ _ (t.V_wave i e) h v,
   fun _ i => Meter.first ((t.V_pitch i).D _ _) fun v e =>
     t.wave_pays _ _ _ (t.D_wave _ _ _ (t.V_wave i e)) h v⟩

lemma second_pays (f s d) (h : Branch t.d₀ r σ)
    (hc : ∀ v, r.K.Bd (raw d s v) (line s.index false f v r.x)) (v) :
    (t.meter r σ).Pays d (key s.index v false) f := by
  rw [t.pays, k_index]
  apply Scale.Bd.mono _ (raw_le ..)
  cases s with
  | minus => simpa [k] using hc v
  | plus =>
    simp only [raw] at hc ⊢
    cases v
    · simpa using hc false
    · simp only [↓reduceIte]
      est [(h.sky t.y_smooth).kval]

namespace Cubic
open scoped Price

variable {t} (c : t.Cubic A)
include c

lemma decays (h : Branch t.d₀ r σ) : t.Decays (t.meter r σ) := by
  have p (i) : Pitch 2 (t.Y i) := t.pitch 2 i
  refine ⟨t.V_decay h, ?_, ?_⟩
  · exact fun i => Meter.second (p i) (t.no_probe 2 i) fun s =>
      t.second_pays _ _ _ h (fun v => (c.cost s v i r).1)
  · intro j i
    apply Meter.second ((p i).D _ _) (t.frame.D_clear (t.no_probe 2 i) _)
    intro s; apply t.second_pays _ _ _ h
    intro v
    simp only [t.D_line, k_index, lab]
    have h' : r.K.Bd (raw 1 s v) (Complex.I * s.k * line s.index false (t.Y i) v r.x) := by
      cases s
      · rw [show raw 1 plus v = raw 0 plus v from rfl]; est [(c.cost plus v i r).1]
      · simp [k]; exact .zero
    est [(c.cost s v i r).2]

/-! ### Consequences of the prices -/

/-- Gauge through column two. At degree two it satisfies homogeneous
Helmholtz, and price forces extinction. To use the dephased estimate,
do variation after base (`ih`), so the correction there drops out. -/
lemma gauge (i) : Van .plain 3 (t.frame.C t.pert i) := by
  have low := t.gauge_second (t.U_gauge t.agrees)
  have wave := t.gauge_equation t.two low i
  have two (k : Key) (hk : k.n = 2)
      (ih : k.v = 1 → (t.remainder i).cf { k with v := 0 } = 0) :
      (t.remainder i).cf k = 0 := by
    have eqn := hel_zero (wave.coeff (t := k) (by rw [Flag.deg_plain, hk]; decide))
    rw [t.C_through i hk.le] at eqn
    have p : price 1 k < 0 ∧ (k.k ≠ 0 → price 1 k < -1) := by
      have abs : |k.k| ≠ 1 := by
        rw [Ne, abs_eq (by decide : (0:ℤ) ≤ 1)]
        unfold Key.k; unfold Key.n at hk; omega
      unfold price feeIndex; rw [hk]
      by_cases z : k.k = 0
      · rw [ite_eq_left z]; exact ⟨by split_ifs <;> price, fun h => False.elim (h z)⟩
      · rw [ite_eq_right z, ite_eq_right abs]
        exact ⟨by price, fun _ => by price⟩
    apply Smooth.ext
    suffices ((t.remainder i).cf k).val = 0 by simp [this]
    apply extinct (Smooth.cAt _) eqn (price 1 k) p.1 (fun h => p.2 (by exact_mod_cast h))
    intro r
    obtain ⟨s, e⟩ := branch t.d₀ r
    have h := (c.decays e).remainder t.agrees i k
    change r.K.Bd _ (dephase _ k _ r.x) at h
    by_cases hv : k.v = 1
    · simpa [dephase, atKey_apply, hv, ih hv] using h
    · simpa [dephase, atKey_apply, hv] using h
  apply Van.of_coeff
  intro k hk; rw [Flag.deg_plain] at hk
  by_cases p : k.n = 2
  · rw [t.C_through i p.le]
    exact two k p fun _ => two _ p fun he => False.elim ((by decide : (0 : Fin 2) ≠ 1) he)
  · exact (low i).coeff (by rw [Flag.deg_plain]; omega)

lemma clean : Closing volume (shade cut t.waste) 0 := by
  have div (f : Fin 4 → Poly) (k : Key) (hk : k.k = 0)
      (p : ∀ (r : Ray) i, r.K.Bd (-(9/4)) (((f i).cf k).val r.x)) :
      Closing volume (shade cut (fun x => (atKey x k (∑ i, t.frame.D i (f i))).re)) 0 := by
    have h := Closing.sum fun i => Closing.sum fun j =>
      (Cut.div_error (Smooth.cAt _) (-(9/4)) (by norm_num) (fun r => p r i) j).smul
        (Low.J t.g j.succ i)
    refine ((h.same (q := shade cut (fun x => atKey x k (∑ i, t.frame.D i (f i))))
      (y := 0) ?_ (by simp)).clm Complex.reCLM).same ?_ (map_zero _)
    · intro R x
      simp only [shade, map_sum, atKey_apply, t.lab_D, hk, lab, Complex.real_smul, mul_sum,
        Int.cast_zero, mul_zero, zero_mul, zero_add]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..
    · intro R x
      unfold shade
      rw [map_smul]
      rfl
  have h := div t.probeFlux .target rfl fun r i =>
    (branch t.d₀ r).elim fun _ e => (c.decays e).probe i
  have k := div t.insertFlux .both rfl fun r i =>
    (branch t.d₀ r).elim fun _ e => (c.decays e).insert i
  exact (h.sub k).same (fun _ _ => (smul_sub ..).symm) (sub_zero _)

/-! ### Reading cubic radiation -/

lemma w_far (v σ i x) :
    Low.far t.M 3 1 v σ x i = remove 1 σ x * line pos3 false (t.W i) v x := by
  have hx : line pos3 false (t.W i) v x = Low.field t.M 3 1 v x i := by
    simpa only [δ_key, ite_eq_left (c.ok v)] using! t.col_read (t := key pos3 v false)
      (show 3 ≠ 0 by decide) c.deg ⟨rfl, rfl⟩ x i
  simp [hx, t.far_eq]

lemma launch (σ) (hs : Sign σ) :
    ∃ b db, Low.Far ((-σ) • t.d₀) (9/8) b ∧ Low.Far ((-σ) • t.d₀) (1/8) db ∧
    ∀ (r : Ray), Branch t.d₀ r σ → ∀ i, ClearTone r σ t.y
      (residue b db (line pos3 false (t.W i)) (line pos1 false (t.U i)))
      (fun d => A d i) := by
  obtain ⟨b, db, hb, hd, h₀, h₁⟩ := c.far.error σ hs
  rw [show (1+1/8:ℝ) = 9/8 by norm_num] at hb
  rw [show (-1+1/8:ℝ) = -7/8 by norm_num] at h₁
  refine ⟨b, db, hb, hd, fun r e i => ⟨⟨?_⟩, ?_⟩⟩
  · convert (e.far h₀).apply i using 1
    funext _ x
    simp only [residue, Bool.false_eq_true, ↓reduceIte, sub_zero, Low.subPhase, Pi.sub_apply,
      c.w_far, Pi.smul_apply, t.u_far _ _ _ _ (c.ok _), smul_eq_mul]
    ring
  · convert (e.far h₁).apply i using 1
    funext _ x
    simp only [changeOf, residue, ↓reduceIte, Bool.false_eq_true, sub_zero, Low.subPhaseVar,
      Low.subPhase, Pi.sub_apply, c.w_far, Pi.smul_apply, t.u_far _ _ _ _ (c.ok _),
      smul_eq_mul, out_eq]
    ring

lemma green_limit' (s : Exc) :
    Integrable (t.echoTest A s) (area 3) ∧
    Closing volume (shade cut (t.green s)) (2 * ∫ d, t.echoTest A s d ∂area 3) := by
  have hs : Secular t.d₀ t.y (t.third s) (t.lead s false) (fun d => read s (A d)) := by
    intro σ sign
    obtain ⟨b, db, hb, hd, hr⟩ := c.launch σ sign
    refine ⟨b, db, hb, hd, fun r e => ?_⟩
    have h (i) : Reads r σ t.y b db (line pos3 false (t.W i)) (line pos1 false (t.V i))
        (fun d => A d i) := by rw [← t.first_match]; exact (hr r e i).listen
    exact (Reads.read h s).congr (fun _ _ => (line_read ..).symm)
      (fun _ _ => (line_read ..).symm) (fun _ => rfl)
  exact green_limit (t.lead_wave s false) (Cap.read (Cap.component c.far.radiation) s)
    t.z_smooth (t.lead_wave s true) (line_reg _ _ _) hs

/-! ### Lorenz condition at cubic order -/

def gaugeAmp (t : Trial) (A : Low.Amp) (i : Fin 4) (d : X 3) : ℂ :=
  Raw.lorenz (cup t.g) (fun j k => Complex.I * cq t.g d j * A d k) i

lemma gaugeCap (i) : Cap t.d₀ (gaugeAmp t A i) := by
  constructor
  · have h := t.factor_smooth
    intro d hd
    unfold gaugeAmp Raw.lorenz unpack
    est [c.far.radiation.smooth d hd]
  · intro d hd hv
    simp [gaugeAmp, Raw.lorenz, unpack, c.far.radiation.loc d hd hv]

lemma gauge_main (e : Branch t.d₀ r σ) (i) :
    Listen r σ t.y (line pos3 false (t.frame.C₁ t.W i)) (gaugeAmp t A i) := by
  obtain ⟨b, db, hb, hd, h⟩ := c.launch σ e.sign
  have hh j k : Reads r σ t.y b db
      (line pos3 false (t.frame.grad t.W j k))
      (line pos1 false (t.frame.grad t.U j k))
      (fun d => Complex.I * cq t.g d j * A d k) := by
    have h' := (h r e k).lab e (t.U_wave k) (e.far hb) (e.far hd) (line_reg _ _ _)
      (Cap.component c.far.radiation k).smooth t.solved.temporal j
    refine h'.congr ?_ ?_ (fun _ => rfl)
    · intro v x; simp only [Frame.grad, d4, t.D_line, k_pos3]
    · intro v x; simp only [Frame.grad, d4, t.D_line, k_pos1]
  have hw : Reads r σ t.y b db
      (line pos3 false (t.frame.C₁ t.W i))
      (line pos1 false (t.frame.C₁ t.U i))
      (gaugeAmp t A i) :=
    (Reads.lorenz hh (cup t.g) i).congr
      (fun v x => (t.frame.at_C₁ x (key pos3 v false) i).symm)
      (fun v x => (t.frame.at_C₁ x (key pos1 v false) i).symm)
      (fun _ => rfl)
  exact hw.pure (by simp [t.U_gauge t.agrees, line])

lemma gauge_rem (e : Branch t.d₀ r σ) (i) :
    Listen r σ t.y (line pos3 false (t.remainder i)) (fun _ => 0) := by
  have ⟨a, b⟩ := (t.pays_one _ _ _ pos3 3 rfl rfl).mp
    fun v => (c.decays e).remainder t.agrees i (key pos3 v false)
  refine ⟨a.mono (by norm_num), ?_⟩
  simp only [mul_zero, sub_zero]
  exact b.mono (by norm_num)

lemma gauge_amp_zero (i d) (hd : d ∈ shell 3) : gaugeAmp t A i d = 0 := by
  refine green_zero t.y_smooth (c.gaugeCap i)
    (line_reg pos3 false (t.frame.C t.pert i)) ?_ ?_ d hd
  · intro v x
    have hg := t.gauge_equation c.deg c.gauge i
    have h := hel_zero (hg.coeff (t := key pos3 v false)
      (by rw [Flag.deg_plain]; exact (by decide : (3 : ℤ) < 3 + 1))) x
    rw [k_pos3, Int.cast_one] at h; exact h
  · intro r σ e
    refine ((c.gauge_rem e i).add (c.gauge_main e i)).congr ?_ (Ev.all (zero_add _))
    intro v
    evt []
    dsimp only [line]; rw [t.C_third i (show (key pos3 v false).n ≤ 3 from le_refl 3)]
    rfl

lemma lorenz (d) (hd : d ∈ shell 3) : Czero t.g d (A d) := by
  have h : Raw.lorenz (cup t.g)
      (fun j k => Complex.I * cq t.g d j * A d k) = 0 :=
    funext fun i => c.gauge_amp_zero i d hd
  rw [show (fun j k => Complex.I * cq t.g d j * A d k) =
      (fun j => cq t.g d j • (Complex.I • A d)) from by
        funext j k; simp only [Pi.smul_apply, smul_eq_mul]; ring,
    Raw.lorenz_symbol, symC_smul] at h
  exact (smul_eq_zero.mp h).resolve_left Complex.I_ne_zero

/-! ### Action settlement -/

lemma ready : t.Ready cut A where
  cubic := c.deg
  agrees := t.agrees
  gauge := c.gauge
  packet b s v := Cut.direct (line_reg _ _ _ _) (t.packet_spec ..)
  source i s v := Cut.helm s (line_reg _ _ _ _) (t.second_spec t.agrees i s v)
    (fun r => (c.second_cost i s v r).1.mono (by cases s <;> cases v <;> norm_num [raw]))
    (fun r j => ((c.second_cost i s v r).2 j).mono (by cases s <;> cases v <;> norm_num [raw]))
  grad i := Cut.gradient (line_reg _ _ _ _) (fun r => (c.second_cost i minus true r).1)
    (fun r => (c.second_cost i minus true r).2)
  green := c.green_limit'
  clean := c.clean

end Cubic

end Trial

end

-- end internal

public section
namespace Low
open ER MeasureTheory

variable {g : Ten ℝ} {M : Ten Tune} {d₀ : X 3} {H : Amp} {y : X 3 → ℝ}

/-- No outgoing second-harmonic radiation in column two (also for variation). -/
theorem second_zero {δ : Bool} (eqn : Solved g M 2 δ)
    (lead : Leading g M δ d₀ H y) {B : Amp} (rad : Second M δ d₀ B) :
    ∀ d ∈ shell 3, B d = 0 := /-impl-/ by
  let r : Run := ⟨g, 2, δ, M, d₀, H, y, le_rfl, eqn, lead⟩
  let t : Trial := ⟨r, y, lead.test⟩
  exact t.second_none rad

/-- Lorenz constraint and device law for the demodulated third-column
outgoing amplitude change `A`. -/
theorem scatter (eqn : Solved g M 3 true)
    (lead : Leading g M true d₀ H y) {A : Amp} (far : Third M d₀ y A) :
    (∀ d ∈ shell 3, Czero g d (A d)) ∧
    ∀ z, COn ⊤ z (shell 3) →
      device g H y z = ∫ d, z d * intensity g (-H d) (A d) ∂area 3 := /-impl-/ by
  let r : Run := ⟨g, 3, true, M, d₀, H, y, by decide, eqn, lead⟩
  have c (z hz) : Trial.Cubic ⟨r, z, hz⟩ A := ⟨le_rfl, rfl, far⟩
  exact ⟨(c y lead.test).lorenz, fun z hz => (c z hz).ready.scatter⟩

end Low

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic
