module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.ConeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.PaletteAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.RaysPhaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverRestore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTorusTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge

/-!
# Welding two halves by the scalar parametrix

Filling solver, ADS qecho. The sine operator applied to a pair of inputs
is returned as a pair on closed hemispheres again (`Sound`).
We lift this operator to secular fields, i.e., periodic intercept plus
time times periodic slope; its outputs are compatible with the palette
even when both inputs can be nonzero right at the wall, without any
matching assumed on traces.

1. Use only the weak equation to identify the values on the closed
   side, and show this commutes with taking phase coefficients.
2. This preserves a palette class of fields without time-periodicity.
   The propagation lemma brings each mode to a hue; use the equation
   to restore full paint. Finite difference order also propagates.
3. Split out slope and intercept; show compatibility with families.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open Set ZoomCalc Wave Wave.Lab ChimeK

@[expose] public section

variable [Zoom]

/-- Secular evaluation. -/
def rampAt {A : Type} [Add A] [SMul K A] (t : K) (p : A × A) : A :=
  p.1 + t • p.2

theorem ktx_vec (t : K) (x : KV 3) : ktx t x = vecT t x := by
  funext i; fin_cases i <;> rfl

namespace Welding

abbrev Ramp := KV 4 → KC × KC

/-- `true`: first hemisphere; `false`: second hemisphere. -/
abbrev Two := Bool → Ramp

def evaluate (u : Ramp) (x : KESU) : KC :=
  rampAt x.1 (u (KESU.stereo x))

end Welding
end

open Welding

@[expose] public section

variable [Request] [Design] [Block] [Loom]

/-- Weld two halves of secular data, pointwise in the phase.
The slope equation could also be included, but the secular equation
suffices for our reconstruction. -/
class WeldTheory where
  weld : Two → Two
  works {X R : Type} [Reps X R] {F : Family X} {w} {u : X → Phase → Two} :
    F.Valid → (∀ i, F.Bulk w (fun a θ => u a θ i)) →
    (∀ i, F.Bulk w (fun a θ => weld (u a θ) i)) ∧
    ∀ a ∈ F.dom, ∀ θ,
      Sound (evaluate (u a θ true)) (evaluate (u a θ false))
        (evaluate (weld (u a θ) true)) (evaluate (weld (u a θ) false))

end

namespace Welding
section Test

variable [Zoom]

abbrev Pair := Bool → Voice

def Solves (u v : Pair) : Prop :=
  Sound (u true) (u false) (v true) (v false)

def test (u : Pair) (t : K) (φ : KS3 → KC) := probe (u true) (u false) t φ

variable {u u' v v' : Pair}

theorem test_congr (e : ∀ i, EqOn (u i) (u' i) KESU.half) :
    test u = test u' := by
  funext t φ
  refine integralZ_congr fun q h => ?_
  have hx : (t, q) ∈ KESU.half := h
  rw [e true hx, e false hx]

theorem test_sub (u v : Pair) (t φ) :
    test (fun i x => u i x - v i x) t φ = test u t φ - test v t φ := by
  simp only [test, probe, sub_mul, integralZ_add, integralZ_sub]
  exact sub_add_sub_comm ..

theorem test_smul (a : K) (u : Pair) (t φ) :
    test (fun i x => a • u i x) t φ = a • test u t φ := by
  simp only [test, probe, smul_mul_assoc, ← smul_add, integralZ_smul]

def Weak (u v : Pair) : Prop :=
  ∀ t φ, SmoothZ φ univ →
    test v t φ = (2 * K.pi)⁻¹ • ∫ᶻ s in 0..2*K.pi,
      KC.phase (-2*s) * test u (t-s) (KS3.sine s φ)

theorem Solves.sound (h : Solves u v) :
    Sound (u true) (u false) (v true) (v false) := h

theorem Solves.weak (h : Solves u v) : Weak u v := h.sound.weak

theorem Solves.smooth (h : Solves u v) (i) : SmoothZ (v i) KESU.half :=
  match i with
  | true => h.sound.vplus
  | false => h.sound.vminus

theorem Solves.sub (h : Solves u v) (g : Solves u' v') :
    Solves (fun i x => u i x - u' i x) (fun i x => v i x - v' i x) where
  plus := h.sound.plus.sub g.sound.plus
  minus := h.sound.minus.sub g.sound.minus
  vplus := (h.smooth true).sub (g.smooth true)
  vminus := (h.smooth false).sub (g.smooth false)
  seam t q hz := congrArg₂ _ (h.sound.seam t q hz) (g.sound.seam t q hz)
  weak := show Weak (fun i x => u i x - u' i x) (fun i x => v i x - v' i x) from fun t φ hf => by
    simp only [test_sub, h.weak t φ hf, g.weak t φ hf, mul_sub, integralZ_sub, smul_sub]

theorem Solves.smul (h : Solves u v) (a : K) :
    Solves (fun i x => a • u i x) (fun i x => a • v i x) where
  plus := .smul (.const _) h.sound.plus
  minus := .smul (.const _) h.sound.minus
  vplus := .smul (.const _) (h.smooth true)
  vminus := .smul (.const _) (h.smooth false)
  seam t q hz := congrArg _ (h.sound.seam t q hz)
  weak := show Weak (fun i x => a • u i x) (fun i x => a • v i x) from fun t φ hf => by
    simp only [test_smul, h.weak t φ hf, mul_smul_comm, integralZ_smul]
    exact smul_comm ..

theorem test_shift (a : K) (u : Pair) (t φ) :
    test (fun i x => u i (KESU.shift a x)) t φ = test u (t+a) φ := rfl

private theorem smooth_shift [KGeom] {f : Voice} (h : SmoothZ f KESU.half) (a : K) :
    SmoothZ (fun x => f (KESU.shift a x)) KESU.half :=
  h.pre (tightZ_kesu_shift.comp (.pair (.const a) .id) (mapsTo_univ ..)) (fun _ hx => hx)

theorem Solves.shift [KGeom] (h : Solves u v) (a : K) :
    Solves (fun i x => u i (KESU.shift a x)) (fun i x => v i (KESU.shift a x)) where
  plus := smooth_shift h.sound.plus a
  minus := smooth_shift h.sound.minus a
  vplus := smooth_shift (h.smooth true) a
  vminus := smooth_shift (h.smooth false) a
  seam t := h.sound.seam (t+a)
  weak :=
    show Weak (fun i x => u i (KESU.shift a x)) (fun i x => v i (KESU.shift a x))
    from fun t φ hf => by
      simp only [test_shift, h.weak (t+a) φ hf, add_sub_right_comm t a]

theorem Solves.congr (h : Solves u v) (hv : ∀ i, SmoothZ (v' i) KESU.half)
    (e : ∀ i, EqOn (v' i) (v i) KESU.half) : Solves u v' where
  plus := h.sound.plus
  minus := h.sound.minus
  vplus := hv true
  vminus := hv false
  seam t q hz := by
    have hp : (t, q) ∈ KESU.half := hz.ge
    have hm : (t, -q) ∈ KESU.half := by
      change 0 ≤ KS3.z (-q)
      rw [KS3.z_neg, hz, neg_zero]
    rw [e true hp, e false hm, h.sound.seam t q hz]
  weak := show Weak u v' from fun t φ hf => by rw [test_congr e, h.weak t φ hf]

variable [KAreaDetect]

theorem Weak.uniq (h : Weak u v) (h' : Weak u' v')
    (hv : ∀ i, LiftsOn (v i) KESU.half) (hv' : ∀ i, LiftsOn (v' i) KESU.half)
    (e : ∀ i, EqOn (u i) (u' i) KESU.half) (i) : EqOn (v i) (v' i) KESU.half := by
  rintro ⟨t, q⟩ hq
  let w i x := v i x - v' i x
  have he φ (hf : SmoothZ φ univ) : test w t φ = 0 := by
    rw [test_sub, h t φ hf, h' t φ hf, test_congr e, sub_self]
  have lifts (j) : LiftsOn (fun x => w j (t, x)) KS3.half :=
    ((hv j).sub (hv' j)).comp (.pair (.const _) .id) (fun _ hx => hx)
  have zero : w true (t, q) = 0 ∧ w false (t, q) = 0 := by
    refine kHalf3_detect (lifts true) (lifts false) ?_ q hq
    intro f hf
    rw [← integralZ_add, ← he _ hf.ofK]
    refine integralZ_congr fun x _ => ?_
    rw [KC.smul_def, KC.smul_def]
    exact congrArg₂ _ (mul_comm _ _) (mul_comm _ _)
  cases i with
  | true => exact sub_eq_zero.mp zero.1
  | false => exact sub_eq_zero.mp zero.2

theorem Solves.uniq (h : Solves u v) (h' : Solves u' v')
    (e : ∀ i, EqOn (u i) (u' i) KESU.half) (i) : EqOn (v i) (v' i) KESU.half :=
  h.weak.uniq h'.weak (fun i => (h.smooth i).liftsOn) (fun i => (h'.smooth i).liftsOn) e i

end Test

/-! ## Taking coefficients -/

variable [Request] [Design] [Block] [Loom]

abbrev Field := Phase → Voice

def note (u : Field) (ν : Phase) : Voice :=
  fun x => Phase.coeff (fun θ => u θ x) ν

abbrev Joint (u : Field) : Prop :=
  LiftsOn (Function.uncurry u) (univ ×ˢ KESU.half)

def notes (u : Phase → Pair) (ν : Phase) : Pair :=
  fun i => note (fun θ => u θ i) ν

theorem coeff_left (z : KC) (f : Phase → KC) (ν) :
    Phase.coeff (fun θ => z * f θ) ν = z * Phase.coeff f ν :=
  Phase.coeff_smul z f ν

theorem coeff_right (z : KC) (f : Phase → KC) (ν) :
    Phase.coeff (fun θ => f θ * z) ν = Phase.coeff f ν * z :=
  Phase.coeff_smul_const f z ν

theorem coeff_scale (a : K) (f : Phase → KC) (ν) :
    Phase.coeff (fun θ => a • f θ) ν = a • Phase.coeff f ν := by
  simp only [KC.smul_def, coeff_left]

theorem Joint.note [TorusTheory] {u : Field} (hu : Joint u) (ν) :
    LiftsOn (note u ν) KESU.half :=
  Phase.liftsOn_coeff (hu.comp (.pair LiftsOn.id.snd LiftsOn.id.fst)
    (fun _ h => ⟨h.2, h.1⟩)) (.const _)

section

variable [KGeom] {u v : Phase → Pair}

theorem coeff_test [TorusTheory] [KAreaRender]
    (hu : ∀ i, Joint (fun θ => u θ i)) (t) {φ} (hf : Lifts φ) (ν) :
    Phase.coeff (fun θ => test (u θ) t φ) ν = test (notes u ν) t φ := by
  unfold test probe
  rw [Phase.coeff_integralZ]
  · simp only [Phase.coeff_add, coeff_right, notes, note]
  · have l (i) : LiftsOn (fun x => u x.2 i (t, x.1)) (kHalf3.set ×ˢ univ) :=
      (hu i).comp (.pair LiftsOn.id.snd (.pair (.const _) LiftsOn.id.fst)) fun _ h => ⟨h.2, h.1⟩
    exact ((l true).mul (hf.comp LiftsOn.id.fst (mapsTo_univ ..))).add
      ((l false).mul (hf.comp ((tightZ_ksph_neg 3).lifts_univ.comp LiftsOn.id.fst
        (mapsTo_univ ..)) (mapsTo_univ ..)))

variable [GenericTheory] [KAreaRender]

omit [Loom] in
omit [KGeom] in
private theorem lifts_sine_aux (m : KS3 → KS3 → KS3) (hm : Lifts (Function.uncurry m))
    (polar : K → KS2 → KS3) (hp : Lifts (Function.uncurry polar))
    {φ : KS3 → KC} (hf : Lifts φ) :
    Lifts (fun x : KESU => x.1.sin • ∫ᶻ n, φ (m (polar (-x.1) n) x.2) ∂kProb2) := by
  refine .smul (LiftsOn.id.fst.sin) (.integralZ_finite ?_)
  refine hf.comp (hm.comp (.pair ?_ LiftsOn.id.fst.snd)
    (mapsTo_univ ..)) (mapsTo_univ ..)
  exact hp.comp (.pair LiftsOn.id.fst.fst.neg LiftsOn.id.snd) (mapsTo_univ ..)

omit [Loom] in
private theorem lifts_sine {φ : KS3 → KC} (hf : Lifts φ) :
    Lifts (fun x : KESU => KS3.sine x.1 φ x.2) :=
  lifts_sine_aux (· * ·) tightZ_ks3_mul.lifts_univ KS3.polar
    ⟨Function.uncurry S3.polar, fun _ _ _ h => h.fst.polar h.snd⟩ hf

private theorem lifts_inner (hu : ∀ i, Joint (fun θ => u θ i)) (t)
    {φ : KS3 → KC} (hf : Lifts φ) {s : Set (K × Phase)} :
    LiftsOn (fun p => KC.phase (-2*p.1) * test (u p.2) (t-p.1) (KS3.sine p.1 φ)) s := by
  unfold test probe
  refine .mul (LiftsOn.phase (.mul (.const _) LiftsOn.id.fst)) (.integralZ_finite ?_)
  have l (i) : LiftsOn (fun x => u x.1.2 i (t-x.1.1, x.2)) (s ×ˢ kHalf3.set) :=
    (hu i).comp (.pair LiftsOn.id.fst.snd
      (.pair (.sub (.const _) LiftsOn.id.fst.fst) LiftsOn.id.snd)) fun _ h => ⟨trivial, h.2⟩
  have k := lifts_sine hf
  exact ((l true).mul (k.comp (.pair LiftsOn.id.fst.fst LiftsOn.id.snd) (mapsTo_univ ..))).add
    ((l false).mul (k.comp (.pair LiftsOn.id.fst.fst
      ((tightZ_ksph_neg 3).lifts_univ.comp LiftsOn.id.snd (mapsTo_univ ..))) (mapsTo_univ ..)))

theorem Weak.notes [TorusTheory] [IntegrationTheory]
    (h : ∀ θ, Weak (u θ) (v θ))
    (hu : ∀ i, Joint (fun θ => u θ i)) (hv : ∀ i, Joint (fun θ => v θ i)) (ν) :
    Weak (notes u ν) (notes v ν) := by
  intro t φ hf
  have hs (s : K) : Lifts (KS3.sine s φ) :=
    (lifts_sine hf.liftsOn).comp (.pair (.const _) .id) (mapsTo_univ ..)
  rw [← coeff_test hv _ hf.liftsOn, funext (fun θ => h θ t φ hf), coeff_scale,
    Phase.coeff_integralZ (lifts_inner hu t hf.liftsOn)]
  simp only [coeff_left, coeff_test hu _ (hs _)]

end

/-! ## A closed-side palette -/

variable {P : Plan} {k : ℝ}

structure Rich (P : Plan) (f : Field) : Prop where
  joint : Joint f
  per (x) : x ∈ KESU.half → Phase.Per (fun θ => f θ x)
  order (x) : x ∈ KESU.half → Phase.Order 2 (fun θ => f θ x)
  paint (ν) : Phase.Label ν → P.Paint ν (note f ν)

section

variable {f g : Field}

theorem Rich.neg (h : Rich P f) : Rich P (fun θ x => -f θ x) where
  joint := h.joint.neg
  per x hx θ ν hv := congrArg _ (h.per x hx θ ν hv)
  order x hx := (h.order x hx).neg
  paint ν hν := by
    unfold note
    simp only [Phase.coeff_neg]
    exact (h.paint ν hν).neg

theorem Rich.add (h : Rich P f) (m : Rich P g) : Rich P (fun θ x => f θ x + g θ x) where
  joint := h.joint.add m.joint
  per x hx θ ν hv := congrArg₂ _ (h.per x hx θ ν hv) (m.per x hx θ ν hv)
  order x hx := (h.order x hx).add (m.order x hx)
  paint ν hν := by
    unfold note
    simp only [Phase.coeff_add]
    exact (h.paint ν hν).add (m.paint ν hν)

theorem Rich.sub (h : Rich P f) (m : Rich P g) : Rich P (fun θ x => f θ x - g θ x) := by
  simp only [sub_eq_add_neg]
  exact h.add m.neg

theorem Rich.clock [BasicPaletteTheory] [TorusTheory] (h : Rich P f) (hp : P.Valid k) :
    Rich P (fun θ x => x.1 • f θ x) where
  joint := LiftsOn.id.snd.fst.smul h.joint
  per x hx θ ν hv := congrArg _ (h.per x hx θ ν hv)
  order x hx := (h.order x hx).map (LinearMap.lsmul K KC x.1)
  paint ν hν := by
    have l : LiftsOn (fun x : KESU => (x.1 : KC)) KESU.half := LiftsOn.id.fst.ofK
    have z := Plan.Paint.of_strict hp l (fun _ _ _ ha _ => ha.fst.ofK)
    have p := z.mul (h.paint ν hν) hp l (h.joint.note ν)
    rw [zero_add] at p
    unfold note
    simp only [coeff_scale]
    simpa only [KC.smul_def] using! p

end

/-! ## Propagation -/

theorem solves_diff {u v : Phase → Pair} (h : ∀ θ, Solves (u θ) (v θ)) (l) (θ) :
    Solves (fun i x => Phase.diff l (fun φ => u φ i x) θ)
      (fun i x => Phase.diff l (fun φ => v φ i x) θ) := by
  induction l generalizing θ with
  | nil => exact h θ
  | cons a l ih => exact (ih _).sub (ih θ)

omit [Loom] in
theorem Solves.zero [KAreaDetect] {u v : Pair} (h : Solves u v)
    (hu : ∀ i x, x ∈ KESU.half → u i x = 0) (i x) (hx : x ∈ KESU.half) : v i x = 0 :=
  (h.uniq (h.sub h) (fun j y hy => (hu j y hy).trans (sub_self _).symm) i hx).trans (sub_self _)

def play (u : Pair) : Pair := Classical.epsilon (Solves u)

omit [Loom] in
theorem play_solves [ScalarTheory] {u} (hu : ∀ i, SmoothZ (u i) KESU.half) :
    Solves u (play u) :=
  let ⟨p, m, h⟩ := ScalarTheory.exists_sound (hu true) (hu false)
  Classical.epsilon_spec (p := Solves u) ⟨fun | true => p | false => m, h⟩

section

variable [KGeom] [PaletteTheory] [RestoreTheory]

private theorem restore (hp : P.Valid k) {ν} {b v : Voice} (hb : SmoothZ b KESU.half)
    (hv : SmoothZ v KESU.half) (e : EqOn (wave v) (difference b) KESU.half)
    (p : P.Paint ν b) (h : P.Hue ν v) : P.Paint ν v := by
  refine RestoreTheory.restore h hp hv (.smul (.const _) (hb.sub (smooth_shift hb _))) ?_ e
  have z : K.sin (-(2*K.pi)) = 0 := by rw [K.sin_neg, two_mul, K.sin_add]; simp
  have g := p.sub (p.shift_time hp hb.liftsOn z)
  simp only [KC.smul_def]
  exact g.const_mul _

variable [ConeTheory] [ScalarTheory]

theorem Solves.paint (hp : P.Valid k) {ν} {u v} (h : Solves u v)
    (p : ∀ i, P.Paint ν (u i)) : ∀ i, P.Paint ν (v i) :=
  let e := ScalarTheory.equation h.sound
  let g := ConeTheory.hue h.sound hp (p true) (p false)
  fun
  | true => restore hp h.sound.plus (h.smooth true) e.1 (p true) g.1
  | false => restore hp h.sound.minus (h.smooth false) e.2 (p false) g.2

theorem propagate [GenericTheory] [IntegrationTheory] [KBridgeTheory] [TorusTheory]
    [BasicPaletteTheory] (hp : P.Valid k)
    {u v : Phase → Pair} (h : ∀ θ, Solves (u θ) (v θ))
    (hu : ∀ i, Rich P (fun θ => u θ i))
    (smooth : ∀ ν i, SmoothZ (notes u ν i) KESU.half)
    (hv : ∀ i, Joint (fun θ => v θ i)) (i) : Rich P (fun θ => v θ i) where
  joint := hv i
  per _ hx θ μ hm := (h _).uniq (h θ) (fun j _ hy => (hu j).per _ hy θ μ hm) i hx
  order x hx l hd hl θ := (solves_diff h l θ).zero
    (fun j _ hy => (hu j).order _ hy l hd hl θ) i x hx
  paint ν hν :=
    let a := play_solves (smooth ν)
    let w := Weak.notes (fun θ => (h θ).weak) (fun j => (hu j).joint) hv ν
    (a.paint hp (fun j => (hu j).paint ν hν) i).congr_half hp
      (a.weak.uniq w (fun j => (a.smooth j).liftsOn) (fun j => (hv j).note ν)
        (fun _ _ _ => rfl) i)
end

/-! ## Passage to and from disk fields -/

def side (f : KV 4 → KC) : Voice :=
  fun x => f (KESU.stereo x)

def lower (u : Voice) (y) := u (KESU.unstereo y)

def write (u : Voice) := kExtend (lower u)

def Loops (u : Voice) : Prop :=
  ∀ j : K, IntK j →
    EqOn (fun x => u (KESU.shift (2*K.pi*j) x)) u KESU.half

omit [Loom] in
theorem side_lower (u : Voice) {x} (hx : x ∈ KESU.half) :
    lower u (KESU.stereo x) = u x :=
  congrArg u (KESU.unstereo_stereo _ (KESU.low_denom hx).ne_zero)

omit [Loom] in
theorem side_write (u : Voice) {x} (hx : x ∈ KESU.half) :
    write u (KESU.stereo x) = u x :=
  (kExtend_of_mem _ (KESU.mapsTo_stereo hx)).trans (side_lower u hx)

section

variable {f : TField KC}

theorem loops_side (h : P.Bulk k f) (θ) : Loops (side (f θ)) := by
  intro j hj x hx
  have m := KESU.mapsTo_stereo hx
  unfold side KESU.stereo
  rw [KESU.stereo, ← ktx_vec] at m
  simp only [← ktx_vec]
  exact h.perT.time θ x.1 _ m j hj

theorem coeff_two (f : Phase → KC) (ν) :
    Phase.coeff f ν = Phase.coeff (fun θ => ((f θ).re : KC)) ν +
      Phase.coeff (fun θ => ((f θ).im : KC)) ν * KC.I := by
  simp only [← coeff_right, ← Phase.coeff_add, KC.re_add_im]

theorem note_side (f : TField KC) (ν) :
    note (fun θ => side (f θ)) ν =
      fun x => Phase.coeff (fun θ => ((side (f θ) x).re : KC)) ν +
        Phase.coeff (fun θ => ((side (f θ) x).im : KC)) ν * KC.I :=
  funext fun _ => coeff_two _ _

variable [KGeom]

theorem rich_side (h : P.Bulk k f) : Rich P (fun θ => side (f θ)) where
  joint := h.smoothT.smooth.liftsOn.comp (.pair LiftsOn.id.fst
    (tightZ_kesu_stereo.smoothZ.liftsOn.comp LiftsOn.id.snd (fun _ h => h.2)))
    fun _ h => ⟨h.1, KESU.mapsTo_stereo h.2⟩
  per _ hx := h.perT.phase _ (KESU.mapsTo_stereo hx)
  order _ hx := h.order _ (KESU.mapsTo_stereo hx)
  paint ν hν := by
    rw [note_side]
    exact (h.paint false ν hν).add ((h.paint true ν hν).mul_const _)

theorem smooth_side_note [Plan.Bulk.Foundation] (h : P.Bulk k f) (ν) :
    SmoothZ (note (fun θ => side (f θ)) ν) KESU.half := by
  have g (i) := (h.coeff_regularZ i ν).smoothZ.pre tightZ_kesu_stereo KESU.mapsTo_stereo
  rw [note_side]
  exact (g false).add ((g true).mul (.const _))

end

section

open scoped ComplexConjugate

omit [Loom] in
private theorem parts (i : Cart.Index KC) :
    ∃ a b : KC, ∀ z : KC, (Cart.coord z i : KC) = a*z + b*conj z := by
  cases i with
  | false =>
    refine ⟨2⁻¹, 2⁻¹, fun z => ?_⟩
    change (z.re : KC) = _
    have g : z + conj z = 2 * z.re := by ext <;> simp [two_mul]
    rw [← mul_add, g, inv_mul_cancel_left₀ (by norm_num : (2:KC) ≠ 0)]
  | true =>
    refine ⟨(2*KC.I)⁻¹, -(2*KC.I)⁻¹, fun z => ?_⟩
    change (z.im : KC) = _
    have g : z - conj z = (2*KC.I) * z.im := by ext <;> simp [two_mul, add_mul]
    rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, g, inv_mul_cancel_left₀
      (mul_ne_zero (by norm_num) KC.I_ne_zero)]

variable [KGeom] [TorusTheory] [BasicPaletteTheory] [Plan.Bulk.Spectrum]

theorem Rich.bulk {u} (h : Rich P u) (hp : P.Valid k)
    (loops : ∀ θ, Loops (u θ)) : P.Bulk k (fun θ => write (u θ)) := by
  refine .of_closed hp ⟨fun _ hx => h.per _ (KESU.mapsTo_unstereo hx), ?_⟩ ?_
    (fun _ hx => ⟨_, h.order _ (KESU.mapsTo_unstereo hx)⟩) ?_
  · intro θ t x hx j hj
    have g := loops θ j hj (KESU.mapsTo_unstereo hx)
    simpa only [ktx_vec, lower, KESU.unstereo, vecT_zero, space_vecT] using! g
  · exact h.joint.comp (.pair LiftsOn.id.fst
      (tightZ_kesu_unstereo.smoothZ.liftsOn.comp LiftsOn.id.snd (fun _ m => m.2)))
      fun _ m => ⟨m.1, KESU.mapsTo_unstereo m.2⟩
  · intro i ν hν
    obtain ⟨a, b, e⟩ := parts i
    have hb := (h.paint _ hν.neg).conj
    rw [neg_neg] at hb
    refine (((h.paint _ hν).const_mul a).add (hb.const_mul b)).congr_half hp fun x hx => ?_
    simp only [side_lower _ hx, e, Phase.coeff_add, coeff_left, Phase.coeff_conj, note]

end

/-! ## Families -/

variable {X R : Type} [Reps X R] {F : Family X} {w : ℝ} {u v : X → Field}

def dom (F : Family X) : Set (X × Phase) := F.dom ×ˢ univ

structure Base (F : Family X) (u : X → Field) : Prop where
  rich a : a ∈ F.dom → Rich (F.plan a) (u a)
  lifts : LiftsOn (fun p => u p.1.1 p.1.2 p.2) (dom F ×ˢ KESU.half)

structure Feed (F : Family X) (u : X → Field) : Prop extends Base F u where
  smooth a : a ∈ F.dom → ∀ ν, SmoothZ (note (u a) ν) KESU.half
  reg a : a ∈ F.dom → ∀ θ, RegularZ (2*F.k) (u a θ) KESU.half
  trail {μ f} : F.paths μ f → ∀ θ, Trail f (fun t => u (μ t) θ)

structure Heard (F : Family X) (u : X → Field) : Prop extends Base F u where
  arc {μ f} : F.paths μ f → ∀ θ x, x ∈ KESU.half →
    Arc (fun t => u (μ t) θ (Box.turn (f t) x))

private theorem width (h : F.Valid) : 0 ≤ 2*F.k :=
  mul_nonneg (by norm_num) ((by unfold Jj; positivity : (0 : ℝ) ≤ 10 * Jj).trans h.lower)

theorem feed_side [KGeom] [PaletteTheory] [Plan.Bulk.Foundation]
    {g : X → TField KC} (hg : F.Bulk w g) (h : F.Valid) :
    Feed F (fun a θ => side (g a θ)) where
  rich a ha := rich_side (hg.bulk a ha)
  lifts := hg.joint.comp (.pair LiftsOn.id.fst.fst (.pair LiftsOn.id.fst.snd
    (tightZ_kesu_stereo.smoothZ.liftsOn.comp LiftsOn.id.snd (fun _ hx => hx.2))))
    (fun _ hx => ⟨hx.1.1, hx.1.2, KESU.mapsTo_stereo hx.2⟩)
  smooth a ha := smooth_side_note (hg.bulk a ha)
  reg a ha _ := (regularZ_stereo_iff (width h)).mpr
    ((hg.bulk a ha).regularZ.right (fun _ hx => ⟨trivial, hx⟩))
  trail hp θ := {
    price := fun _ => ⟨w, fun _ ht _ hx _ =>
      hg.price _ (h.mapsTo hp ht) θ _ (KESU.mapsTo_stereo hx)⟩
    arc := hg.arc_angular h hp θ }

theorem Feed.add (h : Feed F u) (g : Feed F v) :
    Feed F (fun a θ x => u a θ x + v a θ x) where
  rich a ha := (h.rich a ha).add (g.rich a ha)
  lifts := h.lifts.add g.lifts
  smooth a ha ν := by
    unfold note; simp only [Phase.coeff_add]
    exact (h.smooth a ha ν).add (g.smooth a ha ν)
  reg a ha θ := (h.reg a ha θ).add (g.reg a ha θ)
  trail hp θ := {
    price := fun b =>
      let ⟨p, l⟩ := (h.trail hp θ).price b
      let ⟨q, r⟩ := (g.trail hp θ).price b
      ⟨min p q, fun t ht x hx hb => ((l t ht x hx hb).mono (min_le_left ..)).add
        ((r t ht x hx hb).mono (min_le_right ..))⟩
    arc := fun b r hr n hn hn' =>
      ((h.trail hp θ).arc b r hr n hn hn').add ((g.trail hp θ).arc b r hr n hn hn') }

omit [Loom] in
private theorem clock_arc {f} (h : Box.StepArc f) (x : KESU) :
    Arc (fun t => (Box.turn (f t) x).1) := by
  simp only [Box.turn, div_eq_mul_inv]
  exact .mul ((h.arc _).add (h.arc _)) (.const _)

section
variable [BasicPaletteTheory] [TorusTheory]

theorem Feed.clock (h : Feed F u) (hf : F.Valid) :
    Feed F (fun a θ x => x.1 • u a θ x) where
  rich a ha := (h.rich a ha).clock (hf.plan a ha)
  lifts := LiftsOn.id.snd.fst.smul h.lifts
  smooth a ha ν := by
    unfold note; simp only [coeff_scale]
    exact TightZ.id.smoothZ.fst.smul (h.smooth a ha ν)
  reg a ha θ := (TightZ.id.regularZ (width hf)).fst.smul (h.reg a ha θ)
  trail {μ f} hp θ := {
    price := fun b =>
      let ⟨p, m⟩ := (h.trail hp θ).price b
      let ⟨q, hq⟩ := exists_price b
      ⟨min q 0 + p, fun t ht x hx hb =>
        ((hq.mono (min_le_left ..)).also (hb.mono (min_le_right ..))).smul (m t ht x hx hb)⟩
    arc := by
      intro b r hr n hn hn'
      refine .smul ?_ ((h.trail hp θ).arc b r hr n hn hn')
      simp only [Box.turn, KESU.chi,
        KS3.chi_polar _ hr.1 (hr.2.trans (half_le_self K.pi_pos.le)), div_eq_mul_inv]
      have z := (hf.slide hp).step
      exact .mul ((z.arc _).add (z.arc _)) (.const _) }

theorem Heard.offset (h : Heard F u) (g : Heard F v) (hf : F.Valid) :
    Heard F (fun a θ x => u a θ x - x.1 • v a θ x) where
  rich a ha := (h.rich a ha).sub ((g.rich a ha).clock (hf.plan a ha))
  lifts := h.lifts.sub (LiftsOn.id.snd.fst.smul g.lifts)
  arc hp θ x hx := (h.arc hp θ x hx).sub
    ((clock_arc (hf.slide hp).step x).smul (g.arc hp θ x hx))

theorem Heard.bulk [KGeom] [Plan.Bulk.Spectrum] [Box.StepTheory]
    (h : Heard F u) (hf : F.Valid)
    (price : ∀ a ∈ F.dom, ∀ θ x, x ∈ KESU.half → Price w (u a θ x))
    (loops : ∀ a ∈ F.dom, ∀ θ, Loops (u a θ)) :
    F.Bulk w (fun a θ => write (u a θ)) := by
  refine .mk (fun a ha => (h.rich a ha).bulk (hf.plan a ha) (loops a ha))
    (fun a ha θ x hx => ?_) ?_ (fun hp θ x hx => ?_)
  · rw [write, kExtend_of_mem _ hx]
    exact price a ha θ _ (KESU.mapsTo_unstereo hx)
  · refine (h.lifts.comp (.pair (.pair LiftsOn.id.fst LiftsOn.id.snd.fst)
      (tightZ_kesu_unstereo.smoothZ.liftsOn.comp LiftsOn.id.snd.snd (fun _ g => g.2.2)))
      (fun _ g => ⟨⟨g.1, g.2.1⟩, KESU.mapsTo_unstereo g.2.2⟩)).congr ?_
    exact fun p g => (kExtend_of_mem (lower (u p.1 p.2.1)) g.2.2).symm
  · refine (h.arc hp θ _ (KESU.mapsTo_unstereo hx)).congr fun t ht => ?_
    have e := (hf.slide hp).step.ok ht
    rw [write, kExtend_of_mem _ (e.turnT_maps hx), lower, e.un_turnT]

section

variable [KmanTheory] [GenericTheory] [IntegrationTheory] [KBridgeTheory]
variable [RestoreTheory] [PaletteTheory] [ConeTheory] [ScalarTheory]

theorem hearing (hf : F.Valid) {b v : X → Phase → Pair}
    (hb : ∀ i, Feed F (fun a θ => b a θ i))
    (s : ∀ a ∈ F.dom, ∀ θ, Solves (b a θ) (v a θ))
    (i) : Heard F (fun a θ => v a θ i) := by
  have l := ScalarTheory.lifts (s := dom F)
    (fun p hp => (s p.1 hp.1 p.2).sound)
    (fun p hp => (hb true).reg p.1 hp.1 p.2)
    (fun p hp => (hb false).reg p.1 hp.1 p.2)
    (hb true).lifts (hb false).lifts
  have lifts : ∀ j, LiftsOn (fun p => v p.1.1 p.1.2 j p.2) (dom F ×ˢ KESU.half) :=
    fun | true => l.1 | false => l.2
  refine ⟨⟨?_, lifts i⟩, ?_⟩
  · intro a ha
    exact propagate (hf.plan a ha) (s a ha)
      (fun j => (hb j).rich a ha) (fun ν j => (hb j).smooth a ha ν)
      (fun j => (lifts j).comp (.pair (.pair (.const a) LiftsOn.id.fst) LiftsOn.id.snd)
        (fun _ g => ⟨⟨ha, g.1⟩, g.2⟩)) i
  · intro μ f hp θ x hx
    have r := ConeTheory.arc
      (fun t ht => (s (μ t) (hf.mapsTo hp ht) θ).sound)
      (hf.slide hp).step ((hb true).trail hp θ) ((hb false).trail hp θ) x hx
    cases i with
    | true => exact r.1
    | false => exact r.2

end

end

/-! ## Secular intercept and slope -/

def line (u v : Pair) : Pair := fun i x => u i x + x.1 • v i x

def offset (u v : Pair) : Pair := fun i x => u i x - x.1 • v i x

def Priced (w : ℝ) (u : Pair) : Prop := ∀ i x, x ∈ KESU.half → Price w (u i x)

section

variable {b c u v : Pair}

theorem Solves.price [ConeTheory] (s : Solves c v) (hc : Priced w c) : Priced w v := by
  intro i x hx
  have h := ConeTheory.price s.sound (t := x.1)
    (fun y hy _ => ⟨hc true y hy, hc false y hy⟩) (q := x.2) hx
  cases i with
  | true => exact h.1
  | false => exact h.2

theorem offset_price [ConeTheory] (s : Solves (line b c) u) (t : Solves c v)
    (hb : Priced w b) (hc : Priced w c) : Priced w (offset u v) := by
  intro i x hx
  have k (j y) (hy : y ∈ KESU.half) (h : y.1 ∈ Icc (x.1 - 2*K.pi) x.1) :
      Price w (line b c j y - x.1 • c j y) := by
    have m : Price 0 (2*K.pi) := by
      simpa only [zero_add] using (Price.ofNat 2).mul Price.pi_const
    have n := m.of_le (sub_nonneg.mpr h.2) (sub_le_comm.mp h.1)
    rw [line, add_sub_assoc, ← sub_smul]
    refine (hb j y hy).add ?_
    simpa only [zero_add, neg_sub] using n.neg.smul (hc j y hy)
  have h := ConeTheory.price (s.sub (t.smul x.1)).sound (t := x.1)
    (fun y hy g => ⟨k true y hy g, k false y hy g⟩) (q := x.2) hx
  cases i with
  | true => exact h.1
  | false => exact h.2

variable [KGeom] [KAreaDetect]

omit [Loom] in
theorem Solves.loops (t : Solves c v) (hc : ∀ i, Loops (c i)) (i) : Loops (v i) :=
  fun j hj => (t.shift _).uniq t (fun k => hc k j hj) i

omit [Loom] in
theorem offset_loops (s : Solves (line b c) u) (t : Solves c v)
    (hb : ∀ i, Loops (b i)) (hc : ∀ i, Loops (c i)) (i) :
    Loops (offset u v i) := by
  intro j hj x hx
  let d := 2*K.pi*j
  have e : u i (KESU.shift d x) - d • v i x = u i x := by
    refine ((s.shift d).sub (t.smul d)).uniq s (fun k y hy => ?_) i hx
    have f : (KESU.shift d y).1 = y.1 + d := rfl
    change line b c k _ - _ = _
    rw [line, show b k _ = _ from hb k j hj hy, show c k _ = _ from hc k j hj hy,
      f, add_smul, ← add_assoc, add_sub_cancel_right, line]
  change u i (KESU.shift d x) - (x.1+d) • v i (KESU.shift d x) = u i x - _
  rw [show v i _ = _ from t.loops hc i j hj hx, add_comm x.1, add_smul, ← sub_sub, e]

end

structure Track (F : Family X) (w : ℝ) (b : X → Phase → Pair) : Prop where
  feed (i) : Feed F (fun a θ => b a θ i)
  priced a : a ∈ F.dom → ∀ θ, Priced w (b a θ)
  loops a : a ∈ F.dom → ∀ θ i, Loops (b a θ i)

variable [KmanTheory] [PaletteTheory] [PhasePaletteTheory]

theorem track {b : X → Phase → Bool → KV 4 → KC} (hf : F.Valid)
    (h : ∀ i, F.Bulk w (fun a θ => b a θ i)) :
    Track F w (fun a θ i => side (b a θ i)) where
  feed i := feed_side (h i) hf
  priced a ha θ i _ hx := (h i).price a ha θ _ (KESU.mapsTo_stereo hx)
  loops a ha θ i := loops_side ((h i).bulk a ha) θ

def pairUp (u v : Pair) : Two :=
  fun i x => (write (offset u v i) x, write (v i) x)

omit [PaletteTheory] [PhasePaletteTheory] in
theorem pair_sound {u v : Phase → Pair}
    (h : ∀ i, P.Bulk k (fun θ => pairUp (u θ) (v θ) i))
    {b θ} (s : Solves b (u θ)) :
    Solves b (fun i => evaluate (pairUp (u θ) (v θ) i)) := by
  refine s.congr (fun i => ?_) (fun i x hx => ?_)
  · have hr : SmoothZ (fun y => pairUp (u θ) (v θ) i (KESU.stereo y)) KESU.half :=
      ((h i).regularZ.right (fun _ hx => ⟨trivial, hx⟩)).smoothZ.pre tightZ_kesu_stereo
        KESU.mapsTo_stereo
    exact hr.fst.add (TightZ.id.smoothZ.fst.smul hr.snd)
  · simp only [evaluate, rampAt, pairUp, side_write _ hx, offset, sub_add_cancel]

variable [GenericTheory] [IntegrationTheory] [KBridgeTheory] [Box.StepTheory]
variable [BasicPaletteTheory] [TorusTheory] [RestoreTheory] [ConeTheory] [ScalarTheory]

def both (b c : Pair) : Two :=
  pairUp (play (line b c)) (play c)

theorem tracks (hf : F.Valid) {b c : X → Phase → Pair}
    (hb : Track F w b) (hc : Track F w c) :
    (∀ i, F.Bulk w (fun a θ => both (b a θ) (c a θ) i)) ∧
    ∀ a ∈ F.dom, ∀ θ, Solves (line (b a θ) (c a θ))
      (fun i => evaluate (both (b a θ) (c a θ) i)) := by
  let d a θ := line (b a θ) (c a θ)
  let u a θ := play (d a θ)
  let v a θ := play (c a θ)
  have hd (i) : Feed F (fun a θ => d a θ i) := (hb.feed i).add ((hc.feed i).clock hf)
  have s a (ha : a ∈ F.dom) θ : Solves (d a θ) (u a θ) :=
    play_solves (fun i => ((hd i).reg a ha θ).smoothZ)
  have t a (ha : a ∈ F.dom) θ : Solves (c a θ) (v a θ) :=
    play_solves (fun i => ((hc.feed i).reg a ha θ).smoothZ)
  suffices z : ∀ i, F.Bulk w (fun a θ => pairUp (u a θ) (v a θ) i) from
    ⟨z, fun a ha θ => pair_sound (fun i => (z i).bulk a ha) (s a ha θ)⟩
  intro i
  have slope := hearing hf hc.feed t i
  have base := (hearing hf hd s i).offset slope hf
  exact (base.bulk hf
    (fun a ha θ => offset_price (s a ha θ) (t a ha θ) (hb.priced a ha θ) (hc.priced a ha θ) i)
    (fun a ha θ => offset_loops (s a ha θ) (t a ha θ) (hb.loops a ha θ) (hc.loops a ha θ) i)).pair
    (slope.bulk hf (fun a ha θ => (t a ha θ).price (hc.priced a ha θ) i)
      (fun a ha θ => (t a ha θ).loops (hc.loops a ha θ) i))

end Welding

public section

variable [Request] [Design] [Block] [Loom]

opaque makeWeld [KmanTheory] [PaletteTheory] [PhasePaletteTheory] [GenericTheory]
    [IntegrationTheory] [KBridgeTheory] [Box.StepTheory]
    [BasicPaletteTheory] [TorusTheory] [RestoreTheory] [ConeTheory] [ScalarTheory] :
    WeldTheory := {
  weld u := both (fun i => side (fun y => (u i y).1)) (fun i => side (fun y => (u i y).2))
  works hf h := tracks hf
    (track hf (fun i => (h i).fst))
    (track hf (fun i => (h i).snd))
}

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Echo.makeWeld

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
