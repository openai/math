module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Plane.FifthScatterPlaneDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Collision
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Plane.Proof -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCanonFaces -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinSymbolRing -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyAPI

-- internal

/-!
# Plane coefficients: recurrence and readout

* Solve the collision recurrence via leading coefficients (faces).
* Constraint propagation: Lorenz inputs yield Lorenz output.
* Independence of the helicity reading on gauge additions to those inputs.
* API at the end, e.g. `readout` (multilinear expansion in the physical quotient).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Plane

set_option autoImplicit false

open ER
open Complex (I)
open Finset

variable {n : ℕ}

-- begin internal

namespace Proof
open scoped ER.Tensor

open Nil (Face FaceV)

abbrev Metrics (n : ℕ) := Ten (Cloud n)
abbrev Vecs (n : ℕ) := Four (Cloud n)

/-! ## Symbols at the flat state -/

abbrev still := Diff.silent (Fin 4) ℂ

def flat : Sheet ℂ := Sheet.wave eta

lemma flat_valid : flat.Good ∧ eta = flat.u ∧ -1 = flat.r :=
  Sheet.good_iff.mp ⟨eta_inv, by simp [unpack_eta]⟩

lemma u_flat : flat.u = eta := flat_valid.2.1.symm
lemma r_flat : flat.r = -1 := flat_valid.2.2.symm

lemma still_sh {α : Type} (p : V) (x : α → ℂ) :
    still.sh p x = fun i => p i • x :=
  funext fun _ => funext fun _ => zero_add _

lemma scale_zero {R : Type} [CommRing R] (x : Ten R) :
    (Inp.mk x 0 0 0).scale 0 = Inp.mk x 0 0 0 := by
  funext i; cases i <;> simp [Inp.mk, Inp.scale, IdI.weight]

lemma still_inp : flat.inp still = Inp.mk eta 0 0 0 :=
  Sheet.wave_inp ..

lemma slot_F (p : V) (x : T) : flat.slotF still p x = -(B p p • x) := by
  rw [Sheet.slotF, still_inp, Sheet.slotInp, Inp.linF_flat, u_flat, r_flat]
  ein_tensor [Raw.wave, Diff.shh, still_sh, B, Raw.bil]

lemma slot_C (p : V) (x : T) : flat.slotC still p x = lc p x := by
  have small := (Inp.mk eta 0 0 0).linC_scale eta (Inp.mk x 0 0 0) 0
  rw [scale_zero, scale_zero, zero_smul] at small
  rw [Sheet.slotC, still_inp, Sheet.slotInp, Inp.linC_decomp, still_sh, u_flat]
  exact (congrArg₂ (·+·) (Raw.lorenz_symbol eta p x) small).trans (add_zero _)

lemma slot_J (p y : V) : flat.slotJ still p y = jop p y := by
  change Raw.J eta 0 0 y _ = _
  ein_tensor [Raw.J, still_sh, Raw.physD, Raw.mv, jop_apply, Raw.symJ, Raw.symMul]

def rev : T →ₗ[ℂ] T := (Raw.rev_linear eta eta).mk' _

lemma rev_apply : (rev : T → T) = Raw.rev eta eta := rfl

lemma rev_rev (x : T) : rev (rev x) = x := eta_inv.rev_rev x

lemma slot_unacc (x) : flat.unacc x = rev ((half : ℂ) • x) := by
  rw [Sheet.unacc, Raw.FToStress, u_flat, unpack_eta, map_smul]
  simp [rev_apply, show flat.g = eta from rfl]

lemma slot_B (p y : V) :
    Raw.B eta flat.u 0 y (still.sh p y) = -rev (Raw.symMul p y) := by
  rw [u_flat, still_sh]
  have con : Raw.conn (R := ℂ) 0 = 0 := rfl
  have tr : Raw.T (R := ℂ) 0 = 0 := rfl
  ein_tensor [Raw.B, con, tr, Raw.mv, rev_apply, Raw.rev, Raw.tr, Raw.symMul]

lemma slot_div (p : V) (x : T) :
    Raw.div flat.u (Raw.gamma flat.u 0) (rev x) (still.sh p (rev x)) = lc p x := by
  rw [u_flat, still_sh]
  ein_tensor [Raw.div, Raw.gamma, lc_apply, Raw.symC, Raw.mv, rev_apply, Raw.rev]
    with [eta_inv (R := ℂ)]

/-! ## Plane differential and leading coefficients -/

variable (P : Collision n)

def twist : still.Twist (Fin n) := ⟨weights P, fun _ _ _ => rfl⟩
def D : Diff (Fin 4) (Cloud n) := (twist P).diff

lemma freqAt : (twist P).freqAt = freq P := by
  funext s i; exact (Finset.sum_apply i s (weights P)).symm

lemma tri : (D P).Tri still (freq P) := freqAt P ▸ (twist P).tri

lemma D_coeff (i) (x) (s) : (D P i x).coeff s = freq P s i * x.coeff s := by
  rw [D, Diff.Twist.coeff_diff, freqAt]; exact zero_add _

lemma D_d : (D P : Fin 4 → Cloud n → Cloud n) = d (weights P) :=
  funext fun i => funext fun x => Nil.ext fun s => D_coeff P i x s

def wave (g : Metrics n) := Sheet.wave g

lemma inp_wave (g) : (wave g).inp (D P) = inp (weights P) g := by
  rw [wave, Sheet.wave_inp]
  unfold inp Inp.metricInput dd4 d4
  simp only [D_d P]

def F (g : Metrics n) := (wave g).F (D P)
def C (g : Metrics n) := (wave g).C (D P)
def E (g : Metrics n) := (wave g).ein (D P)
def J (g : Metrics n) := (wave g).J (D P)

lemma scaled (g) : (wave g).Scaled (D P) 1 1 :=
  ⟨one_mul _, fun i => by simp [show (wave g).z i = 0 from rfl]⟩

def Based (g : Metrics n) := coeffV g ∅ = eta

variable {g g' : Metrics n} {s : Subs n}

lemma Based.sheet (h : Based g) : coeffV (wave g) ∅ = flat := by
  funext i; cases i with
  | g i => exact congrFun h i
  | _ => rfl

lemma Based.good (h : Based g) : (wave g).Good :=
  Sheet.good_nil.mpr (h.sheet.symm ▸ flat_valid.1)

lemma Based.inv (h : Based g) : Raw.IsInv g (wave g).u := h.good.inv

open RateLink

lemma Based.fields (h : Based g) (s : Subs n) : (face still s).Fields (wave g) flat :=
  face_fields _ _ h.good h.sheet

lemma wave_sub (g g' : Metrics n) : wave g - wave g' = Sheet.wave (g-g') := by
  funext i; cases i with
  | g _ => rfl
  | _ => exact sub_self 0

-- In some applications of the face API we infer the result separately
-- (`have`) and align the goal up to reducibles and instances before the
-- final `exact`, to avoid expensive defeq checks through `Sheet`.

lemma diff_F (hs : s.Nonempty) (h : Based g) (h' : Based g')
    {x : T} (e : FaceV s (g-g') x) :
    FaceV s (F P g - F P g') (-(sym P s • x)) := by
  rw [sym_freq, ← slot_F]
  unfold F
  have a := e.wave
  rw [← wave_sub] at a
  have z := (tri P).F hs h.good h'.good h'.sheet a
  with_reducible_and_instances exact z

lemma diff_C (hs : s.Nonempty) (h : Based g) (h' : Based g')
    {x : T} (e : FaceV s (g-g') x) :
    FaceV s (C P g - C P g') (lc (freq P s) x) := by
  rw [← slot_C]
  unfold C
  have a := e.wave
  rw [← wave_sub] at a
  have z := (tri P).C hs h.good h'.good h'.sheet a
  with_reducible_and_instances exact z

lemma face_J (h : Based g) {v : Vecs n} {y} (e : FaceV s v y) :
    FaceV s (J P g v) (jop (freq P s) y) := by
  rw [← slot_J]
  have q := (tri P).J h.good h.sheet e
  unfold J
  with_reducible_and_instances exact q

def ground : Metrics n := fun i => Nil.C (eta i)

lemma ground_based : Based (ground (n := n)) := by
  funext i; simp [coeffV, ground]

lemma D_ground (i) (j) : D P i (ground j) = 0 := by
  ext s
  rw [D_coeff]
  by_cases hs : s = ∅ <;> simp [ground, hs, freq]

lemma ground_inp : (wave ground).inp (D P) = Inp.mk ground 0 0 0 := by
  rw [wave, Sheet.wave_inp, Inp.metricInput]
  have t : d4 (D P) ground = 0 := funext fun i => funext fun j => D_ground P i j
  rw [t]; congr 1
  funext i j k; simp [dd4, D_ground]

lemma F_ground : F P ground = 0 := by rw [F, Sheet.F, ground_inp, Inp.F_flat]

lemma C_ground : C P ground = 0 := by
  rw [C, Sheet.C, ground_inp, ← scale_zero, Inp.C_scale, zero_smul]

lemma one_ground (h : Based g) (i) : FaceV {i} (g-ground) (coeffV g {i}) := by
  have a : coeffV (ground (n := n)) {i} = 0 := by funext; simp [coeffV, ground]
  simpa only [a, sub_zero] using (FaceV.agree (x := g) (y := ground) (s := {i})
    fun t d => by
      have := card_lt_card d
      have : t = ∅ := by simpa using this
      subst t; exact Eq.trans h (Eq.symm ground_based))

variable {P}

lemma one_F (hp : P.Ok) (h : Based g) (i) : FaceV {i} (F P g) 0 := by
  have q := diff_F P (singleton_nonempty i) h ground_based (one_ground h i)
  rwa [sym_one hp, zero_smul, neg_zero, F_ground, sub_zero] at q

lemma one_C (h : Based g) (i) (e : Lorenz (P.leaf i) (coeffV g {i})) :
    FaceV {i} (C P g) 0 := by
  have q := diff_C P (singleton_nonempty i) h ground_based (one_ground h i)
  rwa [freq_one, lc_mul, (lorenz_iff ..).mp e, smul_zero, C_ground, sub_zero] at q

/-! ## Einstein tensor and divergence at a face -/

variable (P)

lemma ein_eq (h : Based g) :
    E P g = (wave g).unacc (F P g) - (wave g).B (D P) (C P g) := by
  rw [F, C, h.good.unacc_F, show (wave g).lam = 0 by rfl, show (wave g).f = 0 by rfl,
    zero_smul, add_zero, sub_zero, add_sub_cancel_right, E]

lemma face_d {α : Type} {x : α → Cloud n} {a} (e : FaceV s x a) (i) :
    (face still s).vec (1 + 0) (d4 (D P) x i) (still.sh (freq P s) a i) := by
  rw [add_zero, face_vec]
  exact (tri P).diff4 i e

lemma face_B (h : Based g) {x : Vecs n} {a} (e : FaceV s x a) :
    FaceV s ((wave g).B (D P) x) (-rev (Raw.symMul (freq P s) a)) := by
  rw [← slot_B]
  have k := h.fields s
  intro i
  have z := Raw.B.fee _ 0 1 k.metric k.u k.aux (face_vec.mpr e) (face_d P e) i
  rw [add_zero, face_one] at z
  exact z

def ric (s) (f : T) (c : V) := (half : ℂ) • f + Raw.symMul (freq P s) c

variable {P}

lemma face_E (h : Based g) {f c} (hf : FaceV s (F P g) f) (hc : FaceV s (C P g) c) :
    FaceV s (E P g) (rev (ric P s f c)) := by
  have a := face_vec.mp ((h.fields s).unacc (face_vec.mpr hf))
  have b := a.sub (face_B P h hc)
  rw [ein_eq P h, ric, map_add, ← sub_neg_eq_add, ← slot_unacc]
  with_reducible_and_instances exact b

variable (P)

lemma gamma (h : Based g) (s : Subs n) (i) :
    (face still s).vec 0
      (((wave g).inp (D P)).Gamma (wave g).u i) (Raw.gamma flat.u 0 i) := by
  have e : Raw.physD g (d4 (D P) g) 0 = d4 (D P) g := by funext; simp [Raw.physD]
  change (face still s).vec 0 (Raw.gamma _ (Raw.physD g (d4 (D P) g) 0) i) _
  rw [e]
  have b (j) : (face still s).vec 0 (d4 (D P) g j) ((0 : Four T) j) :=
    fun _ => face_zero.mpr ((tri P).base _ _)
  intro k
  have z := Raw.gamma.fee _ 0 0 (h.fields s).u b i k
  rwa [add_zero] at z

lemma face_div (h : Based g) {x : Metrics n} {a} (e : FaceV s x (rev a)) :
    FaceV s ((wave g).div (D P) x) (lc (freq P s) a) := by
  rw [← slot_div]
  intro i
  have z := Raw.div.fee _ 0 1 0 (h.fields s).u (gamma P h s) (face_vec.mpr e) (face_d P e) i
  rw [add_zero, zero_add, face_one] at z
  exact z

variable {P}

lemma half_ne : (half : ℂ) ≠ 0 := by rw [half_complex]; norm_num

lemma constraint (h : Based g) {f c} (hf : FaceV s (F P g) f) (hc : FaceV s (C P g) c) :
    lc (freq P s) f + sym P s • c = 0 := by
  have a := (face_div P h (face_E h hf hc)).coeff
  rw [E, h.good.div_ein (scaled P g)] at a
  have b : lc (freq P s) (ric P s f c) = 0 := a.symm
  rw [ric, map_add, map_smul, lc_symMul, ← sym_freq, ← smul_smul, ← smul_add] at b
  exact (smul_eq_zero.mp b).resolve_left half_ne

/-! ## Polynomial residual for iteration -/

variable (P)

abbrev R (g : Metrics n) := residual (weights P) g
def red (g : Metrics n) := (inp (weights P) g).reduced (wave g).u

lemma F_red (g) : F P g = (wave g).r • red P g := by
  rw [F, Sheet.F, inp_wave, Inp.F, red]

lemma red_F (h : Based g) : red P g = unpack (wave g).u 0 0 • F P g := by
  rw [F_red, smul_smul, h.good.mul, one_smul]

lemma R_red (h : Based g) : R P g = Raw.det g ^ 2 • red P g := by
  rw [R, residual, red, Inp.num_eq_reduced (u := (wave g).u)]
  · rw [show (inp (weights P) g).g = g by rfl]
  · exact h.inv

lemma Based.det (h : Based g) : Nil.base (Raw.det g) = -1 := by
  have a : (face still (∅ : Subs n)).vec 0 g eta := (h.fields ∅).metric
  rw [face_zero.mp (Raw.det.fee _ a), det_eta]

lemma Based.u (h : Based g) : Nil.base (unpack (wave g).u 0 0) = -1 := by
  rw [face_zero.mp (unpack.fee _ 0 (h.fields ∅).u 0 0), u_flat, unpack_eta]; simp

lemma Based.r (h : Based g) : Nil.base (wave g).r = -1 :=
  (face_zero.mp (h.fields ∅).r).trans r_flat

variable {P}

lemma face_neg {z : Cloud n} (hz : Nil.base z = -1) {a} (e : FaceV s g a) :
    FaceV s (z • g) (-a) := by
  rw [← neg_one_smul ℂ a, ← hz]
  exact fun i => (e i).mul_left z

lemma face_R (h : Based g) {f} (e : FaceV s (F P g) f) :
    FaceV s (R P g) (-f) := by
  rw [R_red P h, red_F P h, smul_smul]
  have a : Nil.base (Raw.det g ^ 2 * unpack (wave g).u 0 0) = -1 := by
    rw [map_mul, map_pow, h.det, h.u, neg_one_sq, one_mul]
  exact face_neg a e

lemma face_red (h : Based g) {x} (e : FaceV s (red P g) x) :
    FaceV s (F P g) (-x) := by
  rw [F_red]; exact face_neg h.r e

/-! ## Clearing the proper coefficients -/

lemma top_card : (univ : Subs n).card = n := by simp

lemma middle_nonempty (hs : Middle s) : s.Nonempty :=
  card_pos.mp (lt_of_lt_of_le (by decide) hs.1)

lemma two_lt (h : P.Ok) : 2 < n := by have := h.arity; omega

lemma top_nonempty (h : P.Ok) : (univ : Subs n).Nonempty :=
  card_pos.mp (by rw [top_card]; have := two_lt h; omega)

lemma single_proper (h : P.Ok) (i : Fin n) : {i} ⊂ univ := by
  rw [proper, card_singleton]; have := two_lt h; omega

lemma empty_F (hp : P.Ok) (h : Based g) : coeffV (F P g) ∅ = 0 := by
  obtain ⟨i, -⟩ := top_nonempty hp
  exact (one_F hp h i).lower ∅ (empty_ssubset.mpr (singleton_nonempty i))

def step (P : Collision n) := improve (weights P) (invSym P)
def run (P : Collision n) (v : Inputs n) (k : ℕ) := (step P)^[k] (seed v)

variable (P)

lemma coeff_sub {α : Type} (x y : α → Cloud n) (s) :
    coeffV (x-y) s = coeffV x s - coeffV y s := rfl

lemma step_coeff (g s) :
    coeffV (step P g) s = coeffV g s -
      if Middle s then (sym P s)⁻¹ • coeffV (R P g) s else 0 := by
  funext i
  simp only [step, improve, coeffV, invSym, Pi.sub_apply, Nil.coeff_sub,
    Fintype.card_fin, Middle]
  split <;> rfl

lemma run_succ (v k) : run P v (k+1) = step P (run P v k) :=
  Function.iterate_succ_apply' ..

lemma run_edge (v k) (hs : ¬ Middle s) :
    coeffV (run P v k) s = coeffV (seed v) s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [run_succ, step_coeff, ite_eq_right hs, sub_zero, ih]

lemma run_based (v k) : Based (run P v k) := by
  rw [Based, run_edge P v k (by simp [Middle])]
  funext i; simp [seed, coeffV]

lemma run_one (v k i) : coeffV (run P v k) {i} = v i := by
  rw [run_edge P v k (by simp [Middle])]
  funext j; simp [seed, coeffV]

variable {P}

lemma run_top (h : P.Ok) (v k) : coeffV (run P v k) univ = 0 := by
  have he := (top_nonempty h).ne_empty
  have hs (i : Fin n) : univ ≠ {i} := ne_of_gt (single_proper h i)
  rw [run_edge P v k (by simp [Middle])]
  funext j; simp [seed, coeffV, he, hs]

lemma step_clear (hp : P.Ok) (h : Based g) (h' : Based (step P g)) (hs : Middle s)
    {f} (e : FaceV s (F P g) f) :
    coeffV (F P (step P g)) s = 0 := by
  have a := face_R h e
  have b : FaceV s (step P g - g) ((sym P s)⁻¹ • f) := by
    apply FaceV.mk
    · rw [coeff_sub, step_coeff, ite_eq_left hs, a.coeff, smul_neg, sub_neg_eq_add, add_sub_cancel_left]
    intro t d
    rw [coeff_sub, step_coeff, a.lower t d, smul_zero, ite_self, sub_zero, sub_self]
  have q := (diff_F P (middle_nonempty hs) h' h b).coeff
  rw [coeff_sub, e.coeff, smul_smul, mul_inv_cancel₀ (sym_ne hp hs), one_smul] at q
  rw [sub_eq_iff_eq_add.mp q, neg_add_cancel]

lemma clear (h : P.Ok) (v k) (hs : s ⊂ univ) (hk : s.card ≤ k) :
    coeffV (F P (run P v k)) s = 0 := by
  induction k generalizing s with
  | zero =>
    have : s = ∅ := by simpa using hk
    subst s; exact empty_F h (run_based ..)
  | succ k ih =>
    rcases proper_cases hs with rfl | ⟨i, rfl⟩ | m
    · exact empty_F h (run_based ..)
    · exact (one_F h (run_based ..) i).coeff
    have b := run_based P v (k+1)
    rw [run_succ] at b ⊢
    have low (t) (d : t ⊂ s) := ih (lt_trans d hs) (by have := card_lt_card d; omega)
    exact step_clear h (run_based ..) b m (FaceV.mk rfl low)

variable (P)
def finalMetric (v : Inputs n) := solve (weights P) (invSym P) v

lemma final_eq (v) : finalMetric P v = run P v (Fintype.card (Fin n)) := rfl
lemma fill_eq (v) : fill P v = coeffV (finalMetric P v) := rfl
lemma fire_eq (v) : fire P v = coeffV (R P (finalMetric P v)) univ := by
  funext i
  rw [fire, output, coeffV, R, finalMetric]

lemma final_based (v) : Based (finalMetric P v) := by rw [final_eq]; exact run_based ..
lemma final_one (v i) : coeffV (finalMetric P v) {i} = v i := by rw [final_eq, run_one]

variable {P}

lemma final_F (h : P.Ok) (v) : FaceV univ (F P (finalMetric P v)) (-fire P v) := by
  have low (s) (d : s ⊂ univ) : coeffV (F P (finalMetric P v)) s = 0 := by
    rw [final_eq]; exact clear h _ _ d (card_le_univ _)
  have e := FaceV.mk rfl low
  rw [fire_eq, (face_R (final_based ..) e).coeff, neg_neg]
  exact e

lemma residual_top (h : P.Ok) (v) : FaceV univ (R P (finalMetric P v)) (fire P v) := by
  have a := face_R (final_based ..) (final_F h v)
  rwa [neg_neg] at a

lemma pull_top {A : Mat 4} (hd : A.det ≠ 0) (r : ℂ) (b : Based g)
    {x} (e : FaceV univ (R P g) x) (s) (j) :
    (residual (fun i => r • pullVec A (weights P i)) (pullAll A g) j).coeff s =
      if s = univ then ((A.det : ℂ)^4 * r^2) * pullSymℂ A x j else 0 := by
  have a : (residual (fun i => r • pullVec A (weights P i)) (pullAll A g) j).coeff s =
      ((A.det : ℂ)^4 * r^2) * pullSymℂ A (coeffV (R P g) s) j := by
    rw [coeff_cov hd r _ b.inv]
    unfold coeffV R; rfl
  rw [a]
  split
  · subst s; rw [e.coeff]
  · rename_i d
    have := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ s, d⟩
    rw [e.lower s this, map_zero, Pi.zero_apply, mul_zero]

/-! ## Uniqueness of the full residual -/

lemma unique (hp : P.Ok) (h : Based g) (h' : Based g')
    (e : ∀ i, coeffV g {i} = coeffV g' {i})
    {f f'} (a : FaceV univ (F P g) f) (a' : FaceV univ (F P g') f') : f = f' := by
  have low (s) (hs : s ⊂ univ) : coeffV g s = coeffV g' s := by
    induction s using Finset.strongInduction with | _ s ih =>
    rcases proper_cases hs with rfl | ⟨i, rfl⟩ | m
    · exact Eq.trans h (Eq.symm h')
    · exact e i
    have d := (diff_F P (middle_nonempty m) h h'
      (FaceV.agree fun t d => ih t d (lt_trans d hs))).coeff.symm
    rw [coeff_sub, a.lower s hs, a'.lower s hs, sub_zero, neg_eq_zero] at d
    exact sub_eq_zero.mp ((smul_eq_zero.mp d).resolve_left (sym_ne hp m))
  have d := (diff_F P (top_nonempty hp) h h' (FaceV.agree low)).coeff
  rw [sym_full hp, zero_smul, neg_zero, coeff_sub, a.coeff, a'.coeff] at d
  exact sub_eq_zero.mp d

lemma of_sparse {x : T} (eqn : ∀ (s) (j), (g j).coeff s =
    if s = univ then x j else 0) : FaceV univ g x := by
  exact fun j => ⟨by rw [eqn, ite_eq_left rfl], fun t d => by rw [eqn, ite_eq_right (ne_of_lt d)]⟩

/-! ## Constraint propagation -/

lemma lower_face {α : Type} {x : α → Cloud n} {a} (h : FaceV univ x a)
    (d : s ⊂ univ) : FaceV s x 0 :=
  fun i => (h i).below d

def datum (g : Metrics n) : Inputs n := fun i => coeffV g {i}

lemma datum_final (v) : datum (finalMetric P v) = v := funext (final_one P v)

lemma propagate (hp : P.Ok) (h : Based g) (hd : Physical P (datum g))
    {f} (a : FaceV univ (F P g) f) :
    FaceV univ (C P g) (coeffV (C P g) univ) := by
  have one (i) := one_C (P := P) h i (hd i)
  apply FaceV.mk rfl
  intro s hs
  induction s using Finset.strongInduction with | _ s ih =>
  rcases proper_cases hs with rfl | ⟨i, rfl⟩ | m
  · obtain ⟨i, -⟩ := top_nonempty hp
    exact (one i).lower ∅ (empty_ssubset.mpr (singleton_nonempty i))
  · exact (one i).coeff
  have q := constraint h (lower_face a hs)
    (FaceV.mk rfl fun t d => ih t d (lt_trans d hs))
  rw [map_zero, zero_add] at q
  exact (smul_eq_zero.mp q).resolve_left (sym_ne hp m)

/-! ## A square-zero gauge change

On a nonempty set `s`, a generator `v` supported there induces an
exact change of metric by `J v`. This corrects the face by the
gauge symbol and only affects supersets. If the Einstein tensor is
concentrated at top it stays unchanged, including its top coefficient:
its Lie derivative is zero.
-/

def Small (s : Subs n) (x : Cloud n) := ∀ t, ¬ s ⊆ t → x.coeff t = 0

lemma Small.zero : Small s 0 := fun _ _ => rfl

lemma Small.D (P : Collision n) (i) {x} (h : Small s x) : Small s (D P i x) :=
  fun t d => by rw [D_coeff, h t d, mul_zero]

lemma Small.sq (hs : s.Nonempty) {x y} (h : Small s x) (k : Small s y) : x * y = 0 := by
  obtain ⟨i, hi⟩ := hs
  ext t
  rw [Nil.coeff_mul, Nil.coeff_zero]
  apply sum_eq_zero
  intro u _
  by_cases a : s ⊆ u
  · rw [k _ (fun b => (mem_sdiff.mp (b hi)).2 (a hi)), mul_zero]
  rw [h _ a, zero_mul]

variable (P)

def square (hs : s.Nonempty) : (D P).Square where
  proj := .id _
  small := Small s
  zero := Small.zero
  add h k t d := by rw [Nil.coeff_add, h t d, k t d, add_zero]
  mul x _ k t d := by
    rw [Nil.coeff_mul]
    exact sum_eq_zero fun u _ => by rw [k _ (fun b => d (b.trans sdiff_subset)), mul_zero]
  diff := Small.D P
  sq := Small.sq hs
  congr h i := congrArg (D P i) h

lemma Lie_zero (hs : s.Nonempty) (v : Vecs n) (hv : ∀ i, Small s (v i))
    (x : Metrics n) (hx : ∀ i, Small s (x i)) :
    lieTen (D P) v x = 0 := by
  have a (i j) : v i * d4 (D P) x i j = 0 := Small.sq hs (hv i) ((hx j).D P i)
  have b (j i k) : x j * d4 (D P) v i k = 0 := Small.sq hs (hx j) ((hv k).D P i)
  ein_tensor [lieTen, Raw.J, Raw.mv, Raw.physD] with [a, b]

def gen (s : Subs n) (y : V) : Vecs n := fun i => Nil.single s (y i)

lemma gen_small (s : Subs n) (y) (i) : Small s (gen s y i) :=
  fun t d => by
    have ht : t ≠ s := by rintro rfl; exact d (Subset.refl t)
    rw [gen, Nil.coeff_single, ite_eq_right ht]

lemma J_small (h : Based g) {v : Vecs n} (hv : ∀ i, Small s (v i)) (i) :
    Small s (J P g v i) := by
  intro t d
  have e : FaceV t v 0 := fun j =>
    ⟨hv j t d, fun u b => hv j u fun a => d (a.trans b.1)⟩
  have b := face_J P h e
  rw [map_zero] at b
  exact (b i).coeff

def move (g : Metrics n) (s) (y) := g + J P g (gen s y)

lemma coeff_add (x y : Metrics n) (t) :
    coeffV (x+y) t = coeffV x t + coeffV y t := rfl

lemma move_else (h : Based g) {t} (d : ¬ s ⊆ t) (y) :
    coeffV (move P g s y) t = coeffV g t := by
  rw [move, coeff_add]
  have a : coeffV (J P g (gen s y)) t = 0 := funext fun i =>
    J_small P h (gen_small s y) i t d
  rw [a, add_zero]

lemma move_self (h : Based g) (s y) :
    coeffV (move P g s y) s = coeffV g s + jop (freq P s) y := by
  have e : FaceV s (gen s y) y := fun _ => Face.single ..
  rw [move, coeff_add, (face_J P h e).coeff]

lemma move_based (h : Based g) (hs : s.Nonempty) (y) : Based (move P g s y) := by
  rw [Based, move_else P h (empty_ssubset.mpr hs).2]; exact h

lemma ein_change (hs : s.Nonempty) (h : Based g) (h' : Based g')
    (d : ∀ i, Small s ((g'-g) i)) :
    E P g' - E P g = (wave g).linEin (D P) (Sheet.wave (g'-g)) := by
  have a (i) : Small s ((wave g' - wave g) i) := by
    rw [wave_sub]; cases i with
    | g i => exact d i
    | _ => exact Small.zero
  have q := (square P hs).ein h'.good h.good a
  have r (x : Metrics n) : vecMap (square P hs).proj x = x := rfl
  rw [r, r, wave_sub] at q
  unfold E
  with_reducible_and_instances exact q

variable {P}

lemma move_E (h : Based g) (hs : s.Nonempty) (y) {x} (e : FaceV univ (E P g) x) :
    E P (move P g s y) = E P g := by
  have diff : move P g s y - g = J P g (gen s y) := add_sub_cancel_left ..
  have d (i) : Small s ((move P g s y - g) i) := by
    rw [diff]; exact J_small P h (gen_small s y) i
  apply sub_eq_zero.mp
  rw [ein_change P hs h (move_based P h hs y) d, diff, J, h.good.linEin_J (scaled P g), ← E]
  apply Lie_zero P hs _ (gen_small s y)
  intro i t a
  exact (e i).lower t ⟨subset_univ t, fun b => a ((subset_univ s).trans b)⟩

/-! ## Gauge independence

Match all proper coefficients of a target by these moves. At a first
mismatch, either we're on a singleton, where we know from the readings
that the mismatch is pure gauge; or we're off-shell and this follows
from the Einstein equation. At top, `F` agrees by resonance. The reading
can be taken either on `F` or (up to fixed scalar) on reversed Einstein;
the latter is unchanged by all moves.
-/

lemma align_all {X : Type} (I : X → Prop) (good : X → Subs n → Prop)
    (start : ∃ x, I x)
    (fix : ∀ x, I x → ∀ s, s ⊂ univ → (∀ t, t ⊂ s → good x t) →
      ∃ y, I y ∧ good y s ∧ ∀ t, ¬ s ⊆ t → good x t → good y t) :
    ∃ x, I x ∧ ∀ s, s ⊂ univ → good x s := by
  let score (x) : Set (Subs n) := {s | ∀ t, t ⊆ s → good x t}
  obtain ⟨_, ⟨x, hx, rfl⟩, m⟩ :=
    (Set.toFinite (score '' {x | I x})).exists_maximal (Set.Nonempty.image score start)
  refine ⟨x, hx, fun s d => ?_⟩
  induction s using Finset.strongInduction with | _ s ih =>
  have low (t) (ht : t ⊂ s) := ih t ht (lt_trans ht d)
  obtain ⟨y, hy, hys, k⟩ := fix x hx s d low
  have ys : s ∈ score y := by
    intro t ht
    rcases lt_or_eq_of_le ht with e | rfl
    · exact k t e.2 (low t e)
    · exact hys
  by_contra bad
  have inc : score x ⊆ score y :=
    fun _ a t b => k t (fun c => bad (a s (c.trans b))) (a t b)
  have xs : s ∈ score x := m ⟨y, hy, rfl⟩ inc ys
  exact bad (xs s (Subset.refl _))

structure Solution (P : Collision n) (g : Metrics n) (f : T) (c : V) : Prop where
  based : Based g
  fTop : FaceV univ (F P g) f
  cTop : FaceV univ (C P g) c

lemma match_face (hs : s.Nonempty) (h : Based g) (h' : Based g')
    {x} (d : FaceV s (g-g') x) {f c}
    (hf : FaceV s (F P g') f) (hc : FaceV s (C P g') c) :
    FaceV s (E P g) (rev (ric P s (-(sym P s • x) + f) (lc (freq P s) x + c))) := by
  have a := (diff_F P hs h h' d).add hf
  have b := (diff_C P hs h h' d).add hc
  rw [sub_add_cancel] at a b
  exact face_E h a b

structure Source (P : Collision n) (g' : Metrics n) (z : T) (g : Metrics n) : Prop where
  based : Based g
  top : FaceV univ (E P g) z
  one (i) : ∃ y, coeffV g {i} - coeffV g' {i} = jop (freq P {i}) y

lemma from_ric (hp : P.Ok) (hs : Middle s) {x c}
    (h : rev (ric P s (-(sym P s • x)) c) = 0) :
    ∃ y, x = jop (freq P s) y := by
  obtain ⟨y, hy⟩ := gauge_symMul (freq P s) c
  have a := congrArg rev h
  rw [rev_rev, map_zero, ric, hy, smul_neg, smul_smul, neg_add_eq_zero] at a
  refine ⟨(half * sym P s)⁻¹ • y, ?_⟩
  rw [map_smul, ← a, smul_smul, inv_mul_cancel₀ (mul_ne_zero half_ne (sym_ne hp hs)), one_smul]

variable {z f : T} {c : V}

lemma mismatch (hp : P.Ok) (h : Source P g' z g) (t : Solution P g' f c)
    (hs : s ⊂ univ) (ne : s.Nonempty)
    (low : ∀ u, u ⊂ s → coeffV g u = coeffV g' u) :
    ∃ y, coeffV g s - coeffV g' s = jop (freq P s) y := by
  rcases proper_cases hs with rfl | ⟨i, rfl⟩ | m
  · exact (ne.ne_empty rfl).elim
  · exact h.one i
  have a := match_face ne h.based t.based (FaceV.agree low)
    (lower_face t.fTop hs) (lower_face t.cTop hs)
  have b := a.coeff.symm
  rw [h.top.lower s hs, add_zero] at b
  exact from_ric hp m b

lemma align (hp : P.Ok) (h : Source P g' z g) (t : Solution P g' f c) :
    ∃ w, Source P g' z w ∧ ∀ s, s ⊂ univ → coeffV w s = coeffV g' s := by
  refine align_all (Source P g' z) (fun x s => coeffV x s = coeffV g' s) ⟨g, h⟩ ?_
  intro x a s hs low
  rcases s.eq_empty_or_nonempty with rfl | ne
  · exact ⟨x, a, Eq.trans a.based (Eq.symm t.based), fun _ _ e => e⟩
  obtain ⟨y, hy⟩ := mismatch hp a t hs ne low
  have fixed : coeffV (move P x s (-y)) s = coeffV g' s := by
    rw [move_self P a.based, map_neg, ← hy]; abel
  refine ⟨move P x s (-y), ⟨move_based P a.based ne _, ?_, ?_⟩, fixed,
    fun _ d e => (move_else P a.based d _).trans e⟩
  · rw [move_E a.based ne _ a.top]; exact a.top
  intro i
  by_cases d : s ⊆ {i}
  · have : s = {i} := eq_of_subset_of_card_le d (by rw [card_singleton]; exact ne.card_pos)
    subst s
    exact ⟨0, by rw [fixed, sub_self, map_zero]⟩
  rw [move_else P a.based d]; exact a.one i

lemma listen_ric (hp : P.Ok) (f c) :
    listen P.out (ric P univ f c) = (half : ℂ) • listen P.out f := by
  rw [ric, freq_full hp, map_add, map_smul, listen_symMul hp.out, add_zero]

lemma invariant (hp : P.Ok) (h : Source P g' z g) (t : Solution P g' f c) :
    listen P.out (rev z) = (half : ℂ) • listen P.out f := by
  obtain ⟨w, a, low⟩ := align hp h t
  have e := (match_face (top_nonempty hp) a.based t.based (FaceV.agree low) t.fTop t.cTop).coeff
  rw [a.top.coeff, sym_full hp, zero_smul, neg_zero, zero_add] at e
  rw [e, rev_rev, listen_ric hp]

lemma solution (hp : P.Ok) {v} (hv : Physical P v) :
    ∃ c, Solution P (finalMetric P v) (-fire P v) c :=
  ⟨_, final_based .., final_F hp v,
    propagate hp (final_based ..) (by rwa [datum_final]) (final_F hp v)⟩

lemma independent (hp : P.Ok) {v w} (hv : Physical P v) (hw : Physical P w)
    (he : ∀ i, listen (P.leaf i) (v i) = listen (P.leaf i) (w i)) :
    listen P.out (fire P v) = listen P.out (fire P w) := by
  obtain ⟨c, a⟩ := solution hp hv
  obtain ⟨c', b⟩ := solution hp hw
  have h : Source P (finalMetric P w) (rev (ric P univ (-fire P v) c)) (finalMetric P v) := by
    refine ⟨a.based, face_E a.based a.fTop a.cTop, ?_⟩
    intro i
    rw [final_one, final_one, freq_one]
    apply gauge_of_listen (hp.leaf i)
    · rw [lorenz_iff, map_sub, (lorenz_iff ..).mp (hv i), (lorenz_iff ..).mp (hw i), sub_zero]
    · rw [map_sub, he, sub_self]
    · exact mul_ne_zero Complex.I_ne_zero (sign_ne i)
  have q := invariant hp h b
  rw [rev_rev, listen_ric hp, map_neg, map_neg] at q
  exact neg_injective (smul_right_injective _ half_ne q)

/-! ## Expanding in the helicity basis -/

lemma expand {L : Label} (h : L.Ok) (i : Fin n) (x : Amp) :
    let y := ∑ j, x (signed i j) • pol L (signed i j)
    Lorenz L y ∧ listen L y = x := by
  simp only [lorenz_iff, map_sum, map_smul]
  constructor
  · exact sum_eq_zero fun j _ => by rw [(lorenz_iff ..).mp (pol_lorenz h _), smul_zero]
  funext a
  simp only [Finset.sum_apply, Pi.smul_apply, listen_pol h, signed_eq i a, smul_eq_mul]
  simp [signed_signed]

end Proof

-- end internal

/-! ## API -/

public section

open Proof -- internal

section

variable {P : Collision n} (h : P.Ok) (v : Fin n → Ten ℂ)
include h

-- Uniform collision hypothesis in this API.

set_option linter.unusedSectionVars false in
theorem fill_empty : fill P v ∅ = eta := /-impl-/ by
  rw [fill_eq]; exact final_based ..

set_option linter.unusedSectionVars false in
theorem fill_singleton (i : Fin n) : fill P v {i} = v i := /-impl-/ by
  rw [fill_eq, final_one]

theorem fill_full : fill P v Finset.univ = 0 := /-impl-/ by
  rw [fill_eq, final_eq, run_top h]

set_option linter.unusedSectionVars false in
theorem multilinear :
    ∃ M : MultilinearMap ℂ (fun _ : Fin n => Ten ℂ) (Ten ℂ), fire P = M := /-impl-/
  Proof.multilinear P

theorem lorenz (hv : ∀ i, Lorenz (P.leaf i) (v i)) :
    Lorenz P.out (fire P v) := /-impl-/ by
  obtain ⟨_, a⟩ := solution h hv
  have q := constraint a.based a.fTop a.cTop
  rw [sym_full h, zero_smul, add_zero, freq_full h, map_neg, lc_mul, neg_eq_zero] at q
  rw [lorenz_iff]
  exact (smul_eq_zero.mp q).resolve_left Complex.I_ne_zero

/-- Output helicity in terms of the plane coefficients and the input
helicities, for arbitrary Lorenz representatives. The flip on the
negative leg reflects that `coeff` is indexed by the positive-sheet
input (if we put in a conjugated wave, we read conjugate amplitudes). -/
theorem readout (hv : ∀ i, Lorenz (P.leaf i) (v i)) (ho : Hel) :
    I / 2 * read (axes P.out) (fire P v) ho =
      ∑ hv : Fin n → Hel, P.coeff hv ho *
        ∏ i, read (axes (P.leaf i)) (v i)
          (if Far.sign i < 0 then (hv i).flip else hv i) := /-impl-/ by
  let x (i) := listen (P.leaf i) (v i)
  change I / 2 * listen P.out (fire P v) ho = ∑ j, P.coeff j ho * ∏ i, x i (signed i (j i))
  let w (i : Fin n) (j : Hel) := x i (signed i j) • pol (P.leaf i) (signed i j)
  have hw : Physical P (fun i => ∑ j, w i j) := fun i => (expand (h.leaf i) i (x i)).1
  rw [independent h hv hw (fun i => (expand (h.leaf i) i (x i)).2.symm)]
  obtain ⟨M, hM⟩ := multilinear h
  rw [hM, M.map_sum, map_sum, Finset.sum_apply, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [coeff_formula, input_eq, hM, w]
  rw [M.map_smul_univ, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- Residual in a linearly transformed frame. -/
theorem pull_residual {A : Mat 4} (hd : A.det ≠ 0) (r : ℂ)
    (s : Finset (Fin n)) (j : IdS) :
    (residual (fun i => r • pullVec A (weights P i))
        (pullAll A (solve (weights P) (invSym P) v)) j).coeff s =
      if s = Finset.univ then
        ((A.det : ℂ)^4 * r^2) * pullSymℂ A (fire P v) j
      else 0 := /-impl-/ by
  rw [← finalMetric]
  exact pull_top hd r (final_based ..) (residual_top h v) s j

end

/-- Compute the full residual using *any* metric that has the right
base and singleton values, and zero reduced residual at proper subsets. -/
theorem fire_eq_of_reduced {P : Collision n} (hp : P.Ok)
    (g u : Ten (Nil (Fin n) ℂ)) (v : Fin n → Ten ℂ) (y : Ten ℂ)
    (b : ∀ j, (g j).coeff ∅ = eta j)
    (o : ∀ i j, (g j).coeff {i} = v i j)
    (hu : Raw.IsInv g u)
    (e : ∀ s j, ((inp (weights P) g).reduced u j).coeff s = if s = univ then y j else 0) :
    fire P v = y := /-impl-/ by
  have h : Based g := funext b
  have eq := hu.unique h.inv
  subst u
  have a : Nil.FaceV univ (red P g) y := by rw [red]; exact of_sparse e
  exact neg_injective <| unique hp (final_based ..) h
    (fun i => (final_one P v i).trans (funext (o i)).symm)
    (final_F hp v) (face_red h a)

variable {K : Scale} {P : ℋ (Collision n)} {v : ℋ (Fin n → Ten ℂ)}

theorem fill_bd (hp : Collision.Reg K P) (hv : K.Bd 0 v) :
    K.Bd 0 (fill P v) := /-impl-/
  Proof.bd_fill hp hv

theorem fire_bd (hp : Collision.Reg K P) (hv : K.Bd 0 v) :
    K.Bd 0 (fire P v) := /-impl-/
  Proof.bd_fire hp hv

theorem fire_sub_bd {d : ℝ} {w : ℋ (Fin n → Ten ℂ)}
    (h : Collision.Reg K P) (hv : K.Bd 0 v) (hw : K.Bd 0 w) (he : K.Bd d (v-w)) :
    K.Bd d (fire P v - fire P w) := /-impl-/
  Proof.bd_fire_sub h hv hw he

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Plane
