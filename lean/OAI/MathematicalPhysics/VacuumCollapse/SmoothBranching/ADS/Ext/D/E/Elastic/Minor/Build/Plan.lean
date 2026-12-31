module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor.Build.Reference

/-!
# Manufacture seed templates by moment interpolation

Use the Hum powers of a reference voice (joint moment
right inverse) to rig a simultaneous chirp. We get
polynomial dependence on germ variables, as needed
to build a monic test polynomial.

We also use the single-channel moment right inverse
to make a shear with prescribed payment.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor.Build

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Place Place.Voltage ZoomCalc MvPolynomial
open scoped Matrix

variable {d : Dim} {k : Kind} {v : d.Voice k ℝ}

/-- Static moment right-inverses. -/
structure Rigs (v : d.Voice k ℝ) where
  one : d.Channel → Matrix (d.Leg k) (d.Row k) ℝ
  full (j) : v.m j * one j = 1
  all : Matrix (d.Leg k) (d.Beat k) ℝ
  joint : v.chords * all = 1

lemma rigs_exist (h : v.Hum) : Nonempty (Rigs v) := by
  choose one good using h.full
  obtain ⟨all, joint⟩ := h.joint
  exact ⟨⟨one, good, all, joint⟩⟩

section
variable [Zoom]

lemma m_voice (j : d.Channel) : (voice v).m j = (v.m j).map K.real := by
  have h (x z : ℝ) (r) : K.real (Dim.pitch x z r) = Dim.pitch (K.real x) (K.real z) r := by
    fin_cases r <;> simp [Dim.pitch, map_ofNat]
  ext r i
  simp only [Dim.Voice.m, Dim.moment, Matrix.map_apply, Matrix.of_apply, voice]
  split
  · cases r <;> simp [apply_ite K.real, h]
  · rw [map_zero]

lemma momentum_voice (h : v.Hum) (j) :
    (voice v).m j *ᵥ (voice v).w j = 0 := by
  funext i
  rw [m_voice]
  refine (K.real.map_mulVec (v.m j) (v.w j) i).symm.trans ?_
  rw [h.momentum, Pi.zero_apply, map_zero, Pi.zero_apply]

lemma Rigs.full_voice (r : Rigs v) (j) :
    (voice v).m j * (r.one j).map K.real = 1 := by
  rw [m_voice, ← Matrix.map_mul, r.full]
  exact Matrix.map_one _ (map_zero _) (map_one _)

lemma Rigs.joint_voice (r : Rigs v) :
    (voice v).chords * r.all.map K.real = 1 := by
  have h : (voice v).chords = v.chords.map K.real := by
    ext
    simp [Dim.Voice.chords, voice, apply_ite K.real]
  rw [h, ← Matrix.map_mul, r.joint]
  exact Matrix.map_one _ (map_zero _) (map_one _)

end

/-! ## Shear -/

def initial : d.Row k → ℝ :=
  Sum.elim (fun a => if a.2 = 0 then 1 else 0) (fun _ => 0)

def shear (r : Rigs v) := r.one .head *ᵥ initial

variable (r : Rigs v)

lemma shear_bill [Zoom] (e : d.Edge k) (j : Fin 4) (ξ : K) :
    d.bill (fun i => Dim.pitch ((voice v).x i) ((voice v).z i) j *
      (ξ * K.real (shear r i))) e = if j = 0 then ξ else 0 := by
  have h : v.m .head *ᵥ shear r = initial := by
    rw [shear, Matrix.mulVec_mulVec, r.full, Matrix.one_mulVec]
  refine congrFun ((d.balanced_bill _).eq (d.balanced_const (if j = 0 then ξ else 0)) ?_) e
  intro a ha
  let y : d.Row k := Sum.inl (⟨a, ha⟩, j)
  rw [d.bill_eq]
  calc
    _ = ξ * K.real ((v.m .head *ᵥ shear r) y) := by
      rw [K.real.map_mulVec, ← m_voice]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Function.comp_apply, Dim.Voice.m, Dim.moment, Matrix.of_apply, Dim.Holds,
        ↓reduceIte, y, Sum.elim_inl]
      split <;> ring
    _ = _ := by
      rw [h]
      change ξ * K.real (if j = 0 then 1 else 0) = _
      split <;> simp

/-! ## Rigging the joint chirp -/

abbrev Choir (d : Dim) (k : Kind) := d.Seat k × d.Channel
abbrev Stage (d : Dim) (k : Kind) (n : ℕ) := Choir d k × Fin (n+1)
abbrev top (d : Dim) := 10*d.freq

def embed {n : ℕ} (h : n ≤ Song.cap (top d)) (u : Stage d k n) : d.Beat k :=
  (u.1, ⟨u.2, lt_of_lt_of_le u.2.isLt (Nat.succ_le_succ h)⟩)

lemma embed_injective {n} (h : n ≤ Song.cap (top d)) :
    Function.Injective (embed (k := k) h) := by
  intro x y e
  refine Prod.ext (congrArg (fun p : d.Beat k => p.1) e) (Fin.ext ?_)
  exact congrArg (fun p : d.Beat k => p.2.val) e

def weight (v : d.Voice k ℝ) (a : Choir d k) (i : d.Leg k) :=
  if d.On a.1.val i then v.w a.2 i else 0

def rig {n : ℕ} (i : d.Leg k) (u : Stage d k n) :=
  if h : n ≤ Song.cap (top d) then r.all i (embed h u) else 0

variable (P : Glass.Pattern)
section
variable [Zoom] (g : Touch.GermVar → K)

def setup : Song.Setup (d.Leg k) (Choir d k) K where
  x := (voice v).x
  z := (voice v).z
  g j := Matrix.of (P.specialize g j)
  B := Matrix.of fun a i => K.real (weight v a i)
  q _ _ := 0
  rig _ := Matrix.of fun i u => K.real (rig r i u)
  free _ _ _ := 0

omit [Zoom] in
lemma total_map {R S σ : Type} [CommSemiring R] [CommSemiring S]
    (h : R →+* S) (p : MvPolynomial σ R) :
    (map h p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset h p)

omit [Zoom] in
lemma plane_map {R S : Type} [Ring R] [Ring S] (h : R →+* S) (i j) :
    h (Glass.plane i j) = Glass.plane i j := by
  fin_cases i <;> fin_cases j <;> simp [Glass.plane]

lemma rig_right (n : ℕ) (hn : n ≤ Song.cap (top d)) :
    (setup r P g).mat n * (setup r P g).rig n = 1 := by
  ext u y
  calc
    _ = ((voice v).chords * r.all.map K.real) (embed hn u) (embed hn y) := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro i _
      simp [Song.Setup.mat, setup, rig, hn, Dim.Voice.chords, embed, weight,
        apply_ite K.real, voice]
    _ = _ := by
      rw [r.joint_voice, Matrix.one_apply, Matrix.one_apply]
      simp only [(embed_injective hn).eq_iff]

lemma setup_good : (setup r P g).Good (top d) where
  flat := by
    ext i j : 1
    change P.specialize g 0 i j = _
    rw [Glass.Pattern.specialize, P.flat]
    exact plane_map ..
  deg_g _ i j := (total_map _ _).trans (P.degree _ i j)
  deg_q _ _ _ := by simp [setup]
  right hn _ := by rw [Matrix.mulVec_mulVec, rig_right r P g _ hn, Matrix.one_mulVec]

end

/-! ## Universal curve -/

def reads : Song.Knob (d.Leg k) (Choir d k) → Glass.Recipe
  | .x i => C (v.x i)
  | .z i => C (v.z i)
  | .g n i j t => if n ≤ top d then (P.term n i j).coeff t else 0
  | .B a i => C (weight v a i)
  | .rig n i u => if n ≤ Song.cap (top d) then C (rig r i u) else 0
  | .q .. => 0
  | .free .. => 0

lemma reads_eval [Zoom] (g : Touch.GermVar → K) :
    aeval g ∘ reads r P = (setup r P g).reads (top d) := by
  funext u
  cases u <;> simp [reads, Song.Setup.reads, setup, voice, Glass.Pattern.specialize,
    coeff_map, apply_ite (aeval g)] <;> rfl

variable [Chirp]

def plan : Plan d k where
  curve i n := map (aeval (reads r P)).toRingHom ((Chirp.score _ _).term i n)
  axial := shear r

/-! ## Actual reference seed -/

variable [Zoom] [Request] [Design] {w : dims.Voice k ℝ} (R : Rigs w)
  (g : Touch.GermVar → K) (ξ : K)

local notation "S" => seed w (plan R P) g ξ

lemma seed_solved : (setup R P g).Solved height (S).curve := by
  have h : (S).curve = (Chirp.score _ _).tune (setup R P g) (top dims) := by
    funext i n
    have he : (aeval g).comp (aeval (reads R P)) =
        aeval ((setup R P g).reads (top dims)) := by
      rw [comp_aeval, ← reads_eval]
      rfl
    change map _ (map _ ((Chirp.score _ _).term i n)) =
      map (aeval _).toRingHom _
    rw [map_map, ← he]
    rfl
  rw [h]
  exact (Chirp.sound _ _).solve (setup_good ..)

lemma seed_payment (j e) {n} (hn : 1 ≤ n) (he : n ≤ height) :
    dims.bill (fun i => (S).w j i • (S).curve i n) e = 0 := by
  refine congrFun ((dims.balanced_bill _).eq (dims.balanced_const 0) ?_) e
  intro a ha
  refine Eq.trans ?_ ((seed_solved P R g ξ).payment hn he (⟨a, ha⟩, j))
  rw [Dim.bill_eq]
  apply Finset.sum_congr rfl
  intro i _
  change (if _ then _ else _) = K.real (if dims.On a i then w.w j i else 0) • _
  split
  · rfl
  · rw [map_zero, zero_smul]

variable [Forecast]

lemma seed_witness (b : Book)
    (hw : w.Hum)
    (hi : 0 ≤ b.i 5)
    (hx : Price (-b.i 5) ξ)
    (hp : ∀ i n, n ≤ height → ∀ u,
      Price (-b.i 5) (aeval g (((plan R P).curve i n).coeff u))) :
    (S).Witness b (fun n => Matrix.of (P.specialize g n)) ξ := by
  have ok (x : ℝ) : Price (-b.i 5) (K.real x) :=
    (Price.real x).mono (neg_nonpos.mpr hi)
  refine
    { visible := ?_
      momentum := momentum_voice hw
      full := fun j => ⟨_, R.full_voice j, fun _ _ => ok _⟩
      joint := ⟨_, R.joint_voice, fun _ _ => ok _⟩
      degree := (seed_solved P R g ξ).degree
      null := (seed_solved P R g ξ).null
      payment := seed_payment P R g ξ
      axial := ?_
      across := ?_
      along := ?_
      price_x := fun _ => ok _
      price_z := fun _ => ok _
      price_w := fun _ _ => ok _
      price_curve := ?_
      price_A := fun i => (hx.mul (Price.real _)).mono (by rw [add_zero])
      price_X := fun _ => Price.zero }
  · intro i j h
    change K.real (w.w _ _) = 0
    rw [hw.visible i j h, map_zero]
  · intro e
    have h := shear_bill R e 0 ξ
    simp [Dim.pitch] at h
    exact h
  · intro e
    change dims.bill (fun _ => (0 : K)) e = 0
    simp [Dim.bill]
  · intro e
    have h := shear_bill R e 3 ξ
    rw [ite_eq_right (by decide)] at h
    rw [← neg_zero, ← h]
    simp only [Dim.bill, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [Strike.shearS]
    change _ - _ * 0 = _
    rw [mul_zero, sub_zero, neg_mul]
    rfl
  · intro i n _ he u
    change Price _ ((map _ _).coeff _)
    rw [coeff_map]
    exact hp i n he u

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor.Build
