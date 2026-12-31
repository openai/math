module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Diagonal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAccel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.DiagonalAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinSymbolRing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools

/-!
# Collinear coupling (V K2.1, K5)

Exact quadratic interaction of the fast coefficients in a wave pencil.
Two applications:

* At the second harmonic, `second_wave`, `circular_wave`.
* For the change of the variation mean under a beat (amplitude-only)
  increment one order earlier: `cross_wave`, `real_beat`.

Strategy: first freeze all non-oscillatory slots at the base, retaining
oscillatory slots supported at the two orders of interest. For these sparse
packets the wave coefficients can be computed by a single frozen-collinear
identity over the series ring itself (polarization conditions lift linearly).
Add the final coefficient via the wave diagonal law. Compare to the full
pencils via suitable polynomial relations.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Pencil

set_option autoImplicit false

open scoped ER.PolyRel.Tactic
open ER Rows

variable {R : Type*} [CommRing R] [Algebra ℚ R]
  {B : Pencil R} {u : Ten R} {r : R}

@[expose] public section

/-- Only amplitude slots may be present. -/
structure Osc (L : Pencil R) : Prop where
  p : L.p = 0
  G : L.G = 0
  G1 : L.G1 = 0
  G2 : L.G2 = 0
  settings : L.settings = 0
  drive : L.drive = 0
  q : L.q = 0
  q1 : L.q1 = 0

/-- Polarized oscillation at base. No condition on higher derivatives
of the amplitude. -/
def Aligned (B : Pencil R) (u : Ten R) (L : Pencil R) : Prop :=
  L.Osc ∧ ((Raw.quad u B.q = 0 ∧
      Raw.symC u B.q L.A = 0 ∧ Raw.symC u B.q L.dot = 0) ∨
    (L.A = 0 ∧ L.dot = 0))

/-- Coefficient pencil. -/
def atTone (P : Pencil (Rows R)) (i : Tone) : Pencil R := fun s => coef i (P s)

end

/-! ### Frozen-collinear identity over scalars -/

variable {A : Pencil R}

theorem flip (hu : Raw.IsInv B.G u) (h : B.Aligned u A) :
    Raw.quad A.A (Raw.mv (Raw.adj B.G) B.q) = 0 := by
  rcases h.2 with ⟨hn, ha, -⟩ | ⟨ha, -⟩
  · have he (z : R) :
        Raw.quad A.A (Raw.mv (z • u) B.q) =
          z^2 * Raw.quad A.A (Raw.mv u B.q) := by
      have hm : Raw.mv (z • u) B.q = z • Raw.mv u B.q := by
        funext i
        simp [Raw.mv, unpack, Finset.mul_sum, mul_assoc]
      rw [hm]
      simp only [Raw.quad, Raw.bil, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [Raw.adj_eq hu, he, ← Raw.quad_raiseBoth, Raw.quad_raise_null hn ha, mul_zero]
  · simp [ha, Raw.quad, Raw.bil, unpack]

theorem deWitt_zero (u h : Ten R) : Raw.deWitt u h 0 = 0 :=
  (Raw.deWitt_linear ..).map_zero

def extra (B : Pencil R) (u : Ten R) (A : Pencil R) : Ten R :=
  (half * Raw.deWitt u A.dot A.dot) • Raw.symMul B.q B.q

def added (B A : Pencil R) : Inp R :=
  let m := B.mixedJet A.dot A.dot1
  Inp.mk B.G (B.G1 + m.p) (B.G2 + m.q) B.settings

theorem reduced (hu : Raw.IsInv B.G u) (h : B.Aligned u A) :
    (B.added A).reduced u =
      B.slow.reduced u + (B.transport u A.dot A.dot1 + B.extra u A) := by
  rw [via_mixedJet]
  let m := B.mixedJet A.dot A.dot1
  let j := B.slow
  have hquad : Raw.quadratic u m.p =
      (-(half * half * Raw.deWitt u A.dot A.dot)) • Raw.symMul B.q B.q := by
    change Raw.quadratic u (fun s => B.q s • A.dot) = _
    rcases h.2 with ⟨hn, -, hd⟩ | ⟨-, hd⟩
    · exact Raw.quadratic_null hn hd
    · have hn : Raw.quad u 0 = 0 := by simp [Raw.quad, Raw.bil]
      simpa [hd, deWitt_zero] using Raw.quadratic_null hn (Raw.symC_linear u 0).map_zero
  refine (Raw.reduced_add_pq B.G1 B.G2 j.a j.da j.lam j.f hu m.p m.q).trans ?_
  rw [add_comm, hquad, smul_smul, mul_neg, ← mul_assoc, ← mul_assoc, two_mul,
    half_add_half, one_mul, neg_smul, sub_neg_eq_add]
  rfl

theorem wave_aligned (h : B.Standing u r) (hp : B.p = 0) (ha : B.Aligned u A) :
    (B+A).wave = Raw.det B.G ^ 3 • (B.transport u A.dot A.dot1 + B.extra u A) := by
  have h0 : (B+A).p = 0 := (congrArg₂ (· + ·) hp ha.1.p).trans (add_zero _)
  have hG : (B+A).G = B.G := add_eq_left.mpr ha.1.G
  have hG1 : (B+A).G1 = B.G1 := add_eq_left.mpr ha.1.G1
  have hG2 : (B+A).G2 = B.G2 := add_eq_left.mpr ha.1.G2
  have hsettings : (B+A).settings = B.settings := add_eq_left.mpr ha.1.settings
  have hq : (B+A).q = B.q := add_eq_left.mpr ha.1.q
  have hq1 : (B+A).q1 = B.q1 := add_eq_left.mpr ha.1.q1
  have hdrive : (B+A).drive = B.drive := add_eq_left.mpr ha.1.drive
  have hA : (B+A).A = A.A := add_eq_right.mpr h.A
  have hdot : (B+A).dot = A.dot := add_eq_right.mpr h.dot
  have hdot1 : (B+A).dot1 = A.dot1 := add_eq_right.mpr h.dot1
  have hg : (B+A).g = B.G := by simp [g, hG, h0]
  let m := B.mixedJet A.dot A.dot1
  have hj : (B+A).regular = B.added A := by
    simp only [regular, added, hg, hsettings]
    have h1 : (B+A).g1 = B.G1 + m.p :=
      funext fun s => by simp only [g1, hG1, h0, zero_smul, add_zero, hq, hdot]; rfl
    have h2 : (B+A).g2 = B.G2 + m.q :=
      funext fun s => funext fun t => by
        simp only [g2, hG2, h0, zero_smul, add_zero, hq1, hdot, hq, hdot1,
          Pi.add_apply, m, mixedJet, add_assoc]
        rfl
    rw [h1, h2]
  rw [wave, hG, hj, hdrive, hg, hA, hq]
  have hf := flip h.inv ha
  unfold Raw.quad at hf
  rw [hf, mul_zero, zero_smul, sub_zero]
  have hn : (B.added A).num = B.slow.num +
      Raw.det B.G ^ 2 • (B.transport u A.dot A.dot1 + B.extra u A) := by
    rw [Inp.num_eq_reduced (j := B.added A) h.inv, Inp.num_eq_reduced (j := B.slow) h.inv,
      reduced h.inv ha, smul_add]
    rfl
  have hb : B.slow.num = (B.added A).den • B.drive := by
    rw [Inp.num_eq_F (j := B.slow) h.inv h.norm, h.eq]; rfl
  rw [hn, hb, add_sub_cancel_left, smul_smul, pow_succ' _ 2]

/-! ### Sparse model: constant slow slots plus aligned fast modes -/

/-- Weighted relation for taking one coefficient in any linear expression. -/
def pick (i : Tone) : PolyRel Unit (Rows R) R := JustLinear.poly {
  base := fun f a => f () = C a
  linear := fun f a => coef i (f ()) = a
  zero := (map_zero C).symm
  zero_linear := coef_zero i
  rat := fun _ => rfl
  add := fun hf hg => (congrArg₂ _ hf hg).trans (map_add C ..).symm
  add_linear := fun hf hg => (coef_add ..).trans (congrArg₂ _ hf hg)
  mul := fun hf hg => (congrArg₂ _ hf hg).trans (map_mul C ..).symm
  mul_linear := by
    intro _ _ _ _ hf hg
    rw [Pi.mul_apply, hf, coef_C_mul, hg]
}

variable (B u) (X : Pencil (Rows R))

theorem symC_coef (i : Tone) (ξ : Four R) (h : Ten (Rows R)) (s) :
    coef i (Raw.symC (C ∘ u) (C ∘ ξ) h s) =
      Raw.symC u ξ (coef i ∘ h) s :=
  Raw.symC.polyrel (pick i) 0 0 1
    (fun _ => C ∘ u) u (fun _ => rfl)
    (fun _ => C ∘ ξ) ξ (fun _ => rfl)
    (fun _ => h) (coef i ∘ h) (fun _ => rfl) s

theorem Aligned_constraints (h : B.Aligned u A) :
    Raw.symC u B.q A.A = 0 ∧ Raw.symC u B.q A.dot = 0 := by
  rcases h.2 with h | h
  · exact h.2
  · rw [h.1, h.2, (Raw.symC_linear ..).map_zero]; exact ⟨rfl, rfl⟩

theorem aligned_lift (h : ∀ i, B.Aligned u (X.atTone i)) :
    (B.map C).Aligned (C ∘ u) X := by
  constructor
  · constructor
    · exact Rows.ext fun i => (h i).1.p
    · funext a; exact Rows.ext fun i => congrArg (· a) (h i).1.G
    · funext a b; exact Rows.ext fun i => congrArg (· a b) (h i).1.G1
    · funext a b c; exact Rows.ext fun i => congrArg (· a b c) (h i).1.G2
    · funext a; exact Rows.ext fun i => congrArg (· a) (h i).1.settings
    · funext a; exact Rows.ext fun i => congrArg (· a) (h i).1.drive
    · funext a; exact Rows.ext fun i => congrArg (· a) (h i).1.q
    · funext a b; exact Rows.ext fun i => congrArg (· a b) (h i).1.q1
  by_cases hn : Raw.quad u B.q = 0
  · left
    refine ⟨?_, ?_, ?_⟩
    · rw [← map_zero C, ← hn]
      symm
      polygraph C
    · funext s
      exact Rows.ext fun i => (symC_coef u i B.q X.A s).trans
        (congrFun (Aligned_constraints _ _ (h i)).1 s)
    · funext s
      exact Rows.ext fun i => (symC_coef u i B.q X.dot s).trans
        (congrFun (Aligned_constraints _ _ (h i)).2 s)
  · have hz i := (h i).2.resolve_left (fun hh => hn hh.1)
    right
    exact ⟨funext fun _ => Rows.ext fun i => congrFun (hz i).1 _,
      funext fun _ => Rows.ext fun i => congrFun (hz i).2 _⟩

theorem transport_coef_zero (hu : Raw.IsInv B.G u)
    (i : Tone) (hi : X.atTone i = 0) (l : IdS) :
    coef i ((B.map C).transport (C ∘ u) X.dot X.dot1 l) = 0 := by
  have hB t : (pick i).rel 0 (fun _ => B.map C t) (B t) := rfl
  have hX t : (pick i).rel 1 (fun _ => X t) (X.atTone i t) := rfl
  have hu' l : (pick i).rel 0 (fun _ => (C ∘ u) l) (u l) := rfl
  have eq : (pick i).rel 1 (fun _ => (B.map C).transport (C ∘ u) X.dot X.dot1 l)
      (B.transport u (X.atTone i).dot (X.atTone i).dot1 l) := by
    delta transport dot dot1
    polyrel
  rw [hi] at eq
  exact Eq.trans eq (congrFun (transport_zero hu) l)

theorem deWitt_coef (x : Ten (Rows R)) (i : Tone) :
    coef i (Raw.deWitt (C ∘ u) x x) =
      ∑ z ∈ i.splits, Raw.deWitt u (coef z.1 ∘ x) (coef z.2 ∘ x) := by
  have ht t : coef t (Raw.tr (C ∘ u) x) = Raw.tr u (coef t ∘ x) :=
    Raw.tr.polyrel (pick t) 0 1 (fun _ => C ∘ u) u (fun _ => rfl)
      (fun _ => x) (coef t ∘ x) (fun _ => rfl)
  have hr t l : coef t (Raw.raiseBoth (C ∘ u) x l) =
      Raw.raiseBoth u (coef t ∘ x) l :=
    Raw.raiseBoth.polyrel (pick t) 0 1 (fun _ => C ∘ u) u (fun _ => rfl)
      (fun _ => x) (coef t ∘ x) (fun _ => rfl) l
  unfold Raw.deWitt
  rw [coef_sub, Finset.sum_sub_distrib]
  refine congrArg₂ _ ?_ ?_
  · simp only [Raw.pair, Raw.tr, unpack, coef_sum, coef_mul, hr]
    rw [Finset.sum_comm (s := i.splits)]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  · rw [coef_mul, show (half : Rows R) = C half from rfl]
    simp only [coef_C_mul, ht]

def pairing (u : Ten R) (F : Tone → Pencil R) (i : Tone) : R :=
  ∑ z ∈ i.splits, Raw.deWitt u (F z.1).dot (F z.2).dot

variable {B u X}

theorem packet (h : B.Standing u r) (hp : B.p = 0)
    (ha : ∀ t, B.Aligned u (X.atTone t))
    {i : Tone} (hi : X.atTone i = 0) (l : IdS) :
    coef i ((B.map C + X).wave l) =
      (Raw.det B.G ^ 3 * (half * pairing u X.atTone i)) * Raw.symMul B.q B.q l := by
  have hd : C (Raw.det B.G) = Raw.det (B.map C).G := by polygraph C
  have hq : C (Raw.symMul B.q B.q l) = Raw.symMul (B.map C).q (B.map C).q l := by polygraph C
  rw [wave_aligned (h.map C) ((congrArg C hp).trans (map_zero _))
      (aligned_lift B u X ha),
    ← hd, ← map_pow, Pi.smul_apply, smul_eq_mul, coef_C_mul,
    Pi.add_apply, coef_add, transport_coef_zero _ _ _ h.inv i hi, zero_add,
    extra, Pi.smul_apply, smul_eq_mul, ← hq, mul_comm _ (C _), coef_C_mul,
    show (half : Rows R) = C half from rfl, coef_C_mul, deWitt_coef]
  rw [mul_assoc, mul_comm _ (Raw.symMul ..)]
  rfl

variable {F : Tone → Pencil R}

def model (B : Pencil R) (F : Tone → Pencil R) (i : Tone) (H : Pencil R) :
    Pencil (Rows R) :=
  fun s => ⟨fun t => if t = 0 then B s else if t = i then H s else F t s⟩

/-- Sparse model: standing base, aligned oscillation, plus target coefficient. -/
theorem model_wave (h : B.Standing u r) (hp : B.p = 0)
    (ha : ∀ t, B.Aligned u (F t)) (hz : F 0 = 0)
    {i : Tone} (hi : i ≠ 0) (hx : F i = 0) (H : Pencil R) (l : IdS) :
    coef i ((model B F i H).wave l) =
      B.waveDiag u r H l +
      (Raw.det B.G ^ 3 * (half * pairing u F i)) * Raw.symMul B.q B.q l := by
  let X : Pencil (Rows R) := fun s => ⟨fun t => F t s⟩
  refine Eq.trans ?_ (congrArg (_ + ·) (packet (X := X) h hp ha hx l))
  rw [← sub_eq_iff_eq_add]
  refine (step_wave h hi (fun s => ?_) l).delta
  constructor
  · intro j hj
    have : j ≠ i := by rintro rfl; exact lt_irrefl _ hj
    by_cases hj : j = 0
    · simp [model, map, X, hj, hz]
    · simp [model, map, X, hj, this]
  · simp [model]
  · simp [model, map, X, hi, hx]

theorem aligned_zero (B : Pencil R) (u : Ten R) :
    B.Aligned u 0 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩

/-! ### Second harmonic -/

/-- Monomial downset. -/
def face (i b : Tone) : Prop :=
  i.p ≤ b.p ∧ i.m ≤ b.m ∧ i.δ.toNat ≤ b.δ.toNat

variable {i j t b : Tone}

theorem smaller (h : i.Mix j t) (ht : face t b) : face i b := by
  cases h
  unfold Tone.n Tone.k face at *
  omega

def agree (b : Tone) : PolyRel Unit (Rows R) (Rows R) where
  rel _ x y := ∀ t, face t b → coef t (x ()) = coef t y
  zero _ _ _ := rfl
  rat _ _ _ := rfl
  add h g t ht := congrArg₂ (· + ·) (h t ht) (g t ht)
  mul h g t ht := by
    simp only [coef_mul]
    refine Finset.sum_congr rfl fun z hz => ?_
    have m := Tone.mem_splits.mp hz
    rw [h z.1 (smaller m ht), g z.2 (smaller m.swap ht)]

theorem face_double (hi : i.n = 1) (hd : i.δ = false)
    (ht : face t (i.joint i)) :
    t = 0 ∨ t = i ∨ t = i.joint i := by
  rw [Tone.n] at hi
  simp only [face, Tone.joint, hd, Bool.or_self, Bool.toNat_false] at ht
  rw [Tone.ext_iff, Tone.ext_iff, Tone.ext_iff]
  have hd' : t.δ = false := by
    obtain ⟨_, _, h⟩ := ht; revert h
    cases t.δ <;> decide
  rw [show (0 : Tone) = ⟨0, 0, false⟩ from rfl]
  simp only [Tone.joint, hd, hd', Bool.or_self, and_true]
  omega

theorem single_pair (hm : i.Mix i b)
    (h : ∀ t ≠ i, F t = 0) :
    pairing u F b = Raw.deWitt u (F i).dot (F i).dot := by
  rw [pairing, Finset.sum_eq_single_of_mem (i, i) (Tone.mem_splits.mpr hm)]
  rintro ⟨a, d⟩ _ hne
  dsimp only
  by_cases hd : d = i
  · rw [h a (by rintro rfl; exact hne (by rw [hd])), Raw.deWitt_comm]
    exact deWitt_zero ..
  · rw [h d hd]; exact deWitt_zero ..

/-- Second-harmonic forcing. In particular if the first harmonic
is circular (polarization null in complex DeWitt form), only the
wave diagonal contributes. -/
public theorem second_wave
    (h : B.Standing u r) (hp : B.p = 0)
    {P : Pencil (Rows R)} (hb : P.atTone 0 = B)
    (hi : i.n = 1) (hd : i.δ = false)
    (ha : B.Aligned u (P.atTone i)) (l : IdS) :
    coef (i.joint i) (P.wave l) =
      B.waveDiag u r (P.atTone (i.joint i)) l +
      (Raw.det B.G ^ 3 * (half * Raw.deWitt u (P.atTone i).dot (P.atTone i).dot))
        * Raw.symMul B.q B.q l := by
  let b := i.joint i
  have hm : i.Mix i b := Tone.mix_joint (by simp [hd])
  have hiz : i ≠ 0 := by rintro rfl; simp at hi
  have hn : b.n = 2 := by rw [← hm.n, hi]
  have hbz : b ≠ 0 := fun he => by rw [he] at hn; contradiction
  have hbi : b ≠ i := fun he => by rw [he, hi] at hn; contradiction
  let F (t : Tone) := if t = i then P.atTone i else 0
  have hx : ∀ t ≠ i, F t = 0 := fun _ ht => ite_eq_right ht
  have ha' : ∀ t, B.Aligned u (F t) := by
    intro t; unfold F
    split
    · exact ha
    · exact aligned_zero ..
  let M := model B F b (P.atTone b)
  have e (s : Slot) : (agree b).rel 0 (fun _ => P s) (M s) := by
    intro t ht
    simp only [M, model, coef_mk]
    rcases face_double hi hd ht with rfl | rfl | rfl
    · rw [ite_eq_left rfl]; exact congrFun hb s
    · simp [F, hiz, hbi.symm, atTone]
    · rw [ite_eq_right hbz, ite_eq_left rfl]; rfl
  have ew : coef b (P.wave l) = coef b (M.wave l) :=
    wave.polyrel (agree b) (fun _ => P) M e l b ⟨le_rfl, le_rfl, le_rfl⟩
  refine ew.trans ((model_wave h hp ha' (hx _ hiz.symm) hbz (hx _ hbi) _ l).trans ?_)
  rw [single_pair hm hx, show F i = _ from ite_eq_left rfl]

/-! ### Beat pairing

Compare variation coefficients through a target tone. On its lower
monomial face, primals agree and variations agree except possibly at
the last two orders. Thus computing a variation **difference** is the
same as substituting it for the variation itself. Moreover we may
truncate primal inputs to order one. Implemented as a polynomial
relation between the two full evaluations and this sparse evaluation.
-/

section
variable {S : Type*} [CommRing S] {f g u f' g' u' : S}

def rel (b i : Tone) (f g u : S) : Prop :=
  if i.δ then
    f - g = u ∧ (i.n + 1 < b.n → u = 0)
  else
    f = g ∧ (i.n ≤ 1 → f = u)

theorem rel_zero : rel b i (0 : S) 0 0 := by simp [rel]

theorem rel_add (h : rel b i f g u) (h' : rel b i f' g' u') :
    rel b i (f+f') (g+g') (u+u') := by
  unfold rel at *
  split_ifs at *
  · exact ⟨by rw [add_sub_add_comm, h.1, h'.1],
      fun hi => by rw [h.2 hi, h'.2 hi, add_zero]⟩
  · exact ⟨congrArg₂ _ h.1 h'.1, fun hi => congrArg₂ _ (h.2 hi) (h'.2 hi)⟩

theorem rel_mul_var (hn : i.n + j.n = t.n) (htb : t.n ≤ b.n)
    (h : f - g = u ∧ (i.n + 1 < b.n → u = 0))
    (h' : f' = g' ∧ (j.n ≤ 1 → f' = u')) :
    f * f' - g * g' = u * u' ∧ (t.n + 1 < b.n → u * u' = 0) := by
  refine ⟨?_, fun _ => by rw [h.2 (by omega), zero_mul]⟩
  rw [← h'.1, ← sub_mul, h.1]
  by_cases hj : j.n ≤ 1
  · rw [h'.2 hj]
  · rw [h.2 (by omega), zero_mul, zero_mul]

theorem rel_mul (ht : i.Mix j t) (htb : t.n ≤ b.n)
    (h : rel b i f g u) (h' : rel b j f' g' u') :
    rel b t (f * f') (g * g') (u * u') := by
  obtain ⟨hn, -, hd⟩ := ht
  unfold rel at *
  revert h'; revert h; revert hd
  cases i.δ <;> cases j.δ <;> cases t.δ <;>
    intro hd h h' <;> try contradiction
  · simp only [Bool.false_eq_true, ↓reduceIte] at h h' ⊢
    exact ⟨congrArg₂ _ h.1 h'.1, fun _ => congrArg₂ _ (h.2 (by omega)) (h'.2 (by omega))⟩
  · rw [mul_comm f, mul_comm g, mul_comm u]
    exact rel_mul_var ((add_comm ..).trans hn) htb h' h
  · exact rel_mul_var hn htb h h'

theorem rel_sum {ι : Type} {a d e : ι → S} (s : Finset ι)
    (h : ∀ k ∈ s, rel b i (a k) (d k) (e k)) :
    rel b i (∑ k ∈ s, a k) (∑ k ∈ s, d k) (∑ k ∈ s, e k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using rel_zero
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact rel_add (h _ (Finset.mem_insert_self ..))
      (ih fun _ hm => h _ (Finset.mem_insert_of_mem hm))
end

def compare (b : Tone) : PolyRel Bool (Rows R) (Rows R) where
  rel _ x y := ∀ t, face t b →
    rel b t (coef t (x true)) (coef t (x false)) (coef t y)
  zero _ _ _ := rel_zero
  rat a t _ := by
    rw [coef_algebraMap]
    split
    · subst t; simp [rel]
    · exact rel_zero
  add h g t ht := rel_add (h t ht) (g t ht)
  mul h g t ht := by
    simp only [coef_mul]
    refine rel_sum _ fun z hz => ?_
    have m := Tone.mem_splits.mp hz
    exact rel_mul m (Nat.add_le_add ht.1 ht.2.1)
      (h z.1 (smaller m ht)) (g z.2 (smaller m.swap ht))

@[expose] public section

/- First harmonic, its sideband at odd variation order, and the beat at the next
variation order in the mean mode. -/

def lead : Tone := ⟨1, 0, false⟩
def side (n : ℕ) : Tone := ⟨n+1, n, true⟩
def beat (n : ℕ) : Tone := ⟨n+1, n+1, true⟩

/-- P new, Q old. -/
def BeatAgreement (n : ℕ) (P Q : Pencil (Rows R)) : Prop :=
  ∀ t : Tone, t.n ≤ (beat n).n →
    (t.δ = false ∨ t.n + 1 < (beat n).n) → P.atTone t = Q.atTone t

def beatDiff (P Q : Pencil (Rows R)) (t : Tone) : Pencil R :=
  P.atTone t - Q.atTone t

end

variable {n : ℕ}

theorem face_primal (hd : t.δ = false) (ht : t.n ≤ 1) :
    t = 0 ∨ t = lead ∨ t = lead.opp := by
  rw [show (0 : Tone) = ⟨0, 0, false⟩ from rfl]
  simp only [lead, Tone.opp, Tone.ext_iff, hd, and_true]
  unfold Tone.n at ht; omega

theorem face_var (ht : face t (beat n)) (hd : t.δ = true) (htb : ¬ t.n + 1 < (beat n).n) :
    t = beat n ∨ t = side n ∨ t = (side n).opp := by
  simp only [face, Tone.n, beat] at ht htb
  simp only [beat, side, Tone.opp, Tone.ext_iff, hd, and_true]
  omega

theorem mix_fb : lead.Mix (side n).opp (beat n) := by
  constructor <;> unfold lead side beat Tone.opp
  · simp only [Tone.n]; omega
  · simp only [Tone.k]; omega
  · rfl

theorem four_sum {f : Tone → Tone → R} (n : ℕ)
    (hs : ∀ i j, f i j = f j i)
    (hz : ∀ i j, i ≠ lead → i ≠ lead.opp → i ≠ side n → i ≠ (side n).opp → f i j = 0) :
    half * ∑ z ∈ (beat n).splits, f z.1 z.2 =
      f lead (side n).opp + f lead.opp (side n) := by
  let s : Finset (Tone × Tone) :=
    {(lead, (side n).opp), ((side n).opp, lead), (lead.opp, side n), (side n, lead.opp)}
  have m := mix_fb (n := n)
  have o : lead.opp.Mix (side n) (beat n) := m.opp
  have hs' : s ⊆ (beat n).splits := by
    simp [s, Finset.insert_subset_iff, m, m.swap, o, o.swap]
  rw [← Finset.sum_subset hs']
  · unfold s
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · rw [hs _ lead, hs _ lead.opp]
      linear_combination (f lead (side n).opp + f lead.opp (side n)) *
        (half_add_half : (half : R) + half = 1)
    all_goals simp [side, lead, Tone.opp]
  · rintro ⟨i, j⟩ hij hn
    have ne (x y : Tone) (hxy : x.Mix y (beat n)) (hm : (x, y) ∈ s) : i ≠ x := by
      rintro rfl
      obtain ⟨a, b, c⟩ := Tone.mem_splits.mp hij
      obtain ⟨d, e, g⟩ := hxy
      have : j = y := Tone.ext'' (add_left_cancel (a.trans d.symm))
        (add_left_cancel (b.trans e.symm)) (add_left_cancel (c.trans g.symm))
      exact hn (this.symm ▸ hm)
    refine hz i j (ne _ _ m ?_) (ne _ _ o ?_) (ne _ _ o.swap ?_) (ne _ _ m.swap ?_) <;>
      simp [s]

def parts (n : ℕ) (P Q : Pencil (Rows R)) (t : Tone) : Pencil R :=
  if t.δ then
    if t = side n ∨ t = (side n).opp then beatDiff P Q t else 0
  else
    if t = lead ∨ t = lead.opp then P.atTone t else 0

variable {P Q : Pencil (Rows R)}

omit [Algebra ℚ R] in
theorem parts_zero : parts n P Q 0 = 0 := by
  rw [show (0 : Tone) = ⟨0, 0, false⟩ from rfl]
  simp [parts, lead, Tone.opp]

omit [Algebra ℚ R] in
theorem parts_beat : parts n P Q (beat n) = 0 := by
  simp [parts, beat, side, Tone.opp]

theorem parts_pair :
    half * pairing u (parts n P Q) (beat n) =
      Raw.deWitt u (P.atTone lead).dot (beatDiff P Q (side n).opp).dot +
      Raw.deWitt u (P.atTone lead.opp).dot (beatDiff P Q (side n)).dot := by
  have hz i (h₁ : i ≠ lead) (h₂ : i ≠ lead.opp) (h₃ : i ≠ side n)
      (h₄ : i ≠ (side n).opp) :
      parts n P Q i = 0 := by simp [parts, h₁, h₂, h₃, h₄]
  refine (four_sum (f := fun i j => Raw.deWitt u (parts n P Q i).dot (parts n P Q j).dot)
    n (fun _ _ => Raw.deWitt_comm ..) ?_).trans ?_
  · intro i j h₁ h₂ h₃ h₄; rw [hz i h₁ h₂ h₃ h₄, Raw.deWitt_comm]
    exact deWitt_zero ..
  · simp [parts, lead, side, Tone.opp]

def beatModel (n : ℕ) (P Q : Pencil (Rows R)) :=
  model (P.atTone 0) (parts n P Q) (beat n) (beatDiff P Q (beat n))

omit [Algebra ℚ R] in
theorem beat_ne : beat n ≠ 0 := fun h => Bool.noConfusion (congrArg Tone.δ h)

theorem beat_cmp (agr : BeatAgreement n P Q) (s : Slot) :
    (compare (beat n)).rel 0 (fun b => (cond b P Q) s) (beatModel n P Q s) := by
  intro t ht
  change rel (beat n) t (coef t (P s)) (coef t (Q s)) (coef t (beatModel n P Q s))
  have he (he : t.δ = false ∨ t.n + 1 < (beat n).n) :
      coef t (P s) = coef t (Q s) :=
    congrFun (agr t (Nat.add_le_add ht.1 ht.2.1) he) s
  simp only [beatModel, model, coef_mk]
  split_ifs with hz hb
  · subst t
    exact ⟨he (Or.inl rfl), fun _ => rfl⟩
  · subst t
    exact ⟨rfl, fun h => False.elim (by omega)⟩
  unfold rel
  by_cases hd : t.δ = true
  · rw [ite_eq_left hd]
    suffices ha : coef t (P s) - coef t (Q s) = parts n P Q t s by
      exact ⟨ha, fun hlo => ha.symm.trans (sub_eq_zero.mpr (he (Or.inr hlo)))⟩
    rw [parts, ite_eq_left hd]
    split
    · rfl
    · rename_i h
      exact sub_eq_zero.mpr (he (Or.inr (by_contra fun hlo =>
        h ((face_var ht hd hlo).resolve_left hb))))
  · have hd' : t.δ = false := Bool.eq_false_iff.mpr hd
    rw [ite_eq_right hd]
    refine ⟨he (Or.inl hd'), fun hle => ?_⟩
    rw [parts, ite_eq_right hd, ite_eq_left ((face_primal hd' hle).resolve_left hz)]
    rfl

/-- Change of the variation mean-mode residual under the beat increment. -/
public theorem cross_wave
    (h : B.Standing u r) (hp : B.p = 0)
    (agr : BeatAgreement n P Q)
    (hb : P.atTone 0 = B)
    (hl : B.Aligned u (P.atTone lead))
    (hl' : B.Aligned u (P.atTone lead.opp))
    (hd : B.Aligned u (beatDiff P Q (side n)))
    (hd' : B.Aligned u (beatDiff P Q (side n).opp)) (l : IdS) :
    coef (beat n) (P.wave l) - coef (beat n) (Q.wave l) =
      B.waveDiag u r (beatDiff P Q (beat n)) l +
      (Raw.det B.G ^ 3 *
        (Raw.deWitt u (P.atTone lead).dot (beatDiff P Q (side n).opp).dot +
         Raw.deWitt u (P.atTone lead.opp).dot (beatDiff P Q (side n)).dot)) *
        Raw.symMul B.q B.q l := by
  have ha : ∀ t, B.Aligned u (parts n P Q t) := by
    intro t
    unfold parts
    split_ifs with _ h₁ h₂
    · rcases h₁ with rfl | rfl; exacts [hd, hd']
    · exact aligned_zero ..
    · rcases h₂ with rfl | rfl; exacts [hl, hl']
    · exact aligned_zero ..
  have hw := wave.polyrel (compare (beat n)) (fun b => cond b P Q) _
    (beat_cmp agr) l (beat n) ⟨le_rfl, le_rfl, le_rfl⟩
  subst B
  rw [← parts_pair]
  exact hw.1.trans (model_wave h hp ha parts_zero beat_ne parts_beat _ l)

/-! ### Complex circular harmonic; real beat source -/

variable {B : Pencil ℝ} {L D : Pencil ℂ} {P Q : Pencil (Rows ℂ)}

local notation "ι" => Complex.ofRealHom

/-- A harmonic-one oscillatory coefficient. -/
public structure FirstMode (B : Pencil ℝ) (L : Pencil ℂ) : Prop extends Osc L where
  derivative : L.dot = Complex.I • L.A
  null (_ : L.A ≠ 0) : Raw.quad (invTen B.G) B.q = 0
  lorenz : Raw.symC (ι ∘ invTen B.G) (ι ∘ B.q) L.A = 0

local notation "U" => invTen B.G
local notation "r₀" => normalizer B.G

public theorem FirstMode.aligned (h : B.FirstMode L) :
    Aligned (ι ∘ B) (ι ∘ U) L := by
  refine ⟨h.toOsc, ?_⟩
  rw [h.derivative]
  by_cases hz : L.A = 0
  · right; exact ⟨hz, by rw [hz, smul_zero]⟩
  left
  have hn : ι (Raw.quad U B.q) = Raw.quad (ι ∘ U) (ι ∘ B.q) := by polygraph ι
  rw [h.null hz, map_zero] at hn
  exact ⟨hn.symm, h.lorenz,
    ((Raw.symC_linear (ι ∘ U) (ι ∘ B.q)).map_smul _ _).trans (by rw [h.lorenz, smul_zero])⟩

public theorem Osc.star (h : L.Osc) : (star L).Osc :=
  ⟨star_eq_zero.mpr h.p,
   star_eq_zero.mpr h.G,
   star_eq_zero.mpr h.G1,
   star_eq_zero.mpr h.G2,
   star_eq_zero.mpr h.settings,
   star_eq_zero.mpr h.drive,
   star_eq_zero.mpr h.q,
   star_eq_zero.mpr h.q1⟩

public theorem FirstMode.aligned_star (h : B.FirstMode L) :
    Aligned (ι ∘ B) (ι ∘ U) (star L) := by
  refine ⟨h.toOsc.star, ?_⟩
  have hh (a : Ten ℂ) (ha : Raw.symC (ι ∘ U) (ι ∘ B.q) a = 0) :
      Raw.symC (ι ∘ U) (ι ∘ B.q) (star a) = 0 := by
    funext s
    have he : starRingEnd ℂ (Raw.symC (ι ∘ U) (ι ∘ B.q) a s) =
        Raw.symC (ι ∘ U) (ι ∘ B.q) (star a) s := by
      polygraph (starRingEnd ℂ) <;> exact Complex.conj_ofReal _
    rw [← he, ha, Pi.zero_apply, map_zero]
  rcases h.aligned.2 with ⟨hn, ha, hd⟩ | ⟨ha, hd⟩
  · exact Or.inl ⟨hn, hh _ ha, hh _ hd⟩
  · exact Or.inr ⟨star_eq_zero.mpr ha, star_eq_zero.mpr hd⟩

theorem deWitt_scale (u h k : Ten ℂ) (x y : ℂ) :
    Raw.deWitt u (x • h) (y • k) = x*y*Raw.deWitt u h k := by
  rw [Raw.deWitt_comm, (Raw.deWitt_linear ..).map_smul,
    Raw.deWitt_comm, (Raw.deWitt_linear ..).map_smul, smul_smul, smul_eq_mul]

/-- Vanishing collinear quadratic for circular data. -/
public theorem circular_wave
    (h : B.Standing U r₀) (hp : B.p = 0)
    (hb : P.atTone 0 = ι ∘ B)
    (hl : B.FirstMode (P.atTone lead))
    (hc : Raw.deWitt (ι ∘ U) (P.atTone lead).A (P.atTone lead).A = 0) (l : IdS) :
    coef (lead.joint lead) (P.wave l) =
      waveDiag (ι ∘ B) (ι ∘ U) (ι r₀) (P.atTone (lead.joint lead)) l := by
  rw [second_wave (h.map ι) ((congrArg ι hp).trans (map_zero _)) hb rfl rfl hl.aligned,
    hl.derivative, deWitt_scale, hc, mul_zero, mul_zero, mul_zero, zero_mul, add_zero]
  rfl

@[expose] public def beatIntensity (B : Pencil ℝ) (L D : Pencil ℂ) : ℝ :=
  (Raw.deWitt (ι ∘ invTen B.G) (star L.A) D.A).re

theorem beatIntensity_eq (hl : B.FirstMode L) (hd : B.FirstMode D) :
    Raw.deWitt (ι ∘ U) L.dot (star D.dot) + Raw.deWitt (ι ∘ U) (star L.dot) D.dot =
      ι (2 * beatIntensity B L D) := by
  have hs (a b : Ten ℂ) :
      starRingEnd ℂ (Raw.deWitt (ι ∘ U) a b) = Raw.deWitt (ι ∘ U) (star a) (star b) := by
    polygraph (starRingEnd ℂ)
    exact Complex.conj_ofReal _
  have he := hs (star L.A) D.A
  rw [star_star] at he
  rw [hl.derivative, hd.derivative, star_smul, star_smul, deWitt_scale, deWitt_scale,
    ← he, show star Complex.I = -Complex.I from Complex.conj_I, mul_neg,
    neg_mul Complex.I, Complex.I_mul_I, neg_neg, one_mul, one_mul, add_comm, Complex.add_conj]
  simp [beatIntensity]

theorem source (h : B.Standing U r₀) (hd : B.FirstMode D) (L : Pencil ℂ) (l : IdS) :
    -(Raw.det B.G * B.slow.den *
      accel B.G (beatIntensity B L D • Raw.symMul B.q B.q) l) =
      Raw.det B.G ^ 3 * (2 * beatIntensity B L D) * Raw.symMul B.q B.q l := by
  have ht : Raw.tr U (Raw.symMul B.q B.q) = Raw.quad U B.q := by
    simp only [Raw.tr, Raw.symMul, unpack_pack, Raw.quad, Raw.bil]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [mul_comm (B.q t), mul_add, ← add_mul, half_add_half, one_mul, mul_assoc]
  rw [(accel_linear _).map_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hz : D.A = 0
  · simp [beatIntensity, hz, deWitt_zero]
  rw [accel, Raw.stressToF, Raw.rev, ht, hd.null hz, mul_zero, zero_smul,
    sub_zero, Pi.smul_apply, smul_eq_mul]
  have hdet : B.slow.den * r₀ = Raw.det B.G ^ 2 :=
    den_mul (j := B.slow) h.inv h.norm
  linear_combination (Raw.det B.G * 2 * beatIntensity B L D * Raw.symMul B.q B.q l) * hdet

/-- Beat pairing expressed as the acceleration source. -/
public theorem real_beat
    (h : B.Standing U r₀) (hp : B.p = 0)
    (agr : BeatAgreement n P Q)
    (hb : P.atTone 0 = ι ∘ B)
    {H : Pencil ℝ} (hH : beatDiff P Q (beat n) = ι ∘ H)
    (hl : B.FirstMode (P.atTone lead))
    (hd : B.FirstMode (beatDiff P Q (side n)))
    (hl' : P.atTone lead.opp = star (P.atTone lead))
    (hd' : beatDiff P Q (side n).opp = star (beatDiff P Q (side n)))
    (l : IdS) :
    coef (beat n) (P.wave l) - coef (beat n) (Q.wave l) =
      ι (B.waveDiag U r₀ H l - Raw.det B.G * B.slow.den *
        accel B.G (beatIntensity B (P.atTone lead) (beatDiff P Q (side n)) • Raw.symMul B.q B.q) l) := by
  rw [cross_wave (h.map ι) ((congrArg ι hp).trans (map_zero _)) agr hb
    hl.aligned (hl'.symm ▸ hl.aligned_star) hd.aligned (hd'.symm ▸ hd.aligned_star),
    hH, hl', hd',
    sub_eq_add_neg, source h hd, map_add, map_waveDiag]
  have hdet : ι (Raw.det B.G) = Raw.det (B.map ι).G := by polygraph ι
  have hq : ι (Raw.symMul B.q B.q l) = Raw.symMul (B.map ι).q (B.map ι).q l := by polygraph ι
  rw [map_mul, map_mul, map_pow, hdet, hq, ← beatIntensity_eq hl hd]
  rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Pencil
