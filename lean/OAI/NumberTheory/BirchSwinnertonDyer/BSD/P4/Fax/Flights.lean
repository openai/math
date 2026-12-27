module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plateau
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Real Filter

namespace BSD.P4.Fax
open P2

abbrev pin (p : Nat.Primes) (s : ℝ) := s • Pole.atBase (.finite p)

def Bridges (p : Nat.Primes) (E : Seam) (s h : ℝ) : Prop :=
  Guards (.ofSeam E.toProfile) (.ofX (pin p s)) (pin p h)

/-- MS data for a horizontal equation: E goes from the second (departing,
height h) to the first axis (receiving, height s). Departure log-cutoff zero,
arrival log-cutoff c. r pays the transport fee at p; B is the fee away. -/
structure Flight (A : Primary) (p : Nat.Primes) (E : Seam) (h s c r : ℝ) (B : Pole) : Prop where
  edge : 0 ≤ E
  fare : 0 ≤ r
  pos : 0 ≤ B
  pinB : B.IsPin
  off : ∀ z, 0 < Pole.atBase (.finite p) z → B z = 0
  pay : Pays A E true (pin p r + B)
  guard : Bridges p E (s+r) h
  forward : Forward E c 0

variable {A : Primary} {p : Nat.Primes} {E : Seam} {h s c r : ℝ} {B : Pole}

lemma Bridges.increase (b : Bridges p E s h) {k} (le : h ≤ k) : Bridges p E s k :=
  Guards.mono b (smul_le_smul_of_nonneg_right le (Pole.atBase_nonneg _)) ((Pole.isPin_atBase _).smul _)

def fixedCost (A : Primary) (q : Nat.Primes) : ℝ :=
  log 2 + A.edgeC q * log q

lemma fixedCost_nonneg (A : Primary) (q : Nat.Primes) : 0 ≤ fixedCost A q :=
  add_nonneg (log_nonneg (by norm_num)) (mul_nonneg ((by norm_num : (0 : ℝ) ≤ 2).trans
    (A.two_le_edgeC q)) (log_nonneg (by exact_mod_cast q.2.one_le)))

theorem pickFlight {b : ℝ} (hE : 0 ≤ E) (hb : 0 ≤ b) (span : HasSpan E (log 2))
    (height : ∀ z, E z ≤ b) (hr : r = b * fixedCost A p)
    (g : Bridges p E (s+r) h) (f : Forward E c 0) :
    ∃ B : Pole, Flight A p E h s c r B := by
  classical
  have hl := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have hn : 0 ≤ r := hr.symm ▸ mul_nonneg hb (fixedCost_nonneg _ _)
  have hp := smul_nonneg hn (Pole.atBase_nonneg (.finite p))
  have hf : {q | ¬ A.obj.GoodAt q}.Finite := A.eventually_goodAt
  let qs := hf.toFinset.erase p
  let G := (b * log 2) • Pole.H
  let F (q : Nat.Primes) := pin q (b * fixedCost A q)
  let B := G + ∑ q ∈ qs, F q
  have hg : 0 ≤ G := smul_nonneg (mul_nonneg hb hl) Pole.H_nonneg
  have hs (q) : 0 ≤ F q := smul_nonneg (mul_nonneg hb (fixedCost_nonneg ..)) (Pole.atBase_nonneg _)
  have ht := Finset.sum_nonneg (s := qs) fun q _ => hs q
  have hx : 0 ≤ B := add_nonneg hg ht
  have hi : B.IsPin := (Pole.isPin_H.smul _).add
    (Pole.IsPin.sum fun q _ => (Pole.isPin_atBase _).smul _)
  refine ⟨B,hE,hn,hx,hi, ?_, ⟨_,_,add_nonneg hp hx, ((Pole.isPin_atBase _).smul _).add hi,
    hl,hb,span,height, Or.inr ((le_add_of_nonneg_right ht).trans (le_add_of_nonneg_left hp)),?_⟩,g,f⟩
  · rintro (z|z) hz
    · rw [Pole.atBase_inl] at hz
      split at hz
      next e =>
        unfold B
        rw [Pole.add_apply, Pole.sum_apply, Finset.sum_eq_zero, add_zero]
        · simp [G,Pole.H,Pole.atBase_inl,e]
        · intro q hq
          simp [F,pin,Pole.atBase_inl,e,(Finset.mem_erase.mp hq).1.symm]
      · exact (lt_irrefl _ hz).elim
    · simp at hz
  · intro q
    by_cases good : A.obj.GoodAt q
    · exact Or.inl ⟨good, span.singleWinding (log_le_log (by norm_num) (by exact_mod_cast q.2.two_le))⟩
    right
    by_cases e : q = p
    · subst q
      rw [hr]
      exact le_add_of_nonneg_right hx
    refine le_add_of_nonneg_of_le hp (le_add_of_nonneg_of_le hg ?_)
    exact Finset.single_le_sum (fun q _ => hs q) (Finset.mem_erase.mpr ⟨e,hf.mem_toFinset.mpr good⟩)

def pan (E : Seam) (a : ℝ) : Seam := a • E.right ⟨-log a,1⟩

@[simp] lemma pan_apply (E : Seam) (a : ℝ) (z : TimeAxis) :
    pan E a z = a * E ⟨z.t + log a,z.g⟩ := by
  simp [pan,Profile.right_apply]
  left; congr 1; exact TimeType.ext (by simp) (by simp)
lemma nu_pan (E : Seam) {a} (ha : 0 < a) : (pan E a).nu = E.nu := by
  simp [pan,TimeType.R, exp_neg,exp_log ha, ha.ne']

structure Beam (E : Seam) (l : ℝ) : Prop where
  nonneg : 0 ≤ E
  range : ∀ z, 0 < E z → z.t ∈ Set.Icc l (l + log 2)

namespace Beam
variable {l : ℝ} (g : Beam E l)

include g

lemma span : HasSpan E (log 2) := by
  simpa using HasSpan.of_Icc g.range

lemma swept {a} (ha : 0 < a) : Beam (pan E a) (l - log a) where
  nonneg z := by simpa using (show 0 ≤ pan E a z by rw [pan_apply]; exact mul_nonneg ha.le (g.nonneg _))
  range z hz := by
    rw [pan_apply, mul_pos_iff_of_pos_left ha] at hz
    have ⟨h,k⟩ : l ≤ z.t + log a ∧ z.t + log a ≤ l + log 2 := g.range _ hz
    constructor <;> linarith

omit g
def K (E : Seam) := 1 + 3 * E.decayNorm (1/2) 1

lemma kpos (E : Seam) : 0 < K E := by
  have := E.decayNorm_nonneg (1/2) 1
  unfold K; positivity

lemma high (E : Seam) {a} (ha : 0 < a) (z : TimeAxis) :
    pan E a z ≤ a * K E := by
  rw [pan_apply]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    ((E.smooth.guard_sup _).trans (le_add_of_nonneg_left zero_le_one))) ha.le

def reach (E : Seam) (p : Nat.Primes) (l s : ℝ) :=
  exp (l + log 2) * (s + 2 * K E * (1 + log p))

include g
lemma bridge {a} (ha : 0 < a) (hs : 0 ≤ s) {h} (hh : reach E p l s ≤ h) :
    Bridges p (pan E a) (a*s) h := by
  have w := g.swept ha
  obtain ⟨F,hF⟩ := (pan E a).level
  let L := exp (l + log 2) / a
  have eq : reach E p l s = L * (a*s + 2 * (a*K E) * (1 + log (Place.finite p).size)) := by
    change exp (l + log 2) * _ = exp (l + log 2) / a * (_ + _ * (1 + log p))
    field_simp
  rw [eq] at hh
  refine Bridges.increase (guard_pin w.nonneg hF (by unfold L; positivity) ?_
    (mul_nonneg ha.le (kpos E).le) (high E ha) ?_ (mul_nonneg ha.le hs) (.finite p)).guards hh
  · intro z hz
    unfold L
    rw [show a = exp (log a) from (exp_log ha).symm, ← exp_sub]
    exact exp_le_exp.mpr ((w.range _ hz).2.trans (by linarith))
  · intro u t v
    rw [pan_apply,pan_apply, ← mul_sub, abs_mul, abs_of_pos ha,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ha.le
    exact (E.smooth.guard_lip ..).trans (by
      simp only [add_sub_add_right_eq_sub]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (abs_nonneg _))

omit g in
def low (E : Seam) (l : ℝ) := max (-l) (log (K E))

lemma fly {a} (ha : 0 < a) (hs : 0 ≤ s) (hc : log a + low E l ≤ c)
    (hh : reach E p l (s + K E * fixedCost A p) ≤ h) :
    ∃ r B, Flight A p (pan E a) h (a*s) c r B := by
  have w := g.swept ha
  refine ⟨_,pickFlight w.nonneg (mul_nonneg ha.le (kpos E).le) w.span (high E ha) rfl ?_ ?_⟩
  · rw [mul_assoc, ← mul_add]
    exact g.bridge ha (add_nonneg hs (mul_nonneg (kpos E).le (fixedCost_nonneg ..))) hh
  · intro z hz
    constructor
    · refine (high E ha z).trans ?_
      rw [← log_le_iff_le_exp (mul_pos ha (kpos E)), log_mul ha.ne' (kpos E).ne']
      exact (add_le_add le_rfl (le_max_right ..)).trans hc
    · linarith [(w.range _ hz).1, show -l ≤ low E l from le_max_left ..]

theorem reference (A : Primary) (p : Nat.Primes) :
    ∀ᶠ h in atTop, ∃ c, 0 ≤ c ∧ ∃ r B, Flight A p (pan E h) h h c r B := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (reach E p l (1 + K E * fixedCost A p))] with h hh hk
  refine ⟨max 0 (log h + low E l),le_max_left ..,?_⟩
  simpa using g.fly hh zero_le_one (le_max_right 0 _) hk

/-- From sufficiently high fixed reference, land at any duration and cutoff,
up to further raising the cutoff: use scale duration plus physical cutoff. -/
theorem landing (A : Primary) (p : Nat.Primes) {w : ℝ} (hw : low E l ≤ w) :
    ∀ᶠ h in atTop, ∀ {s}, 0 ≤ s → ∀ c, ∃ a, 0 < a ∧
      ∃ r B, Flight A p (pan E a) h s (log (s + exp c) + w) r B := by
  filter_upwards [eventually_ge_atTop (reach E p l (1 + K E * fixedCost A p))]
    with h hk s hs c
  let a := s + exp c
  have ha : 0 < a := add_pos_of_nonneg_of_pos hs (exp_pos _)
  have : reach E p l (s/a + K E * fixedCost A p) ≤ h := by
    refine le_trans ?_ hk
    unfold reach
    gcongr
    exact (div_le_one ha).mpr (le_add_of_nonneg_right (exp_pos _).le)
  refine ⟨a,ha,?_⟩
  simpa only [mul_div_cancel₀ _ ha.ne'] using g.fly ha (div_nonneg hs ha.le)
    (add_le_add le_rfl hw) this

end Beam

def Hue (F : Level) (g : F.G) (E : Seam) : Prop :=
  ∀ z, 0 < E z → F.res z.g = g

lemma Hue.swept {F : Level} {g : F.G} (e : Hue F g E) {a} (ha : 0 < a) :
    Hue F g (pan E a) := by
  intro z hz
  rw [pan_apply, mul_pos_iff_of_pos_left ha] at hz
  exact e ⟨z.t + log a,z.g⟩ hz

private theorem bump (F : Level) (g : F.G) (a b c d : ℝ) (hab : a < b) (hcd : c < d) :
    ∃ E : Seam, 0 ≤ E ∧ Hue F g E ∧
      (∀ z, 0 < E z → z.t ∈ Set.Icc a d) ∧
      ∀ z, z.t ∈ Set.Icc b c → F.res z.g = g → E z = 1 :=
  ⟨(Seam.plateau a b c d).color F g,
   Seam.color_nonneg (Seam.plateau_nonneg _ _ _ _) _ _,
   fun _ h => (Seam.color_support h.ne').1,
   fun _ h => Set.Ioo_subset_Icc_self (Seam.plateau_support (Seam.color_support h.ne').2),
   fun _ ht hg => by rw [Seam.color_apply, _root_.ite_eq_left hg, Seam.plateau_one hab hcd ht]⟩

lemma scaled {F : Level} {g : F.G} {a b : ℝ}
    (e : 0 ≤ E) (f : Hue F g E) (s : ∀ z, 0 < E z → z.t ∈ Set.Icc a b)
    (h : b ≤ a + log 2) {k : ℝ} (hk : 0 < k) :
    Beam (k • E) a ∧ Hue F g (k • E) ∧
      (∀ z : TimeAxis, 0 < (k • E) z → z.t ∈ Set.Icc a b) := by
  have t : ∀ z, 0 < (k • E) z → 0 < E z :=
    fun _ hz => (mul_pos_iff_of_pos_left hk).mp hz
  exact ⟨⟨smul_nonneg hk.le e, fun z hz =>
    Set.Icc_subset_Icc le_rfl h (s z (t z hz))⟩,
    fun z hz => f z (t z hz), fun z hz => s z (t z hz)⟩

theorem runway (F : Level) (d : ℝ) :
    ∃ E : Seam, d < E.nu ∧ Beam E 0 ∧ Hue F 1 E ∧
      (∀ z, 0 < E z → z.t ∈ Set.Icc 0 (log 2 / 2)) := by
  have := log_pos (by norm_num : (1:ℝ) < 2)
  let t := log 2 / 4
  obtain ⟨E,e,f,s,m⟩ := bump F 1 0 t t (log 2 / 2)
    (by unfold t; linarith) (by unfold t; linarith)
  have pos : 0 < E.nu := Seam.nu_pos (e.lt_of_ne (by
    rintro rfl
    simpa using m ⟨t,1⟩ ⟨le_rfl,le_rfl⟩ (by simp)))
  obtain ⟨k,k0,hk⟩ : ∃ k, 0 < k ∧ d / E.nu < k :=
    (exists_gt (max 0 (d / E.nu))).imp fun _ h => max_lt_iff.mp h
  refine ⟨_,?_,scaled e f s (by linarith) k0⟩
  simpa using (div_lt_iff₀ pos).mp hk

theorem outer (F : Level) (g : F.G) (a k : ℝ) :
    ∃ E : Seam, Beam E (a - log 2 / 4) ∧ Hue F g E ∧
      ∀ z, z.t ∈ Set.Icc a (a + log 2 / 2) → F.res z.g = g → k ≤ E z := by
  have := log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨E,e,f,s,m⟩ := bump F g (a - log 2 / 4) a (a + log 2 / 2)
    (a - log 2 / 4 + log 2) (by linarith) (by linarith)
  have t := scaled e f s le_rfl (lt_max_of_lt_right (b := k) zero_lt_one)
  refine ⟨_,t.1,t.2.1,fun z hz hg => ?_⟩
  change k ≤ _ * E z
  rw [m z hz hg,mul_one]
  exact le_max_left ..

end BSD.P4.Fax

end OAI.NumberTheory.BirchSwinnertonDyer
