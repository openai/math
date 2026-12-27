module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Gap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.CoreDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Kernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Degree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P7.Rank

open SharedCat P2 H

variable {A : Arith} {X : A.C}

section
variable [Bundle X]

/-- Layer cost by comparing the actual induced piece M/T with a
shifted copy of S/T. -/
private lemma cost_layer {S M T : Subobject X} (tm : T ≤ M) (ms : M ≤ S)
    (sat : Saturated T) (d : Depth A) (paid : d.onSub S ≤ M)
    {b : ℝ} (col : dgap S M = b * mass (T.grade S)) (w : ℝ) (bd : b ≤ d.cost) :
    H0 (T.grade M) w ≤
      H0 (T.grade S) 0 + (w-b)⁺ * mass (T.grade S) + (d.cost-b) * mass (T.grade S) := by
  let f := Subobject.gradeOfLE (d.onSub_le T) paid
  have ts := tm.trans ms
  have ts' := d.onSub_mono ts
  have : Mono f := by
    apply (Subobject.mono_gradeOfLE_iff ..).mpr
    rw [d.onSub_of_saturated _ sat]
    exact inf_le_inf (d.onSub_le_down _) le_rfl
  have : IsIso (A.η.map f) := by
    apply isIso_of_mono_of_len_le
    change mass (T.grade M) ≤ mass ((d.onSub T).grade _)
    rw [mass_grade tm, mass_grade ts', Depth.mass_onSub, Depth.mass_onSub,
      ← size_liftCut M, ← size_liftCut S]
    exact sub_le_sub_right (size_mono (liftCut_mono ms)) _
  have gain : deg (T.grade M) - deg ((d.onSub T).grade (d.onSub S)) =
      (d.cost-b) * mass (T.grade S) := by
    rw [dgap_of_le ms, mass_grade ts] at col
    rw [deg_grade tm, deg_grade ts', Depth.subdeg_onSub, Depth.subdeg_onSub, mass_grade ts]
    linarith only [col]
  apply (H0_le_add_deg_sub f w).trans
  rw [gain, d.H0_onSub_grade ts]
  have cmp : w-d.cost ≤ (w-b)⁺ := (sub_le_sub_left bd w).trans (le_posPart _)
  exact add_le_add ((monotone_H0 _ cmp).trans (by
    linarith only [H0_sub_H0_le (T.grade S) (posPart_nonneg (w-b))])) le_rfl

private lemma tiny (f : ℝ → ℝ) (D : ℝ)
    (h : ∀ s t, 0 ≤ s → s < t → t ≤ 1 → f s - f t ≤ D * (t-s)^2) :
    f 0 ≤ f 1 := by
  have g (n : ℕ) {s t : ℝ} (hs : 0 ≤ s) (st : s < t) (ht : t ≤ 1) :
      (2:ℝ)^n * (f s - f t) ≤ D * (t-s)^2 := by
    induction n generalizing s t with
    | zero => simpa using h s t hs st ht
    | succ n ih =>
      have a : s < (s+t)/2 := by linarith
      have b : (s+t)/2 < t := by linarith
      rw [pow_succ]
      linarith only [ih hs a (b.le.trans ht), ih (hs.trans a.le) b ht]
  by_contra! k
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (D / (f 0 - f 1)) (by norm_num : (1:ℝ) < 2)
  apply ((div_lt_iff₀ (sub_pos.mpr k)).mp hn).not_ge
  simpa using g n le_rfl zero_lt_one le_rfl

/-- Combined slicing bound. Telescope over arbitrarily small slices
of the coefficient filtration. The potential p pays once for the
unshifted H⁰ of all the layers. -/
theorem slicing (L : Subobject X) (K : ℝ → Subobject X)
    (p : ℝ → ℝ) (w μ b D : ℝ) (nn : 0 ≤ D) (k0 : K 0 = ⊤) (k1 : K 1 ≤ L)
    (anti : ∀ s t, 0 ≤ s → s ≤ t → K t ≤ K s)
    (step : ∀ s t, 0 ≤ s → s < t → t ≤ 1 →
      Saturated (K t) ∧
      mass ((K t).grade (K s)) = (t-s)*μ ∧
      H0 ((K t).grade (K s)) 0 ≤ p t - p s ∧
      dgap (K s) (K t ⊔ (K s ⊓ L)) = b*((t-s)*μ) ∧
      ∃ d : Depth A, d.cost = b + (t-s)*D ∧ d.onSub (K s) ≤ K t ⊔ (K s ⊓ L)) :
    H0 (L : A.C) w - H0 (K 1 : A.C) w ≤ (p 1 - p 0) + (w-b)⁺ * μ := by
  have h : H0 (L : A.C) w - H0 (K 1 : A.C) w ≤ H0 ((K 1).grade L) w :=
    sub_le_iff_le_add'.mpr (H0_shortExact (Subobject.gradeSC_shortExact k1) w)
  apply h.trans

  let f s := H0 ((K 1).grade (K s ⊓ L)) w + p s + s * ((w-b)⁺ * μ)
  suffices f 0 ≤ f 1 by
    have endpt : H0 ((K 1).grade (K 1)) w ≤ 0 :=
      H0_grade_le le_rfl (fun R a b ↦ by rw [b.antisymm a, sub_self])
    dsimp [f] at this
    rw [k0, top_inf_eq, inf_eq_left.mpr k1] at this
    linarith only [this, endpt]

  apply tiny f (D * μ)
  intro s t hs st ht
  have ts := anti s t hs st.le
  have layer := H0_grade_add (le_inf (anti t 1 (hs.trans st.le) ht) k1)
    (inf_le_inf ts le_rfl) w
  have transport := H0_iso
    (Subobject.gradeInfIso (K t) (K s ⊓ L) ≪≫ Subobject.gradeSupIso _ _) w
  rw [← inf_assoc, inf_eq_left.mpr ts] at transport
  rw [transport] at layer
  obtain ⟨sat, m, pot, gap, d, c, paid⟩ := step s t hs st ht
  rw [← m] at gap
  have bd : b ≤ d.cost := c ▸ le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr st.le) nn)
  have price := cost_layer le_sup_left (sup_le ts inf_le_left) sat d paid gap w bd
  rw [c, m] at price
  dsimp [f]
  linarith only [layer, price, pot]

end

/-! ## Paying for slices by a plateau -/

variable [Shifts A] [H.Good A] (T : Tape A) [T.Good]

/-- Coefficient lattice. -/
def K (w : ℝ) (p : Profile) : Subobject (T.obj w) :=
  sat (T.kernel w p)

variable {F : Level} {p q : Profile}

lemma ratK (h : p.Regular F) (w : ℝ) : Rational (T.kernel w p) :=
  T.rational_kernel h.nonneg h.compact h.bv

lemma liftK (h : p.Regular F) (w : ℝ) :
    liftCut (K T w p) = T.kernel w p := (ratK T h w).liftCut_sat

lemma Kmono (hp : p.Regular F) (hq : q.Regular F) (le : p ≤ q) (w : ℝ) :
    K T w q ≤ K T w p :=
  (ratK T hq w).sat_mono (ratK T hp w) (T.kernel_antitone w hp.nonneg le)

lemma massK (h : p.Regular F) {w : ℝ} (hw : p.mu ≤ w) :
    mass (K T w p : A.C) = w - p.mu := by
  rw [← size_liftCut, liftK T h, Tape.size_kernel _ _ h.nonneg,
    posPart_eq_self.mpr (sub_nonneg.mpr hw)]

lemma χK (h : p.Regular F) {w : ℝ} (hw : p.mu < w) (b : ℝ) :
    subchi (K T w p) b = (b - p.nu) * (w - p.mu) - p.energy := by
  rw [K, (ratK T h w).subchi_sat, cutChi, Tape.size_kernel _ _ h.nonneg,
    posPart_eq_self.mpr (sub_nonneg.mpr hw.le)]
  linarith only [T.cutDeg_kernel h.nonneg h.compact h.bv hw]

lemma diagK (h : p.Regular F) (w b : ℝ) :
    H0 (K T w p : A.C) b = size (T.diag b w p) := by
  rw [K, (ratK T h w).H0_sat, T.size_diag b w h.nonneg]

private lemma grade_widen (hp : p.Regular F) (hq : q.Regular F) {w v : ℝ} (h : w ≤ v) :
    H0 ((K T w p).grade (K T w q)) 0 ≤ H0 ((K T v p).grade (K T v q)) 0 := by
  let f := T.radix ⟨2, Nat.prime_two⟩ w v
  have e {p : Profile} (hp : p.Regular F) : (K T v p).pull f = K T w p := by
    rw [K, ← (ratK T hp v).sat_pull]
    simp [f, K, T.pull_radix_kernel _ h hp.nonneg]
  let g := Subobject.gradeMap f (Subobject.push_le_iff_le_pull.mpr (e hp).ge)
    (Subobject.push_le_iff_le_pull.mpr (e hq).ge)
  have : Mono g := (Subobject.mono_gradeMap_iff ..).mpr (by rw [e hp]; exact inf_le_right)
  exact H0_le_of_mono g _

lemma mass_layer (hp : p.Regular F) (m : p.mu ≤ 1)
    {s t : ℝ} (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ 1) :
    mass ((K T 1 (t • p)).grade (K T 1 (s • p))) = (t-s) * p.mu := by
  have nt := hs.trans st
  have r {x} (hx : x ≤ (1:ℝ)) : (x • p).mu ≤ 1 := by
    rw [Profile.mu_smul]; exact _root_.le_trans (_root_.mul_le_of_le_one_left (Profile.mu_nonneg hp.nonneg) hx) m
  rw [mass_grade (Kmono T (hp.smul hs) (hp.smul nt)
    (smul_le_smul_of_nonneg_right st hp.nonneg) _),
    massK T (hp.smul hs) (r (st.trans ht)), massK T (hp.smul nt) (r ht)]
  simp only [Profile.mu_smul]; ring

/-- A unit plateau paying both masses, with no negative contribution
from slopes tested at the vertical mass. -/
def Cheap (C : ℝ) : Prop :=
  1 ≤ C ∧ ∃ q : Profile, 0 ≤ q ∧ (∀ x : TimeAxis, |x.t| ≤ 1/2 → q x = 1) ∧
    q.mu ≤ C ∧ q.nu ≤ C ∧
    ∀ (r w : ℝ), 0 ≤ r → (r • q).mu < w →
      Rational (T.kernel w (r • q)) ∧ H1 (K T w (r • q) : A.C) (r • q).nu = 0

theorem potential {C a : ℝ} (cheap : Cheap T C) (ha : 0 ≤ a)
    (hp : p.Regular F) (m : p.mu ≤ 1)
    (flat : ∀ x, p x ≠ 0 → |x.t| ≤ 1/2 ∧ p x = a) :
    ∃ φ : ℝ → ℝ,
      φ 1 - φ 0 ≤ p.energy + (2+C*a)*p.nu + (C*a)*p.mu ∧
      ∀ s t, 0 ≤ s → s < t → t ≤ 1 →
        H0 ((K T 1 (t • p)).grade (K T 1 (s • p))) 0 ≤ φ t - φ s := by
  obtain ⟨-, q, nq, one, mq, vq, ctl⟩ := cheap
  let w := 2+a*q.mu
  let b := a*q.nu
  have uq := Profile.mu_nonneg nq
  have νq := Profile.nu_nonneg nq
  have wide : 1 < w := by dsimp [w]; linarith only [mul_nonneg ha uq]
  refine ⟨fun t ↦ -subchi (K T w (t • p)) b, ?_, ?_⟩
  · have z : (0 : Profile).mu < w := by simpa using zero_lt_one.trans wide
    dsimp only
    rw [one_smul, zero_smul, χK T hp (m.trans_lt wide), χK T (Profile.Regular.zero (F := F)) z]
    simp only [Profile.mu_zero, Profile.nu_zero, Profile.energy_zero, w, b]
    have ν := Profile.nu_nonneg hp.nonneg
    have μ := Profile.mu_nonneg hp.nonneg
    linarith only [mul_nonneg μ ν, mul_nonneg (mul_nonneg ha μ) (sub_nonneg.mpr vq),
      mul_nonneg (mul_nonneg ha ν) (sub_nonneg.mpr mq)]
  intro s t hs st ht
  have rs := hp.smul hs
  have rt := hp.smul (hs.trans st.le)
  have le := Kmono T rs rt (smul_le_smul_of_nonneg_right st.le hp.nonneg) w

  let r := (s*a) • q
  have sa := mul_nonneg hs ha
  have la : s*a ≤ a := mul_le_of_le_one_left ha (st.le.trans ht)
  have nr : 0 ≤ r := smul_nonneg sa nq
  have rn : r.nu ≤ b := by rw [Profile.nu_smul]; exact mul_le_mul_of_nonneg_right la νq
  obtain ⟨rat, van⟩ := ctl (s*a) w sa (by
    rw [Profile.mu_smul]; dsimp [w]; linarith only [mul_le_mul_of_nonneg_right la uq])

  -- Both fit, even their maximum.
  have kw : (t • p ⊔ r).mu ≤ w := by
    have le' : p ≤ a • q := fun x ↦ by
      by_cases hx : p x = 0
      · rw [hx]; exact smul_nonneg ha nq x
      · obtain ⟨i, j⟩ := flat x hx
        simp [j, one x i]
    have tp : t • p ≤ p := by simpa using smul_le_smul_of_nonneg_right ht hp.nonneg
    apply (Profile.mu_mono (sup_le (tp.trans le')
      (smul_le_smul_of_nonneg_right la nq))).trans
    rw [Profile.mu_smul]; dsimp [w]; linarith
  have flat_eq : (t • p) ⊓ r = s • p := by
    ext x
    by_cases hx : p x = 0
    · simp [hx]; exact nr x
    · obtain ⟨i, j⟩ := flat x hx
      simp [j, r, one x i, mul_le_mul_of_nonneg_right st.le ha]

  -- Plateau kernel maps to layer, spanning generically.
  have one_way : K T w r ≤ K T w (s • p) :=
    rat.sat_mono (ratK T rs w)
      (T.kernel_antitone w rs.nonneg (flat_eq.ge.trans inf_le_right))
  have gen : liftCut (K T w (s • p)) ≤ liftCut (K T w (t • p)) ⊔ liftCut (K T w r) := by
    rw [liftK T rs, liftK T rt, K, rat.liftCut_sat,
      ← T.kernel_inf rt.nonneg nr kw, flat_eq]

  apply (grade_widen T rt rs wide.le).trans
  apply (monotone_H0 _ (Profile.nu_nonneg nr)).trans
  rw [neg_sub_neg, ← chi_grade le]
  have h := H1_grade_le_sub le one_way gen r.nu
  rw [van, H1] at h
  apply (sub_nonpos.mp h).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right rn (mass_nonneg _))

end BSD.P7.Rank

end OAI.NumberTheory.BirchSwinnertonDyer
