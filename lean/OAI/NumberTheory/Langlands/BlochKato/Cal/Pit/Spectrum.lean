module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Bias
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Spectral coefficients

At a split vertical flag f, the ratio cycl(f⁻¹) lifts; it is
the normalized prime. Characteristic coefficients for biased
representations at f and f⁻¹ also lift, after paying a fixed power
of that ratio. This is where the tint Match hypotheses are used.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open _root_.Filter


section Matrix
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}

def chord (A : Tabloid n R) (m : ℕ) := A.charpoly.coeff (n-m)

lemma chord_map (f : R →+* S) (A : Tabloid n R) (m) :
    f (chord A m) = chord (A.map f) m := by
  simp [chord, Matrix.charpoly_map]

lemma chord_scale (A : Tabloid n R) (c : R) {m} (h : m ≤ n) :
    chord (c • A) m = c^m * chord A m := by
  have t : m ≤ Fintype.card (Fin n) := by simpa
  unfold chord
  rw [show n-m = Fintype.card (Fin n)-m by simp,
    Matrix.charpoly_coeff_eq_sum_minors _ m t,
    Matrix.charpoly_coeff_eq_sum_minors _ m t,
    mul_left_comm (c^m), Finset.mul_sum _ _ (c^m)]
  refine congrArg _ (Finset.sum_congr rfl fun s hs => ?_)
  rw [Matrix.submatrix_smul,Pi.smul_apply,Pi.smul_apply,Matrix.det_smul,
    Fintype.card_coe,(Finset.mem_powersetCard.mp hs).2]

lemma trace_chord [NeZero n] (A : Tabloid n R) :
    A.trace = -chord A 1 := by simp [Matrix.trace_eq_neg_charpoly_coeff,chord]

end Matrix

variable {D : Hub}

/-- Signal pays exactly. -/
def Priced (s : ∀ k, Sig D k) :=
  ∃ x, Good D x ∧ ∀ᶠ k in home.f, signed D k (x k) = s k

def claim {k} (s : Sig D k) : D.R :=
  Function.invFun D.active s.2

lemma claim_signed {k} (x : D.R) :
    claim (signed D k x) = x :=
  Function.leftInverse_invFun D.active_injective x

namespace Priced
variable {s t : ∀ k, Sig D k}

lemma claims (h : Priced s) : Good D (fun k => claim (s k)) :=
  let ⟨_,g,e⟩ := h
  g.congr (e.mono fun _ b => by beta_reduce; rw [← b,claim_signed])

lemma aliasing {p} (h : Priced s) :
    Alias (folio D) p (fun k => doubled D k (claim (s k))) s := by
  refine (Alias.doubled h.claims).signal ?_
  obtain ⟨_,_,e⟩ := h
  exact e.mono fun _ b => by rw [← b,claim_signed]

lemma congr (h : Priced s) (a : ∀ᶠ k in home.f, s k = t k) : Priced t :=
  let ⟨x,g,e⟩ := h
  ⟨x,g,(e.and a).mono fun _ ⟨b,c⟩ => b.trans c⟩

lemma mul (h : Priced s) (l : Priced t) : Priced (fun k => s k * t k) :=
  let ⟨_,g,e⟩ := h
  let ⟨_,g',e'⟩ := l
  ⟨_,g.mul g',(e.and e').mono fun _ ⟨b,c⟩ => by rw [map_mul,b,c]⟩

lemma neg (h : Priced s) : Priced (fun k => -s k) :=
  let ⟨_,g,e⟩ := h
  ⟨_,g.neg,e.mono fun _ b => by rw [map_neg,b]⟩

lemma pow (h : Priced s) (n : ℕ) : Priced (fun k => s k ^ n) :=
  let ⟨_,g,e⟩ := h
  ⟨_,g.pow n,e.mono fun _ b => by rw [map_pow,b]⟩

end Priced

/-- Local recipe for Priced. Amount paying factors through a regular
coefficient times an integral factor. Amount roomful uniformly. -/
def Offers {k} (s : Sig D k) (a : D.R) (R : ℝ) :=
  ∃ z : D.R, IsIntegral ℤ z.val ∧ signed D k (a*z) = s ∧
    ∀ σ : ArchOf D, ‖ocular σ (a*z)‖ ≤ R

lemma pay {s : ∀ k, Sig D k} {a R} (g : Entry a)
    (r : home.M 0.813 R)
    (h : ∀ᶠ k in home.f, Offers (s k) (a k) (R k)) :
    Priced s := by
  have b (σ : ArchOf D) : Room (fun k => ocular σ (claim (s k))) :=
    r.lower (h.mono fun _ ⟨_,_,e,l⟩ =>
      ⟨norm_nonneg _, by beta_reduce; rw [← e,claim_signed]; exact l σ⟩)
  refine ⟨fun k => claim (s k),⟨?_,b D.σ⟩,
    h.mono fun _ ⟨_,_,e,_⟩ => by beta_reduce; rw [← e,claim_signed]⟩
  refine (show Entry _ from ⟨?_,fun σ => (b σ).high⟩)
  obtain ⟨C,c⟩ := g.cleared
  refine ⟨C,(c.and h).mono fun _ ⟨⟨n,l,f⟩,⟨_,i,e,_⟩⟩ => ⟨n,l,?_⟩⟩
  rw [← e,claim_signed,Cleared,MulMemClass.coe_mul, ← mul_assoc]
  exact IsIntegral.mul f i

variable {μ : Mission} {k : ℕ}

abbrev rpm (f : Point μ k) := cycl f⁻¹

def speed (μ : Mission) (k) (Y : ℤ) (p : Nat.Primes) :=
  gain μ k (2 * -Y) * (p.val : μ.D.R)

def Flag (Y : ℤ) (p : Nat.Primes) (f : Point μ k) :=
  p ∈ μ.C.split ∧ ∃ w : Phase (μ.C.G k) p, f = read μ Y (μ.C.flag k w)

namespace Flag

variable {Y p} {f : Point μ k}

lemma timed (h : Flag Y p f) :
    theta f = -logPrime p + Y * radius μ k := by
  obtain ⟨_,_,rfl⟩ := h
  rfl

lemma biased (h : Flag Y p f) : bias f = Y := by
  obtain ⟨_,_,rfl⟩ := h
  rfl

lemma labels (h : Flag Y p f) :
    ∃ l, sealant f⁻¹ = μ.C.label k (l * μ.C.phi k p * l⁻¹) ∧
      timbre f⁻¹ = μ.C.tr k (l * μ.C.phi k p * l⁻¹) := by
  obtain ⟨s,w,rfl⟩ := h
  have a : Masked μ (μ.C.flag k w) := μ.C.paint_flag k w s
  refine ⟨w.val.2,?_,?_⟩
  · change (sealant (read ..))⁻¹ = _
    rw [read_sealant a,Reel.record,inv_inv]
    rfl
  · change (timbre (read ..))⁻¹ = _
    rw [read_timbre a,inv_inv]
    rfl


lemma prime_mark (h : Flag Y p f) :
    (gloss f⁻¹).val = ↑(p : ℕ) := by
  obtain ⟨l,a,_⟩ := h.labels
  rw [gloss,a,map_mul,map_mul,map_inv,map_mul,map_mul,map_inv,
    mul_comm (μ.P.F.omega k (μ.C.label k l)), mul_assoc,mul_inv_cancel,mul_one]
  exact μ.valid.film k p h.1.1

lemma arch_speed (h : Flag Y p f) (σ : μ.D.R →+* ℂ) :
    σ (speed μ k Y p) = aura (-theta f) := by
  rw [speed,map_mul,gain_map,map_natCast,h.timed]
  have e : -(-logPrime p + Y * radius μ k) =
      ((2 * -Y : ℤ) : ℝ) * radius μ k / 2 + logPrime p := by push_cast; ring
  rw [e,aura_add]
  unfold aura
  rw [logPrime,
    Real.exp_log (by exact_mod_cast p.prop.pos), Complex.ofReal_natCast]

lemma matches_speed (h : Flag Y p f) :
    signed μ.D k (speed μ k Y p) = rpm f := by
  refine Prod.ext ?_ (h.arch_speed μ.D.active)
  change μ.D.red k (speed ..) = μ.D.red k (gain μ k (2 * -bias f)) * (gloss f⁻¹).val
  rw [h.biased,h.prime_mark,speed,map_mul,map_natCast]

lemma rpm_prime (h : Flag 0 p f) : rpm f = (p.val : Sig μ.D k) := by
  rw [← h.matches_speed]
  simp [speed,gain_zero]

lemma rpm_unit (f : Point μ k) : IsUnit (rpm f) := IsUnit.map cycl (Group.isUnit _)

lemma offers (h : Flag Y p f) :
    Offers (rpm f) (gain μ k (2 * -Y)) (Real.exp (-theta f)) := by
  refine ⟨p.val,by rw [Subring.coe_natCast]; exact isIntegral_natCast ..,
    h.matches_speed, fun σ => ?_⟩
  rw [← speed, h.arch_speed, aura_norm]

end Flag

/-- The geometric or arithmetic half of the spectral test. -/
def Part (p : Nat.Primes) (g : Point μ k) :=
  ∃ t l, sealant g = μ.C.label k l ∧ timbre g = μ.C.tr k l ∧
    theta g = t + bias g * radius μ k ∧
    ∀ r, (μ.P.τ r).Match μ.d p t k l

lemma Flag.arith {Y p} {f : Point μ k} (h : Flag Y p f) :
    Part p f⁻¹ := by
  obtain ⟨l,a,b⟩ := h.labels
  refine ⟨logPrime p, _, a,b,?_,fun r => (μ.valid.tint r).forward h.1 k l⟩
  rw [theta_inv, h.timed,show bias f⁻¹ = -bias f by rfl,h.biased]
  push_cast
  ring

lemma Flag.geom {Y p} {f : Point μ k} (h : Flag Y p f) :
    Part p f := by
  obtain ⟨l,a,b⟩ := h.labels
  refine ⟨-logPrime p, (l * μ.C.phi k p * l⁻¹)⁻¹, ?_,?_,by rw [h.timed,h.biased],
    fun r => (μ.valid.tint r).backward h.1 k l⟩
  · rw [map_inv, ← a]
    exact (inv_inv _).symm
  · rw [map_inv, ← b]
    exact (inv_inv _).symm

abbrev rootLift (μ : Mission) (r : μ.P.R) (k) (B) :=
  gain μ k ((μ.P.τ r).w * B)

abbrev pct (μ : Mission) (r : μ.P.R) (m : ℕ) (x : ℝ) :=
  2^(μ.P.n r) * Real.exp ((m * (μ.P.τ r).w / 2) * x)

/-- Unpaid chord. -/
lemma Part.gives {p} {g : Point μ k} (h : Part p g)
    (r) {m} (l : m ≤ μ.P.n r) :
    ∃ z : μ.D.R, IsIntegral ℤ (((p.val : μ.D.R)^μ.d * z).val) ∧
      signed μ.D k ((rootLift μ r k (bias g))^m * z) = chord (plate (some r) g) m ∧
      ∀ σ : ArchOf μ.D,
        ‖ocular σ ((rootLift μ r k (bias g))^m * z)‖ ≤ pct μ r m (theta g) := by
  obtain ⟨t,a,s,e,u,v⟩ := h
  obtain ⟨P,W,A,I,H⟩ := v r
  refine ⟨P.coeff (μ.P.n r-m), by simpa using I (μ.P.n r-m), ?_,?_⟩
  · refine Prod.ext ?_ ?_
    · change μ.D.red k _ = bib _ _ _
      rw [map_mul,map_pow,← Polynomial.coeff_map, W,chord_map,plate_word,chord_scale _ _ l,s]
      rfl
    · have ep : (plate (some r) g).map (blur _ _) =
          μ.D.active (rootLift μ r k (bias g)) • (μ.P.τ r).rep t (μ.C.tr k a) := by
        rw [plate_arch,e,u,rootLift,gain_map,Reel.Tint.rep,← complex_smul,
          ← mul_smul]
        have o : (wash μ (some r)).w * (t + bias g * radius μ k) / 2 =
            (((μ.P.τ r).w * bias g : ℤ) : ℝ) * radius μ k / 2 +
            (μ.P.τ r).w * t / 2 := by
          rw [wash]; push_cast; ring
        rw [o,aura_add]; rfl
      change μ.D.active ((rootLift μ r k (bias g))^m * P.coeff (μ.P.n r-m)) = blur _ _ _
      rw [map_mul,map_pow,← Polynomial.coeff_map,A,chord_map,ep,chord_scale _ _ l]
      rfl
  · intro σ
    rw [map_mul,map_pow,norm_mul,norm_pow,rootLift,gain_map,aura_norm,u]
    refine (mul_le_mul_of_nonneg_left (H σ _) (by positivity)).trans ?_
    rw [Nat.cast_sub l, pct, mul_left_comm, ← Real.exp_nat_mul, ← Real.exp_add]
    apply le_of_eq
    congr 2
    push_cast
    ring
where
  complex_smul (x : ℝ) (M : Tabloid (μ.P.n r) ℂ) :
      (x : ℂ) • M = x • M := by simp

lemma Flag.chord_offer {Y p} {f : Point μ k} (h : Flag Y p f)
    {g : Point μ k} (b : Part p g)
    (r) {m} (l : m ≤ μ.P.n r) :
    Offers (rpm f ^ μ.d * chord (plate (some r) g) m)
      (gain μ k (2 * -Y) ^ μ.d * (rootLift μ r k (bias g))^m)
      (Real.exp (-theta f) ^ μ.d * pct μ r m (theta g)) := by
  obtain ⟨z,i,e,u⟩ := b.gives r l
  refine ⟨_, i,?_,?_⟩
  · rw [mul_mul_mul_comm, ← mul_pow, ← speed, map_mul,map_pow,h.matches_speed,e]
  · intro σ
    rw [mul_mul_mul_comm, ← mul_pow, ← speed, map_mul,map_pow,h.arch_speed,norm_mul,norm_pow,aura_norm]
    exact mul_le_mul_of_nonneg_left (u σ) (by positivity)

/-- Axis spectra on path. Bias constant, normalized pitch affordable. -/
def Notes (f : ∀ k, Point μ k) :=
  Muted f ∧ ∃ Y, ∀ᶠ k in home.f, ∃ p, Flag Y p (f k)

namespace Notes

variable {f : ∀ k, Point μ k}

lemma priced (h : Notes f) : Priced (fun k => rpm (f k)) := by
  obtain ⟨m,Y,e⟩ := h
  have r : home.M 0.813 (fun k => Real.exp (-theta (f k))) := by simpa using m (-1)
  exact pay (gain_entry μ _) r (e.mono fun _ ⟨_,l⟩ => l.offers)

end Notes

inductive Turn
| face
| back

def Turn.flip {G : Type} [Inv G] : Turn → G → G
| .face => id
| .back => Inv.inv

lemma Muted.turn {g : ∀ k, Point μ k} (h : Muted g) (s : Turn) :
    Muted (fun k => s.flip (g k)) := by
  cases s
  · exact h
  · exact h.inv

lemma Flag.orient {Y p} {f : Point μ k} (h : Flag Y p f) (s : Turn) :
    Part p (s.flip f) ∧ bias (s.flip f) =
      (s.flip (Multiplicative.ofAdd Y)).toAdd := by
  cases s
  · exact ⟨h.geom,h.biased⟩
  · exact ⟨h.arith,congrArg Neg.neg h.biased⟩

namespace Notes

variable {f : ∀ k, Point μ k}

lemma base (h : Notes f) (s : Turn) (r) {m} (l : m ≤ μ.P.n r) :
    Priced (fun k => rpm (f k) ^ μ.d * chord (plate (some r) (s.flip (f k))) m) := by
  obtain ⟨b,Y,e⟩ := h
  have i : Entry (fun k => gain μ k (2 * -Y) ^ μ.d *
      (rootLift μ r k (s.flip (Multiplicative.ofAdd Y)).toAdd)^m) :=
    ((gain_entry ..).pow _).mul ((gain_entry ..).pow _)
  have t : home.M 0.813 (fun k => Real.exp (-theta (f k))) := by simpa using b (-1)
  have v : home.M 0.813 (fun k =>
      Real.exp (-theta (f k)) ^ μ.d * pct μ r m (theta (s.flip (f k)))) :=
    (t.pow _).mul ((Run.M.const _).mul (b.turn s _))
  refine pay i v ?_
  filter_upwards [e] with k ⟨p,h⟩
  obtain ⟨a,d⟩ := h.orient s
  rw [← d]
  exact h.chord_offer a r l

lemma plus (h : Notes f) (s : Turn) (r) {m} (l : m ≤ μ.P.n r) {N} (t : μ.d ≤ N) :
    Priced (fun k => rpm (f k) ^ N * chord (plate (some r) (s.flip (f k))) m) :=
  ((h.priced.pow (N-μ.d)).mul (h.base s r l)).congr
    (.of_forall fun _ => by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel t])

lemma trace (h : Notes f) (r : Face μ) {N} (t : μ.d ≤ N) :
    Priced (fun k => rpm (f k) ^ N * (plate r (f k)⁻¹).trace) := by
  cases r with
  | none =>
    refine (h.priced.pow N).congr (.of_forall fun k => ?_)
    have e : rank μ none = 1 := rfl
    rw [plate_none,Matrix.trace_one,Fintype.card_fin,e,Nat.cast_one,mul_one]
  | some r =>
    exact (h.plus .back r (m := 1) (NeZero.pos (μ.P.n r)) t).neg.congr
      (.of_forall fun _ => by rw [trace_chord,mul_neg]; rfl)

end Notes


end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
