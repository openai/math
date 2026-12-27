module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Corr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Symbol
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Acts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Approx

/-!
# Kummer graph for raw modular symbols

A graph between bounded-power symbols and power classes, realized
by packets of meromorphic roots. Here we prove formal compatibilities
and uniqueness (symbol determines class).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Auto

open GF E
open OnePoint

variable {p : Nat.Primes} {m : ℕ} {U V : Level}

def Power (p : Nat.Primes) (m : ℕ) : Prop := ∃ n : ℕ, m = p.val^n

lemma Power.pos (h : Power p m) : 0 < m := by
  obtain ⟨n,rfl⟩ := h
  exact pow_pos p.prop.pos _

section phase

private lemma represents (x : PMod p) :
    ∃ n k : ℕ, x = k • PMod.gen n := by
  obtain ⟨n,hn⟩ := PMod.exists_killed x
  obtain ⟨i,rfl⟩ := (PMod.killed_iff_range ..).mp hn
  refine ⟨n,i.val,?_⟩
  rw [← PMod.ι_one, ← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

private def valPhase (p : Nat.Primes) (n k : ℕ) : ℂ :=
  GF.qp (p.val^n) 1 ^ k

private lemma liftGen (a b k : ℕ) :
    k • (PMod.gen a : PMod p) = (k * p.val^b) • PMod.gen (a+b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, ← mul_assoc, mul_smul, ← Nat.add_assoc, PMod.gen_succ]
    exact ih

private lemma liftPhase (p : Nat.Primes) (a b k : ℕ) :
    valPhase p a k = valPhase p (a+b) (k * p.val^b) := by
  unfold valPhase
  rw [pow_add, mul_comm k, pow_mul]
  congr 1
  unfold GF.qp Function.Periodic.qParam
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  have : (p.val : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  field_simp

private lemma phase_inj_aux (a b k l : ℕ) :
    valPhase p a k = valPhase p b l ↔ k • (PMod.gen a : PMod p) = l • PMod.gen b := by
  rw [liftPhase p a b, liftPhase p b a l, liftGen a b, liftGen b a l, Nat.add_comm b a]
  generalize a+b=n; generalize k * _ = k'; generalize l * _ = l'
  rw [← PMod.ι_one, ← map_nsmul, ← map_nsmul, (PMod.ι_injective _).eq_iff]
  simp only [nsmul_eq_mul, mul_one]
  rw [valPhase,valPhase, ← GF.root_nat, ← GF.root_nat, (GF.root_injective _).eq_iff]

@[no_expose] def phase (x : PMod p) : ℂ :=
  valPhase p (represents x).choose (represents x).choose_spec.choose

lemma phase_gen (n k : ℕ) :
    phase (k • PMod.gen n : PMod p) = GF.qp (p.val^n) 1 ^ k := by
  change valPhase .. = valPhase p n k
  rw [phase_inj_aux]
  exact (represents _).choose_spec.choose_spec.symm

lemma phase_injective : Function.Injective (phase (p := p)) := by
  intro x y
  obtain ⟨a,k,rfl⟩ := represents x
  obtain ⟨b,l,rfl⟩ := represents y
  rw [phase_gen, phase_gen]
  exact (phase_inj_aux ..).mp

@[simp] lemma phase_zero : phase (0 : PMod p) = 1 := by
  simpa using phase_gen (p := p) 0 0

@[simp] lemma phase_add (x y : PMod p) : phase (x+y) = phase x * phase y := by
  obtain ⟨a,k,rfl⟩ := represents x
  obtain ⟨b,l,rfl⟩ := represents y
  rw [liftGen a b, liftGen b a l, Nat.add_comm b a, ← add_smul, phase_gen, phase_gen, phase_gen, pow_add]

lemma phase_ne_zero (x : PMod p) : phase x ≠ 0 :=
  left_ne_zero_of_mul (b := phase (-x)) (by rw [← phase_add, add_neg_cancel, phase_zero]; simp)

@[simp] lemma phase_neg (x : PMod p) : phase (-x) = (phase x)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (by rw [← phase_add, add_neg_cancel, phase_zero])).symm

@[simp] lemma norm_phase (x : PMod p) : ‖phase x‖ = 1 := by
  obtain ⟨a,k,rfl⟩ := represents x
  rw [phase_gen, norm_pow, (GF.qp_primitive _).norm'_eq_one, one_pow]
  exact NeZero.ne _

lemma phase_nsmul (x : PMod p) (n : ℕ) : phase (n • x) = phase x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, phase_add, ih, pow_succ]

lemma phase_sum {ι : Type*} (s : Finset ι) (f : ι → PMod p) :
    phase (∑ i ∈ s, f i) = ∏ i ∈ s, phase (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, phase_add, ih]

lemma Power.phase_of_root (hm : Power p m) {L : Type*} [Field L] [Algebra ℂ L]
    {u : L} (hu : u^m = 1) : ∃ x : PMod p, algebraMap ℂ L (phase x) = u := by
  obtain ⟨a,rfl⟩ := hm
  have h := (GF.qp_primitive (p.val^a)).map_of_injective (algebraMap ℂ L).injective
  obtain ⟨k, -, hk⟩ := h.eq_pow_of_pow_eq_one hu
  exact ⟨k • PMod.gen a, by rw [phase_gen, map_pow, hk]⟩

end phase

/-- Meromorphic evaluation of a tuple. -/
def readAt (t : G) : E U →ₐ[ℂ] Mer := F.mer.comp (eval t)

lemma readAt_def (t : G) (f : E U) : readAt t f = F.mer (eval t f) := rfl

lemma readAt_rat (f : E U) (s : GQ) (t : G) :
    readAt (ratG s * t) f = Mer.slash s⁻¹ (readAt t f) := by
  simp only [readAt_def, eval_rat, F.mer_slash]

lemma readAt_fixed (f : E U) (t : G) {u : G} (hu : u ∈ U.sub) :
    readAt (t * u) f = readAt t f := by
  rw [readAt_def, readAt_def, eval_fixed _ _ hu]

structure Stem (m : ℕ) (f : E U) (x : Raw (PMod p))
    (h : G → OnePoint ℚ → Mer) : Prop where
  covariant (r : GQ) (t : G) (a) : h (ratG r * t) (r • a) = Mer.slash r⁻¹ (h t a)
  level (t : G) {u : G} (hu : u ∈ U.sub) (a) : h (t * u) a = h t a
  root (t a) : h t a ^ m = readAt t f
  nonzero (t a) : h t a ≠ 0
  reads (t a b) : algebraMap ℂ Mer (phase (x t a b)) = h t a / h t b

/-- The dictionary relation. -/
def Links (x : Raw (PMod p)) (y : Kummer m U) : Prop :=
  ∃ f : E U, y.Rep f ∧ ∃ h, Stem m f x h

namespace Links

variable {x : Raw (PMod p)} {y : Kummer m U}

lemma fixed (h : Links x y) : Fixed U x := by
  obtain ⟨_,_,_,s⟩ := h
  intro u hu
  refine Raw.ext fun t a b => ?_
  apply phase_injective
  apply (algebraMap ℂ Mer).injective
  simp [s.reads, s.level _ hu]

lemma killed (h : Links x y) : m • x = 0 := by
  obtain ⟨f,r,_,s⟩ := h
  refine Raw.ext fun t a b => ?_
  rw [Raw.smul_apply, Raw.zero_apply]
  apply phase_injective
  apply (algebraMap ℂ Mer).injective
  have hv : readAt t f ≠ 0 := (r.isUnit.map (readAt t)).ne_zero
  rw [phase_nsmul, phase_zero, map_pow, map_one, s.reads, div_pow,
      s.root, s.root, div_self hv]

lemma zero : Links (0 : Raw (PMod p)) (0 : Kummer m U) := by
  refine ⟨1, .zero, fun _ _ => 1, ?_⟩
  constructor <;> simp

lemma add {x' : Raw (PMod p)} {y' : Kummer m U}
    (h : Links x y) (h' : Links x' y') : Links (x+x') (y+y') := by
  obtain ⟨f,r,v,s⟩ := h
  obtain ⟨f',r',v',s'⟩ := h'
  refine ⟨f*f', r.add r', fun t a => v t a * v' t a, ?_⟩
  constructor
  · intros; rw [s.covariant,s'.covariant,map_mul]
  · intro _ _ hu _; rw [s.level _ hu,s'.level _ hu]
  · intros; rw [mul_pow,s.root,s'.root,map_mul]
  · intros; exact mul_ne_zero (s.nonzero _ _) (s'.nonzero _ _)
  · intros; rw [Raw.add_apply, phase_add, map_mul, s.reads, s'.reads, div_mul_div_comm]

lemma neg (h : Links x y) : Links (-x) (-y) := by
  obtain ⟨f,r,v,s⟩ := h
  let g := r.isUnit.unit⁻¹
  have fg : f * g.val = 1 := r.isUnit.unit.mul_inv
  have rg : (-y).Rep g.val := by
    apply (Kum.rep_iff g).mpr
    simp [g,r.eq]
  refine ⟨g.val, rg, fun t a => (v t a)⁻¹, ?_⟩
  constructor
  · intros; rw [s.covariant, map_inv₀]
  · intro _ _ hu _; rw [s.level _ hu]
  · intro t a; rw [inv_pow,s.root]; exact inv_eq_of_mul_eq_one_right (by rw [← map_mul, fg, map_one])
  · intro t a; exact inv_ne_zero (s.nonzero t a)
  · intros; rw [Raw.neg_apply, phase_neg, map_inv₀, s.reads, inv_div']

lemma sub {x' : Raw (PMod p)} {y' : Kummer m U}
    (h : Links x y) (h' : Links x' y') : Links (x-x') (y-y') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma zsmul (h : Links x y) (n : ℤ) : Links (n • x) (n • y) := by
  induction n using Int.induction_on with
  | zero => simpa using zero (p := p) (m := m) (U := U)
  | succ _ ih => rw [add_smul, add_smul, one_smul,one_smul]; exact ih.add h
  | pred _ ih => rw [sub_smul, sub_smul, one_smul,one_smul]; exact ih.sub h

lemma shift (h : Links x y) {g : G} (hg : Shift U V g) :
    Links (g • x) (Kum.map (shift g hg) y) := by
  obtain ⟨f,r,v,s⟩ := h
  refine ⟨_, r.map _, fun t => v (t*g), ?_⟩
  constructor
  · simp [mul_assoc,s.covariant]
  · intro t u hu a
    simpa [mul_assoc] using s.level (t*g) (hg _ hu) a
  · simp [s.root,readAt_def]
  · exact fun t a => s.nonzero _ _
  · simp [s.reads]

lemma pull (h : Links x y) (le : V ≤ U) : Links x (Kum.map (pull le) y) := by
  have he : E.shift 1 (.one le) = E.pull le := AlgHom.ext fun _ => ext' (by simp)
  simpa [he] using h.shift (.one le)

lemma deck (h : Links x y) {g : G} (hg : g ∈ Subgroup.normalizer U.sub) :
    Links (g • x) (Kum.map (deck g hg) y) := by
  rw [Kum.map_congr (E.deck g hg) (E.shift g (.normal hg)) (deck_eq_shift _ _)]
  exact h.shift (.normal hg)

lemma up {n : ℕ} (h : Links x y) (e : m ∣ n) :
    Links x (Kum.up e y) := by
  obtain ⟨f,r,v,s⟩ := h
  refine ⟨_, r.up e, v, ⟨s.covariant,s.level, ?_, s.nonzero,s.reads⟩⟩
  intro t a
  rw [map_pow, ← s.root t a, ← pow_mul, Nat.mul_div_cancel' e]

lemma transfer {ι : Type} [Fintype ι] {g : ι → G} (h : Links x y) (c : Corr U V g) :
    Links (∑ i, g i • x) (Kum.map c.prod y) := by
  obtain ⟨f,r,v,s⟩ := h
  refine ⟨_, r.map _, fun t a => ∏ i, v (t*g i) a, ?_⟩
  constructor
  · simp [mul_assoc,s.covariant]
  · intro t u hu a
    obtain ⟨e,he⟩ := c.perm hu
    exact Fintype.prod_equiv e _ _ (fun i => by
      simpa [mul_assoc] using s.level (t * g (e i)) (he i) a)
  · intro t a
    simp [← Finset.prod_pow, s.root, readAt_def, c.eval_prod]
  · intro t a; exact Finset.prod_ne_zero_iff.mpr fun _ _ => s.nonzero _ _
  · intro t a b
    simp [phase_sum, s.reads, Finset.prod_div_distrib]

lemma rep (h : Links x y) (hm : 0 < m) {g : E U} (r : y.Rep g) : ∃ v, Stem m g x v := by
  obtain ⟨f,rf,v,s⟩ := h
  obtain ⟨b,rfl⟩ := (r.eq_iff rf).mp rfl
  have ub : IsUnit b := (isUnit_pow_iff hm.ne').mp (isUnit_of_mul_isUnit_left r.isUnit)
  have ne (t) := (ub.map (readAt t)).ne_zero
  refine ⟨fun t a => readAt t b * v t a, ?_⟩
  constructor
  · intros; rw [readAt_rat,s.covariant,map_mul]
  · intro _ _ hu _; rw [readAt_fixed _ _ hu,s.level _ hu]
  · intros; rw [mul_pow,s.root,map_mul,map_pow]
  · exact fun t a => mul_ne_zero (ne _) (s.nonzero _ _)
  · intro t a b
    rw [s.reads, mul_div_mul_left _ _ (ne _)]

/-- Formula for periods from any root; in particular links of the zero class
are boundary. -/
lemma period (h : Links x y) (hm : Power p m)
    {f : E U} (hf : y.Rep f)
    {t : G} {w : Mer} (hw : w ^ m = readAt t f)
    (a : OnePoint ℚ) (r : GQ) (hr : t⁻¹ * (ratG r * t) ∈ U.sub) :
    Mer.slash r w = algebraMap ℂ Mer (phase (x t a (r • a))) * w := by
  obtain ⟨v,s⟩ := h.rep hm.pos hf
  -- h_{ra} = slash r⁻¹ h_a; thus slash r h_{ra}=h_a
  have ha : v t (r • a) = Mer.slash r⁻¹ (v t a) := by
    rw [← s.covariant]
    simpa using (s.level t hr _).symm
  obtain ⟨z,hz⟩ := hm.phase_of_root (u := w / v t (r • a)) (by
    rw [div_pow,hw,s.root]
    exact div_self (hf.isUnit.map _).ne_zero)
  rw [← (eq_div_iff (s.nonzero _ _)).mp hz, map_mul, AlgEquiv.commutes, s.reads,
      mul_left_comm (_ / _), div_mul_cancel₀ _ (s.nonzero _ _), ha, ← Mer.slash_mul,
      inv_mul_cancel, Mer.slash_one]

lemma boundary (h : Links x (0 : Kummer m U)) (hm : Power p m)
    (t : G) (a : OnePoint ℚ) (r : GQ) (hr : t⁻¹ * (ratG r * t) ∈ U.sub) :
    x t a (r • a) = 0 := by
  apply phase_injective
  apply (algebraMap ℂ Mer).injective
  simpa using (h.period hm .zero (t := t) (w := 1) (by simp) a r hr).symm

end Links

open scoped MatrixGroups

/-- Make a tuple from integral tags and growth. -/
lemma from_compact (w : Khat → Mer)
    (hc : ∀ γ k, w (Khat.int γ * k) = Mer.slash ((GQ.int γ)⁻¹) (w k))
    (hu : ∀ k, ∀ u ∈ U.compact, w (k * u) = w k)
    (hg : ∀ k, (w k).Growth) :
    ∃ f : E U, ∀ k, readAt (includeG k) f = w k := by
  obtain ⟨N,hN,hle⟩ := U.exists_principal_le
  have : NeZero N := ⟨hN⟩
  have hs (γ k) : Mer.slash (GQ.int γ) (w k) = w ((Khat.int γ)⁻¹ * k) := by
    simpa using (hc γ⁻¹ k).symm
  have hm (k) : (w k).IsModular := by
    refine ⟨⟨N,NeZero.pos _, fun γ hγ => ?_⟩, fun γ => by rw [hs]; apply hg⟩
    rw [hs]
    have h : k⁻¹ * ((Khat.int γ)⁻¹ * k) ∈ U.compact := by
      apply Level.compact_mono hle
      simp [Level.mem_principal, red_int, (GF.mem_gamma _).mp hγ]
    simpa using hu k _ h
  let z (k) := F.mk (w k) (hm k)
  have h : Coherent U z := by
    constructor
    · intro γ k; exact F.ext (by simp [z,hc])
    · intro k u h; exact F.ext (by simp [z,hu _ _ h])
  exact ⟨extend _ _ h, fun k => by simp [readAt_def,z]⟩

lemma Stem.growth {x : Raw (PMod p)} {f : E U} {v}
    (h : Stem m f x v) (hm : 0 < m) (t a) :
    (v t a).Growth := by
  apply Mer.Growth.of_pow hm
  rw [h.root, readAt_def]
  exact (eval t f).modular.growth

namespace Links

variable {x : Raw (PMod p)} {y : Kummer m U}

lemma of_zero (hm : 0 < m) (h : Links (0 : Raw (PMod p)) y) : y = 0 := by
  obtain ⟨f,r,v,s⟩ := h
  have same (t a b) : v t a = v t b := by
    exact (div_eq_one_iff_eq (s.nonzero t b)).mp (by rw [← s.reads]; simp)
  obtain ⟨g,hg⟩ := from_compact (U := U) (fun k => v (includeG k) ∞)
    (fun γ k => by
      rw [map_mul, ← rat_int, ← s.covariant]
      exact same ..)
    (fun k u hu => by rw [map_mul]; exact s.level _ hu _)
    (fun k => s.growth hm _ _)
  refine r.zero_iff.mpr ⟨g, E.ext fun k => F.ext ?_⟩
  change readAt _ (g^m) = readAt _ f
  rw [map_pow,hg,s.root]

lemma unique {z : Kummer m U} (h : Links x y) (k : Links x z) (hm : 0 < m) : y = z :=
  sub_eq_zero.mp (of_zero (p := p) hm (by simpa using h.sub k))

end Links

lemma stem_global (hm : Power p m) {f : E U} (hf : IsUnit f) (v : G → OnePoint ℚ → Mer)
    (hc : ∀ r t a, v (ratG r * t) (r • a) = Mer.slash r⁻¹ (v t a))
    (hu : ∀ t, ∀ u ∈ U.sub, ∀ a, v (t * u) a = v t a)
    (hr : ∀ t a, v t a ^ m = readAt t f) :
    ∃ x : Raw (PMod p), Stem m f x v := by
  have ne (t) := (hf.map (readAt t)).ne_zero
  have nv (t a) : v t a ≠ 0 := by
    intro h
    exact ne t (by rw [← hr t a, h, zero_pow hm.pos.ne'])
  choose φ eq using fun t a b => hm.phase_of_root (u := v t a / v t b)
    (by rw [div_pow, hr,hr,div_self (ne _)])
  have inj : ∀ α β : PMod p,
      algebraMap ℂ Mer (phase α) = algebraMap ℂ Mer (phase β) → α = β :=
    fun _ _ e => phase_injective ((algebraMap ℂ Mer).injective e)
  refine ⟨⟨φ, ?_, ?_, U, ?_⟩, ⟨hc, fun t _ h => hu t _ h, hr,nv,eq⟩⟩
  · intro t a b c
    apply inj
    rw [phase_add,map_mul,eq,eq,eq,div_mul_div_cancel₀ (nv _ _)]
  · intro r t a b
    apply inj
    rw [eq,hc,hc, ← map_div₀, ← eq, AlgEquiv.commutes]
  · intro u h t a b
    apply inj
    rw [eq,eq,hu _ _ h,hu _ _ h]

lemma stem_compact (hm : Power p m) {f : E U} (hf : IsUnit f) (w : Khat → OnePoint ℚ → Mer)
    (hc : ∀ γ k a, w (Khat.int γ * k) (GQ.int γ • a) = Mer.slash ((GQ.int γ)⁻¹) (w k a))
    (hu : ∀ k, ∀ u ∈ U.compact, ∀ a, w (k * u) a = w k a)
    (hr : ∀ k a, w k a ^ m = readAt (includeG k) f) :
    ∃ (x : Raw (PMod p)) (v : _), Stem m f x v ∧ ∀ k a, v (includeG k) a = w k a := by
  let v := G.extend Level.det_top fun r k a => Mer.slash r⁻¹ (w k (r⁻¹ • a))
  have he (r k a) :
      v (ratG r * includeG k) a = Mer.slash r⁻¹ (w k (r⁻¹ • a)) := by
    unfold v
    rw [G.extend_top_apply]
    intro r k γ
    funext a
    rw [mul_inv_rev, Mer.slash_mul, ← hc, mul_smul, smul_inv_smul]
  suffices ∃ x : Raw (PMod p), Stem m f x v from
    ⟨_,_,this.choose_spec, fun k a => by simpa [Mer.slash_one] using he 1 k a⟩
  apply stem_global hm hf
  · intro r t a
    obtain ⟨s,k,rfl⟩ := t.exists_rat_integral
    rw [← mul_assoc, ← map_mul, he,he, mul_inv_rev, Mer.slash_mul,mul_smul,inv_smul_smul]
  · intro t u h a
    obtain ⟨s,k,rfl⟩ := t.exists_rat_integral
    obtain ⟨l,rfl⟩ := U.le_range h
    rw [mul_assoc, ← map_mul,he,he,hu k l h]
  · intro t a
    obtain ⟨s,k,rfl⟩ := t.exists_rat_integral
    rw [he, ← map_pow,hr,readAt_rat]

lemma same_symbol {x y : Raw (PMod p)}
    (h : ∀ k a b, algebraMap ℂ Mer (phase (x (includeG k) a b)) =
      algebraMap ℂ Mer (phase (y (includeG k) a b))) :
    x = y := by
  refine Raw.ext fun t a b => ?_
  obtain ⟨s,k,rfl⟩ := t.exists_rat_integral
  rw [x.covariance,y.covariance]
  exact phase_injective ((algebraMap ℂ Mer).injective (h ..))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
