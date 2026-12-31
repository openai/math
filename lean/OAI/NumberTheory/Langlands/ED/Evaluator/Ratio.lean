module

public import OAI.NumberTheory.Langlands.AG.SpaceZariski
public import OAI.NumberTheory.Langlands.ED.Cross

/-!
# Ratios on a standard open

Given a width symbol s and a coefficient evaluation F with F(s) invertible,
reconstruct the tower point in D(s), assuming the affine section-fraction
properties. The key is evaluating homogeneous fractions; uses the offsets.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open CategoryTheory AG LineData Division
open Division (Arrow)

variable {d : Type} [Fintype d] [Division] [Laws]
variable {A B : CommAlgCat.{0} K0} {W V U H : Width d}
variable [Curve] [OriginData] [LineData] [Realize] [FiberLaw]
variable {F : Evaluator d A} {x : TE d A} {y : TE d B}

namespace Evaluator

structure Standard (s : Sec d) (y : TE d B) : Prop where
  unit : IsUnit (value y s)
  universal {A : _} (x : TE d A) (hx : IsUnit (value x s)) :
    ∃ φ : B ⟶ A, (TE d).map φ y = x
  write (b : B) :
    ∃ (n : ℕ) (t : Sec d), value y t = b • value y (s ^ n)
  clear (t u : Sec d) (h : value y t = value y u) :
    ∃ n : ℕ, t * s ^ n = u * s ^ n

structure Ready (F : Evaluator d A) (s : Sec d) (y : TE d B) : Prop extends Standard s y where
  positive : s.width.Positive
  coeff : IsUnit (F.coeff 0 s)

def Rep (F : Evaluator d A) (s : Sec d) (y : TE d B) (n : ℕ) (b : B) (a : A) : Prop :=
  ∃ t : Sec d, value y t = b • value y (s ^ n) ∧ F.coeff 0 t = a * F.coeff 0 (s ^ n)

def Graph (F : Evaluator d A) (s : Sec d) (y : TE d B) (b : B) (a : A) : Prop :=
  ∃ n : ℕ, F.Rep s y n b a

variable {s : Sec d} {m n : ℕ} {b b' : B} {a a' : A}

namespace Ready

variable (h : F.Ready s y)

include h

lemma power (n : ℕ) : IsUnit (F.coeff 0 (s ^ n)) :=
  F.coeff_pow_unit h.positive.nonneg h.coeff n

lemma total (b : B) : ∃ a, F.Graph s y b a := by
  obtain ⟨n, t, ht⟩ := h.write b
  obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp (h.power n)
  exact ⟨F.coeff 0 t * z, n, t, ht, by rw [mul_assoc, mul_comm z, hz, mul_one]⟩

lemma mul_rep (p : F.Rep s y m b a) (q : F.Rep s y n b' a') :
    F.Rep s y (m + n) (b * b') (a * a') := by
  obtain ⟨t, ht, ht'⟩ := p
  obtain ⟨u, hu, hu'⟩ := q
  have hw : t.width = (s ^ m).width := congrArg Fiber.width ht
  have hw' : u.width = (s ^ n).width := congrArg Fiber.width hu
  have hn : (s ^ n).width.Nonneg := by
    rw [Sec.w_pow]
    exact nsmul_nonneg _ h.positive.nonneg
  refine ⟨t*u, ?_, ?_⟩
  · rw [pow_add, map_mul, map_mul, ht, hu, smul_mul_assoc, mul_smul_comm, mul_smul]
  · rw [pow_add, coeff_mul, coeff_mul, ht', hw]
    obtain ⟨z, hz⟩ := F.offset (0 + (s ^ m).width) 0 hn
    rw [hz u hw', hz _ rfl, hu']
    ac_rfl

lemma mul (p : F.Graph s y b a) (q : F.Graph s y b' a') :
    F.Graph s y (b*b') (a*a') := by
  obtain ⟨_, p⟩ := p
  obtain ⟨_, q⟩ := q
  exact ⟨_, h.mul_rep p q⟩

lemma step (p : F.Rep s y m b a) (n : ℕ) : F.Rep s y (m+n) b a := by
  have e : F.Rep s y n 1 1 := ⟨s ^ n, by simp⟩
  simpa using h.mul_rep p e

lemma joint (p : F.Graph s y b a) (q : F.Graph s y b' a') :
    ∃ n, F.Rep s y n b a ∧ F.Rep s y n b' a' := by
  obtain ⟨m, p⟩ := p
  obtain ⟨n, q⟩ := q
  exact ⟨_, h.step p n, add_comm n m ▸ h.step q m⟩

lemma unique (p : F.Graph s y b a) (q : F.Graph s y b a') : a = a' := by
  obtain ⟨n, ⟨t, ht, ct⟩, ⟨u, hu, cu⟩⟩ := h.joint p q
  obtain ⟨m, eq⟩ := h.clear t u (ht.trans hu.symm)
  have hw : t.width = (s ^ n).width := congrArg Fiber.width ht
  have hw' : u.width = (s ^ n).width := congrArg Fiber.width hu
  have e := congrArg (F.coeff 0) eq
  rw [coeff_mul, coeff_mul, ct, cu, hw, hw', mul_assoc, mul_assoc,
    ← coeff_mul, ← pow_add] at e
  exact (h.power _).mul_right_cancel e

omit h in
lemma lift_arr (p : F.Rep s y n b a) :
    ∃ t : Arrow 0 (s ^ n).width, (realizeSec t).eval y = b • (s ^ n).global.eval y ∧
      F.coeff 0 ⟨_, t⟩ = a * F.coeff 0 (s ^ n) := by
  obtain ⟨⟨W, t⟩, ht, ct⟩ := p
  obtain rfl : W = (s ^ n).width := congrArg Fiber.width ht
  exact ⟨t, Fiber.mk_injective _ ht, ct⟩

lemma add (p : F.Graph s y b a) (q : F.Graph s y b' a') :
    F.Graph s y (b+b') (a+a') := by
  obtain ⟨n, p, q⟩ := h.joint p q
  obtain ⟨t, ht, ct⟩ := lift_arr p
  obtain ⟨u, hu, cu⟩ := lift_arr q
  refine ⟨n, ⟨_, t+u⟩, ?_, by rw [coeff_add, ct, cu, add_mul]⟩
  change Fiber.mk _ ((realizeSec (t+u)).eval y) = _
  rw [map_add, QC.Sec.eval_add, ht, hu, ← add_smul]
  rfl

omit h in
lemma scalar (r : K0) :
    F.Graph s y (algebraMap K0 B r) (algebraMap K0 A r) := by
  refine ⟨0, ⟨_, r • (s ^ 0).arr⟩, ?_, F.coeff_smul ..⟩
  change Fiber.mk _ ((realizeSec (r • (s ^ 0).arr)).eval y) = _
  rw [map_smul]
  rfl

lemma exists_alg : ∃ φ : B ⟶ A, ∀ b, F.Graph s y b (φ b) := by
  choose f hf using h.total
  refine ⟨CommAlgCat.ofHom {
    toFun := f
    map_zero' := h.unique (hf _) (by simpa using (scalar (F:=F) (s:=s) (y:=y) 0))
    map_one' := h.unique (hf _) (by simpa using (scalar (F:=F) (s:=s) (y:=y) 1))
    map_add' _ _ := h.unique (hf _) (h.add (hf _) (hf _))
    map_mul' _ _ := h.unique (hf _) (h.mul (hf _) (hf _))
    commutes' _ := h.unique (hf _) (scalar _)
  }, hf⟩

omit h [Laws] in
lemma proportional (t s : Sec d) (hw : t.width = s.width)
    (hu : IsUnit (value y s)) : ∃ b : B, value y t = b • value y s := by
  obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨b, hb⟩ := (Fiber.width_eq_zero (value y t * z)).mp (by
    rw [Fiber.width_mul, value_width, hw, ← value_width y s, ← Fiber.width_mul,
      hz, Fiber.width_one])
  exact ⟨b, by rw [← mul_one (value y t), ← hz, mul_comm _ z, ← mul_assoc, ← hb,
    smul_mul_assoc, one_mul]⟩

lemma cross (φ : B ⟶ A) (hp : ∀ b, F.Graph s y b (φ b)) (n : ℕ) :
    F.Cross ((TE d).map φ y) (s ^ n).width := by
  have hu : IsUnit (value y (s ^ n)) := by rw [map_pow]; exact h.unit.pow _
  have step (t : Sec d) (b : B) (ht : value y t = b • value y (s ^ n)) :
      F.coeff 0 t = φ b * F.coeff 0 (s ^ n) := by
    obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp (h.power n)
    have eq : F.coeff 0 t = (F.coeff 0 t * z) * F.coeff 0 (s ^ n) := by
      rw [mul_assoc, mul_comm z, hz, mul_one]
    have e := h.unique (hp b) ⟨n, t, ht, eq⟩
    exact e.symm ▸ eq
  intro t u ht hu'
  obtain ⟨b, hb⟩ := proportional _ _ ht hu
  obtain ⟨c, hc⟩ := proportional _ _ hu' hu
  rw [step _ _ hb, step _ _ hc, ← map_value φ rfl, ← map_value φ rfl,
    hb, hc, Fiber.map_smul, Fiber.map_smul, smul_smul, smul_smul]
  congr 1
  ac_rfl

variable [GeometryLaw]

lemma unit_at (hx : F.Compatible x) : IsUnit (value x s) := by
  obtain ⟨m, hm⟩ := (hx _).reads h.positive.nonneg 0
  rw [hm.2 s rfl, ← one_mul m, ← smul_mul_assoc]
  apply IsUnit.mul _ (hm.unit h.positive.nonneg)
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp h.coeff
  exact isUnit_iff_exists_inv.mpr
    ⟨b • 1, by rw [smul_mul_assoc, one_mul, smul_smul, hb, one_smul]⟩

lemma compatible : ∃! x, F.Compatible x := by
  obtain ⟨φ, hφ⟩ := h.exists_alg
  refine ⟨_, compatible_of_ray h.positive (fun n => Sec.w_pow s n ▸ h.cross φ hφ n), ?_⟩
  intro x hx
  have hu := h.unit_at hx
  obtain ⟨ψ, hψ⟩ := h.universal _ hu
  suffices ψ = φ by exact this ▸ hψ.symm
  ext b
  obtain ⟨n, t, ht, ct⟩ := hφ b
  have e : value x t = ψ b • value x (s ^ n) := by
    rw [← map_value ψ hψ, ht, Fiber.map_smul, map_value]
  have g := hx _ (s ^ n) t rfl (congrArg Fiber.width ht)
  rw [ct, e, mul_comm (φ b), mul_smul] at g
  replace g := (h.power n).smul_left_cancel.mp g
  rw [map_pow] at g
  have ge : (ψ b • (1 : Fiber x)) = φ b • (1 : Fiber x) :=
    (hu.pow n).mul_right_cancel (by simpa [smul_mul_assoc])
  let b' := Fiber.unitFrame x
  change Fiber.mk 0 (ψ b • b'.vec) = Fiber.mk 0 (φ b • b'.vec) at ge
  simpa using congrArg b'.coeff (Fiber.mk_injective _ ge)

end Ready

def HasStandards (d : Type) [Fintype d] : Prop :=
  ∀ s : Sec d, s.width.Positive → ∃ B y, Standard s (B := B) y

variable [GeometryLaw] (h : HasStandards d)

include h

lemma compatible_near (F : Evaluator d A) :
    ZLocal A (fun φ => ∃! x, (F.map φ).Compatible x) := by
  classical
  intro q
  obtain ⟨s, hs, hs'⟩ : ∃ s : Sec d, s.width = 1 ∧ F.coeff 0 s ∉ q.asIdeal := by
    by_contra! g
    exact q.isPrime.one_notMem (F.coeff_induction 0 Width.positive_one.nonneg
      (· ∈ q.asIdeal) q.asIdeal.zero_mem (fun _ _ => q.asIdeal.add_mem)
      (fun a _ => q.asIdeal.mul_mem_left a) g)
  refine ⟨_, hs', fun B φ hu => ?_⟩
  have pos : s.width.Positive := hs.symm ▸ Width.positive_one
  obtain ⟨C, y, hy⟩ := h s pos
  exact Ready.compatible (F:=F.map φ) ⟨hy, pos, hu⟩

lemma compatible_unique {x x' : TE d A} (hx : F.Compatible x) (hy : F.Compatible x') : x = x' := by
  have := GeometryLaw.qcSep d
  exact LocEq.eq ((compatible_near h F).mono fun φ he => he.unique (hx.map φ) (hy.map φ))

lemma compatible_local (F : Evaluator d A) [IsLocalRing A] : ∃ x, F.Compatible x := by
  classical
  obtain ⟨s, hs, hu⟩ := F.exists_coeff_unit Width.positive_one.nonneg 0
  have pos : s.width.Positive := hs.symm ▸ Width.positive_one
  obtain ⟨C, y, hy⟩ := h s pos
  exact (Ready.compatible ⟨hy, pos, hu⟩).exists

theorem compatible (F : Evaluator d A) : ∃! x, F.Compatible x := by
  have := GeometryLaw.qcSep d
  obtain ⟨x, hx⟩ := Zariski.exists_point (fun φ y => (F.map φ).Compatible y)
    (fun ψ _ _ hy => hy.map ψ) (fun hu => compatible_unique h hu)
    ((compatible_near h F).mono fun _ he => he.exists)
  refine existsUnique_of_exists_of_unique ⟨x, ?_⟩ (fun _ _ => compatible_unique h)
  intro H s t hs ht
  refine Fiber.ext_local (ht.trans hs.symm) (fun φ => ?_)
  obtain ⟨y, hy⟩ := compatible_local h (F.map φ)
  obtain rfl := hx φ y hy
  rw [Fiber.map_smul, Fiber.map_smul, map_value, map_value]
  exact hy _ _ _ hs ht

theorem reconstruction {k : Type} [Field k] [Algebra K0 k]
    {R : Type} [CommRing R] [Algebra k R] (p : Framed k d R) : ∃! x, ∃ b, p.Matches x b := by
  simpa only [Framed.compatible_iff] using compatible h p.evaluator

end Evaluator
end OAI.NumberTheory.Langlands.ED
