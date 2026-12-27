module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Models
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ConeDet.ConeDet


@[expose] public noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QForm.Defect

open _root_.CategoryTheory CategoryTheory Limits HomologicalComplex SharedCat ConeDet Filter
open BSDSpec.Volumes (Bounded Single Signs boundary proj incl coneIn coneOut)
open scoped ENNReal

variable {P : Probe.{u}} [P.Saturated]
variable {I : Type} [AddCommGroup I] [One I]
variable {C D E : CochainComplex (QForm P) I}

attribute [local irreducible] Adic.Hat Frac.functor

abbrev Family (C : CochainComplex (QForm P) I) := ∀ i, Model (C.X i)

def BoundedModels (x : Family C) := ∀ᶠ i in cofinite, IsZero (x i).form

private lemma exists_aux (U : QForm P) : ∃ m : Model U, IsZero U → IsZero m.form := by
  by_cases z : IsZero U
  · obtain ⟨m, h⟩ := zero_model z
    exact ⟨m, fun _ => h⟩
  · exact ⟨Classical.ofNonempty, fun h => (z h).elim⟩

lemma exists_models (hc : Bounded C) : ∃ x : Family C, BoundedModels x := by
  choose m hm using fun i => exists_aux (C.X i)
  exact ⟨m, hc.mono hm⟩

variable (v : Place ℚ)

def points (x : Family C) (i) := μ v (x i)

lemma BoundedModels.points {x : Family C} (hx : BoundedModels x) :
    ∀ᶠ i in cofinite, points v x i = 0 :=
  hx.mono (fun _ hi => Model.μ_zero v hi)

lemma BoundedModels.bounded {x : Family C} (hx : BoundedModels x) : Bounded C :=
  hx.mono (fun _ hi => Model.isZero hi)

abbrev rFrame {f : C ⟶ D} (s : Cof f E) (z : Locus ⊤ E) :=
  (Frame.ofCof s z).map (realizeFunctor P v) (realize_exact P v).obj

abbrev rCone [DecidableEq I] (f : C ⟶ D) :=
  rFrame v (.ofCone f) (locus _)

def LocalQuasi (f : C ⟶ D) : Prop := QuasiIso ((complexes (realizeFunctor P v)).map f)

lemma localQuasi {f : C ⟶ D} (h : QuasiIso f) : LocalQuasi v f := by
  unfold LocalQuasi
  infer_instance

lemma localQuasi_iff {f : C ⟶ D} :
    LocalQuasi v f ↔ ∀ i, IsIso (realizeMap v (homologyMap f i)) :=
  quasi_map_iff (realizeFunctor P v)

lemma localQuasi_rank {f : C ⟶ D} (s : Cof f E) (z : Locus ⊤ E) :
    LocalQuasi v f ↔ ∀ i, rank (z.H i) = 0 :=
  (localQuasi_iff v).trans ((rFrame v s z).iso_iff.trans
    (forall_congr' (fun _ => (rank_eq_zero_realize ..).symm)))

lemma localQuasi_cone [DecidableEq I] {f : C ⟶ D} :
    LocalQuasi v f ↔ ∀ i, rank ((homotopyCofiber f).homology i) = 0 :=
  localQuasi_rank v (.ofCone f) (locus _)

lemma LocalQuasi.everywhere {v} {f : C ⟶ D} (h : LocalQuasi v f) (w) : LocalQuasi w f := by
  classical
  rwa [localQuasi_cone, ← localQuasi_cone v]

def cost (z : Locus ⊤ E) (i) :=
  defect (realizeMap v (z.z i)) (realizeMap v (z.p i)) +
    defect (realizeMap v (z.j i)) (realizeMap v (z.q i))

def kappa (C : CochainComplex (QForm P) I) (i) := cost v (locus C) i

def fee (f : C ⟶ D) (x : Family C) (y : Family D) (i) :=
  (μ v (y i) + kappa v D i) - (μ v (x i) + kappa v C i) +
    logDet (realizeMap v (homologyMap f i))

def change (ε : I → ℝ) (v : Place ℚ) (f : C ⟶ D) (x : Family C) (y : Family D) :=
  alt ε (fee v f x y)

/-- Cone term point of origin in degree i. -/
def base {f : C ⟶ D} (s : Cof f E) (x : Family C) (y : Family D) (i) :=
  μ v (y i) + μ v (x (i+1)) - defect (realizeMap v (s.u i)) (realizeMap v (s.v i))

lemma normal : Normal (haarDet P) := fun _ h => haarDet_zero h

variable {ε : I → ℝ} {f : C ⟶ D} {x : Family C} {y : Family D}

lemma finite_fee (hx : BoundedModels x) (hy : BoundedModels y) (h : LocalQuasi v f) :
    Function.HasFiniteSupport (fee v f x y) := by
  classical
  have : ∀ i, IsIso ((rCone v f).h i) := (localQuasi_iff v).mp h
  exact (rCone v f).finite_fee normal
    (bounded_map _ hx.bounded) (bounded_map _ hy.bounded) (hx.points v) (hy.points v)

theorem local_formula (s : Cof f E) (z : Locus ⊤ E) (he : Signs ε)
    (hx : BoundedModels x) (hy : BoundedModels y) (h : LocalQuasi v f) :
    change ε v f x y =
      alt ε (fun i => base v s x y i + cost v z i) := by
  have : ∀ i, IsIso ((rFrame v s z).h i) := (localQuasi_iff v).mp h
  exact (rFrame v s z).formula normal he
    (bounded_map _ hx.bounded) (bounded_map _ hy.bounded) (hx.points v) (hy.points v)

lemma finite_torsion (s : Cof f E) (z : Locus ⊤ E)
    (hx : BoundedModels x) (hy : BoundedModels y) :
    Function.HasFiniteSupport (fun i => base v s x y i + cost v z i) :=
  have k := (rFrame v s z).finite_torsion normal
    (bounded_map _ (s.bounded hx.bounded hy.bounded)) (hx.points v) (hy.points v)
  k

lemma zero_kappa {i} (hz : IsZero (C.X i)) :
    kappa v C i = 0 :=
  ((locus C).map (realizeFunctor P v) (realize_exact P v).obj).zero_cost normal
    ((realizeFunctor P v).map_isZero hz)

/-! ### Product formula -/

/-- When cohomology has rank zero, each term of the torsion expression,
adjusted for the two boundaries, sums to a length (by UD models). -/
lemma sum_term (i) (hr : rank (E.homology i) = 0)
    (m : Model (E.X i)) (b : ∀ j, Model (boundary E j)) :
    HasSum (fun v => (μ v m + kappa v E i) - (μ v (b i) + μ v (b (i+1))))
      (entropy (E.homology i)).toReal := by
  obtain ⟨u, hu⟩ := exists_ud hr
  let z : Model (E.cycles i) := Classical.ofNonempty
  have h := ((product (ses_outer E i) z m (b _)).add
    (product (ses_inner E i) (b _) z u)).add hu.sum_μ
  rw [zero_add, zero_add] at h
  refine h.congr_fun fun v => ?_
  have hk : kappa v E i =
    defect (realizeMap v (E.iCycles i)) (realizeMap v (proj E i)) +
    defect (realizeMap v (incl E i)) (realizeMap v (E.homologyπ i)) := rfl
  rw [hk]; ring

def length (E : CochainComplex (QForm P) I) (i) :=
  (entropy (E.homology i)).toReal

theorem sum_torsion (he : Signs ε) {m : Family E} (hm : BoundedModels m)
    (hr : ∀ i, rank (E.homology i) = 0) :
    HasSum (fun v => alt ε (fun i => μ v (m i) + kappa v E i)) (alt ε (length E)) := by
  choose b hb using fun i => exists_aux (boundary E i)
  have hb0 : ∀ᶠ i in cofinite, IsZero (b i).form :=
    hm.bounded.mono fun i hz => hb i ((locus E).zero_B i hz)
  let t (v : Place ℚ) (i) :=
    (μ v (m i) + kappa v E i) - (μ v (b i) + μ v (b (i+1)))
  have ht : ∀ᶠ i in cofinite, ∀ v, t v i = 0 := by
    have : ∀ᶠ i in cofinite, IsZero (b (i+1)).form :=
      (Equiv.addRight 1).injective.tendsto_cofinite.eventually hb0
    filter_upwards [hm,hm.bounded,hb0,this] with i h₁ h₂ h₃ h₄ v
    unfold t
    rw [Model.μ_zero v h₁, zero_kappa v h₂, Model.μ_zero v h₃, Model.μ_zero v h₄, sub_self]
  refine (distribute t (length E) ht (fun i => sum_term i (hr i) (m i) b)).congr_fun fun v =>
    telescope he (fun i => μ v (b i)) (hb0.mono fun _ hi => Model.μ_zero v hi)
      (ht.mono fun _ hi => hi v) (fun i => ?_)
  unfold t
  ring

section
variable {v} [DecidableEq I]

/-- Product formula with defect. -/
theorem formula (he : Signs ε)
    (hx : BoundedModels x) (hy : BoundedModels y) (h : LocalQuasi v f) :
    HasSum (fun w => change ε w f x y)
      (alt ε (length (homotopyCofiber f))) := by
  let s := Cof.ofCone f
  choose m hm eq using fun i =>
    split_model (s.ses i) (s.t i) (s.tv i) (y i) (x (i+1))
  have hm0 : BoundedModels m := by
    have : ∀ᶠ i in cofinite, IsZero (x (i+1)).form :=
      (Equiv.addRight 1).injective.tendsto_cofinite.eventually hx
    filter_upwards [hy,this] with i using hm i
  refine (sum_torsion he hm0 ((localQuasi_cone v).mp h)).congr_fun fun w => ?_
  rw [local_formula w s (locus _) he hx hy (h.everywhere w)]
  refine congrArg (alt ε) (funext fun i => ?_)
  rw [base, ← eq i w, add_sub_cancel_left]
  rfl

omit [DecidableEq I] in
lemma length_zero {i} (h : IsZero (E.homology i)) : length E i = 0 := by
  rw [length, (entropy_eq_zero _).mpr h, ENNReal.toReal_zero]

omit [DecidableEq I] in
lemma finite_length (hb : Bounded E) : Function.HasFiniteSupport (length E) :=
  hb.mono (show ∀ i, IsZero (E.X i) → length E i = 0 from fun i hi =>
    length_zero ((locus E).zero_H i hi))

variable (he : Signs ε) (hx : BoundedModels x) (hy : BoundedModels y)

section
include he hx hy

theorem vanishing (h : QuasiIso f) : ∑' w, change ε w f x y = 0 := by
  rw [(formula he hx hy (localQuasi (.infinite default) h)).tsum_eq]
  simp [alt, length_zero (quasi_iff_cone.mp h _)]

theorem parity (h : LocalQuasi v f) (c : ℝ)
    (hz : ∀ i, ε i ≠ c → IsZero ((homotopyCofiber f).homology i)) :
    (∑' w, change ε w f x y = 0) ↔ QuasiIso f := by
  refine ⟨fun h₀ => quasi_iff_cone.mpr (fun i => ?_), vanishing he hx hy⟩
  rw [(formula he hx hy h).tsum_eq] at h₀
  have t := (hasSum_alt (ε := ε)
    (finite_length ((Cof.ofCone f).bounded hx.bounded hy.bounded))).mul_left (c⁻¹)
  rw [h₀, mul_zero] at t
  have t₀ : HasSum (length (homotopyCofiber f)) 0 :=
    t.congr_fun (fun j => by
      by_cases hj : ε j = c
      · rw [← hj, inv_mul_cancel_left₀ (he.2 j).1]
      · rw [length_zero (hz j hj), mul_zero, mul_zero])
  have k := le_antisymm (le_hasSum t₀ i (fun _ _ => ENNReal.toReal_nonneg))
    ENNReal.toReal_nonneg
  have hf := (entropy_ne_top _).mpr ((localQuasi_cone v).mp h i)
  rwa [length, ENNReal.toReal_eq_zero_iff, or_iff_left hf, entropy_eq_zero] at k

end

/-! ### Single degree -/

variable {i : I} (a : Single C i) (b : Single D i)
include he a b

theorem local_single :
    LocalQuasi v f ↔ IsIso (realizeMap v (f.f i)) :=
  (localQuasi_iff v).trans ((rCone v f).single_iff (steps he)
    (single_map _ a) (single_map _ b))

theorem change_single (h : LocalQuasi v f)
    (hxy : ∀ j, j ≠ i → IsZero (x j).form ∧ IsZero (y j).form) :
    change ε v f x y =
      ε i * (logDet (realizeMap v (f.f i)) + μ v (y i) - μ v (x i)) := by
  have : ∀ j, IsIso ((rCone v f).h j) := (localQuasi_iff v).mp h
  rw [change, alt, tsum_eq_single i]
  · congr 1
    exact (rCone v f).single_fee normal (steps he) (single_map _ a) (single_map _ b)
      (points v x) (points v y)
  · intro j hj
    have hz : fee v f x y j = 0 :=
      (rCone v f).zero_fee (m := points v x) (m' := points v y) normal
        (single_map _ a j hj) (single_map _ b j hj)
        (Model.μ_zero v (hxy j hj).1) (Model.μ_zero v (hxy j hj).2)
    rw [hz,mul_zero]

include hx hy

theorem lattice_source (h : LocalQuasi v f) (hi : ε i = 1)
    (hm : ∃ m : Model (C.X i), Mono m.form.hom) :
    0 ≤ ∑' w, change ε w f x y ∧
      ((∑' w, change ε w f x y = 0) ↔ IsIso (f.f i)) := by
  obtain ⟨m, hm⟩ := hm
  have := mono_toRealize_of_iso v hm m.e
  have := (local_single he a b).mp h
  have z : ∀ j, j ≠ i → IsZero ((homotopyCofiber f).homology j) :=
    (Frame.ofCone f).single_cone (steps he) a b (mono_of_mono_realize v _)
  constructor
  · rw [(formula he hx hy h).tsum_eq, alt]
    refine tsum_nonneg (fun j => ?_)
    by_cases hj : j = i
    · rw [hj, hi, one_mul]
      exact ENNReal.toReal_nonneg
    · rw [length_zero (z j hj), mul_zero]
  · rw [parity he hx hy h (ε i) (fun j hj => z j (ne_of_apply_ne _ hj))]
    simp only [quasiIso_iff, quasiIsoAt_iff_isIso_homologyMap]
    exact (Frame.ofCone f).single_iff (steps he) a b

end


variable {A B : CochainComplex (Form P) I}

/-- The cycle presentation from upstairs. -/
abbrev upper (A : CochainComplex (Form P) I) :
    Locus ⊤ ((complexes (Form.rat P)).obj A) :=
  (locus A).map (Form.rat P) (fun _ => trivial)

lemma cost_upper (A : CochainComplex (Form P) I) (i) :
    origin v (A.X i).toQ + cost v (upper A) i =
      origin v (A.homology i).toQ +
      origin v (boundary A i).toQ + origin v (boundary A (i+1)).toQ := by
  have h := haar_integral v (ses_outer A i)
  have k := haar_integral v (ses_inner A i)
  rw [haar_ses] at h k
  change _ + (defect (realizeMap v (Form.homQ (A.iCycles i)))
    (realizeMap v (Form.homQ (proj A i))) +
    defect (realizeMap v (Form.homQ (incl A i)))
    (realizeMap v (Form.homQ (A.homologyπ i)))) = _
  linear_combination h + k

variable (a : (complexes (Form.rat P)).obj A ≅ C)
  (b : (complexes (Form.rat P)).obj B ≅ D)

def liftModels : Family C :=
  fun i => ⟨A.X i, (eval _ _ i).mapIso a⟩

lemma bounded_liftModels (ha : Bounded A) : BoundedModels (liftModels a) := ha

variable [DecidableEq I] {g : A ⟶ B}
variable (comm : a.hom ≫ f = (complexes (Form.rat P)).map g ≫ b.hom)

/-- View the integral cone as a rational cone. -/
def upstairs : Cof f ((complexes (Form.rat P)).obj (homotopyCofiber g)) :=
  ((Cof.ofCone g).map (Form.rat P)).transport a b comm

include comm

lemma base_upstairs (i) :
    base v (upstairs a b comm) (liftModels a) (liftModels b) i =
      origin v ((homotopyCofiber g).X i).toQ := by
  have eq := μ_integral v ((upstairs a b comm).ses i)
    (liftModels b i) (standard ((homotopyCofiber g).X i)) (liftModels a _)
    (ses_cone g i)
    ((hom_inv_assoc b i (Form.homQ (coneIn g i))).trans (Category.comp_id _).symm)
    (Category.id_comp ((upstairs a b comm).v i))
  rw [base, ← eq, add_sub_cancel_left]
  exact μ_standard v

variable {v} (h : LocalQuasi v f)
include h

lemma integral_rank (i) :
    rank ((homotopyCofiber g).homology i).toQ = 0 :=
  (localQuasi_rank v (upstairs a b comm) (upper _)).mp h i

lemma integral_finite (i) :
    LCFinite ((homotopyCofiber g).homology i).src :=
  (finite_model_iff ((homotopyCofiber g).homology i).toQ).mpr (integral_rank a b comm h i)

variable (he : Signs ε) (ha : Bounded A) (hb : Bounded B)
include he ha hb

theorem integral (w : Place ℚ) :
    change ε w f (liftModels a) (liftModels b) =
      alt ε (fun i => origin w ((homotopyCofiber g).homology i).toQ) := by
  have hz := (Cof.ofCone g).bounded ha hb
  rw [local_formula w (upstairs a b comm) (upper _) he
    (bounded_liftModels a ha) (bounded_liftModels b hb) (h.everywhere w)]
  apply telescope he (fun i => origin w (boundary (homotopyCofiber g) i).toQ)
  · exact hz.mono fun i hi => origin_zero w ((locus _).zero_B i hi)
  · exact hz.mono fun i hi => origin_zero w ((locus _).zero_H i hi)
  intro i
  rw [base_upstairs, cost_upper]
  ring

theorem integral_arch (w : IPlace ℚ) :
    change ε (.infinite w) f (liftModels a) (liftModels b) =
      alt ε (fun i => ((homotopyCofiber g).homology i).src.entropy.toReal) := by
  rw [integral a b comm h he ha hb]
  exact congrArg (alt ε) (funext (fun i =>
    origin_rank_zero_arch w (integral_rank a b comm h i)))

theorem integral_prime (p : Nat.Primes) :
    change ε (.finite p) f (liftModels a) (liftModels b) =
      -alt ε (fun i =>
        (primaryGroup p ((homotopyCofiber g).homology i).src : P.RAb).entropy.toReal) := by
  rw [integral a b comm h he ha hb, alt, alt, ← tsum_neg]
  refine tsum_congr (fun i => ?_)
  rw [origin_rank_zero_prime p (integral_rank a b comm h i),
    ((integral_finite a b comm h i).primary p).2, mul_neg]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QForm.Defect
