module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalResidue

/-!
# Residues of nonarchimedean values
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open IsUltrametricDist

namespace NA

variable {G : Type*} [SeminormedAddCommGroup G] [IsUltrametricDist G]
variable {x y z : G} {r : ℝ}

lemma add (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x+y‖ ≤ r :=
  (norm_add_le_max x y).trans (max_le hx hy)
lemma sub (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x-y‖ ≤ r :=
  sub_eq_add_neg x y ▸ add hx ((norm_neg y).trans_le hy)
lemma trans (hx : ‖x-y‖ ≤ r) (hy : ‖y-z‖ ≤ r) : ‖x-z‖ ≤ r :=
  sub_add_sub_cancel x y z ▸ add hx hy
lemma le (hx : ‖x-y‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x‖ ≤ r := by
  simpa using add hx hy

lemma add_lt (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x+y‖ < r :=
  (norm_add_le_max x y).trans_lt (max_lt hx hy)
lemma sub_lt (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x-y‖ < r :=
  sub_eq_add_neg x y ▸ add_lt hx ((norm_neg y).trans_lt hy)
lemma trans_lt (hx : ‖x-y‖ < r) (hy : ‖y-z‖ < r) : ‖x-z‖ < r :=
  sub_add_sub_cancel x y z ▸ add_lt hx hy
lemma lt (hx : ‖x-y‖ < r) (hy : ‖y‖ < r) : ‖x‖ < r := by
  simpa using add_lt hx hy

lemma eq (h : ‖x-y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have e := norm_add_eq_max_of_norm_ne_norm h.ne
  rwa [sub_add_cancel, max_eq_right h.le] at e

end NA

universe u
variable (F : Type u) [NormedField F] [IsUltrametricDist F]

-- Put one opaque barrier between residue statements and quotient rings,
-- for elaboration and kernel performance.
private structure ResPack where
  carrier : Type u
  [fld : Field carrier]
  equiv : LocalRes F ≃+* carrier

private opaque pack : ResPack F := { carrier := LocalRes F, equiv := RingEquiv.refl _ }

/-- A model of the residue field of F. -/
@[no_expose] def Res : Type u := (pack F).carrier

@[no_expose] instance : Field (Res F) := (pack F).fld

@[no_expose] def resEquiv : LocalRes F ≃+* Res F := (pack F).equiv

/-- Residue quotient map on integers. -/
@[no_expose]
def redHom : LocalInt F →+* Res F :=
  (resEquiv F).toRingHom.comp (IsLocalRing.residue _)

lemma resEquiv_residue (x : LocalInt F) :
    resEquiv F (IsLocalRing.residue _ x) = redHom F x := by rfl

lemma redHom_surjective : Function.Surjective (redHom F) :=
  (resEquiv F).surjective.comp IsLocalRing.residue_surjective

instance [IsAlgClosed F] : IsAlgClosed (Res F) :=
  IsAlgClosed.of_ringEquiv _ _ (resEquiv F)

variable {F}

lemma redHom_zero {x : LocalInt F} : redHom F x = 0 ↔ ‖x‖ < 1 := by
  rw [← resEquiv_residue, EmbeddingLike.map_eq_zero_iff]
  exact LocalInt.residue_eq_zero

lemma redHom_eq {x y : LocalInt F} : redHom F x = redHom F y ↔ ‖x - y‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, redHom_zero]

/-- Residue, taking the dummy value zero when the element isn't integral. -/
@[no_expose] def red (x : F) : Res F :=
  if h : ‖x‖ ≤ 1 then redHom F ⟨x, h⟩ else 0

lemma red_coe (x : LocalInt F) : red x.val = redHom F x := _root_.dite_eq_left x.property
lemma red_def (x : F) (hx : ‖x‖ ≤ 1) : red x = redHom F ⟨x, hx⟩ := _root_.dite_eq_left hx
lemma red_out {x : F} (hx : ¬‖x‖ ≤ 1) : red x = 0 := _root_.dite_eq_right hx

variable {x y : F}

lemma red_eq (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : red x = red y ↔ ‖x - y‖ < 1 := by
  rw [red_def x hx, red_def y hy, redHom_eq]
  rfl

lemma red_ne : red x ≠ 0 ↔ ‖x‖ = 1 := by
  by_cases h : ‖x‖ ≤ 1
  · rw [red_def x h, Ne, redHom_zero]
    exact ⟨fun hx => le_antisymm h (not_lt.mp hx), fun hx => not_lt.mpr hx.ge⟩
  · exact iff_of_false (not_not.mpr (red_out h)) (fun hx => h hx.le)

/-- x reduces to a (including the condition of integrality).
For ease of pointwise calculations. -/
structure Red (x : F) (a : Res F) : Prop where
  le : ‖x‖ ≤ 1
  eq : red x = a

lemma red_self (h : ‖x‖ ≤ 1) : Red x (red x) := ⟨h, rfl⟩

lemma red_int (x : LocalInt F) : Red x.val (redHom F x) := ⟨x.property, red_coe _⟩

lemma red_lift (a : Res F) : ∃ x, Red x a := by
  obtain ⟨x,rfl⟩ := redHom_surjective F a
  exact ⟨_, red_int x⟩

variable {a b : Res F}

@[elab_as_elim] lemma Red.induction
    {P : F → Res F → Prop} (h : Red x a) (H : ∀ z : LocalInt F, P z.val (redHom F z)) :
    P x a := by
  rw [← h.eq, red_def x h.le]
  exact H ⟨x,h.le⟩

namespace Red

variable (h : Red x a)

include h in
lemma close (g : Red y b) : ‖x - y‖ < 1 ↔ a = b := by
  rw [← red_eq h.le g.le, h.eq, g.eq]

include h in
lemma congr (he : ‖x - y‖ < 1) : Red y a := by
  have hle : ‖y‖ ≤ 1 := NA.le ((norm_sub_rev y x).trans_le he.le) h.le
  exact ⟨hle, ((red_eq h.le hle).mpr he).symm.trans h.eq⟩

lemma zero : Red (0 : F) 0 := by
  simpa using red_int (0 : LocalInt F)

lemma one : Red (1 : F) 1 := by simpa using red_int (1 : LocalInt F)
lemma natCast (n : ℕ) : Red (n : F) n := by simpa using red_int (n : LocalInt F)
lemma intCast (n : ℤ) : Red (n : F) n := by simpa using red_int (n : LocalInt F)
lemma lt_iff : Red x 0 ↔ ‖x‖ < 1 := by
  constructor
  · intro h
    simpa using (h.close zero).mpr rfl
  · intro h
    exact zero.congr (by simpa)
lemma close_iff : Red x 1 ↔ ‖x - 1‖ < 1 :=
  ⟨fun h => (h.close one).mpr rfl, fun h => one.congr ((norm_sub_rev ..).trans_lt h)⟩

include h

lemma norm_iff : ‖x‖ = 1 ↔ a ≠ 0 := by rw [← red_ne, h.eq]
lemma norm (ha : a ≠ 0) : ‖x‖ = 1 := h.norm_iff.mpr ha
lemma ne (ha : a ≠ 0) : x ≠ 0 := norm_pos_iff.mp (by rw [h.norm ha]; exact one_pos)
lemma lt : ‖x‖ < 1 ↔ a = 0 := by simpa using h.close zero

lemma same (g : Red x b) : a = b := h.eq.symm.trans g.eq
lemma unique (g : Red y b) (e : x = y) : a = b := h.same (e ▸ g)

lemma neg : Red (-x) (-a) := by
  refine h.induction fun u => ?_
  rw [← map_neg]
  exact red_int (-u)

lemma mul (g : Red y b) : Red (x*y) (a*b) := by
  refine h.induction fun u => g.induction fun v => ?_
  rw [← map_mul]
  exact red_int (u*v)

lemma add (g : Red y b) : Red (x+y) (a+b) := by
  refine h.induction fun u => g.induction fun v => ?_
  rw [← map_add]
  exact red_int (u+v)
lemma sub (g : Red y b) : Red (x-y) (a-b) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add g.neg
lemma pow (n : ℕ) : Red (x^n) (a^n) := by
  refine h.induction fun u => ?_
  rw [← map_pow]
  exact red_int (u^n)
lemma inv (ha : a ≠ 0) : Red x⁻¹ a⁻¹ := by
  have hle : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv, h.norm ha, inv_one]
  exact ⟨hle, eq_inv_of_mul_eq_one_left <|
    ((red_self hle).mul h).unique one (inv_mul_cancel₀ (h.ne ha))⟩
lemma div (g : Red y b) (hb : b ≠ 0) : Red (x/y) (a/b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact h.mul (g.inv hb)
lemma zpow (ha : a ≠ 0) (n : ℤ) : Red (x^n) (a^n) := by
  cases n with
  | ofNat n => simpa using h.pow n
  | negSucc n => rw [zpow_negSucc,zpow_negSucc]; exact (h.pow (n+1)).inv (pow_ne_zero _ ha)

omit h
variable {ι : Type*} {f : ι → F} {g : ι → Res F} {s : Finset ι}

lemma sum (hg : ∀ i ∈ s, Red (f i) (g i)) : Red (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [← Finset.sum_attach, ← Finset.sum_attach s g]
  exact Finset.sum_hom_rel zero (fun i _ _ => add (hg _ i.property))

lemma prod (hg : ∀ i ∈ s, Red (f i) (g i)) : Red (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  rw [← Finset.prod_attach, ← Finset.prod_attach s g]
  exact Finset.prod_hom_rel one (fun i _ _ => mul (hg _ i.property))

open Polynomial in
lemma eval (h : Red x a) {p : F[X]} {r : (Res F)[X]} (hr : ∀ i, Red (p.coeff i) (r.coeff i)) :
    Red (p.eval x) (r.eval a) := by
  let n := max p.natDegree r.natDegree + 1
  rw [eval_eq_sum_range' (n := n) (Nat.lt_succ_of_le (le_max_left ..)),
      eval_eq_sum_range' (n := n) (Nat.lt_succ_of_le (le_max_right ..))]
  exact sum fun i _ => (hr i).mul (h.pow i)

end Red

@[simp] lemma red_zero : red (0 : F) = 0 := Red.zero.eq
@[simp] lemma red_one : red (1 : F) = 1 := Red.one.eq
@[simp] lemma red_natCast (n : ℕ) : red (n : F) = n := (Red.natCast _).eq
@[simp] lemma red_intCast (n : ℤ) : red (n : F) = n := (Red.intCast _).eq

variable {E : Type*} [NormedField E] [IsUltrametricDist E]

/-- Residue map induced by an isometric homomorphism. -/
@[no_expose]
def Res.map (f : F →+* E) (hf : ∀ x, ‖f x‖ = ‖x‖) : Res F →+* Res E :=
  (resEquiv E).toRingHom.comp ((LocalRes.map f hf).comp (resEquiv F).symm.toRingHom)

lemma Red.map (h : Red x a) (f : F →+* E) (hf : ∀ x, ‖f x‖ = ‖x‖) :
    Red (f x) (Res.map f hf a) := by
  refine h.induction fun u => ?_
  rw [← resEquiv_residue]
  change Red _ (resEquiv E (LocalRes.map _ _
    ((resEquiv F).symm (resEquiv F _))))
  rw [RingEquiv.symm_apply_apply, LocalRes.map_residue, resEquiv_residue]
  exact red_int (LocalInt.map f hf u)

lemma Res.map_red (f : F →+* E) (hf : ∀ x, ‖f x‖ = ‖x‖) (x : F) :
    Res.map f hf (red x) = red (f x) := by
  by_cases h : ‖x‖ ≤ 1
  · exact ((red_self h).map f hf).eq.symm
  · rw [red_out h, map_zero, red_out (by rwa [hf])]

variable [NormedAlgebra F E]

/-- Residue extension. Lower priority than the identity algebra.
Beware diamond if specializing to a trivial extension. -/
scoped instance (priority := 20) resAlgebra : Algebra (Res F) (Res E) :=
  (Res.map (algebraMap F E) (norm_algebraMap' E)).toAlgebra

lemma Res.map_algebraMap :
    Res.map (algebraMap F E) (norm_algebraMap' E) = algebraMap (Res F) (Res E) := rfl

variable (E) in
lemma Red.map_alg (h : Red x a) :
    Red (algebraMap F E x) (algebraMap _ _ a) :=
  h.map (algebraMap F E) (norm_algebraMap' E)

variable (E) in
lemma red_algebraMap (x : F) :
    red (algebraMap F E x) = algebraMap _ _ (red x) :=
  (Res.map_red (algebraMap F E) (norm_algebraMap' E) x).symm


lemma res_surj_of_dense (hd : DenseRange (algebraMap F E)) :
    Function.Surjective (algebraMap (Res F) (Res E)) := by
  intro b
  obtain ⟨y, hy⟩ := red_lift b
  obtain ⟨x, hx⟩ := hd.exists_dist_lt y one_pos
  rw [dist_eq_norm] at hx
  exact ⟨red x, by rw [← red_algebraMap]; exact (hy.congr hx).eq⟩

section Relative
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra F K]

def Res.mapAlg (f : E →ₐ[F] K) (hf : ∀ x, ‖f x‖ = ‖x‖) :
    Res E →ₐ[Res F] Res K where
  toRingHom := Res.map f.toRingHom hf
  commutes' a := by
    obtain ⟨x, hx⟩ := red_lift a
    exact ((hx.map_alg E).map f.toRingHom hf).unique (hx.map_alg K) (f.commutes x)

lemma Red.mapAlg {x : E} {a : Res E} (h : Red x a) (f : E →ₐ[F] K)
    (hf : ∀ x, ‖f x‖ = ‖x‖) : Red (f x) (Res.mapAlg f hf a) :=
  h.map f.toRingHom hf

lemma Res.mapAlg_red (f : E →ₐ[F] K) (hf : ∀ x, ‖f x‖ = ‖x‖) (x : E) :
    Res.mapAlg f hf (red x) = red (f x) :=
  Res.map_red f.toRingHom hf x

end Relative

variable (F E) (K : Type*) [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra F K] [NormedAlgebra E K] [IsScalarTower F E K]

lemma Res.tower : IsScalarTower (Res F) (Res E) (Res K) :=
  IsScalarTower.of_algebraMap_eq (fun a => by
    obtain ⟨x,h⟩ := red_lift a
    exact (h.map_alg K).unique ((h.map_alg E).map_alg K)
      (IsScalarTower.algebraMap_apply _ _ _ _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
