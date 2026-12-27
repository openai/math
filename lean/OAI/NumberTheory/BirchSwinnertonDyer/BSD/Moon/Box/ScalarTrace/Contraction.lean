module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Cart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Unit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Unitor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ExtractFrame
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Diagonal contraction algebra

For orientation: ultimately we'll work with a geometric curve,
with degree on its Picard group giving the values of an integration map
on Chern classes. Here the curve enters only via a frame resolving its
cohomology up to a nonzero multiple, and integration; the diagonal only
via some arrows `l`, `r` with a few key properties.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ScalarTrace

open CategoryTheory Category Preadditive
open Land

variable {p : Nat.Primes} {X Y Z S : Land}

/-! ## Pure-injectivity of ℤp

Applied to extend degree off the Chern classes.
-/

section

open Modular.Auto

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

private theorem along (i : A →+ B) (d : A →+ PMod p)
    (hd : ∀ a, i a = 0 → d a = 0) :
    ∃ f : B →+ PMod p, ∀ a, f (i a) = d a := by
  obtain ⟨g, hg⟩ := (i.rangeRestrict.liftOfSurjective
    i.rangeRestrict_surjective).symm.surjective
      ⟨d, fun a ha => hd a (congrArg Subtype.val ha)⟩
  obtain ⟨f, hf⟩ := PMod.extend _ i.range.subtype_injective g
  exact ⟨f, fun a => (hf (i.rangeRestrict a)).trans
    (DFunLike.congr_fun (congrArg Subtype.val hg) a)⟩

private def agree (n : ℕ) (a b : ℤ_[p]) : Prop :=
  a • (PMod.gen n : PMod p) = b • (PMod.gen n : PMod p)

private theorem agree.prev {n : ℕ} {a b : ℤ_[p]}
    (h : agree (n+1) a b) : agree n a b := by
  unfold agree at *
  rw [← PMod.gen_succ, smul_comm a, smul_comm b, h]

private theorem agree.ext {a b : ℤ_[p]} (h : ∀ n, agree n a b) : a = b :=
  PMod.faithful fun x => by
    obtain ⟨n, hx⟩ := PMod.exists_killed x
    obtain ⟨k, rfl⟩ := PMod.nsmul_gen_of_killed hx
    rw [smul_comm a, smul_comm b, h n]

private theorem agree.closed {n : ℕ} {T : Type*} [TopologicalSpace T]
    {f g : T → ℤ_[p]} (a : Continuous f) (b : Continuous g) :
    IsClosed {x | agree n (f x) (g x)} := by
  simp only [agree, PMod.smul_gen_eq]
  exact isClosed_le (a.sub b).norm continuous_const

/-- Extend along a map reflecting divisibility by every power of p.
First extend separately modulo each power, using a divisible group.
Then compactness. -/
theorem extend (i : A →+ B) (d : A →+ ℤ_[p])
    (h : ∀ (a : A) (n : ℕ), (∃ b, i a = p.val ^ n • b) → ∃ x, a = p.val ^ n • x) :
    ∃ τ : B →+ ℤ_[p], ∀ a, τ (i a) = d a := by
  let S (n) := {u : B → ℤ_[p] | (∀ x y, agree n (u (x+y)) (u x + u y)) ∧
    (∀ a, agree n (u (i a)) (d a))}
  have dec n : S (n+1) ⊆ S n :=
    fun _ hu => ⟨fun x y => (hu.1 x y).prev, fun a => (hu.2 a).prev⟩
  have cl n : IsClosed (S n) := by
    simp only [S, _root_.Set.ofPred_and, _root_.Set.ofPred_forall]
    have c x : Continuous (fun u : B → ℤ_[p] => u x) := continuous_apply _
    exact (isClosed_iInter fun _ => isClosed_iInter fun _ => agree.closed (c _)
      ((c _).add (c _))).inter
        (isClosed_iInter fun _ => agree.closed (c _) continuous_const)
  suffices ne : ∀ n, (S n).Nonempty by
    obtain ⟨τ, hτ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      S dec ne (cl 0).isCompact cl
    have hτ' := Set.mem_iInter.mp hτ
    exact ⟨.mk' τ (fun x y => agree.ext (fun n => (hτ' n).1 x y)),
      fun a => agree.ext (fun n => (hτ' n).2 a)⟩
  intro n
  let w := (PMod.gen n : PMod p)
  let j : A × B →+ B := .mk' (fun ab => i ab.1 - p.val ^ n • ab.2)
    (fun x y => by simp [sub_add_sub_comm])
  let d' : A × B →+ PMod p := .mk' (fun ab => d ab.1 • w)
    (fun x y => by simp [add_smul])
  have ker : ∀ ab, j ab = 0 → d' ab = 0 := by
    rintro ⟨a, b⟩ hab
    change d a • w = 0
    obtain ⟨x, rfl⟩ := h a n ⟨b, sub_eq_zero.mp hab⟩
    rw [map_nsmul, smul_assoc, smul_comm _ (d x), PMod.pow_gen, smul_zero]
  obtain ⟨f, hf⟩ := along j d' ker
  have kills (b) : p.val ^ n • f b = 0 := by
    have e : f (i 0 - p.val ^ n • b) = d 0 • w := hf (0, b)
    simpa only [map_zero, zero_sub, map_neg, map_nsmul, zero_smul, neg_eq_zero] using e
  choose u hu using (fun b => (PMod.killed_iff ..).mp (kills b))
  refine ⟨u, fun x y => ?_, fun a => ?_⟩
  · rw [agree, add_smul, hu, hu, hu, map_add]
  · rw [agree, hu]
    simpa only [smul_zero, sub_zero] using
      (show f (i a - p.val ^ n • 0) = d a • w from hf (a, 0))

theorem linear (f : ℤ_[p] →+ ℤ_[p]) (x : ℤ_[p]) : f x = x * f 1 := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  obtain ⟨k, y, rfl⟩ : ∃ (k : ℕ) (y : ℤ_[p]), x = k • (1 : ℤ_[p]) + p.val ^ n • y := by
    let k := (PadicInt.toZModPow n x).val
    have : (p.val : ℤ_[p]) ^ n ∣ x - k • 1 := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
      simp [k]
    obtain ⟨y, hy⟩ := this
    refine ⟨k, y, ?_⟩
    rw [nsmul_eq_mul _ y, Nat.cast_pow, ← hy, add_sub_cancel]
  rw [map_add, map_nsmul, map_nsmul]
  simp [-Nat.cast_pow]

end

/-! ## A package for cohomology over the geometric point

Given that the Chern class detects divisibility, manufacture a functional,
an integral multiple of integration, with prescribed values there.
-/

section

/-- The object `A` of cohomology on `X/S` comes with a counit and a frame.
We may regard `S` as the geometric point. -/
structure Frame (p : Nat.Primes) (f : X ⟶ S) (A : Box S) where
  discrete : ∀ a : U p S ⟶ U p S, Deg 0 a
  e : pull f A ⟶ U p X
  cart : Cart f e
  I : Type
  [finite : Fintype I]
  m : ℕ
  m_ne : m ≠ 0
  u : I → (U p S ⟶ A)
  v : I → (A ⟶ U p S)
  resolve : ∑ i, v i ≫ u i = m • 𝟙 A

attribute [instance] Frame.finite

namespace Frame

variable {f : X ⟶ S} {A : Box S} (B : Frame p f A) {i : ℤ}

/-- Adjunction: vectors in A are the same as classes on X. -/
def br : (U p S ⟶ A) ≃+ (U p X ⟶ U p X) :=
  B.cart.equiv.symm

theorem br_eq (y) : B.br y = pb f y ≫ B.e := rfl

theorem deg_br {y} (d : Deg i y) : Deg i (B.br y) :=
  (d.pb f).compR B.cart.deg

theorem deg_unbr {x} (d : Deg i x) : Deg i (B.br.symm x) :=
  B.cart.deg_lift₀ d

theorem br_pre (a : U p S ⟶ U p S) (y) : B.br (a ≫ y) = pb f a ≫ B.br y := by
  rw [br_eq, pb_comp, assoc, br_eq]

/-- Multiply (on the right) by the class of a vector. -/
def right : (U p S ⟶ A) →+ (A ⟶ A) :=
  B.cart.lift.comp ((Box.pre B.e).comp B.br.toAddMonoidHom)

@[reassoc] theorem pb_right (z) : pb f (B.right z) ≫ B.e = B.e ≫ B.br z :=
  B.cart.lift_fac _

theorem br_right (y z) : B.br (y ≫ B.right z) = B.br y ≫ B.br z := by
  rw [br_eq, pb_comp, assoc, pb_right, ← assoc, ← br_eq]

theorem deg_right {z} (d : Deg i z) : Deg i (B.right z) :=
  B.cart.deg_lift₀ (B.cart.deg.compL (B.deg_br d))

variable {K : Type} [Field K] [Countable K] [IsAlgClosed K]

private theorem scale_surjective :
    Function.Surjective (scale (primary_U p (spec K))) :=
  fun a => (ac_scale a).imp fun _ h => h.symm

theorem discrete_ac
    (a : U p (spec K) ⟶ U p (spec K)) : Deg 0 a := by
  obtain ⟨r, rfl⟩ := scale_surjective a
  exact deg_scale _ _

private theorem realize
    (surj : Function.Surjective (scale (primary_U p S)))
    (τ : (U p S ⟶ A) →+ ℤ_[p]) :
    ∃ t : A ⟶ U p S, ∀ y, y ≫ t = B.m • scale (primary_U p S) (τ y) := by
  let σ := scale (primary_U p S)
  have lin (a : U p S ⟶ U p S) (y) : a ≫ σ (τ y) = σ (τ (a ≫ y)) := by
    obtain ⟨r, rfl⟩ := surj a
    have h := linear (τ.comp ((Box.post y).comp σ)) r
    simp only [AddMonoidHom.comp_apply, post_apply, σ, scale_one, id_comp] at h
    rw [h, mul_comm, scale_mul]
  refine ⟨∑ i, B.v i ≫ σ (τ (B.u i)), fun y => ?_⟩
  rw [comp_sum]
  simp only [← assoc, lin]
  simp only [assoc, ← map_sum, ← comp_sum]
  rw [B.resolve, comp_nsmul, comp_id, map_nsmul, map_nsmul]

/-- Integrate, with prescribed values on some classes
(such as Chern classes relative to p). -/
theorem integrate {f : X ⟶ spec K} {A : Box (spec K)}
    (B : Frame p f A)
    {P : Type*} [AddCommGroup P]
    (c : P →+ (U p X ⟶ U p X)) (d : P →+ ℤ)
    (dc : ∀ L, Deg 2 (c L))
    (pure : ∀ (L : P) (n : ℕ), (∃ a, c L = p.val ^ n • a) → ∃ M, L = p.val ^ n • M) :
    ∃ t, Deg (-2) t ∧ ∀ L,
      B.br.symm (c L) ≫ t = B.m • (d L • 𝟙 (U p (spec K))) := by
  obtain ⟨τ, hτ⟩ := extend c ((Int.castAddHom ℤ_[p]).comp d) pure
  obtain ⟨t, ht⟩ := B.realize scale_surjective (τ.comp B.br.toAddMonoidHom)
  refine ⟨part (0 - 2) t, deg_part _ _, fun L => ?_⟩
  rw [← (B.deg_unbr (dc L)).part_comp, (B.discrete _).eq, ht]
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.apply_symm_apply, hτ, Int.coe_castAddHom, scale_intCast]

end Frame

end

/-! ## Trace certificate

Produce a certificate which will let us evaluate a supertrace by cyclicity of
the ordinary trace.
-/

section

open Plate

theorem even_central {a : U p S ⟶ U p S} {i} (da : Deg i a) (h : Even i) (b) :
    a ≫ b = b ≫ a := by
  induction b using hom_induction with
  | add => simp [*]
  | deg j b db => rw [U_comm da db, tw_even _ (h.mul_right j)]

namespace Frame

variable {f : X ⟶ S} {A : Box S} (B : Frame p f A)

/-- Certificate for the supertrace `N` of an endomorphism `φ`. -/
def Cert (φ : A ⟶ A) (N : ℕ) : Prop :=
  ∃ (s : B.I → (A ⟶ U p S)) (w : B.I → (U p S ⟶ A)),
    (∀ y : U p S ⟶ A, y ≫ (∑ i, s i ≫ w i) = B.m^2 • odd y) ∧
    ∑ i, w i ≫ φ ≫ s i = (B.m^2 * N) • 𝟙 (U p S)

variable (t : A ⟶ U p S) (l : U p X ⟶ pull f A)

def T : (U p S ⟶ A) →+ (A ⟶ U p S) :=
  (Box.post t).comp B.right

theorem T_eq (z) : B.T t z = B.right z ≫ t := rfl

def L : (A ⟶ U p S) →+ (U p S ⟶ A) :=
  B.br.symm.toAddMonoidHom.comp ((Box.pre l).comp (pb f))

theorem br_L (v) : B.br (B.L l v) = l ≫ pb f v :=
  B.br.apply_symm_apply _

theorem L_post (v) (a : U p S ⟶ U p S) :
    B.L l (v ≫ a) = a ≫ B.L l v := by
  apply B.br.injective
  rw [br_L, pb_comp, ← assoc, br_pre, br_L,
    even_central ((B.discrete a).pb f) (by decide)]

variable {t l}

theorem turn (dt : Deg (-2) t) (y z : U p S ⟶ A) :
    y ≫ B.T t z = z ≫ B.T t (odd y) := by
  induction y using hom_induction with
  | add => simp [*]
  | deg i y dy =>
  induction z using hom_induction with
  | add => simp [*]
  | deg j z dz =>
  have eq : y ≫ B.right z = tw (i*j) (z ≫ B.right y) := by
    apply B.br.injective
    rw [br_right, map_tw, br_right, U_comm (B.deg_br dy) (B.deg_br dz)]
  rw [dy.odd, map_tw, comp_tw, T_eq, T_eq, ← assoc, eq, tw_comp, assoc]
  by_cases h : 0 = j + (i + -2)
  · rw [show j = 2 - i by omega, mul_sub, tw_sub_apply,
      tw_even _ (even_two.mul_left i), tw_self]
  have dn := dz.comp ((B.deg_right dy).comp dt)
  rw [show z ≫ B.right y ≫ t = 0 from
    (B.discrete _).eq.symm.trans (dn.eq_zero h), tw_zero, tw_zero]

variable (project : l ≫ pb f t = B.m • 𝟙 (U p X))
    (slide : ∀ y, l ≫ pb f (B.right y) = B.br y ≫ l)
include project slide

theorem roundtrip (y) : B.L l (B.T t y) = B.m • y := by
  apply B.br.injective
  rw [br_L, T_eq, pb_comp, ← assoc, slide, assoc, project, comp_nsmul,
    Category.comp_id, map_nsmul]

theorem sign (dt : Deg (-2) t) (y : U p S ⟶ A) :
    y ≫ (∑ i, B.T t (B.u i) ≫ B.L l (B.v i)) = B.m^2 • odd y := by
  have term i :
      y ≫ B.T t (B.u i) ≫ B.L l (B.v i) =
      B.L l ((B.v i ≫ B.u i) ≫ B.T t (odd y)) := by
    rw [← assoc, B.turn dt, assoc (B.v i), L_post]
  rw [comp_sum]
  simp only [term]
  rw [← map_sum, ← sum_comp, B.resolve, nsmul_comp, id_comp, map_nsmul,
    B.roundtrip project slide, sq, mul_smul]

theorem contraction (dt : Deg (-2) t) {φ : A ⟶ A} {N : ℕ}
    (r : U p X ⟶ pull f A)
    (mate : ∀ v, B.br (B.L l v ≫ φ) = r ≫ pb f v)
    (measure : B.br.symm (r ≫ B.e) ≫ t = B.m • (N • 𝟙 (U p S))) : B.Cert φ N := by
  refine ⟨fun i => B.T t (B.u i), fun i => B.L l (B.v i), B.sign project slide dt, ?_⟩
  have term i : B.br ((B.L l (B.v i) ≫ φ) ≫ B.right (B.u i)) =
      r ≫ pb f (B.v i ≫ B.u i) ≫ B.e := by
    rw [br_right, mate, assoc, br_eq, pb_comp, assoc]
  have sum : ∑ i, (B.L l (B.v i) ≫ φ) ≫ B.right (B.u i) =
      B.m • B.br.symm (r ≫ B.e) := by
    apply B.br.injective
    rw [map_sum]
    simp only [term]
    rw [← comp_sum, ← sum_comp, ← map_sum, B.resolve, map_nsmul,
      pb_id, nsmul_comp, id_comp, comp_nsmul, map_nsmul, AddEquiv.apply_symm_apply]
  simp only [T_eq, ← assoc]
  rw [← sum_comp, sum, nsmul_comp, measure, sq, mul_smul, mul_smul]

end Frame

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ScalarTrace
