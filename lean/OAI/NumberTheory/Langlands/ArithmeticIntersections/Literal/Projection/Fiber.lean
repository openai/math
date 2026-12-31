module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Projection.Reduction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Lagrange

/-!
# Fiber interpolation over the good shell
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open Filter Topology

namespace Projection

open Polynomial Study

variable {p : ℕ} [Fact p.Prime]
variable {S : Study (Tilt p (Cp p))} {A : S.Star} {L : Sheet A}
variable (π : Projection L)

structure Fiber (a : Cp p) where
  good : π.Good a
  Z : Fin π.P.natDegree → Cp p
  U : Fin π.P.natDegree → Fin L.F.natDegree → Cp p
  rootZ (i) : (baseEval π.P a).eval (Z i) = 0
  rootU (i j) : (baseEval L.F (Z i)).eval (U i j) = 0
  injZ : Function.Injective Z
  injU (i) : Function.Injective (U i)

variable {a : Cp p}

lemma fiber (ha : π.Good a) : Nonempty (π.Fiber a) := by
  obtain ⟨Z,zi,rz⟩ := roots_enum (π.monic.map _).ne_zero (π.monic.natDegree_map _)
    (fun x hx => norm_pos_iff.mp (π.d_pos.trans_le (π.deriv_z ha hx)))
  choose U ui ru using fun i => roots_enum (L.monic.map _).ne_zero (L.monic.natDegree_map _)
    (fun x hx => norm_pos_iff.mp (π.d_pos.trans_le (π.deriv_u ha.2.le (rz i) hx)))
  exact ⟨ha,Z,U,rz,ru,zi,ui⟩

def cost := π.d⁻¹ ^ π.P.natDegree * π.d⁻¹ ^ L.F.natDegree

lemma one_le_cost : 1 ≤ π.cost := by
  have h := (one_le_inv₀ π.d_pos).mpr π.d_small
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h) (one_le_pow₀ h)

namespace Fiber

variable {π} (F : π.Fiber a)

lemma normZ (i) : ‖F.Z i‖ ≤ 1 := π.norm_z F.good.2.le (F.rootZ i)

lemma normU (i j) : ‖F.U i j‖ ≤ 1 :=
  (PolyBound₂.base L.coeff_le (F.normZ i)).root (L.monic.map _) (F.rootU i j)

lemma sepZ (i j) (hne : i ≠ j) : π.d ≤ dist (F.Z i) (F.Z j) :=
  (π.deriv_z F.good (F.rootZ j)).trans
    ((π.coeff_le.base F.good.2.le).sep (π.monic.map _) (F.rootZ i) (F.rootZ j)
      (F.injZ.ne hne))

lemma sepU (i j k) (hne : j ≠ k) : π.d ≤ dist (F.U i j) (F.U i k) :=
  (π.deriv_u F.good.2.le (F.rootZ i) (F.rootU i k)).trans
    ((PolyBound₂.base L.coeff_le (F.normZ i)).sep (L.monic.map _) (F.rootU i j)
      (F.rootU i k) ((F.injU i).ne hne))

def sample (k : π.Index) :=
  (π.surj F.good.2.le (F.rootZ k.1) (F.rootU k.1 k.2)).choose

lemma spec (k : π.Index) : π.t (F.sample k) = a ∧ L.z (F.sample k) = F.Z k.1 ∧
    L.u (F.sample k) = F.U k.1 k.2 :=
  (π.surj F.good.2.le (F.rootZ k.1) (F.rootU k.1 k.2)).choose_spec

lemma sample_mem {k : π.Index} (ha : ‖a‖ = π.s) : F.sample k ∈ π.region ∩ π.collar := by
  have h : ‖π.t (F.sample k)‖ = π.s := by rw [(F.spec _).1,ha]
  exact ⟨h.le, (π.good _ h.ge (h.trans_lt π.s_lt)).1⟩

def weight (b k : π.Index) :=
  (cardPoly F.Z k.1).coeff b.1.val * (cardPoly (F.U k.1) k.2).coeff b.2.val

lemma weight_bound (b k) : ‖F.weight b k‖ ≤ π.cost := by
  have h₁ := cardPoly_bound F.normZ π.d_pos π.d_small F.sepZ k.1 b.1.val
  have h₂ := cardPoly_bound (F.normU k.1) π.d_pos π.d_small (F.sepU k.1) k.2 b.2.val
  rw [Fintype.card_fin] at h₁ h₂
  exact Ultra.mul h₁ h₂

lemma delta (b c : π.Index) :
    ∑ k, F.weight b k * π.term c (F.sample k) = if c = b then 1 else 0 := by
  let f i := (cardPoly F.Z i).coeff b.1.val * F.Z i ^ c.1.val
  let g i j := (cardPoly (F.U i) j).coeff b.2.val * F.U i j ^ c.2.val
  have hf : ∑ i, f i = if c.1 = b.1 then 1 else 0 := cardPoly_delta F.injZ _ _
  have hg i : ∑ j, g i j = if c.2 = b.2 then 1 else 0 := cardPoly_delta (F.injU _) _ _
  have h k : F.weight b k * π.term c (F.sample k) = f k.1 * g k.1 k.2 := by
    rw [weight, term, (F.spec k).2.1, (F.spec k).2.2]
    exact mul_mul_mul_comm ..
  simp only [h,Fintype.sum_prod_type, ← Finset.mul_sum,hg, ← Finset.sum_mul,hf]
  simp only [Prod.ext_iff]
  by_cases h : c.1 = b.1 <;> simp [h]

lemma recover (Q) (b) : ∑ k, F.weight b k * π.synth Q (F.sample k) = (Q b).eval a := by
  simp only [synth, (F.spec _).1, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, delta]

def Over (E : Subfield (Cp p)) :=
  (∀ i, F.Z i ∈ E) ∧ (∀ i j, F.U i j ∈ E)

lemma stages_over (ha : a ∈ algField p) : ∀ᶠ E in stages p, F.Over E := by
  have hz i := alg_of_root (coeff_baseEval_mem π.alg ha) (π.monic.map _).ne_zero (F.rootZ i)
  have hu i j := alg_of_root (coeff_baseEval_mem L.alg (hz i)) (L.monic.map _).ne_zero
    (F.rootU i j)
  exact (eventually_all.mpr (fun i => stages_mem (hz i))).and
    (eventually_all.mpr (fun i => eventually_all.mpr (fun j => stages_mem (hu i j))))

variable {F} {E : Subfield (Cp p)}

lemma Over.sample (h : F.Over E) (k) : L.Coord E (F.sample k) := by
  rw [Sheet.Coord,(F.spec k).2.1,(F.spec k).2.2]
  exact ⟨h.1 _,h.2 _ _⟩

lemma Over.weight (h : F.Over E) (b k) : F.weight b k ∈ E :=
  E.mul_mem (cardPoly_mem h.1 _ _) (cardPoly_mem (h.2 _) _ _)

end Fiber

lemma synth_bound {M : ℝ} (hm : 0 ≤ M) {Q} (h : ∀ x, ‖π.synth Q x‖ ≤ M) (b) :
    PolyBound (Q b) (π.cost * M) := by
  refine polyBound_of_shell π.s_lt (fun a hlo hhi => ?_)
  obtain ⟨F⟩ := π.fiber (a := a) ⟨hlo,hhi⟩
  rw [← F.recover]
  exact Ultra.sum (mul_nonneg (zero_le_one.trans π.one_le_cost) hm)
    (fun k _ => Ultra.mul (F.weight_bound b k) (h _))

structure Ready (E : Subfield (Cp p)) : Prop where
  closed : IsClosed (E : Set (Cp p))
  coeffP (i j) : (π.P.coeff i).coeff j ∈ E
  coeffF (i j) : (L.F.coeff i).coeff j ∈ E
  over : L.Over E π.t

lemma ready : ∀ᶠ E in stages p, π.Ready E := by
  filter_upwards [stages_closed, stages_poly₂ π.alg, stages_poly₂ L.alg, π.over]
    with E hc hp hf ho
  exact ⟨hc,hp,hf,ho⟩

private lemma inj {ι : Type*} {f g : ι → Cp p}
    (h : ∀ i j, i ≠ j → π.d ≤ dist (f i) (f j))
    {r : ℝ} (hr : r < π.d) (hg : ∀ i, dist (g i) (f i) ≤ r) :
    Function.Injective g := by
  intro i j he
  by_contra hn
  refine hr.not_ge ((h i j hn).trans (Ultra.trans ((dist_comm ..).trans_le (hg i)) ?_))
  exact he.symm ▸ hg j

variable {π}

lemma Fiber.move (F : π.Fiber a) {r : ℝ} (hr : 0 ≤ r) (hd : r < π.d)
    {b} (hb : π.Good b) (h : dist b a ≤ r * π.d * π.d) :
    ∃ G : π.Fiber b, (∀ k, L.sep (G.sample k) (F.sample k) ≤ r) ∧
      ∀ ⦃E⦄, π.Ready E → F.Over E → b ∈ E → G.Over E := by
  have hd' := mul_le_of_le_one_right hr π.d_small
  let Z i := hensel (baseEval π.P b) (F.Z i)
  have hz i := π.coeff_le.start π.monic F.good.2.le (F.rootZ i)
    (π.deriv_z F.good (F.rootZ i)) (mul_nonneg hr π.d_pos.le) (hd'.trans_lt hd) h
  have dz i : dist (Z i) (F.Z i) ≤ r := (hz i).close.trans hd'
  let U i j := hensel (baseEval L.F (Z i)) (F.U i j)
  have hu i j := PolyBound₂.start L.coeff_le L.monic (F.normZ i) (F.rootU i j)
    (π.deriv_u F.good.2.le (F.rootZ i) (F.rootU i j)) hr hd (hz i).close
  have du i j : dist (U i j) (F.U i j) ≤ r := (hu i j).close
  let G : π.Fiber b := ⟨hb,Z,U,fun i => (hz i).equation, fun i j => (hu i j).equation,
    inj π F.sepZ hd dz, fun i => inj π (F.sepU i) hd (du i)⟩
  refine ⟨G,fun k => ?_,?_⟩
  · rw [Sheet.sep,(G.spec k).2.1,(G.spec k).2.2,(F.spec k).2.1,(F.spec k).2.2]
    exact max_le (dz _) (du _ _)
  · intro E he hf hb
    have mz i := (hz i).mem he.closed (coeff_baseEval_mem he.coeffP hb) (hf.1 i)
    exact ⟨mz,fun i j => (hu i j).mem he.closed (coeff_baseEval_mem he.coeffF (mz i))
      (hf.2 i j)⟩

end Projection

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal
