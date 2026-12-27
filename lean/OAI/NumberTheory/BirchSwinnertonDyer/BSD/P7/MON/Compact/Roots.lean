module
import Mathlib.Algebra.Module.Submodule.Union
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact.Model
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Compact: elementary root theory
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology MeasureTheory
open scoped Matrix.Norms.Frobenius Matrix RealInnerProductSpace

namespace BSD.P7.MON.Compact

variable {n : Type} [Fintype n] [DecidableEq n]

namespace Model

variable {E : Submodule ℝ (V n)} {m : Model E} {α β : V n} {x y : M n}

lemma exists_unit (ha : α ∈ m.roots) : ∃ e, m.Block α e ∧ ‖e‖ = 1 := by
  obtain ⟨-, x, hx, nx⟩ := mem_roots.mp ha
  refine ⟨_, hx.smul ((‖x‖ : ℂ)⁻¹), ?_⟩
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr nx)]

open scoped Classical in
/-- A unit vector chosen in each root space. We do not require
any compatibility of choices. -/
def e (m : Model E) (α : V n) : M n :=
  if h : α ∈ m.roots then (exists_unit h).choose else 0

lemma e_spec (ha : α ∈ m.roots) : m.Block α (m.e α) ∧ ‖m.e α‖ = 1 := by
  rw [e, _root_.dite_eq_left ha]; exact (exists_unit ha).choose_spec

lemma eb (ha : α ∈ m.roots) : m.Block α (m.e α) := (e_spec ha).1

/-- Root coordinate. -/
def c (m : Model E) (α : V n) : M n →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun x := Matrix.trace (star (m.e α) * x)
    map_add' := by simp [mul_add]
    map_smul' := by simp
  }

lemma c_apply : m.c α x = Matrix.trace (star (m.e α) * x) := rfl

lemma ce (ha : α ∈ m.roots) : m.c α (m.e α) = 1 := by
  rw [c_apply, hs_sq, (e_spec ha).2, Complex.ofReal_one, one_pow]

lemma e_ne (ha : α ∈ m.roots) : m.e α ≠ 0 := by
  intro h
  have := ce ha
  rw [h, map_zero] at this
  exact zero_ne_one this

lemma Block.br_star (hx : m.Block α x) (ha : α ∈ m.roots) :
    ⁅x, star (m.e α)⁆ = m.c α x • D α := by
  have h := hx.bracket (eb ha).str
  rw [add_neg_cancel] at h
  have h' := h.sub ((m.D_block (root_mem ha)).smul (m.c α x))
  refine sub_eq_zero.mp (m.diag_zero h'.mem h'.diag (fun a ae => ?_))
  rw [mul_sub, Matrix.trace_sub, ← trace_lie, hx.action ae, smul_mul_assoc,
    Matrix.trace_smul, Matrix.trace_mul_comm x, ← c_apply, mul_smul_comm, Matrix.trace_smul,
    trace_D, real_inner_comm a, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]

lemma br_e (ha : α ∈ m.roots) : ⁅m.e α, star (m.e α)⁆ = D α := by
  rw [(eb ha).br_star ha, ce ha, one_smul]

lemma c_br (ha : α ∈ m.roots) (x : M n) :
    m.c α ⁅x, m.e α⁆ = Matrix.trace (D α * x) := by
  rw [c_apply, Matrix.trace_mul_comm, trace_lie, br_e ha, Matrix.trace_mul_comm]

/-- Norm of the result of applying an adjoint. -/
lemma norm_br (x y : M n) :
    (‖⁅x, y⁆‖ : ℂ)^2 = Matrix.trace (star y * ⁅star x, ⁅x, y⁆⁆) := by
  rw [← hs_sq, star_lie, trace_lie]

lemma Block.strength (h : m.Block β x) (ha : α ∈ m.roots) :
    ‖⁅star (m.e α), x⁆‖^2 - ‖⁅m.e α, x⁆‖^2 = ⟪β, α⟫ * ‖x‖^2 := by
  apply Complex.ofReal_injective
  push_cast
  rw [norm_br, norm_br, star_star, ← Matrix.trace_sub, ← mul_sub, ← lie_lie,
    br_e ha, h.action (root_mem ha), mul_smul_comm, Matrix.trace_smul, hs_sq, smul_eq_mul]

lemma Block.lower_nonzero (h : m.Block β x) (nx : x ≠ 0)
    (ha : α ∈ m.roots) (hp : 0 < ⟪β, α⟫) : ⁅star (m.e α), x⁆ ≠ 0 := by
  intro eq
  have : 0 < ⟪β, α⟫ * ‖x‖^2 := by positivity
  rw [← h.strength ha, eq, norm_zero] at this
  nlinarith

lemma Block.dim_one (h : m.Block α x) (ha : α ∈ m.roots) :
    x = m.c α x • m.e α := by
  have hx := h.sub ((eb ha).smul (m.c α x))
  by_contra ne
  apply hx.lower_nonzero (sub_ne_zero.mpr ne) ha (real_inner_self_pos.mpr (nz ha))
  rw [← lie_skew, hx.br_star ha, map_sub, map_smul, ce ha, smul_eq_mul, mul_one, sub_self,
    zero_smul, neg_zero]

lemma Block.lower_raise (h : m.Block β x) (nx : x ≠ 0)
    (ha : α ∈ m.roots) (hp : 0 < ⟪β, α⟫) : ⁅m.e α, ⁅star (m.e α), x⁆⁆ ≠ 0 := by
  intro eq
  apply h.lower_nonzero nx ha hp
  have := norm_br (star (m.e α)) x
  rw [star_star, eq, mul_zero, Matrix.trace_zero] at this
  simpa using this

lemma no_double (ha : α ∈ m.roots) : α + α ∉ m.roots := by
  intro hb
  obtain ⟨-, x, hx, nx⟩ := mem_roots.mp hb
  apply hx.lower_raise nx ha
  · rw [inner_add_left]
    exact add_pos (real_inner_self_pos.mpr (nz ha)) (real_inner_self_pos.mpr (nz ha))
  · have h := (eb ha).str.bracket hx
    rw [neg_add_cancel_left] at h
    rw [h.dim_one ha, lie_smul, lie_self, smul_zero]

lemma trace_part {x y : M n} (h : Supp E (-α) x) :
    Matrix.trace (x * part E α y) = Matrix.trace (x * y) := by
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [part_apply]
  split
  · rfl
  · rename_i ne
    rw [h i j (fun e => ne ?_), zero_mul, zero_mul]
    rw [show gap E j i = -gap E i j by simp [gap], e, neg_neg]

lemma expansion (hx : x ∈ m.L) :
    part E 0 x + ∑ α ∈ m.roots, m.c α x • m.e α = x := by
  refine (congrArg (_ + ·) (Finset.sum_congr rfl ?_)).trans (decompose hx)
  intro a ha
  have e := (m.part_block hx a).dim_one ha
  rw [c_apply, trace_part (eb ha).str.supp] at e
  exact e.symm

lemma trace_cartan (ha : α ∈ m.roots)
    {a : V n} (h : part E 0 x = Complex.I • D a) :
    Matrix.trace (D α * x) = Complex.I * ⟪α, a⟫ := by
  rw [← trace_part (α := 0) (by rw [neg_zero]; exact (m.D_block (root_mem ha)).supp),
    h, mul_smul_comm, Matrix.trace_smul, trace_D, smul_eq_mul]

def Positive (m : Model E) (v α : V n) : Prop :=
  α ∈ m.roots ∧ 0 < ⟪α, v⟫

def Regular (m : Model E) (v : V n) : Prop :=
  ∀ α ∈ m.roots, ⟪α, v⟫ ≠ 0

def Simple (m : Model E) (v α : V n) : Prop :=
  m.Positive v α ∧
  ∀ β, m.Positive v β → ∀ γ, m.Positive v γ → α ≠ β + γ

lemma exists_regular (m : Model E) : ∃ v ∈ E, m.Regular v := by
  obtain ⟨v, hv, h⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists E
    (fun a : ↥m.roots => (innerSL ℝ a.val).toLinearMap)
    (fun a => ⟨a, root_mem a.property, (real_inner_self_pos.mpr (nz a.property)).ne'⟩)
  exact ⟨v, hv, fun a ha => h ⟨a, ha⟩⟩

variable {v : V n}

lemma sign (h : m.Regular v) (ha : α ∈ m.roots) :
    m.Positive v α ∨ m.Positive v (-α) := by
  rcases (h α ha).lt_or_gt with hn | hp
  · exact .inr ⟨root_neg ha, by rwa [inner_neg_left, neg_pos]⟩
  · exact .inl ⟨ha, hp⟩

lemma cross (h : m.Regular v) (ha : m.Simple v α) (hb : m.Simple v β) (hne : α ≠ β) :
    ⁅star (m.e α), m.e β⁆ = 0 := by
  by_contra hn
  have root := ((eb ha.1.1).str.bracket (eb hb.1.1)).root (by
    rw [Ne, neg_add_eq_zero]; exact hne) hn
  rcases sign h root with hp | hp
  · exact hb.2 _ hp _ ha.1 (by abel)
  · exact ha.2 _ hp _ hb.1 (by abel)

lemma split_positive (ha : m.Positive v α) (hn : ¬m.Simple v α) :
    ∃ β γ, m.Positive v β ∧ m.Positive v γ ∧ α = β + γ ∧ 0 < ⟪α, β⟫ := by
  rw [Simple, and_iff_right ha] at hn
  push Not at hn
  obtain ⟨β, hb, γ, hg, he⟩ := hn
  rcases lt_or_ge 0 ⟪α, β⟫ with hp | hp
  · exact ⟨β, γ, hb, hg, he, hp⟩
  · refine ⟨γ, β, hg, hb, he.trans (add_comm ..), ?_⟩
    have : 0 < ⟪α, β + γ⟫ := by
      rw [← he]; exact real_inner_self_pos.mpr (nz ha.1)
    rw [inner_add_right] at this
    linarith

/-- Generation from simple roots. A nonsimple positive root space can be
reached as a bracket of positive root spaces of smaller height, by the
norm identity for lowering followed by raising. -/
lemma generate (h : m.Regular v)
    (S : Submodule ℂ (M n)) (str : ∀ x ∈ S, star x ∈ S)
    (br : ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ ∈ S)
    (cartan : ∀ a ∈ E, D a ∈ S)
    (hs : ∀ a, m.Simple v a → m.e a ∈ S) : m.L ≤ S := by
  classical
  let bad := m.roots.filter (fun a => m.Positive v a ∧ m.e a ∉ S)
  have reduce {a} (ha : a ∈ m.roots) (ea : m.e a ∈ S) {z} (hz : m.Block a z) : z ∈ S := by
    rw [hz.dim_one ha]; exact S.smul_mem _ ea
  have hb : ¬bad.Nonempty := by
    intro hb
    obtain ⟨a, ha, low⟩ := bad.exists_min_image (fun b => ⟪b, v⟫) hb
    obtain ⟨-, pa, na⟩ := Finset.mem_filter.mp ha
    obtain ⟨b, g, pb, pg, eq, hp⟩ := split_positive pa (fun p => na (hs _ p))
    have ih {d} (p : m.Positive v d) (lt : ⟪d, v⟫ < ⟪a, v⟫) : m.e d ∈ S := by
      by_contra nd
      exact lt.not_ge (low d (Finset.mem_filter.mpr ⟨p.1, p, nd⟩))
    have B := ih pb (by rw [eq, inner_add_left]; linarith [pg.2])
    have G := ih pg (by rw [eq, inner_add_left]; linarith [pb.2])
    have hz := (eb pb.1).str.bracket (eb pa.1)
    rw [show -b + a = g by rw [eq]; abel] at hz
    have hw := (eb pb.1).bracket hz
    rw [← eq] at hw
    have wn := (eb pa.1).lower_raise (e_ne pa.1) pb.1 hp
    have wm := br _ B _ (reduce pg.1 G hz)
    rw [hw.dim_one pa.1] at wm wn
    exact na ((S.smul_mem_iff (left_ne_zero_of_smul wn)).mp wm)
  have pos {a} (p : m.Positive v a) : m.e a ∈ S := by
    by_contra n
    exact hb ⟨a, Finset.mem_filter.mpr ⟨p.1, p, n⟩⟩
  intro z hz
  rw [← decompose hz]
  apply S.add_mem
  · have hp := m.part_block hz 0
    obtain ⟨a, ha, b, hb, e⟩ := m.diag_repr hp.mem hp.diag
    rw [e]; exact S.add_mem (cartan a ha) (S.smul_mem _ (cartan b hb))
  · apply S.sum_mem
    intro a ha
    have hp := m.part_block hz a
    rcases sign h ha with p | p
    · exact reduce p.1 (pos p) hp
    · simpa using str _ (reduce p.1 (pos p) hp.str)

section Transport
variable {F : Submodule ℝ (V n)} {r : Model F}
  (f : V n ≃ₗᵢ[ℝ] V n) (hf : ∀ a, f a ∈ r.roots ↔ a ∈ m.roots)
include hf

lemma Regular.map (h : m.Regular v) : r.Regular (f v) := by
  intro a ha
  obtain ⟨a, rfl⟩ := f.surjective a
  rw [f.inner_map_map]
  exact h a ((hf a).mp ha)

lemma pos_map : r.Positive (f v) (f α) ↔ m.Positive v α := by
  rw [Positive, Positive, hf, f.inner_map_map]

lemma simple_map : r.Simple (f v) (f α) ↔ m.Simple v α := by
  rw [Simple, Simple, pos_map f hf]
  refine and_congr_right (fun _ => ⟨?_, ?_⟩)
  · intro h b pb g pg e
    apply h (f b) ((pos_map f hf).mpr pb) (f g) ((pos_map f hf).mpr pg)
    rw [e, map_add]
  · intro h b pb g pg e
    obtain ⟨b, rfl⟩ := f.surjective b
    obtain ⟨g, rfl⟩ := f.surjective g
    apply h b ((pos_map f hf).mp pb) g ((pos_map f hf).mp pg)
    exact f.injective (by rw [e, map_add])

end Transport

end Model

/-! ### Realization of reflections -/

section
omit [DecidableEq n]

def mirror (α : V n) : V n ≃ₗᵢ[ℝ] V n :=
  (ℝ ∙ α)ᗮ.reflection

lemma mirror_apply (α a : V n) :
    mirror α a = a - (2 * (⟪α, a⟫ / ‖α‖^2)) • α := by
  rw [mirror, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    neg_sub]
  simp [mul_smul, two_smul]

lemma mirror_self (α : V n) : mirror α α = -α :=
  Submodule.reflection_orthogonalComplement_singleton_eq_neg α

lemma mirror_twice (α a : V n) : mirror α (mirror α a) = a :=
  Submodule.reflection_reflection ..

lemma mirror_mem {E : Submodule ℝ (V n)} {α a : V n} (h : α ∈ E) (ha : a ∈ E) :
    mirror α a ∈ E := by
  rw [mirror_apply]
  exact E.sub_mem ha (E.smul_mem _ h)
end

private lemma rotate (x h : M n) (eq : ⁅x, ⁅x, h⁆⁆ = -h) :
    adj (ex (Real.pi • x)) h = -h := by
  let v (t : ℝ) := Real.cos t • h + Real.sin t • ⁅x, h⁆
  have der (t : ℝ) : HasDerivAt v ⁅x, v t⁆ t := by
    unfold v
    refine (((Real.hasDerivAt_cos t).smul_const h).add
      ((Real.hasDerivAt_sin t).smul_const _)).congr_deriv ?_
    rw [lie_add, lie_smul, lie_smul, eq, smul_neg, neg_smul, add_comm]
  simpa [v] using adj_flow x v der Real.pi

namespace Model

variable {E : Submodule ℝ (V n)} {m : Model E} {α β : V n}

def axis (m : Model E) (α : V n) : M n :=
  Real.sqrt ((2 * ‖α‖^2)⁻¹) • (m.e α - star (m.e α))

def w (m : Model E) (α : V n) : G n := ex (Real.pi • axis m α)

lemma wK (ha : α ∈ m.roots) : m.w α ∈ m.K :=
  let x := (eb ha).mem
  m.ex_mem
    (m.L.smul_of_tower_mem _ (m.L.smul_of_tower_mem _ (m.L.sub_mem x (m.Lstar x))))
    (((skew_sub_star _).real_smul _).real_smul _)

private lemma hit (ha : α ∈ m.roots) {a : V n} (h : a ∈ E) :
    ⁅m.e α - star (m.e α), D a⁆ = (-⟪α, a⟫) • (m.e α + star (m.e α)) := by
  rw [← lie_skew, lie_sub, (eb ha).action h, (eb ha).str.action h, inner_neg_left,
    Complex.coe_smul, Complex.coe_smul]
  module

private lemma hit_twice (ha : α ∈ m.roots) :
    ⁅axis m α, ⁅axis m α, D α⁆⁆ = -D α := by
  have hp : ‖α‖ ≠ 0 := norm_ne_zero_iff.mpr (nz ha)
  rw [axis, smul_lie, smul_lie, hit ha (root_mem ha), real_inner_self_eq_norm_sq,
    lie_smul, lie_smul, sub_lie, lie_add, lie_add, lie_self, lie_self,
    ← lie_skew (star (m.e α)) (m.e α), br_e ha, smul_smul, ← sq, Real.sq_sqrt (by positivity)]
  match_scalars
  field_simp
  ring

lemma wD (ha : α ∈ m.roots) {a : V n} (h : a ∈ E) :
    adj (m.w α) (D a) = D (mirror α a) := by
  let t := ⟪α, a⟫ / ‖α‖^2
  have hb := E.sub_mem h (E.smul_mem t (root_mem ha))
  have hi : ⟪α, a - t • α⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    unfold t
    rw [div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (nz ha))), sub_self]
  have fixed : adj (m.w α) (D (a - t • α)) = D (a - t • α) := by
    refine adj_eq.mpr (ex_commute ?_)
    rw [Commute, SemiconjBy, ← sub_eq_zero, ← Ring.lie_def, axis, smul_lie, smul_lie,
      hit ha hb, hi, neg_zero, zero_smul, smul_zero, smul_zero]
  rw [map_sub, map_smul, map_sub, adj_real,
    show adj (m.w α) (D α) = _ from rotate _ _ (hit_twice ha)] at fixed
  rw [sub_eq_iff_eq_add.mp fixed, mirror_apply, map_sub, map_smul]
  change _ = D a - (2 * t) • D α
  module

lemma w_tor (ha : α ∈ m.roots) {a : V n} (h : a ∈ E) :
    act (m.w α) (tor a) = tor (mirror α a) := by
  rw [tor, ← ex_adj, map_smul, wD ha h, tor]

lemma mirror_root (ha : α ∈ m.roots) (hb : β ∈ m.roots) : mirror α β ∈ m.roots := by
  have hx := m.adj_mem (wK ha) (eb hb).mem
  have h : m.Block (mirror α β) (adj (m.w α) (m.e β)) := by
    refine ⟨hx, supp_of_action (mirror_mem (root_mem ha) (root_mem hb)) ?_⟩
    intro a hae
    have r := mirror_mem (root_mem ha) hae
    generalize hw : mirror α a = b at r
    have he : a = mirror α b := by rw [← hw, mirror_twice]
    rw [he, ← wD ha r, ← adj_lie, (eb hb).action r, map_smul, (mirror α).inner_map_map]
  exact h.root (by simpa using nz hb) ((map_ne_zero_iff _ (adj _).injective).mpr (e_ne hb))

lemma mirror_perm (ha : α ∈ m.roots) :
    ∃ p : Equiv.Perm n, ∀ a ∈ E, pv p a = mirror α a := by
  obtain ⟨p, h⟩ := match_perm (m.w α)
  exact ⟨p, fun a ae => h _ _ (wD ha ae)⟩

lemma Block.tor_action {x : M n} (h : m.Block α x) {a : V n} (ha : a ∈ E) :
    adj (tor a) x = cis ⟪α, a⟫ • x := by
  ext i j : 2
  rw [adj_tor, Matrix.smul_apply, smul_eq_mul, ← gap_inner E i j ha]
  by_cases e : gap E i j = α
  · rw [e]
  · rw [h.supp i j e, mul_zero, mul_zero]

end Model

omit [DecidableEq n] in
def coroot (α : V n) := (2 / ‖α‖^2) • α

namespace Model
variable {E : Submodule ℝ (V n)} {m : Model E} {α : V n}

/-- The half-period element for a coroot commutes with the rotation,
but also that rotation inverts it. -/
lemma coroot_period (ha : α ∈ m.roots) : tor ((2 * Real.pi) • coroot α) = 1 := by
  let a := Real.pi • coroot α
  have h : a ∈ E := E.smul_mem _ (E.smul_mem _ (root_mem ha))
  have he : cis ⟪α, a⟫ = 1 := by
    unfold a coroot
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (nz ha))), mul_comm, cis_two_pi]
  have hx : adj (tor a) (axis m α) = axis m α := by
    rw [axis, adj_real, map_sub, adj_star (TU E (tor_mem h)), (eb ha).tor_action h,
      he, one_smul]
  have commute : act (tor a) (m.w α) = m.w α := by
    rw [w, ← ex_adj, adj_real, hx]
  have rn : mirror α a = -a := by
    unfold a coroot
    rw [map_smul, map_smul, mirror_self, smul_neg, smul_neg]
  have hwa := w_tor ha h
  rw [act_apply, mul_inv_eq_iff_eq_mul] at commute
  rw [rn, tor_neg, act_apply, ← commute, mul_inv_cancel_right] at hwa
  rw [two_mul, add_smul, tor_add]
  exact eq_inv_iff_mul_eq_one.mp hwa

lemma integral_pairing (ha : α ∈ m.roots) {x : V n} (hx : x ∈ lattice E) :
    ∃ k : ℤ, ⟪x, coroot α⟫ = k := by
  obtain ⟨f, -, h⟩ := lattice_exp hx
  have mem : (2 * Real.pi) • coroot α ∈ E := E.smul_mem _ (E.smul_mem _ (root_mem ha))
  apply cis_period
  rw [← real_inner_smul_right, ← h _ mem, coroot_period ha,
    ← tor_zero, h _ E.zero_mem, inner_zero_right, cis_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact.Model
