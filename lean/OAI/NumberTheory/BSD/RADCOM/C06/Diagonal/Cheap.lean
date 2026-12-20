module
public import OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.Chart
import OAI.NumberTheory.BSD.RADCOM.QMat.Tactic
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic

/-!
# Cheap-wall directions for width correction

A fixed list of cheap directions (bounded cost in collapsed coordinates,
coordinate rows after collapse). Express H minus its left counterpart
by their wall thicknesses (signed), additive in H.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C06.Diagonal

open QMat
local notation "R" => WallDom.rat

/-- Widths varying with the stage index. -/
abbrev Widths := ℕ → HMat ℕ

/-- A cheap direction and charge functional. -/
structure Leg (g : Chart) where
  v : ℕ → QRow ℕ
  k : ℕ
  mem : k ∈ g.r
  ray (i) : (R (g.l ∪ g.r)).Ray (v i)
  collapse (i) : v i * g.fold = unitRow k
  fee : HMat ℕ →+ ℚ

variable {g : Chart} {p : Finset ℕ}

namespace Leg
variable (a : Leg g) {t : ℚ}

/-- Use the direction with a rational thickness, scaled by ε. -/
def wall (t : ℚ) (i : ℕ) : Wall ℤ := ⟨a.v i, 0, t * eps i⟩

theorem step (hp : g.Scope p) (ht : 0 ≤ t) (i) :
    (R (g.l ∪ p)).Step (a.wall t i) :=
  ⟨(a.ray i).mono (Finset.union_subset_union_right hp.lower),
    (RatReal.cast t).mul (eps_rat i), mul_nonneg (by exact_mod_cast ht) (eps_pos i).le⟩

theorem same (t u i) : (a.wall t i).Same (a.wall u i) := ⟨rfl,rfl⟩

theorem wall_add (t u i) : a.wall (t + u) i = a.wall t i + a.wall u i := by
  ext <;> simp [wall, _root_.add_mul]

theorem wall_zero (i) : (a.wall 0 i).t = 0 := by simp [wall]

def degree : ℚ →+ Widths where
  toFun t i := (a.wall t i).wt
  map_zero' := funext fun i => Wall.wt_zero (a.wall_zero i)
  map_add' t u := funext fun i => by rw [wall_add]; exact Wall.wt_add rfl

theorem degree_apply (t i) :
    a.degree t i = (t * eps i : ℝ) • (a.v i).sq := rfl

theorem degree_fold (t i) :
    (a.degree t i).pull g.fold = (t * eps i : ℝ) • (unitRow a.k).sq := by
  rw [degree_apply, HMat.smul_pull, ← QMat.sq_mul, collapse]

end Leg

def weight (l : List (Leg g)) (H : HMat ℕ) : Widths :=
  (l.map fun a => a.degree (a.fee H)).sum

variable (H : HMat ℕ) in
@[simp] theorem weight_nil : weight ([] : List (Leg g)) H = 0 := rfl

@[simp] theorem weight_cons (a : Leg g) (l : List (Leg g)) (H) :
    weight (a :: l) H = a.degree (a.fee H) + weight l H := by simp [weight]

@[simp] theorem weight_append (l m : List (Leg g)) (H) :
    weight (l ++ m) H = weight l H + weight m H := by simp [weight]

namespace Chart

/- We represent
  L† A H B D + (adjoint),
where L and D are the two matrices `half` and `diff` below.
At the end put both selectors A=B the right identity;
reduce by bilinearity to diagonal units. -/
private def half (g : Chart) := (2 : ℝ)⁻¹ • (diagId g.r + g.P)

private def diff (g : Chart) := diagId g.r - g.P

private def cross (g : Chart) (A : QMat ℕ ℕ) : QMat ℕ ℕ :=
  let M := g.half.adj * A * g.diff
  M + M.adj

private def Paid (g : Chart) (M : HMat ℕ → QMat ℕ ℕ) : Prop :=
  ∃ l : List (Leg g), ∀ ⦃H⦄, (R g.r).Valid H → ∀ i, (weight l H i).mat = g.cross (M H)

private theorem Paid.zero : Paid g (fun _ => 0) := ⟨[], by simp [cross]⟩

private theorem Paid.add {M N}
    (h : Paid g M) (k : Paid g N) : Paid g (fun H => M H + N H) := by
  obtain ⟨l,h⟩ := h
  obtain ⟨m,k⟩ := k
  refine ⟨l ++ m, fun H hv i => ?_⟩
  rw [weight_append, Pi.add_apply, HMat.mat_add, h hv, k hv]
  dsimp only [cross]
  qmat

private theorem Paid.sum {s : Finset ℕ} {M : ℕ → HMat ℕ → QMat ℕ ℕ}
    (h : ∀ i ∈ s, Paid g (M i)) : Paid g (fun H => ∑ i ∈ s, M i H) := by
  induction s using Finset.induction with
  | empty => simpa using Paid.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

open scoped Quaternion

private theorem diagFee (j k : ℕ) :
    ∃ f : HMat ℕ →+ ℚ, ∀ ⦃H⦄, (R g.r).Valid H →
      unitRow j * H.mat * (unitRow k).adj = (f H : ℝ) • (1 : QMat Unit Unit) := by
  let coe := Algebra.linearMap ℚ ℍ
  have c (q : ℚ) : coe q = (q : ℍ) := by simp [coe]
  obtain ⟨π,hπ⟩ := coe.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot_of_injective (by intro q t; simp [c]))
  refine ⟨⟨⟨fun H => π (H j k), by simp⟩, ?_⟩, ?_⟩
  · intro H K
    exact map_add π _ _
  intro H hv
  obtain ⟨q,hq⟩ := mem_qRat.mp (hv.entries j k)
  change _ = (π (H j k) : ℝ) • _
  apply QMat.ext; rintro ⟨⟩ ⟨⟩
  simp only [adj_unitRow, mul_unitCol_apply, unitRow_mul_apply, smul_apply,
    one_apply, ↓reduceIte]
  rw [← hq, ← c, ← LinearMap.comp_apply, hπ, c]
  simp [Algebra.smul_def]

private theorem mkLeg {j k} (hj : j ∈ g.r) (hk : k ∈ g.r)
    (f : HMat ℕ →+ ℚ) (t : ℕ → ℝ) (ht : ∀ i, RatReal (t i)) :
    ∃ a : Leg g, a.fee = f ∧
      ∀ i, a.v i = unitRow j * g.half + t i • (unitRow k * g.diff) := by
  let v i := unitRow j * g.half + t i • (unitRow k * g.diff)
  have d := cols_diagId g.r
  have r := WallDom.ray_unitRow false hj
  have cl i : v i * g.fold = unitRow j := by
    dsimp only [v, half, diff]
    qmat [g.mul_fold (d.mono g.sub), g.p_mul_fold, r.cols.mul_diagId]
  refine ⟨⟨v, j, hj, fun i => ⟨?_, ?_, ?_⟩, cl, f⟩, rfl, fun _ => rfl⟩
  · have h := g.cols.mono (Finset.subset_union_left (s₂ := g.r))
    have d' := d.mono (Finset.subset_union_right (s₁ := g.l))
    exact (((d'.add h).smul _).mul _).add (((d'.sub h).mul _).smul _)
  · have mem {x : ℝ} (hx : RatReal x) : (x : ℍ) ∈ qRat := (WallDom.scalar_iff false x).mp hx
    have e := entriesIn_diagId qRat g.r
    exact (r.entries.mul ((e.add g.rat).smul (mem (by simp)))).add
      (((WallDom.ray_unitRow false hk).entries.mul (e.sub g.rat)).smul (mem (ht i)))
  · exact fun hz => r.ne (by rw [← cl i, hz, QMat.zero_mul])

private theorem corner {j k} (hj : j ∈ g.r) (hk : k ∈ g.r) :
    Paid g (fun H => ((unitRow j).adj * unitRow j) * H.mat * ((unitRow k).adj * unitRow k)) := by
  obtain ⟨f,hf⟩ := diagFee (g := g) j k
  obtain ⟨a,e,h⟩ := mkLeg hj hk f (fun i => (2 : ℝ)⁻¹ * (eps i)⁻¹)
    (by intro; simp [eps_rat])
  obtain ⟨b,e',h'⟩ := mkLeg hj hk (-f) (fun i => -((2 : ℝ)⁻¹ * (eps i)⁻¹))
    (by intro; simp [eps_rat])
  refine ⟨[a,b], fun H hv i => ?_⟩
  simp only [weight_cons, weight_nil, add_zero, Pi.add_apply, Leg.degree_apply, e, e', h, h',
    AddMonoidHom.neg_apply, Rat.cast_neg, cross, HMat.mat_add, HMat.mat_smul, HMat.mat_sq]
  qmat [hf hv, eps_pos i]

theorem exists_list (g : Chart) :
    ∃ l : List (Leg g), ∀ ⦃H⦄, (R g.r).Valid H → ∀ i, weight l H i = H - H.pull g.P := by
  have h : Paid g (fun H => diagId g.r * H.mat * diagId g.r) := by
    simp only [diagId_eq_sum, QMat.mul_sum, QMat.sum_mul, ← adj_unitRow]
    exact Paid.sum (fun k hk => Paid.sum (fun j hj => corner hj hk))

  obtain ⟨l,h⟩ := h
  refine ⟨l, fun H hv i => HMat.ext ?_⟩
  have d := hv.on.rows.diagId_mul
  simp only [h hv, d, hv.on.cols.mul_diagId, HMat.mat_sub, HMat.mat_pull]
  dsimp only [cross, half, diff]
  qmat [d, adj_diagId g.r, H.adj_mat]

/-- The fixed program for width correction. -/
def program (g : Chart) : List (Leg g) := g.exists_list.choose

theorem program_weight (g : Chart) {H} (hv : (R g.r).Valid H) :
    weight g.program H = fun _ => H - H.pull g.P :=
  funext (g.exists_list.choose_spec hv)

end Chart
end OAI.NumberTheory.BSD.RADCOM.C06.Diagonal
