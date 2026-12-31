module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Defs

/-! Sup gauge on a countable product. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ACloud

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
variable (A : ACloud E X)

/-- Smaller weight means smaller balls. -/
def reweight (w : ℝ≥0) (hw : 0 < w) : ACloud E X where
  ball r := A.ball (w*r)
  stone := A.stone
  torsion := A.torsion
  compact r := A.compact _
  mono _ _ h := A.mono (mul_le_mul_right h _)
  sep := by rw [mul_zero, A.sep]
  right h := A.right fun t ht => by
    specialize h (t/w) ((lt_div_iff₀' hw).mpr ht)
    rwa [mul_div_cancel₀ _ hw.ne'] at h
  add hx hy := by rw [mul_add]; exact A.add hx hy
  neg hx := A.neg hx
  root hn h := A.root hn (by rwa [mul_left_comm] at h)

theorem reweight_tame (w) (hw : 0 < w) : (A.reweight w hw).tame = A.tame := by
  ext x
  constructor
  · intro h c hc
    obtain ⟨r,q⟩ := h c hc
    exact ⟨w*r,q⟩
  · intro h c hc
    obtain ⟨r,q⟩ := h c hc
    exact ⟨r/w,show A.fee x (w*(r/w)) ≤ c from by rwa [mul_div_cancel₀ _ hw.ne']⟩

variable {ι : Type} [Countable ι] {Y : ι → Type}
  [∀ i, AddCommGroup (Y i)] [∀ i, Module E.R (Y i)]
  (B : ∀ i, ACloud E (Y i))

def pi : ACloud E (∀ i, Y i) where
  ball r := {v | ∀ i, v i ∈ (B i).ball r}
  stone := .pi fun i => (B i).stone
  torsion hn _ _ h := funext fun i => (B i).torsion hn (congrFun h i)
  compact r := by
    rw [ofPred_forall]
    have s := Point.Stone.pi (fun i => (B i).stone)
    exact s.iInter fun i => s.preimage (f := fun v : ∀ j, Y j => v i) (B i).stone
      (fun _ _ => rfl) ((B i).compact r)
  mono _ _ h _ hv i := (B i).mono h (hv i)
  sep := by ext v; simp [sep, funext_iff]
  right h i := (B i).right fun _ w => h _ w i
  add hu hv i := (B i).add (hu i) (hv i)
  neg hu i := (B i).neg (hu i)
  root hn h := by
    choose v w e using fun i => (B i).root hn (h i)
    exact ⟨v,w,funext e⟩

theorem pi_ball (r v) : v ∈ (pi B).ball r ↔ ∀ i, v i ∈ (B i).ball r := Iff.rfl

theorem pi_eval {v} (h : v ∈ (pi B).tame) (i) : v i ∈ (B i).tame := by
  intro c hc
  obtain ⟨r,w⟩ := h c hc
  exact ⟨r,E.payMono w fun _ p => p i⟩

def eval (i) : (pi B).tame →ₗ[E.R] (B i).tame where
  toFun v := ⟨_,pi_eval B v.property i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Countable ι] in
theorem pi_few (s : Finset ι) (v : ∀ i, Y i) (h : ∀ i ∈ s, v i ∈ (B i).tame)
    (c : ℝ≥0∞) (hc : 0 < c) :
    ∃ r, E.cost {m | ∀ i ∈ s, m • v i ∈ (B i).ball r} ≤ c := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => exact ⟨0,E.payFree (by simp)⟩
  | @insert i s _ ih =>
    obtain ⟨r,w⟩ := h i (by simp) _ (ENNReal.half_pos hc.ne')
    obtain ⟨r',w'⟩ := ih (fun j hj => h j (by simp [hj])) _ (ENNReal.half_pos hc.ne')
    refine ⟨max r r', le_trans (E.payBoth w w' ?_) (ENNReal.add_halves _).le⟩
    intro m a b j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact (B j).mono (le_max_left ..) a
    · exact (B j).mono (le_max_right ..) (b j hj)

theorem pi_tame_finite (s : Finset ι) (v : ∀ i, Y i) (h : ∀ i ∈ s, v i ∈ (B i).tame)
    (off : ∀ i ∉ s, v i = 0) : v ∈ (pi B).tame := by
  intro c hc
  obtain ⟨r,w⟩ := pi_few B s v h c hc
  refine ⟨r,E.payMono w fun m k i => ?_⟩
  by_cases hi : i ∈ s
  · exact k i hi
  simpa [off i hi] using (B i).zero r

omit [Countable ι] in
def piFinite [Finite ι] : (pi B).tame ≃ₗ[E.R] (∀ i, (B i).tame) where
  toFun v i := eval B i v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨fun i => v i, by
    cases nonempty_fintype ι
    exact pi_tame_finite B .univ _ (fun i _ => (v i).property) (by simp)⟩
  left_inv _ := rfl
  right_inv _ := rfl

end ACloud

end OAI.NumberTheory.Langlands.BlochKato.TP
