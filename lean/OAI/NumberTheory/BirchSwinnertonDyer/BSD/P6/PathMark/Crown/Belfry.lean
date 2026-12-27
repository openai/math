module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Language
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Curtain


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown
open Plate Paint CategoryTheory

variable {F : Type} [Field F]

/-- Bigraded representable cells, width ≤ rank, with exactly one vertex
(in degree zero) at each rank. The vertex coefficient, with injection
labels forgotten, defines an augmentation to ℚ in that rank. -/
structure Belfry (F : Type) [Field F] extends Draft F where
  rk : Cell → ℤ
  rk_δ t : toFan.On (fun i => rk i = rk t) (δ.row t)
  le_rk t : (width t).rank ≤ rk t
  deg_nonneg t : 0 ≤ deg t
  vertex : ℕ → Cell
  deg_vertex n : deg (vertex n) = 0
  rk_vertex n : rk (vertex n) = n
  width_vertex n : (width (vertex n)).rank = n
  eq_vertex t : deg t = 0 → t = vertex (width t).rank
  vertex_δ t n : toFan.bare (δ.row t) (vertex n) = 0

namespace Belfry

variable (P : Belfry F)

attribute [simp] deg_vertex rk_vertex width_vertex

@[instance_reducible] def fiber (a : VI F) : D (P.Idx a) where
  rk i := P.rk i.cell
  deg i := P.deg i.cell
  δ := P.δ.app
  δδ := P.square
  δ_pure := by
    intro x r d hx
    refine P.δ.on (H := fun t => P.rk t = r ∧ P.deg t = d)
      (K := fun t => P.rk t = r ∧ P.deg t = d - 1) hx ?_
    rintro t ⟨rfl, rfl⟩ i hi
    exact ⟨P.rk_δ t i hi, P.deg_δ t i hi⟩

variable {a b : VI F}

@[simp] theorem fiber_rk (i : P.Idx a) :
    (P.fiber a).rk i = P.rk i.cell := rfl

@[simp] theorem fiber_deg (i : P.Idx a) :
    (P.fiber a).deg i = P.deg i.cell := rfl

@[simp] theorem fiber_δ :
    (P.fiber a).δ = P.δ.app := rfl

theorem pull_maps (f : a ⟶ b) : (P.fiber b).Maps (P.fiber a) (P.pull f) where
  map_δ x := (P.δ.natural₀ f x).symm
  map_pure := by
    intro x r d hx
    rw [add_zero]
    exact Fan.On.pull (H := fun t => P.rk t = r ∧ P.deg t = d) hx f

theorem vertex_coeff_δ (x : P.Val a) (n : ℕ) :
    P.bare (P.δ.app x) (P.vertex n) = 0 := by
  induction x using Free.ind with
  | atom i => rw [P.δ.bare_dot, P.vertex_δ]
  | zero => simp
  | add _ _ h k => simp [h, k]
  | smul _ _ h => simp [h]

/-- Lift cycles killed by augmentation at a prescribed rank. -/
def Clear (r : ℕ) : Prop :=
  ∀ (a : VI F), a.rank ≤ r →
    ∀ {x d}, (P.fiber a).Pure x r d → P.δ.app x = 0 → P.bare x (P.vertex r) = 0 →
    ∃ y, (P.fiber a).Pure y r (d + 1) ∧ P.δ.app y = x

/-- No component of the differential enters width zero. -/
def Quiet : Prop :=
  ∀ t, P.On (fun i => 0 < (P.width i).rank) (P.δ.row t)

theorem Quiet.on {P : Belfry F} (h : P.Quiet) (x : P.Val a) :
    P.On (fun i => 0 < (P.width i).rank) (P.δ.app x) :=
  P.δ.on (H := fun _ => True) (fun _ _ => trivial) (fun t _ => h t)

end Belfry

/-- Configuration-test slope conclusion. -/
def SharpBelfry (F : Type) [Field F] : Prop :=
  ∀ (P : Belfry F) (r : ℕ), P.Clear r → P.Quiet →
    ∀ t, P.rk t = r → (P.width t).rank = 0 → 2 * (r : ℤ) ≤ P.deg t

/-- Frame system: presheaf of module chains, quasi-isomorphic on
each fiber to a copy of the algebra (shifted in rank). Also equipped
with a suspension operation, using block sum even on labels of
injections. -/
structure Carillon (F : Type) [Field F] extends Belfry F where
  rk_eq t : rk t = (width t).rank
  width_zero t : (width t).rank = 0 → deg t = 0

  α : Type
  A : Alg α
  tip : A.Tip
  action a : Action (toBelfry.fiber a) A
  pull_act {a b : VI F} (f : a ⟶ b) x y :
    toFan.pull f ((action b).act x y) = (action a).act (toFan.pull f x) y

  enter (a : VI F) : Free α →ₗ[ℚ] toFan.Val a
  enter_maps a : A.reg.Maps (action a) (enter a) a.rank
  enter_qi a r : A.QI (toBelfry.fiber a) (enter a) a.rank r
  bare_enter a n : toFan.bare (enter a (A.u n)) = dot (vertex (n + a.rank))

  σ (s : ℕ) : Op toFan toFan (VI.plus s)
  σ_maps s a : (action a).Maps (action ((VI.plus s).obj a)) (σ s).app s
  bare_σ s n : toFan.bare ((σ s).row (vertex n)) = dot (vertex (s + n))

variable {r : ℕ} {m : ℤ}

namespace Carillon

/-- Lift a request's augmentation at its rank. -/
structure Reply (S : Carillon F) (u : Request F r m) where
  f : Op u.T.toFan S.toFan
  pure_row i : (S.fiber (u.T.width i)).Pure (f.row i) r (u.T.deg i)
  chain_row i : S.δ.app (f.row i) = f.app (u.T.δ.row i)
  coeff i : S.bare (f.row i) (S.vertex r) = u.t i

def Responds (S : Carillon F) : Prop :=
  ∀ {r m} (u : Request F r m), Nonempty (S.Reply u)

end Carillon

variable {α : Type}

/-- Model (up to prescribed rank) with its own triangular module
resolution. A slot in rank 0 (the peg); other slots are in positive
rank, degree at least two. -/
structure Lacuna (A : Alg α) (r : ℕ) where
  β : Type
  P : Alg β
  φ : Free β →ₗ[ℚ] Free α
  maps : P.Maps A φ
  qi : ∀ n : ℤ, n ≤ r → P.QI A.toD φ 0 n

  Θ : Type
  C : Curtain P Θ
  full : C.Full
  peg : Θ
  rk_peg : C.rk peg = 0
  deg_peg : C.deg peg = 0
  pitch_peg : C.pitch peg = 0
  other : ∀ i, i ≠ peg → 0 < C.rk i ∧ 2 ≤ C.deg i
  rk_le i : C.rk i ≤ r

  /-- Decomposition modulo stabilization. -/
  resolve : ∀ (n : ℕ), n ≤ r → ∀ {x d}, (P.pair C.toGrade).Pure x n d →
    C.δ P.reg x = 0 →
    ∃ y, ∃ a : ℚ, (P.pair C.toGrade).Pure y n (d + 1) ∧
      C.δ P.reg y = x - a • slot peg (P.u n)

namespace Lacuna

variable {A : Alg α} (L : Lacuna A r)

def Blocked : Prop :=
  ∀ i, 2 * L.C.rk i ≤ L.C.deg i

/-- Critical coefficients and chain identities for a cycle
of rank `r`, degree `2m-2`, given the slope bound. The
weights come from critical (line of slope 2) slots. Label
the peg by the star too, with low weight zero as opposed
to weight `m` for the quadratic coefficients of the cycle.
-/
structure Signal (m : ℤ) (c : Free L.β) where
  /-- Slots in use, e.g. closed under taking dependencies.
  We don't need this explicitly finite. -/
  latch : L.Θ → Prop
  latch_pitch i : latch i → Along latch (L.C.pitch i)
  B : Beat m
  key : B.X → L.Θ
  latch_key x : latch (key x)
  injective_key : Function.Injective key
  key_star : key B.star = L.peg
  rk_key x : L.C.rk (key x) = B.low x
  deg_key x : L.C.deg (key x) = 2 * B.low x
  range_key i : latch i → L.C.deg i = 2 * L.C.rk i → L.C.deg i ≤ 2 * m - 1 →
    ∃ x, key x = i

  h : Free (L.β × L.Θ)
  h_pure : (L.P.pair L.C.toGrade).Pure h r (2 * m - 1)
  latch_h : Along latch h
  δ_h : L.C.δ L.P.reg h = slot L.peg c

  /-- Critical restriction operators. -/
  γ : B.X → L.Θ → Free (L.β × L.Θ)
  γ_peg y : γ y L.peg = 0
  γ_pure y i : (L.P.pair L.C.toGrade).Pure (γ y i)
    (L.C.rk i - B.wt y) (L.C.deg i - 2 * B.wt y)
  latch_γ y i : latch i → Along latch (γ y i)
  δ_γ y i : L.C.δ L.P.reg (γ y i) = L.P.reg.effect (γ y) (L.C.pitch i)

  k : B.X → Free (L.β × L.Θ)
  k_pure y : (L.P.pair L.C.toGrade).Pure (k y)
    (r - B.wt y) (2 * m - 2 * B.wt y)
  latch_k y : Along latch (k y)
  δ_k y : L.C.δ L.P.reg (k y) = L.P.reg.effect (γ y) h

  coeff x y z : x ≠ B.star → B.wt x = B.wt y + B.low z →
    coord (key z) (γ y (key x)) = B.head x y z • L.P.u 0
  coeff_k y z : m = B.wt y + B.low z →
    coord (key z) (k y) = -B.head B.star y z • L.P.u ((r : ℤ) - m).toNat

def Sends : Prop :=
  L.Blocked →
    ∀ (m : ℤ), 2 ≤ m → m ≤ r →
      ∀ c, L.P.Pure c r (2 * m - 2) → L.P.δ c = 0 → Nonempty (L.Signal m c)

end Lacuna

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown
