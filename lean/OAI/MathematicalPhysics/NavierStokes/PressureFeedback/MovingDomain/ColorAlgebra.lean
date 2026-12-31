module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Definition
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscBasic
public import OAI.Tactic.Jets.EstimateJets
public import OAI.Analysis.AsymptoticField.Matrix
import OAI.Analysis.AsymptoticField.Integral

/-!
# The color algebra

Use `jets` as for `Loan`, but simply for membership (no price).
Target head `Lit` or `Glow`. We offer matching rules for both
predicates (the `Lit` algebra is essentially inherited line-by-line).

Also develops closure properties under uniform limits, integration
in time and integration in a parameter. See `Lit.paramCI` (joint NI
and bound).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.AsymptoticField.MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.MovingDomain

open Set Analysis.AsymptoticField
open scoped FastCol

variable [Scale]

open scoped Matrix Matrix.Norms.Elementwise

/-! ## Algebra -/

section
variable {a b : 𝓡} {H : Hue a b}
variable {X : Type} [AddCommGroup X] [Module 𝓡 X] {S : Sky X}

variable {Y Z : Type} [AddCommGroup Y] [Module 𝓡 Y] [AddCommGroup Z] [Module 𝓡 Z]

attribute [jet_pred f] Lit Glow

-- Identity serves as the monotonicity rule (dummy unit price).
@[jet_mono]
theorem Glow.id_rule {f : 𝓡 × 𝓡 → Y} (h : Glow H f) [Nonempty Unit] : Glow H f := h

@[jet_mono]
theorem Lit.id_rule {f : 𝓡 × X → Y} (h : Lit S f) [Nonempty Unit] : Lit S f := h

theorem Sky.Stable.maps (hs : S.Stable) {x : X} (hx : x ∈ S.dom)
    {d : 𝓡} (hd : ‖d‖ < S.color.width) :
    MapsTo (S.line x d) (hueBox S.color.launch S.color.gate) S.box :=
  fun _ hp => ⟨hp.1, hs hx <| (norm_mul_le ..).trans_lt
    ((mul_le_of_le_one_left (norm_nonneg _) (le_of_lt hp.2)).trans_lt hd)⟩

theorem Glow.congr {f g : 𝓡 × 𝓡 → Y} (h : Glow H f) (e : EqOn g f (hueBox a b)) :
    Glow H g :=
  fun L => H.congr (h L) fun _ hp => congrArg _ (e hp)

theorem Lit.congr {f g : 𝓡 × X → Y} (h : Lit S f) (hs : S.Stable) (e : EqOn g f S.box) :
    Lit S g :=
  fun _ hx _ hd => (h hx hd).congr fun _ hp => e (hs.maps hx hd hp)

theorem Glow.scalar {f : 𝓡 × 𝓡 → 𝓡} (h : Glow H f) : H.glows f :=
  h LinearMap.id

theorem Hue.glow {f} (h : H.glows f) : Glow H f := by
  intro L
  exact H.congr (H.mul h (H.static (BDisc.const (L 1)))) fun p _ => by
    simpa using L.map_smul (f p) 1

end

namespace Glow
variable {a b : 𝓡} {H : Hue a b}
section
variable {Y Z : Type} [AddCommGroup Y] [Module 𝓡 Y] [AddCommGroup Z] [Module 𝓡 Z]

variable {f g : 𝓡 × 𝓡 → Y}

@[jet_rule high]
theorem const (y : Y) : Glow H (fun _ => y) :=
  fun _ => H.static (BDisc.const _)

@[jet_rule]
theorem linear (h : Glow H f) (L : Y →ₗ[𝓡] Z) : Glow H (fun p => L (f p)) :=
  fun T => h (T.comp L)

@[jet_rule]
theorem add (h : Glow H f) (k : Glow H g) : Glow H (fun p => f p + g p) :=
  fun L => H.congr (H.add (h L) (k L)) fun _ _ => L.map_add ..

theorem smul_base {c} (h : Glow H c) (hf : Glow H f) :
    Glow H (fun p => (c p : 𝓡) • f p) :=
  fun L => H.congr (H.mul h.scalar (hf L)) fun _ _ => L.map_smul ..

@[jet_rule]
theorem neg (h : Glow H f) : Glow H (fun p => -f p) :=
  h.linear (-LinearMap.id)

@[jet_rule]
theorem sub (h : Glow H f) (k : Glow H g) : Glow H (fun p => f p - g p) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

@[jet_rule]
theorem sum {ι : Type} {s : Finset ι} {f : ι → 𝓡 × 𝓡 → Y}
    (h : ∀ i ∈ s, Glow H (f i)) : Glow H (fun p => ∑ i ∈ s, f i p) := by
  simp only [← Finset.sum_apply]
  exact Finset.sum_induction _ (fun g => Glow H g) (fun _ _ => add) (const 0) h

/-- Generated additively by pure tensors. -/
private theorem gen [FiniteDimensional 𝓡 Y] (hf : Glow H f)
    (P : (𝓡 × 𝓡 → Y) → Prop) (zero : P fun _ => 0)
    (atom : ∀ g, H.glows g → ∀ y, P (fun p => g p • y))
    (add : ∀ g h, P g → P h → P (fun p => g p + h p)) : P f := by
  let c := Module.finBasis 𝓡 Y
  have e : (∑ i, fun p => c.repr (f p) i • c i) = f := by
    funext p
    rw [Finset.sum_apply, c.sum_repr]
  rw [← e]
  exact Finset.sum_induction _ P add zero fun i _ => atom _ (hf (c.coord i)) _

theorem bi [FiniteDimensional 𝓡 Y] {g : 𝓡 × 𝓡 → Z} (h : Glow H f) (k : Glow H g)
    {W : Type} [AddCommGroup W] [Module 𝓡 W]
    (B : Y →ₗ[𝓡] Z →ₗ[𝓡] W) : Glow H (fun p => B (f p) (g p)) := by
  refine gen h (fun f => Glow H (fun p => B (f p) (g p))) ?_ ?_ ?_
  · simp only [map_zero, LinearMap.zero_apply]
    exact const _
  · intro r hr y
    simp only [map_smul, LinearMap.smul_apply]
    exact (Hue.glow hr).smul_base (k.linear (B y))
  · intro _ _ h₁ h₂
    simp only [map_add, LinearMap.add_apply]
    exact h₁.add h₂

@[jet_rule]
theorem fst {f : 𝓡 × 𝓡 → Y × Z} (h : Glow H f) : Glow H (fun p => (f p).1) :=
  h.linear (LinearMap.fst ..)

@[jet_rule]
theorem snd {f : 𝓡 × 𝓡 → Y × Z} (h : Glow H f) : Glow H (fun p => (f p).2) :=
  h.linear (LinearMap.snd ..)

@[jet_rule]
theorem prod {g : 𝓡 × 𝓡 → Z} (h : Glow H f) (k : Glow H g) :
    Glow H (fun p => (f p, g p)) :=
  ((h.linear (LinearMap.inl 𝓡 Y Z)).add (k.linear (LinearMap.inr 𝓡 Y Z))).congr
    fun p _ => by simp

variable {m n l : Type}

@[jet_rule low]
theorem apply {f : 𝓡 × 𝓡 → m → Y} (h : Glow H f) (i : m) : Glow H (fun p => f p i) :=
  h.linear (LinearMap.proj i)

@[jet_rule]
theorem pi [Finite m] {f : 𝓡 × 𝓡 → m → Y} (h : ∀ i, Glow H (fun p => f p i)) :
    Glow H (fun p i => f p i) := by
  classical
  cases nonempty_fintype m
  refine (sum (s := Finset.univ) (fun i _ =>
    (h i).linear (LinearMap.single 𝓡 (fun _ => Y) i))).congr fun p _ => ?_
  ext i
  simp

@[jet_rule]
theorem vecCons {n : ℕ} {g : 𝓡 × 𝓡 → Fin n → Y}
    (h : Glow H f) (k : Glow H g) : Glow H (fun p => Matrix.vecCons (f p) (g p)) :=
  pi (Fin.cases h (fun i => k.apply i))

private theorem matrix_iff {f : 𝓡 × 𝓡 → Matrix m n Y} :
    Glow H f ↔ Glow H (fun p i j => f p i j) := Iff.rfl

@[jet_rule low]
theorem rowApply {f : 𝓡 × 𝓡 → Matrix m n Y} (h : Glow H f) (i : m) : Glow H (fun p => f p i) :=
  (matrix_iff.mp h).apply i

@[jet_rule low]
theorem entry {f : 𝓡 × 𝓡 → Matrix m n Y} (h : Glow H f) (i : m) (j : n) :
    Glow H (fun p => f p i j) := (h.rowApply i).apply j

@[jet_rule]
theorem matrix_of {f : 𝓡 × 𝓡 → m → n → Y} (h : Glow H f) : Glow H (fun p => Matrix.of (f p)) := h

theorem of_entry [Finite m] [Finite n] {f : 𝓡 × 𝓡 → Matrix m n Y}
    (h : ∀ i j, Glow H (fun p => f p i j)) : Glow H f :=
  matrix_iff.mpr (pi (fun i => pi (h i)))

@[jet_rule]
theorem row {f : 𝓡 × 𝓡 → Matrix m n Y} (h : Glow H f) (i : m) : Glow H (fun p => (f p).row i) :=
  h.rowApply i

@[jet_rule]
theorem col [Finite m] {f : 𝓡 × 𝓡 → Matrix m n Y} (h : Glow H f) (j : n) :
    Glow H (fun p => (f p).col j) :=
  pi fun i => h.entry i j

@[jet_rule]
theorem transpose [Finite m] [Finite n] {f : 𝓡 × 𝓡 → Matrix m n Y}
    (h : Glow H f) : Glow H (fun p => (f p)ᵀ) :=
  of_entry fun i j => h.entry j i

@[jet_rule]
theorem trace [Fintype m] {f : 𝓡 × 𝓡 → Matrix m m Y} (h : Glow H f) :
    Glow H (fun p => (f p).trace) :=
  sum fun i _ => h.entry i i

variable {R : Type} [CommRing R] [Algebra 𝓡 R] [FiniteDimensional 𝓡 R]

@[jet_rule]
theorem smul [Module R Y] [IsScalarTower 𝓡 R Y] [SMulCommClass R 𝓡 Y]
    {c : 𝓡 × 𝓡 → R} (h : Glow H c) (k : Glow H f) :
    Glow H (fun p => c p • f p) :=
  h.bi k (Algebra.lsmul 𝓡 𝓡 Y).toLinearMap

end

variable {m n l : Type}
variable {R : Type} [CommRing R] [Algebra 𝓡 R] [FiniteDimensional 𝓡 R]

@[jet_rule]
theorem mul {f g : 𝓡 × 𝓡 → R} (h : Glow H f) (k : Glow H g) :
    Glow H (fun p => f p * g p) :=
  h.bi k (LinearMap.mul 𝓡 R)

@[jet_rule]
theorem pow {f : 𝓡 × 𝓡 → R} (h : Glow H f) (n : ℕ) :
    Glow H (fun p => f p ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih => simp only [pow_succ]; exact ih.mul h

@[jet_rule]
theorem finprod {s : Finset m} {f : m → 𝓡 × 𝓡 → R} (h : ∀ i ∈ s, Glow H (f i)) :
    Glow H (fun p => ∏ i ∈ s, f i p) := by
  simp only [← Finset.prod_apply]
  exact Finset.prod_induction _ (fun g => Glow H g) (fun _ _ => mul) (const 1) h

@[jet_rule]
theorem cross {f g : 𝓡 × 𝓡 → Fin 3 → R} (h : Glow H f) (k : Glow H g) :
    Glow H (fun p => f p ⨯₃ g p) := by
  simp only [cross_apply]
  jets

@[jet_rule]
theorem vecMulVec [Finite m] [Finite n] {f : 𝓡 × 𝓡 → m → R} {g : 𝓡 × 𝓡 → n → R}
    (h : Glow H f) (k : Glow H g) :
    Glow H (fun p => Matrix.vecMulVec (f p) (g p)) :=
  of_entry fun i j => (h.apply i).mul (k.apply j)

variable [Fintype m]

@[jet_rule]
theorem dot {f g : 𝓡 × 𝓡 → m → R} (h : Glow H f) (k : Glow H g) :
    Glow H (fun p => f p ⬝ᵥ g p) :=
  sum fun i _ => (h.apply i).mul (k.apply i)

@[jet_rule]
theorem matMul [Finite n] [Finite l] {f : 𝓡 × 𝓡 → Matrix n m R} {g : 𝓡 × 𝓡 → Matrix m l R}
    (h : Glow H f) (k : Glow H g) : Glow H (fun p => f p * g p) :=
  of_entry fun i j => (h.row i).dot (k.col j)

@[jet_rule]
theorem mulVec [Finite n] {f : 𝓡 × 𝓡 → Matrix n m R} {g : 𝓡 × 𝓡 → m → R}
    (h : Glow H f) (k : Glow H g) : Glow H (fun p => f p *ᵥ g p) :=
  pi fun i => (h.row i).dot k

@[jet_rule]
theorem vecMul [Finite n] {f : 𝓡 × 𝓡 → m → R} {g : 𝓡 × 𝓡 → Matrix m n R}
    (h : Glow H f) (k : Glow H g) : Glow H (fun p => f p ᵥ* g p) :=
  pi fun i => h.dot (k.col i)

@[jet_rule]
theorem det [DecidableEq m] {f : 𝓡 × 𝓡 → Matrix m m R} (h : Glow H f) :
    Glow H (fun p => (f p).det) := by
  simp only [Matrix.det_apply']
  exact sum fun _ _ => (const _).mul (finprod fun _ _ => h.entry _ _)

@[jet_rule]
theorem adjugate [DecidableEq m] {f : 𝓡 × 𝓡 → Matrix m m R} (h : Glow H f) :
    Glow H (fun p => (f p).adjugate) := by
  refine of_entry fun i j => ?_
  simp only [Matrix.adjugate_apply]
  refine det (of_entry fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases e : k = j
  · simp only [ite_eq_left e]
    exact const _
  · simp only [ite_eq_right e]
    exact h.entry k l

end Glow

namespace Lit
variable {X : Type} [AddCommGroup X] [Module 𝓡 X] {S : Sky X}
section
variable {Y Z : Type} [AddCommGroup Y] [Module 𝓡 Y] [AddCommGroup Z] [Module 𝓡 Z]

variable {f g : 𝓡 × X → Y}

@[jet_rule high]
theorem const (y : Y) : Lit S (fun _ => y) :=
  fun _ _ _ _ => Glow.const y

@[jet_rule]
theorem linear (h : Lit S f) (L : Y →ₗ[𝓡] Z) : Lit S (fun p => L (f p)) :=
  fun _ hx _ hd => Glow.linear (h hx hd) L

@[jet_rule]
theorem add (h : Lit S f) (k : Lit S g) : Lit S (fun p => f p + g p) :=
  fun _ hx _ hd => Glow.add (h hx hd) (k hx hd)

theorem smul_base {c} (h : Lit S c) (hf : Lit S f) :
    Lit S (fun p => (c p : 𝓡) • f p) :=
  fun _ hx _ hd => Glow.smul_base (h hx hd) (hf hx hd)

@[jet_rule]
theorem neg (h : Lit S f) : Lit S (fun p => -f p) :=
  fun _ hx _ hd => Glow.neg (h hx hd)

@[jet_rule]
theorem sub (h : Lit S f) (k : Lit S g) : Lit S (fun p => f p - g p) :=
  fun _ hx _ hd => Glow.sub (h hx hd) (k hx hd)

@[jet_rule]
theorem sum {ι : Type} {s : Finset ι} {f : ι → 𝓡 × X → Y}
    (h : ∀ i ∈ s, Lit S (f i)) : Lit S (fun p => ∑ i ∈ s, f i p) :=
  fun _ hx _ hd => Glow.sum (fun i hi => h i hi hx hd)

theorem bi [FiniteDimensional 𝓡 Y] {g : 𝓡 × X → Z} (h : Lit S f) (k : Lit S g)
    {W : Type} [AddCommGroup W] [Module 𝓡 W]
    (B : Y →ₗ[𝓡] Z →ₗ[𝓡] W) : Lit S (fun p => B (f p) (g p)) :=
  fun _ hx _ hd => Glow.bi (h hx hd) (k hx hd) B

@[jet_rule]
theorem fst {f : 𝓡 × X → Y × Z} (h : Lit S f) : Lit S (fun p => (f p).1) :=
  fun _ hx _ hd => Glow.fst (h hx hd)

@[jet_rule]
theorem snd {f : 𝓡 × X → Y × Z} (h : Lit S f) : Lit S (fun p => (f p).2) :=
  fun _ hx _ hd => Glow.snd (h hx hd)

@[jet_rule]
theorem prod {g : 𝓡 × X → Z} (h : Lit S f) (k : Lit S g) :
    Lit S (fun p => (f p, g p)) :=
  fun _ hx _ hd => Glow.prod (h hx hd) (k hx hd)

variable {m n l : Type}

@[jet_rule low]
theorem apply {f : 𝓡 × X → m → Y} (h : Lit S f) (i : m) : Lit S (fun p => f p i) :=
  fun _ hx _ hd => Glow.apply (h hx hd) i

@[jet_rule]
theorem pi [Finite m] {f : 𝓡 × X → m → Y} (h : ∀ i, Lit S (fun p => f p i)) :
    Lit S (fun p i => f p i) :=
  fun _ hx _ hd => Glow.pi (fun i => h i hx hd)

@[jet_rule]
theorem vecCons {n : ℕ} {g : 𝓡 × X → Fin n → Y}
    (h : Lit S f) (k : Lit S g) : Lit S (fun p => Matrix.vecCons (f p) (g p)) :=
  fun _ hx _ hd => Glow.vecCons (h hx hd) (k hx hd)

@[jet_rule low]
theorem rowApply {f : 𝓡 × X → Matrix m n Y} (h : Lit S f) (i : m) : Lit S (fun p => f p i) :=
  fun _ hx _ hd => Glow.rowApply (h hx hd) i

@[jet_rule low]
theorem entry {f : 𝓡 × X → Matrix m n Y} (h : Lit S f) (i : m) (j : n) :
    Lit S (fun p => f p i j) :=
  fun _ hx _ hd => Glow.entry (h hx hd) i j

@[jet_rule]
theorem matrix_of {f : 𝓡 × X → m → n → Y} (h : Lit S f) : Lit S (fun p => Matrix.of (f p)) :=
  fun _ hx _ hd => Glow.matrix_of (h hx hd)

theorem of_entry [Finite m] [Finite n] {f : 𝓡 × X → Matrix m n Y}
    (h : ∀ i j, Lit S (fun p => f p i j)) : Lit S f :=
  fun _ hx _ hd => Glow.of_entry (fun i j => h i j hx hd)

@[jet_rule]
theorem row {f : 𝓡 × X → Matrix m n Y} (h : Lit S f) (i : m) : Lit S (fun p => (f p).row i) :=
  fun _ hx _ hd => Glow.row (h hx hd) i

@[jet_rule]
theorem col [Finite m] {f : 𝓡 × X → Matrix m n Y} (h : Lit S f) (j : n) :
    Lit S (fun p => (f p).col j) :=
  fun _ hx _ hd => Glow.col (h hx hd) j

@[jet_rule]
theorem transpose [Finite m] [Finite n] {f : 𝓡 × X → Matrix m n Y}
    (h : Lit S f) : Lit S (fun p => (f p)ᵀ) :=
  fun _ hx _ hd => Glow.transpose (h hx hd)

@[jet_rule]
theorem trace [Fintype m] {f : 𝓡 × X → Matrix m m Y} (h : Lit S f) :
    Lit S (fun p => (f p).trace) :=
  fun _ hx _ hd => Glow.trace (h hx hd)

variable {R : Type} [CommRing R] [Algebra 𝓡 R] [FiniteDimensional 𝓡 R]

@[jet_rule]
theorem smul [Module R Y] [IsScalarTower 𝓡 R Y] [SMulCommClass R 𝓡 Y]
    {c : 𝓡 × X → R} (h : Lit S c) (k : Lit S f) :
    Lit S (fun p => c p • f p) :=
  fun _ hx _ hd => Glow.smul (h hx hd) (k hx hd)

end

variable {m n l : Type}
variable {R : Type} [CommRing R] [Algebra 𝓡 R] [FiniteDimensional 𝓡 R]

@[jet_rule]
theorem mul {f g : 𝓡 × X → R} (h : Lit S f) (k : Lit S g) :
    Lit S (fun p => f p * g p) :=
  fun _ hx _ hd => Glow.mul (h hx hd) (k hx hd)

@[jet_rule]
theorem pow {f : 𝓡 × X → R} (h : Lit S f) (n : ℕ) :
    Lit S (fun p => f p ^ n) :=
  fun _ hx _ hd => Glow.pow (h hx hd) n

@[jet_rule]
theorem finprod {s : Finset m} {f : m → 𝓡 × X → R} (h : ∀ i ∈ s, Lit S (f i)) :
    Lit S (fun p => ∏ i ∈ s, f i p) :=
  fun _ hx _ hd => Glow.finprod (fun i hi => h i hi hx hd)

@[jet_rule]
theorem cross {f g : 𝓡 × X → Fin 3 → R} (h : Lit S f) (k : Lit S g) :
    Lit S (fun p => f p ⨯₃ g p) :=
  fun _ hx _ hd => Glow.cross (h hx hd) (k hx hd)

@[jet_rule]
theorem vecMulVec [Finite m] [Finite n] {f : 𝓡 × X → m → R} {g : 𝓡 × X → n → R}
    (h : Lit S f) (k : Lit S g) :
    Lit S (fun p => Matrix.vecMulVec (f p) (g p)) :=
  fun _ hx _ hd => Glow.vecMulVec (h hx hd) (k hx hd)

variable [Fintype m]

@[jet_rule]
theorem dot {f g : 𝓡 × X → m → R} (h : Lit S f) (k : Lit S g) :
    Lit S (fun p => f p ⬝ᵥ g p) :=
  fun _ hx _ hd => Glow.dot (h hx hd) (k hx hd)

@[jet_rule]
theorem matMul [Finite n] [Finite l] {f : 𝓡 × X → Matrix n m R} {g : 𝓡 × X → Matrix m l R}
    (h : Lit S f) (k : Lit S g) : Lit S (fun p => f p * g p) :=
  fun _ hx _ hd => Glow.matMul (h hx hd) (k hx hd)

@[jet_rule]
theorem mulVec [Finite n] {f : 𝓡 × X → Matrix n m R} {g : 𝓡 × X → m → R}
    (h : Lit S f) (k : Lit S g) : Lit S (fun p => f p *ᵥ g p) :=
  fun _ hx _ hd => Glow.mulVec (h hx hd) (k hx hd)

@[jet_rule]
theorem vecMul [Finite n] {f : 𝓡 × X → m → R} {g : 𝓡 × X → Matrix m n R}
    (h : Lit S f) (k : Lit S g) : Lit S (fun p => f p ᵥ* g p) :=
  fun _ hx _ hd => Glow.vecMul (h hx hd) (k hx hd)

@[jet_rule]
theorem det [DecidableEq m] {f : 𝓡 × X → Matrix m m R} (h : Lit S f) :
    Lit S (fun p => (f p).det) :=
  fun _ hx _ hd => Glow.det (h hx hd)

@[jet_rule]
theorem adjugate [DecidableEq m] {f : 𝓡 × X → Matrix m m R} (h : Lit S f) :
    Lit S (fun p => (f p).adjugate) :=
  fun _ hx _ hd => Glow.adjugate (h hx hd)

end Lit

section
variable {a b : 𝓡} {H : Hue a b}
variable {X : Type} [AddCommGroup X] [Module 𝓡 X] {S : Sky X}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace 𝓡 V]
  [NormedAddCommGroup W] [NormedSpace 𝓡 W]

@[jet_rule]
theorem Glow.clm {f : 𝓡 × 𝓡 → V} (h : Glow H f) (L : V →L[𝓡] W) :
    Glow H (fun p => L (f p)) :=
  h.linear L.toLinearMap

@[jet_rule]
theorem Lit.clm {f : 𝓡 × X → V} (h : Lit S f) (L : V →L[𝓡] W) :
    Lit S (fun p => L (f p)) :=
  h.linear L.toLinearMap

end

/-! ## Analysis -/

open Filter

variable {a b : 𝓡} {H : Hue a b}
variable {X : Type} [AddCommGroup X] [Module 𝓡 X] {S : Sky X}

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [FiniteDimensional 𝓡 Y]

theorem Glow.closed {f : ℕ → 𝓡 × 𝓡 → Y} {g}
    (h : ∀ n, Glow H (f n)) (t : TendstoUniformlyOn f g atTop (hueBox a b)) :
    Glow H g := by
  intro L
  exact H.closed (fun n => h n L)
    (L.toContinuousLinearMap.uniformContinuous.comp_tendstoUniformlyOn t)

theorem Lit.closed {f : ℕ → 𝓡 × X → Y} {g}
    (hs : S.Stable) (h : ∀ n, Lit S (f n)) (t : TendstoUniformlyOn f g atTop S.box) :
    Lit S g := by
  intro x hx d hd
  exact Glow.closed (fun n => h n hx hd) ((t.comp (S.line x d)).mono (hs.maps hx hd))

namespace Glow
variable {f : 𝓡 × 𝓡 → Y}

theorem bounded (hf : Glow H f) : ∃ A, ∀ p ∈ hueBox a b, ‖f p‖ ≤ A := by
  apply gen hf (fun f => ∃ A, ∀ p ∈ hueBox a b, ‖f p‖ ≤ A) ⟨0, fun _ _ => (norm_zero).le⟩
  · intro g hg y
    obtain ⟨A, h⟩ := H.bounded hg
    exact ⟨_, fun _ hp => (norm_smul ..).trans_le
      (mul_le_mul_of_nonneg_right (h _ hp) (norm_nonneg y))⟩
  · rintro _ _ ⟨A, g⟩ ⟨B, h⟩
    exact ⟨_, fun _ hp => (norm_add_le ..).trans (add_le_add (g _ hp) (h _ hp))⟩

variable {Y₀} [Model Y Y₀] [ModelVectorSpace Y Y₀]
include Y₀

theorem static {f : 𝓡 → Y} {A} (hf : BDisc f A) : Glow H (fun p => f p.2) := by
  let : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  exact fun L => H.static (hf.map L.toContinuousLinearMap)

theorem bdisc (hf : Glow H f) (q : 𝓡 → 𝓡 × 𝓡)
    (h : ∀ g, H.glows g → ∃ A, BDisc (fun z => g (q z)) A) :
    ∃ A, BDisc (fun z => f (q z)) A := by
  let : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  apply gen hf (fun f => ∃ A, BDisc (fun z => f (q z)) A) ⟨_, BDisc.const _⟩
  · intro g hg y
    obtain ⟨_, h⟩ := h g hg
    exact ⟨_, h.smul (BDisc.const y)⟩
  · rintro _ _ ⟨_, g⟩ ⟨_, h⟩
    exact ⟨_, g.add h⟩

theorem ends (hf : Glow H f) {t} (ht : t ∈ ({a, b} : Set 𝓡)) :
    ∃ A, BDisc (fun z => f (t, z)) A :=
  hf.bdisc (fun z => (t, z)) (fun _ h => H.ends h t ht)

theorem freeze (hf : Glow H f) {t} (ht : t ∈ ({a, b} : Set 𝓡)) :
    Glow H (fun p => f (t, p.2)) :=
  let ⟨_, h⟩ := hf.ends ht
  static h

theorem ni (hf : Glow H f) {z} (hz : ‖z‖ < 1) :
    NearlyInternalOn (fun t => f (t, z)) (Icc a b) := by
  apply gen hf (fun f => NearlyInternalOn (fun t => f (t, z)) _) (NearlyInternalOn.const _)
  · exact fun g hg y => (H.ni hg z hz).smul (.const _)
  · exact fun _ _ => NearlyInternalOn.add

theorem prim (hf : Glow H f) : Glow H (fun p => intervalIntegral a p.1 fun t => f (t, p.2)) := by
  intro L
  refine H.congr (H.prim (hf L)) fun p hp => ?_
  exact (intervalIntegral_lm ((hf.ni hp.2).mono
    (ordConnected_Icc.uIcc_subset (left_mem_Icc.mpr H.le) hp.1)) L).symm

theorem back (hf : Glow H f) : Glow H (fun p => intervalIntegral b p.1 fun t => f (t, p.2)) := by
  refine (hf.prim.sub (hf.prim.freeze (t := b) (by simp))).congr fun p hp => ?_
  exact ((hf.ni hp.2).intervalIntegral_sub_intervalIntegral ordConnected_Icc
    (left_mem_Icc.mpr H.le) (right_mem_Icc.mpr H.le) hp.1).symm

theorem paramCI {f : 𝓡 → 𝓡 × 𝓡 → Y} {c d : 𝓡} {A : ℝ}
    (hf : ∀ x ∈ uIcc c d, Glow H (f x))
    (hn : ∀ z, ‖z‖ < 1 → NearlyInternalOn (fun xt => f xt.1 (xt.2, z)) (uIcc c d ×ˢ Icc a b))
    (hb : ∀ x ∈ uIcc c d, ∀ p ∈ hueBox a b, ‖f x p‖ ≤ A) :
    Glow H (fun p => intervalIntegral c d fun x => f x p) := by
  intro L
  let M := L.toContinuousLinearMap
  have g := H.paramCI (A := ‖M‖ * A) (fun _ hx => hf _ hx L)
    (fun z hz => (hn z hz).linear L)
    (fun _ hx _ hp => (M.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (hb _ hx _ hp) (norm_nonneg _)))
  refine H.congr g fun p hp => ?_
  exact (intervalIntegral_lm ((hn _ hp.2).comp
    (NearlyInternalOn.id.prod (NearlyInternalOn.const _)) (fun _ hx => ⟨hx, hp.1⟩)) L).symm

end Glow

namespace Lit
variable {Y₀} [Model Y Y₀] [ModelVectorSpace Y Y₀] {f : 𝓡 × X → Y}
include Y₀

theorem static {f : X → Y}
    (hf : ∀ x ∈ S.dom, ∀ d : 𝓡, ‖d‖ < S.color.width →
      ∃ A, BDisc (fun z => f (x + (z * d) • S.axis)) A) :
    Lit S (fun p => f p.2) :=
  fun x hx d hd =>
    let ⟨_, h⟩ := hf x hx d hd
    Glow.static h

theorem ends (hf : Lit S f) {x} (hx : x ∈ S.dom) {d : 𝓡} (hd : ‖d‖ < S.color.width)
    {t} (ht : t ∈ ({S.color.launch, S.color.gate} : Set 𝓡)) :
    ∃ A, BDisc (fun z => f (t, x + (z * d) • S.axis)) A :=
  (hf hx hd).ends ht

theorem freeze (hf : Lit S f) {t} (ht : t ∈ ({S.color.launch, S.color.gate} : Set 𝓡)) :
    Lit S (fun p => f (t, p.2)) :=
  fun _ hx _ hd => (hf hx hd).freeze ht

theorem prim (hf : Lit S f) :
    Lit S (fun p => intervalIntegral S.color.launch p.1 fun t => f (t, p.2)) :=
  fun _ hx _ hd => (hf hx hd).prim

theorem back (hf : Lit S f) :
    Lit S (fun p => intervalIntegral S.color.gate p.1 fun t => f (t, p.2)) :=
  fun _ hx _ hd => (hf hx hd).back

variable {X₀} [Model X X₀]

theorem paramCI (hs : S.Stable) {f : 𝓡 → 𝓡 × X → Y} {c d : 𝓡} {A : ℝ}
    (hf : ∀ x ∈ uIcc c d, Lit S (f x))
    (hn : NearlyInternalOn (Function.uncurry f) (uIcc c d ×ˢ S.box))
    (hb : ∀ x ∈ uIcc c d, ∀ p ∈ S.box, ‖f x p‖ ≤ A) :
    Lit S (fun p => intervalIntegral c d fun x => f x p) := by
  intro x hx v hv
  refine Glow.paramCI (fun _ h => hf _ h hx hv) ?_
    (fun _ h _ hp => hb _ h _ (hs.maps hx hv hp))
  intro z hz
  refine hn.comp (NearlyInternalOn.id.fst.prod
    (NearlyInternalOn.id.snd.prod (NearlyInternalOn.const (x + (z * v) • S.axis)))) ?_
  intro q h
  exact ⟨h.1, hs.maps hx hv (show (q.2, z) ∈ _ from ⟨h.2, hz⟩)⟩

end Lit

theorem Awake.congr (hs : S.Stable) {F G} (h : Awake S F) (e : EqOn G F S.box) :
    Awake S G := by
  obtain ⟨r, hr, d⟩ := h.dist
  refine ⟨h.lit.congr hs e, r, hr, fun δ hδ lt x hx y hy v hv => ?_⟩
  exact (d δ hδ lt x hx y hy v hv).congr fun _ hp => by
    rw [e (hs.maps hx hv hp), e (hs.maps hy hv hp)]

section
variable {D : Set X}

omit [FiniteDimensional 𝓡 Y] in
theorem Lit.over {f : 𝓡 × X → Y} (h : Lit S f) (sub : D ⊆ S.dom) :
    Lit (S.over D) f :=
  fun _ hx _ hd => h (sub hx) hd

theorem Awake.over {F} (h : Awake S F) (sub : D ⊆ S.dom) : Awake (S.over D) F :=
  let ⟨r, hr, d⟩ := h.dist
  ⟨h.lit.over sub, r, hr, fun δ ne lt _ hx _ hy => d δ ne lt _ (sub hx) _ (sub hy)⟩

theorem Sky.Stable.maps_not (hs : S.Stable) {x} (hx : x ∉ S.dom)
    {d : 𝓡} (hd : ‖d‖ < S.color.width) :
    MapsTo (S.line x d) (hueBox S.color.launch S.color.gate)
      (S.color.period ×ˢ S.domᶜ) := by
  intro p hp
  refine ⟨hp.1, fun hm => hx ?_⟩
  have h : ‖-(p.2 * d)‖ < S.color.width := by
    rw [norm_neg, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (le_of_lt hp.2)).trans_lt hd
  simpa [Sky.line] using hs hm h

omit [FiniteDimensional 𝓡 Y] in
theorem Lit.extend_zero {f g : 𝓡 × X → Y} (h : Lit S f)
    (hs : S.Stable) (eq : EqOn g f S.box)
    (zero : EqOn g (fun _ => 0) (S.color.period ×ˢ S.domᶜ)) :
    Lit (S.over D) g := by
  intro x _ d hd
  by_cases hx : x ∈ S.dom
  · exact (h.congr hs eq) hx hd
  · exact (Glow.const 0).congr fun _ hp => zero (hs.maps_not hx hd hp)

end

theorem Glow.approx {f : 𝓡 × 𝓡 → Y}
    (h : ∀ ε > 0, ∃ g, Glow H g ∧ ∀ p ∈ hueBox a b, ‖f p - g p‖ ≤ ε) :
    Glow H f := by
  obtain ⟨u, _, upos, ulim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose g hg he using fun n => h (u n) (upos n)
  apply Glow.closed hg
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hp => ?_
  filter_upwards [ulim.eventually (gt_mem_nhds hp)] with n hn p hp'
  rw [dist_eq_norm]
  exact (he n p hp').trans_lt hn

theorem Lit.approx {f : 𝓡 × X → Y}
    (hs : S.Stable) (h : ∀ ε > 0, ∃ g, Lit S g ∧ ∀ p ∈ S.box, ‖f p - g p‖ ≤ ε) :
    Lit S f := by
  intro x hx d hd
  refine Glow.approx fun ε hp => ?_
  obtain ⟨g, hg, he⟩ := h ε hp
  exact ⟨_, hg hx hd, fun _ hp => he _ (hs.maps hx hd hp)⟩

end PressureFeedback.MovingDomain

end

end OAI.MathematicalPhysics.NavierStokes
