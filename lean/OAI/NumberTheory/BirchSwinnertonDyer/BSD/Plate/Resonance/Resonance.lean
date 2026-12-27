module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.Module

/-!
# A linear algebra lemma for relative weak Lefschetz

An endomorphism of a countable-dimensional complex vector space has
at most countably many eigenvalues. When a coefficient of the cutting
function can take uncountably many values, we can therefore choose
it so that the corresponding scalar shift is injective.

For forms, each axis acts by wedging with a member of a frame of
closed 1-forms. Under the shift hypotheses,
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resonance.exists_contraction`
gives a cutting function q with the following property. If x is closed
and dq ∧ x is divisible by q, there is a z such that every axis kills
x − d(qz).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resonance

open Cardinal

noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {ι : Type}

lemma eigen {W : Type} [AddCommGroup W] [Module ℂ W]
    (a b : V →ₗ[ℂ] W) (hc : Module.rank ℂ W ≤ ℵ₀)
    (hk : LinearMap.ker b ≤ LinearMap.ker a)
    {S : Set ℂ} (hS : ¬ S.Countable) :
    ∃ t ∈ S, ∀ x, a x + t • b x = 0 → b x = 0 := by
  -- Write a = f ∘ b.
  obtain ⟨f, hf⟩ :=
    ((Submodule.liftQ _ a hk) ∘ₗ b.quotKerEquivRange.symm.toLinearMap).exists_extend
  have fac x : f (b x) = a x := by
    have := DFunLike.congr_fun hf ⟨b x, x, rfl⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      b.quotKerEquivRange_symm_apply_image] at this
    exact this
  by_contra! ht
  choose x h ne using show ∀ t : S, ∃ x, a x + t.val • b x = 0 ∧ b x ≠ 0
    from fun t => ht t t.2
  apply hS
  apply Set.countable_coe_iff.mp
  apply mk_le_aleph0_iff.mp
  refine le_trans (LinearIndependent.cardinal_le_rank
    (Module.End.eigenvectors_linearIndependent' (-f) _ Subtype.val_injective
      (fun t => b (x t)) (fun t => ?_))) hc
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  exact ⟨by rw [LinearMap.neg_apply, fac]; exact neg_eq_iff_add_eq_zero.mpr (h t), ne t⟩

lemma resonate (a b : V →ₗ[ℂ] V) (hc : Module.rank ℂ V ≤ ℵ₀)
    (U N : Submodule ℂ V)
    (hk : ∀ x ∈ U, b x ∈ N → a x ∈ N)
    {S : Set ℂ} (hS : ¬ S.Countable) :
    ∃ t ∈ S, ∀ x ∈ U, a x + t • b x ∈ N → b x ∈ N := by
  have iff (x : V) : N.mkQ x = 0 ↔ x ∈ N := Submodule.Quotient.mk_eq_zero _
  obtain ⟨t, ht, h⟩ := eigen
    (N.mkQ ∘ₗ a ∘ₗ U.subtype) (N.mkQ ∘ₗ b ∘ₗ U.subtype)
    ((rank_quotient_le N).trans hc)
    (fun x hx => (iff _).mpr (hk _ x.2 ((iff _).mp hx))) hS
  refine ⟨t, ht, fun x hx hx' => (iff _).mp (h ⟨x, hx⟩ ?_)⟩
  rw [← iff, map_add, map_smul] at hx'
  exact hx'

def ker (L : ι → V →ₗ[ℂ] V) (s : Set ι) : Submodule ℂ V where
  carrier := {x | ∀ i ∈ s, L i x = 0}
  add_mem' h k i hi := by rw [map_add, h i hi, k i hi, add_zero]
  zero_mem' i _ := map_zero _
  smul_mem' c _ h i hi := by rw [map_smul, h i hi, smul_zero]

lemma axes {P : Type} [Nonempty P]
    (L : ι → V →ₗ[ℂ] V)
    (D : P → V →ₗ[ℂ] V)
    (hc : Module.rank ℂ V ≤ ℵ₀)
    (free : ∀ i x, L i x = 0 → ∃ y, L i y = x ∧ ∀ j ≠ i, L j x = 0 → L j y = 0)
    (lsq : ∀ i x, L i (L i x) = 0)
    (dsq : ∀ p x, D p (D p x) = 0)
    (anti : ∀ p i x, L i (D p x) = - D p (L i x))
    (shift : ∀ p i, ¬ {t : ℂ | ∃ q, D q = D p + t • L i}.Countable)
    (s : Set ι) (hs : s.Finite) :
    ∃ p, ∀ x ∈ ker L sᶜ, D p x = 0 →
      ∃ y ∈ ker L sᶜ, ∀ i, L i (x - D p y) = 0 := by
  have act p S : ∀ x ∈ ker L S, D p x ∈ ker L S := fun x hx j hj => by
    rw [anti, hx j hj, map_zero, neg_zero]
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    exact ⟨Classical.ofNonempty, fun x hx _ => ⟨0, Submodule.zero_mem _, fun i => by
      rw [map_zero, sub_zero]; exact hx i (by simp)⟩⟩
  | @insert i s hi hs ih =>
    obtain ⟨p, hp⟩ := ih
    let U := ker L (insert i s)ᶜ
    let N := U.map (D p ∘ₗ L i)
    have hk : ∀ x ∈ U, L i x ∈ N → D p x ∈ N := by
      rintro x hx ⟨y, hy, h⟩
      change D p (L i y) = _ at h
      have hu := U.add_mem hx (act p _ y hy)
      obtain ⟨z, e, hz⟩ := free i (x + D p y) (by rw [map_add, anti, h, add_neg_cancel])
      refine ⟨z, fun j hj => hz j (fun he => hj (Or.inl he)) (hu j hj), ?_⟩
      rw [LinearMap.comp_apply, e, map_add, dsq, add_zero]
    obtain ⟨t, ⟨q, eq⟩, he⟩ := resonate (D p) (L i) hc U N hk (shift p i)
    have fixed x (hx : L i x = 0) : D q x = D p x := by
      rw [eq, LinearMap.add_apply, LinearMap.smul_apply, hx, smul_zero, add_zero]
    refine ⟨q, fun x hx dx => ?_⟩
    obtain ⟨y, hy, h⟩ := he x hx (show (D p + t • L i) x ∈ N by rw [← eq, dx]; apply N.zero_mem)
    change D p (L i y) = _ at h
    have hi' : L i (x + D q y) = 0 := by
      rw [map_add, anti, fixed _ (lsq i y), h, add_neg_cancel]
    have hmem : x + D q y ∈ ker L sᶜ := by
      intro j hj
      by_cases hji : j = i
      · exact hji.symm ▸ hi'
      · exact U.add_mem hx (act q _ y hy) j (fun hjs => hjs.elim hji hj)
    obtain ⟨z, hz, hfin⟩ := hp _ hmem (by rw [← fixed _ hi', map_add, dsq, dx, add_zero])
    refine ⟨z - y, U.sub_mem (fun j hj => hz j (fun hjs => hj (Or.inr hjs))) hy, fun j => ?_⟩
    rw [map_sub (D q), sub_sub_eq_add_sub, fixed _ (hz i hi)]
    exact hfin j

def atom (n : ℕ) : V →ₗ[ℂ] (ℕ →₀ V) := Finsupp.lsingle n

lemma atom_def (n) (x : V) : atom n x = Finsupp.single n x := rfl

lemma induction {motive : (ℕ →₀ V) → Prop} (v : ℕ →₀ V)
    (atom : ∀ n x, motive (atom n x))
    (add : ∀ v w, motive v → motive w → motive (v+w)) : motive v :=
  Finsupp.induction_linear v (by simpa only [map_zero] using atom 0 0) add atom

def raised (L : V →ₗ[ℂ] V) : (ℕ →₀ V) →ₗ[ℂ] (ℕ →₀ V) :=
  Finsupp.mapRange.linearMap L

lemma raised_atom (L : V →ₗ[ℂ] V) (n x) : raised L (atom n x) = atom n (L x) :=
  Finsupp.mapRange_single (hf := map_zero L)

def delta (d L : V →ₗ[ℂ] V) : (ℕ →₀ V) →ₗ[ℂ] (ℕ →₀ V) :=
  Finsupp.lsum ℂ fun n => atom n ∘ₗ L + atom (n+1) ∘ₗ d

lemma delta_atom (d L : V →ₗ[ℂ] V) (n x) :
    delta d L (atom n x) = atom n (L x) + atom (n+1) (d x) := by
  unfold delta
  rw [atom_def]
  rw [Finsupp.lsum_single]
  rfl

def mulShift (q : V →ₗ[ℂ] V) (a : ℂ) : (ℕ →₀ V) →ₗ[ℂ] (ℕ →₀ V) :=
  Finsupp.lsum ℂ fun n => atom n ∘ₗ q - (n+a) • atom (n+1)

lemma mulShift_atom (q : V →ₗ[ℂ] V) (a n x) :
    mulShift q a (atom n x) = atom n (q x) - (n+a) • atom (n+1) x := by
  rw [mulShift, atom_def, Finsupp.lsum_single]
  rfl

lemma chain (d L q : V →ₗ[ℂ] V)
    (qL : ∀ x, L (q x) = q (L x))
    (qd : ∀ x, d (q x) = L x + q (d x))
    (v) : mulShift q 0 (delta d L v) = delta d L (mulShift q 1 v) := by
  induction v using induction with
  | add v w ih jh => simp only [map_add, ih, jh]
  | atom n x =>
    simp only [delta_atom, map_add, mulShift_atom, map_sub, map_smul,
      qL, qd, Nat.cast_add, Nat.cast_one]
    module

/-- Divided powers. -/
def dp (q : V →ₗ[ℂ] V) : ℕ → V →ₗ[ℂ] V
  | 0 => .id
  | n+1 => (n+1 : ℂ)⁻¹ • (dp q n ∘ₗ q)

variable (d L q : V →ₗ[ℂ] V)

lemma dp_comm (h : ∀ x, L (q x) = q (L x)) (n x) :
    dp q n (L x) = L (dp q n x) := by
  induction n generalizing x with
  | zero => simp [dp]
  | succ n ih =>
    rw [dp, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
      LinearMap.comp_apply, LinearMap.comp_apply, ← h, ih]

lemma dp_next (n : ℕ) (x) : (n+1 : ℂ) • dp q (n+1) x = dp q n (q x) := by
  rw [dp, LinearMap.smul_apply, LinearMap.comp_apply, smul_smul,
    mul_inv_cancel₀ (Nat.cast_add_one_ne_zero _), one_smul]

lemma dp_d
    (qL : ∀ x, L (q x) = q (L x))
    (qd : ∀ x, d (q x) = L x + q (d x))
    (n x) :
    d (dp q (n+1) x) = dp q n (L x) + dp q (n+1) (d x) := by
  induction n generalizing x with
  | zero => simpa [dp] using qd x
  | succ n ih =>
    apply smul_right_injective V (Nat.cast_add_one_ne_zero (R := ℂ) (n+1))
    dsimp only
    rw [← map_smul, dp_next, ih, qL, ← dp_next, qd, map_add, smul_add, dp_next q (n+1),
      Nat.cast_add, Nat.cast_one]
    module

/-- Evaluate divided powers at q. -/
def read : (ℕ →₀ V) →ₗ[ℂ] V := Finsupp.lsum ℂ (dp q)

lemma read_atom (n x) : read q (atom n x) = dp q n x := Finsupp.lsum_single ..

lemma read_comm (h : ∀ x, L (q x) = q (L x)) (v) :
    read q (raised L v) = L (read q v) := by
  induction v using induction with
  | add v w ih jh => simp only [map_add, ih, jh]
  | atom n x => rw [raised_atom, read_atom, read_atom, dp_comm _ _ h]

lemma read_mulShift (v) : read q (mulShift q 1 v) = 0 := by
  induction v using induction with
  | add v w ih jh => simp only [map_add, ih, jh, add_zero]
  | atom n x => rw [mulShift_atom, map_sub, map_smul, read_atom, read_atom, dp_next, sub_self]

lemma read_delta
    (qL : ∀ x, L (q x) = q (L x))
    (qd : ∀ x, d (q x) = L x + q (d x))
    (v) : ∃ z, read q (delta d L v) = d (q z) := by
  induction v using induction with
  | add v w ih jh =>
    obtain ⟨z,e⟩ := ih
    obtain ⟨y,f⟩ := jh
    exact ⟨z+y, by simp only [map_add, e, f]⟩
  | atom n x =>
    refine ⟨(n+1 : ℂ)⁻¹ • dp q n x, ?_⟩
    rw [delta_atom, map_add, read_atom, read_atom, ← dp_d d L q qL qd, dp,
      LinearMap.smul_apply, LinearMap.comp_apply, dp_comm q q (fun _ => rfl), map_smul q]

lemma free_raised (A : ι → V →ₗ[ℂ] V)
    (free : ∀ i x, A i x = 0 → ∃ y, A i y = x ∧ ∀ j ≠ i, A j x = 0 → A j y = 0)
    (i v) (h : raised (A i) v = 0) :
    ∃ w, raised (A i) w = v ∧
      ∀ j ≠ i, raised (A j) v = 0 → raised (A j) w = 0 := by
  have aux (x : V) : ∃ y, (x = 0 → y = 0) ∧
      (A i x = 0 → A i y = x ∧ ∀ j ≠ i, A j x = 0 → A j y = 0) := by
    by_cases hx : x = 0
    · exact ⟨0, fun _ => rfl, fun _ => by simp [hx]⟩
    by_cases hx' : A i x = 0
    · obtain ⟨y, hy⟩ := free i x hx'
      exact ⟨y, fun e => (hx e).elim, fun _ => hy⟩
    · exact ⟨0, fun _ => rfl, fun e => (hx' e).elim⟩
  choose f f0 hf using aux
  have hv n := hf (v n) (DFunLike.congr_fun h n)
  exact ⟨Finsupp.mapRange f (f0 _ rfl) v,
    Finsupp.ext fun n => (hv n).1,
    fun j hj e => Finsupp.ext fun n => (hv n).2 j hj (DFunLike.congr_fun e n)⟩

/-- Algebraic resonance lemma. Think `V` = global forms, `axis` = wedge
with each of a frame of closed 1-forms. A parameter space `P` of
cutting functions, `q` = multiplication by the function, `dq` = wedge
with its differential. Suppose we can move in each coordinate
direction, also shift the constant term (e.g., `P` a nonempty analytic
open in a complex affine space of functions).

Then for some parameter the following holds: every closed form `x`
with `dq x` divisible by `q` equals, modulo forms killed by all axes,
a `d`-boundary with primitive divisible by `q`. -/
public theorem exists_contraction [Finite ι] {P : Type} [Nonempty P]
    (d : V →ₗ[ℂ] V) (axis : ι → V →ₗ[ℂ] V) (q dq : P → V →ₗ[ℂ] V)
    (hc : Module.rank ℂ V ≤ ℵ₀)
    (dsq : ∀ x, d (d x) = 0)
    (sq : ∀ p x, dq p (dq p x) = 0)
    (comm : ∀ p x, dq p (q p x) = q p (dq p x))
    (comm_axis : ∀ p i x, axis i (q p x) = q p (axis i x))
    (leibniz : ∀ p x, d (q p x) = dq p x + q p (d x))
    (anti : ∀ p x, d (dq p x) = - dq p (d x))
    (danti : ∀ i x, axis i (d x) = - d (axis i x))
    (aanti : ∀ p i x, axis i (dq p x) = - dq p (axis i x))
    (axis_sq : ∀ i x, axis i (axis i x) = 0)
    (free : ∀ i x, axis i x = 0 →
      ∃ y, axis i y = x ∧ ∀ j ≠ i, axis j x = 0 → axis j y = 0)
    (shift : ∀ p i, ¬ {t : ℂ | ∃ r, ∀ x, dq r x = dq p x + t • axis i x}.Countable)
    (shiftQ : ∀ p, ¬ {t : ℂ | ∃ r, dq r = dq p ∧ ∀ x, q r x = q p x + t • x}.Countable) :
    ∃ p, ∀ x y, d x = 0 → dq p x = q p y → ∃ z, ∀ i, axis i (x - d (q p z)) = 0 := by
  -- Sequence complex with differential dq + T d.
  have hc' : Module.rank ℂ (ℕ →₀ V) ≤ ℵ₀ := by
    rw [rank_finsupp']
    exact (mul_le_mul' mk_le_aleph0 hc).trans_eq aleph0_mul_aleph0
  have lsq i v : raised (axis i) (raised (axis i) v) = 0 :=
    Finsupp.ext fun n => axis_sq i (v n)
  have ds p v : delta d (dq p) (delta d (dq p) v) = 0 := by
    induction v using induction with
    | add v w ih jh => simp only [map_add, ih, jh, add_zero]
    | atom n x => simp [delta_atom, sq, dsq, anti]
  have asy p i v : raised (axis i) (delta d (dq p) v) =
      - delta d (dq p) (raised (axis i) v) := by
    induction v using induction with
    | add v w ih jh => simp only [map_add, ih, jh, neg_add]
    | atom n x => simp only [delta_atom, raised_atom, map_add, map_neg, neg_add, danti, aanti]
  have shift' p i : ¬ {t : ℂ | ∃ r, delta d (dq r) =
      delta d (dq p) + t • raised (axis i)}.Countable := by
    intro h
    apply shift p i
    apply h.mono
    rintro t ⟨r,e⟩
    refine ⟨r, LinearMap.ext fun v => ?_⟩
    induction v using induction with
    | add v w ih jh => rw [map_add, map_add, ih, jh]
    | atom n x => rw [delta_atom, LinearMap.add_apply, LinearMap.smul_apply,
        delta_atom, raised_atom, e, map_add, map_smul]; abel
  obtain ⟨p, hp⟩ := axes (raised ∘ axis) (delta d ∘ dq) hc'
    (free_raised axis free) lsq ds asy shift' _ (Set.finite_univ)
  simp only [Function.comp_apply] at hp

  -- Vary constant term to avoid resonance of mulShift modulo boundaries.
  have hk : ∀ v ∈ (⊤ : Submodule ℂ (ℕ →₀ V)),
      v ∈ LinearMap.range (delta d (dq p)) →
      mulShift (q p) 0 v ∈ LinearMap.range (delta d (dq p)) := by
    rintro _ _ ⟨w, rfl⟩
    exact ⟨_, (chain d _ _ (comm p) (leibniz p) w).symm⟩
  obtain ⟨t, ⟨r, same, move⟩, reg⟩ :=
    resonate (mulShift (q p) 0) LinearMap.id hc' ⊤ _ hk (shiftQ p)
  refine ⟨r, fun x y dx cut => ?_⟩

  -- Lift x modulo the specialization relation from a cycle.
  rw [←same] at hp reg
  have boundary : atom 0 y ∈ LinearMap.range (delta d (dq r)) := by
    refine reg _ Submodule.mem_top ⟨atom 0 x, ?_⟩
    simp [delta_atom, dx, cut, move, mulShift_atom]
  obtain ⟨w, hw⟩ := boundary
  have cyc : delta d (dq r) (atom 0 x - mulShift (q r) 1 w) = 0 := by
    rw [map_sub, ←chain d _ _ (comm r) (leibniz r), hw]
    simp [delta_atom, dx, cut, mulShift_atom]
  obtain ⟨v, _, hv⟩ := hp _ (fun i hi => (hi trivial).elim) cyc

  -- Evaluate.
  obtain ⟨z, e⟩ := read_delta d _ _ (comm r) (leibniz r) v
  refine ⟨z, fun i => ?_⟩
  have := congrArg (read (q r)) (hv i)
  rw [read_comm _ _ (comm_axis r i), map_sub (read _), e, map_sub (read _),
    read_atom, dp, read_mulShift, sub_zero, map_zero] at this
  exact this

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resonance
