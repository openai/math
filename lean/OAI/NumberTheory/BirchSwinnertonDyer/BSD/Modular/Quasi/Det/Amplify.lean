module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Fourier
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.ZeroTest.Interpolation
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
From a rank cap at every scale (on a space of truncated series) to
an exact relation. Uses amplification: if the cap at one scale
only gives a relation to high order, multiply spaces by the resulting
series of that high order, violating the cap at a later scale.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

open Filter Topology
open scoped Real Manifold
open Function.Periodic (qParam)

open PowerSeries (coeff)
namespace Det

def degree (i : Quad) : ℕ := i.1.1 + i.1.2.1 + i.1.2.2 + i.2

def space (a : ℕ → ℤ) (n : ℕ) : Submodule ℂ CS :=
  Submodule.span ℂ {v | ∃ i, degree i ≤ n ∧ C4 a i = v}

/-- Truncation map. -/
def cut (n) : CS →ₗ[ℂ] (Fin n → ℂ) := LinearMap.pi (fun i => coeff i.val)

/-- Truncated space of dimension strictly less than t^28. -/
def Cap (a : ℕ → ℤ) (t : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι], Fintype.card ι = t^28 →
    ∀ v : ι → CS, (∀ i, v i ∈ space a (7*t^8)) →
      ¬ LinearIndependent ℂ (cut (t^132) ∘ v)

variable {a : ℕ → ℤ} {n m t : ℕ}

namespace space

theorem mon {i} (h : degree i ≤ n) : C4 a i ∈ space a n :=
  Submodule.subset_span ⟨i,h,rfl⟩

theorem mono (h : n ≤ m) : space a n ≤ space a m :=
  Submodule.span_mono (by rintro _ ⟨i,t,rfl⟩; exact ⟨i,t.trans h,rfl⟩)

theorem box (i : Box n) : C3 (unbox i) ∈ space a (3*n) := by
  have h : degree (unbox i, 0) ≤ 3*n := by simp [degree,unbox]; omega
  simpa [C4,m4] using mon (a:=a) h

theorem mul {v w} (hv : v ∈ space a n) (hw : w ∈ space a m) : v*w ∈ space a (n+m) := by
  apply Submodule.span_induction₂ _ _ _ _ _ _ _ hv hw
  · rintro _ _ ⟨i,h,rfl⟩ ⟨j,k,rfl⟩
    rw [C4, ← m4_add]
    apply mon
    simp only [degree,Prod.fst_add,Prod.snd_add] at *
    omega
  · simp
  · simp
  · intros; rw [add_mul]; apply Submodule.add_mem <;> assumption
  · intros; rw [mul_add]; apply Submodule.add_mem <;> assumption
  · intros; rw [smul_mul_assoc]; apply Submodule.smul_mem; assumption
  · intros; rw [mul_smul_comm]; apply Submodule.smul_mem; assumption

theorem pow {v} (hv : v ∈ space a n) (j : ℕ) : v^j ∈ space a (n*j) := by
  induction j with
  | zero =>
    simp only [pow_zero, mul_zero]
    simpa [C4,m4,m3] using mon (a:=a) (show degree 0 ≤ 0 from le_rfl)
  | succ j ih =>
    rw [pow_succ,Nat.mul_succ]
    exact mul ih hv

end space

open PowerSeries

private theorem kernel (c : Cap a t) {ι : Type} [Fintype ι]
    (hi : Fintype.card ι = t^28)
    (v : ι → CS) (hv : ∀ i, v i ∈ space a (7*t^8)) :
    ∃ b : ι → ℂ, (∃ i, b i ≠ 0) ∧ ((t^132 : ℕ) : ℕ∞) ≤ order (∑ i, b i • v i) := by
  have h := c _ hi v hv
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨b,e,ne⟩ := h
  simp only [Function.comp_apply, ← map_smul, ← map_sum] at e
  exact ⟨b,ne,nat_le_order _ _ (fun k hk => congrFun e ⟨k,hk⟩)⟩

private theorem high (l : LinearIndependent ℂ (C4 a)) (ht : 2 ≤ t) (c : Cap a t) :
    ∃ g ∈ space a (4*t^8), ∃ m : ℕ, t^132 ≤ m ∧ order g = m := by
  let ι := Box (t^7) × Fin (t^7)
  have hi : Fintype.card ι = t^28 := by simp [ι,Box]; ring
  let j (i : ι) : Quad := (unbox i.1,i.2)
  let v := C4 a ∘ j
  have hv (i) : v i ∈ space a (4*t^8) := by
    have : t^7 ≤ t^8 := by gcongr; omega
    exact space.mon (by simp only [degree,j,unbox]; omega)
  obtain ⟨b,⟨i,ne⟩,h⟩ := kernel c hi v (fun i => space.mono (by omega) (hv i))
  have iv : LinearIndependent ℂ v := l.comp j fun _ _ e =>
    Prod.ext (unbox_injective (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e))
  have nz : (∑ i, b i • v i) ≠ 0 := fun e => ne (Fintype.linearIndependent_iff.mp iv b e i)
  refine ⟨_, Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ (b i) (hv i)),
    _, ?_, (coe_toNat_order nz).symm⟩
  exact_mod_cast h.trans_eq (coe_toNat_order nz).symm

/-- Orders from disjoint intervals [j m,(j+1)m). -/
private theorem blocks {k : ℕ} {g : CS} (hg : order g = m) (v : Fin k → CS)
    (short : ∀ i, ↑m ≤ order (v i) → v i = 0)
    (high : ((k*m : ℕ) : ℕ∞) ≤ order (∑ i, v i * g^i.val)) :
    ∀ i, ↑m ≤ order (v i) := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    suffices h : (((i.val+1)*m : ℕ) : ℕ∞) ≤ order (v i * g^i.val) by
      rw [order_mul,order_pow,hg,nsmul_eq_mul, ← Nat.cast_mul,
        add_mul,one_mul,add_comm _ m,Nat.cast_add] at h
      exact (WithTop.add_le_add_iff_right (_root_.ENat.natCast_ne_top _)).mp h
    apply nat_le_order
    intro n hn
    have l : (n:ℕ∞) < order (∑ i, v i * g^i.val) := by
      apply lt_of_lt_of_le _ high
      exact_mod_cast hn.trans_le (Nat.mul_le_mul_right _ i.isLt)
    have hz := coeff_of_lt_order n l
    rw [map_sum,Finset.sum_eq_single i] at hz
    · exact hz
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h|h
      · rw [short _ (ih j h),zero_mul,map_zero]
      · apply coeff_of_lt_order
        rw [order_mul,order_pow,hg,nsmul_eq_mul, ← Nat.cast_mul]
        apply lt_of_lt_of_le _ le_add_self
        exact_mod_cast hn.trans_le (Nat.mul_le_mul_right _ h)
    · simp

private theorem improve (cap : ∀ᶠ t in atTop, Cap a t) :
    ∀ᶠ u in atTop, ∀ g ∈ space a (4*u^4), ∀ m : ℕ, order g = m → u^64 ≤ m → u^128 < m := by
  have tend : Tendsto (fun u : ℕ => u^8) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [cap,tend.eventually ZeroTest.estimate] with u c z g hg m hm l
  by_contra! sm
  let ι := Fin (u^4) × Box (u^8)
  let w (p : ι) := C3 (unbox p.2) * g^p.1.val
  have hw (p) : w p ∈ space a (7*u^8) := by
    refine space.mono ?_ (space.mul (space.box _) (space.pow hg _))
    calc
      _ ≤ 3*u^8 + 4*u^4*u^4 := by gcongr; exact p.1.isLt.le
      _ = _ := by ring
  obtain ⟨b,⟨⟨j,i⟩,ne⟩,h⟩ := kernel c (by simp [ι,Box]; ring) w hw
  rw [Fintype.sum_prod_type] at h
  let v (j : Fin (u^4)) := ∑ i, b (j,i) • C3 (unbox i)
  simp only [w, ← smul_mul_assoc, ← Finset.sum_mul] at h
  have t : ((u^4*m : ℕ) : ℕ∞) ≤ order (∑ j, v j * g^j.val) := by
    refine le_trans ?_ h
    exact_mod_cast (Nat.mul_le_mul_left (u^4) sm).trans_eq (pow_add u 4 128).symm
  have vanish (j) (hj : ↑m ≤ order (v j)) : ∀ i, b (j,i) = 0 := by
    apply z
    intro k hk
    rw [← pow_mul] at hk
    exact coeff_of_lt_order _ (lt_of_lt_of_le (by exact_mod_cast hk.trans_le l) hj)
  have short (j) (hj : ↑m ≤ order (v j)) : v j = 0 := by simp [v,vanish j hj]
  exact ne (vanish _ (blocks hm v short t j) i)

theorem amplify (cap : ∀ᶠ t in atTop, Cap a t) :
    ¬ LinearIndependent ℂ (C4 a) := by
  intro l
  obtain ⟨d,hd⟩ := eventually_atTop.mp (improve cap)
  obtain ⟨t,c,ht⟩ := (cap.and (eventually_ge_atTop (max 2 d))).exists
  obtain ⟨g,hg,m,high,ord⟩ := high l (by omega) c
  have sq : t ≤ t^2 := Nat.le_self_pow (by decide) t
  have grow (u) (hu : t^2 ≤ u) : u^64 ≤ m := by
    induction u,hu using Nat.le_induction with
    | base =>
      refine le_trans ?_ high
      rw [← pow_mul]
      gcongr <;> omega
    | succ u hu ih =>
      have us : 2 ≤ u := by omega
      have e : 4*t^8 ≤ 4*u^4 := by
        rw [show 8 = 2*4 by rfl,pow_mul]; gcongr
      have w := hd u (by omega) g (space.mono e hg) m ord ih
      refine le_trans ?_ w.le
      rw [show 128 = 2*64 by rfl,pow_mul]; gcongr
      nlinarith
  let u := max (t^2) (m+1)
  exact (Nat.not_succ_le_self _) ((le_max_right ..).trans
    ((Nat.le_self_pow (by decide) u).trans (grow u (le_max_left ..))))

/-! ## Certifying cap by monomial minors -/

open Submodule Module

private theorem select {ι α M : Type} [Fintype ι]
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (v : α → M) (h : Fintype.card ι ≤ finrank ℂ (span ℂ (Set.range v))) :
    ∃ j : ι → α, LinearIndependent ℂ (v ∘ j) := by
  obtain ⟨β,j,_,e,l⟩ := exists_linearIndependent' ℂ v
  have := l.finite
  let := Fintype.ofFinite β
  rw [← e,finrank_span_eq_card l] at h
  obtain ⟨k⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨j ∘ k,l.comp k k.injective⟩

private theorem minor {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]
    (v : α → β → ℂ) (h : Fintype.card ι ≤ finrank ℂ (span ℂ (Set.range v))) :
    ∃ (r : ι → α) (s : ι → β), (Matrix.of fun i j => v (r i) (s j)).det ≠ 0 := by
  obtain ⟨r,l⟩ := select v h
  let A := Matrix.of (v ∘ r)
  have e : finrank ℂ (span ℂ (Set.range A.col)) = Fintype.card ι := by
    rw [← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row]
    exact finrank_span_eq_card l
  obtain ⟨s,t⟩ := select A.col e.ge
  refine ⟨r,s, ?_⟩
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit]
  exact t

theorem by_minor (h : ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι = t^28 →
    ∀ (r : ι → Quad) (s : ι → ℕ), (∀ i, degree (r i) ≤ 7*t^8) → (∀ i, s i < t^132) →
      (Matrix.of fun i j => coeff (s j) (Z4 a (r i))).det = 0) :
    Cap a t := by
  classical
  intro ι _ hi v hv l
  let f := cut (t^132)
  let w (j : {j // degree j ≤ 7*t^8}) := f (C4 a j.val)
  have g : Fintype.card ι ≤ finrank ℂ (span ℂ (Set.range w)) := by
    rw [← finrank_span_eq_card l]
    apply Submodule.finrank_mono
    refine span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    change v i ∈ (span ℂ (Set.range w)).comap f
    have sub : space a (7*t^8) ≤ (span ℂ (Set.range w)).comap f := by
      refine span_le.mpr ?_
      rintro _ ⟨j,hj,rfl⟩
      exact mem_comap.mpr (subset_span ⟨⟨j,hj⟩,rfl⟩)
    exact sub (hv i)
  obtain ⟨r,s,ne⟩ := minor w g
  apply ne
  let A := Matrix.of fun i j => coeff (s j).val (Z4 a (r i).val)
  have hz : A.det = 0 := h ι hi _ _ (fun i => (r i).property) (fun j => (s j).isLt)
  let σ := Int.castRingHom ℂ
  suffices e : Matrix.of (fun i j => w (r i) (s j)) = σ.mapMatrix A by
    rw [e, ← RingHom.map_det,hz,map_zero]
  ext i j
  exact C4_coeff ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Det
