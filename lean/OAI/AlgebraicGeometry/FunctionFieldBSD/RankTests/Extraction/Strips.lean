module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Extraction.Corner
public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Extraction.Taper

/-!
# Strip spaces

Instead of the sum of subspaces use the direct sum, keeping strip components visible.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
open Function Module

variable {k : Type} [Field k]

namespace Code
open Setup

variable {d : ℕ} {q : Setup d} {A D E : Code k d} {r : ℕ}


theorem Good.full (h : A.Good q r) (i) : (A.corner i).Full q.m q.B r where
  toLaws := h.laws i
  toSize := h.corner i
  pos := Nat.mul_pos (q.Ppos.trans_le q.Pm) (q.Ppos.trans_le q.PB)

variable (A q)

abbrev Sq (i) := (A.corner i).Sq q.P

theorem Good.sq_dim {A : Code k d} {q : Setup d} (h : A.Good q r) (i) :
    finrank k (A.Sq q i) = r * q.P^2 :=
  ((h.full i).tail q.Pm q.PB).1

abbrev Mem := A.Sq q q.root

def interp (l : Site d → Fin q.m → ℕ) :
    A.S →ₗ[k] (∀ i, A.J i ⧸ (A.corner i).stair (l i)) :=
  LinearMap.pi fun i => Submodule.mkQ _ ∘ₗ A.ev i

def blank (l) := LinearMap.ker (A.interp q l)

abbrev Strips (s : Side) := ∀ a, A.blank q (q.strip s a)

def total (s) : A.Strips q s →ₗ[k] A.S := assemble fun _ => Submodule.subtype _

def query (s i) : A.Strips q s →ₗ[k] A.Sq q i :=
  (A.corner i).square q.P ∘ₗ A.ev i ∘ₗ A.total q s

variable {A q}

theorem blank_iff {l v} : v ∈ A.blank q l ↔ ∀ i, A.ev i v ∈ (A.corner i).stair (l i) := by
  rw [blank, LinearMap.mem_ker, funext_iff]
  exact forall_congr' fun i => Submodule.Quotient.mk_eq_zero _

theorem Good.blank (h : A.Good q r) {l} (al : q.Allowed l) :
    r * (∑ j, ∑ i, l i j) + finrank k (A.blank q l) = finrank k A.S := by
  have := h.finite
  have : ∀ i, Module.Finite k (A.corner i).J := fun i => (h.corner i).finite
  have sur : Surjective (A.interp q l) := by
    intro v
    choose w hw using fun i => Submodule.mkQ_surjective _ (v i)
    obtain ⟨s, hs⟩ := h.lifts l al w
    exact ⟨s, funext fun i => ((Submodule.Quotient.eq _).mpr (hs i)).trans (hw i)⟩
  have := (A.interp q l).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur, finrank_top, finrank_pi_fintype] at this
  rw [Finset.sum_comm, Finset.mul_sum]
  convert this using 2
  exact Finset.sum_congr rfl fun i _ => ((h.full i).stair (al.anti i) (al.le i)).1.symm
  rfl

theorem Good.strip_dim (h : A.Good q r) (s) :
    finrank k (A.Strips q s) ≤ r*q.P^2 + q.b*r*(q.P + 2*q.c*q.m) := by
  have := h.finite
  have bnd (a) :
      finrank k (A.blank q (q.strip s a)) ≤ r * (q.P*q.b + q.P + 2*q.c*q.m) := by
    apply Nat.le_of_add_le_add_left (a := r * (∑ j, ∑ i, q.strip s a i j))
    rw [h.blank (q.allowed s a), ← mul_add]
    apply h.dim.trans
    apply Nat.mul_le_mul_left
    calc
      _ = ∑ j : Fin q.m, ((∑ i, q.strip s a i j) + q.taper j + 2*q.c) := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun j _ => by have := q.strip_cost s a j; omega
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_comm q.m]
        have := q.sum_taper
        omega
  unfold Strips
  rw [finrank_pi_fintype]
  refine (Finset.sum_le_sum fun a _ => bnd a).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  unfold P
  exact le_of_eq (by ring)

private theorem Good.grow (h : A.Good q r) {s a x}
    (R : Submodule k (A.J x))
    (inside : ∀ v, A.ev x (A.total q s v) ∈ R)
    (next : (A.corner x).stair (q.bump s a x x) ≤ R) :
    (A.corner x).stair (q.strip s a x) ≤ R := by
  intro v hv
  let w : ∀ i, A.J i := Pi.single x v
  obtain ⟨e, he⟩ := h.lifts _ (q.bump_allowed s a x) w
  have he' : e ∈ A.blank q (q.strip s a) := by
    apply blank_iff.mpr
    intro i
    have le : (A.corner i).stair (q.bump s a x i) ≤
        (A.corner i).stair (q.strip s a i) :=
      iSup_mono fun _ => (h.laws i).range_le le_rfl (Nat.le_add_right ..)
    have hw : w i ∈ (A.corner i).stair (q.strip s a i) := by
      by_cases p : i = x
      · subst i; simpa [w]
      simp [w, p]
    simpa using Submodule.add_mem _ (le (he i)) hw
  have hv' := inside (Pi.single a ⟨e, he'⟩)
  rw [total, assemble_single, Submodule.coe_subtype] at hv'
  simpa [w] using R.sub_mem hv' (next (he x))

/-- Query maps are onto at weight-zero points, by triangularity across strips. -/
theorem Good.query (h : A.Good q r) {s x} (w : q.weight s x = 0) :
    Surjective (A.query q s x) := by
  let C := A.corner x
  let R := (LinearMap.range (A.query q s x)).comap (C.square q.P)
  have tl : C.tail q.P ≤ R := by
    intro v hv
    unfold R; rw [ Submodule.mem_comap, (Corner.square_zero _ v).mpr hv]
    exact Submodule.zero_mem _
  rw [Corner.tail_eq, sup_le_iff] at tl
  have aux a (ha : a ≤ q.b) : LinearMap.range (C.mon 0 (a*q.b)) ≤ R := by
    induction ha using Nat.decreasingInduction with
    | self => simpa [P, pow_two] using tl.2
    | of_succ a ha ih =>
      let j0 : Fin q.m := ⟨0, q.Ppos.trans_le q.Pm⟩
      have hst := Corner.stair_contains (A := C) (q.strip s ⟨a, ha⟩ x) j0
      rw [q.strip_query w] at hst
      refine hst.trans (h.grow R (fun v => ⟨v, rfl⟩) (iSup_le fun j => ?_))
      by_cases hj : q.P ≤ j.val
      · exact ((h.laws x).range_le hj (Nat.zero_le _)).trans tl.1
      refine ((h.laws x).range_le (Nat.zero_le _) ?_).trans ih
      rw [bump, ite_eq_left rfl, q.strip_query w, taper, add_mul, one_mul]
      exact le_of_eq (by simp; omega)
  intro v
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ v
  exact aux 0 (by omega) (show v ∈ _ from ⟨v, by simp [Corner.mon]⟩)

/-- H-side vanishing at the Y points, expressed using reflection. -/
theorem Good.coarse_zero (h : A.Good q r) (i) (p : Fin q.h × Fin q.l)
    (hp : p.1.val + p.2.val < q.h) (v) :
    ((A.corner (Y i)).coarse q.P).flipMon p
      (A.ev (Y i) (A.total q .H v)) = 0 := by
  let C := A.corner (Y i)
  have hf (a) : C.stair (q.strip .H a (Y i)) ≤ LinearMap.ker ((C.coarse q.P).flipMon p) := by
    apply iSup_le
    rintro j _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, Corner.flipMon, Corner.coarse_mon, ← (h.laws _).add]
    suffices q.m ≤ (q.h-1-p.1.val)*q.P + j.val ∨
        q.B ≤ (q.l-1-p.2.val)*q.P + q.strip .H a (Y i) j by rw [(h.laws _).vanish this]; rfl
    have he := q.strip_H a i j
    have hidden : q.B ≤
        (q.h-1-p.1.val)*q.P + (q.l-1-p.2.val)*q.P + q.P := by
      rw [← add_mul, show ∀ n, n*q.P+q.P = (n+1)*q.P from fun _ => by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  rw [total, assemble_apply, map_sum, map_sum]
  exact Finset.sum_eq_zero fun a _ => hf a (blank_iff.mp (v a).2 _)

namespace Hom

variable (f : A.Hom D)

theorem blank {l v} (h : v ∈ A.blank q l) : f.s v ∈ D.blank q l :=
  blank_iff.mpr fun i => by rw [← f.ev]; exact (f.cor i).stair _ (blank_iff.mp h i)

variable (q)

def strips (s) : A.Strips q s →ₗ[k] D.Strips q s :=
  LinearMap.pi fun a => (f.s.restrict fun _ => f.blank) ∘ₗ LinearMap.proj a

abbrev sq (i) : A.Sq q i →ₗ[k] D.Sq q i := (f.cor i).sq q.P
abbrev mem := f.sq q q.root

variable {q}

theorem total (s v) : f.s (A.total q s v) = D.total q s (f.strips q s v) := by
  rw [Code.total, Code.total, assemble_apply, assemble_apply, map_sum]
  rfl

theorem query (s i v) :
    f.sq q i (A.query q s i v) = D.query q s i (f.strips q s v) := by
  unfold Code.query sq
  simp only [LinearMap.comp_apply, Corner.Hom.sq_mk, f.ev, f.total]

end Hom
end Code
end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
