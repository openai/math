module

public import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Hatch
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Padding in cell layouts
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND.Geometry

open NumberTheory.Langlands

variable {I J K : Type} [Finite I] [Finite J] [Finite K] [Nonempty I] [Nonempty J] [Nonempty K]
variable {C : Ac.{0}} [Tensor C] [Rows C] [QLinear C] (S : LMS C) {A : Row C}

def pad (e : I × J ≃ K) (x : S (A.reps J)) : S (A.reps K) :=
  S.gate (.ofEquiv e) (S.tile I x)

variable (e : I × J ≃ K)

theorem gate_pad (f : MatIso I I) (g : MatIso J J) (x : S (A.reps J)) :
    S.gate (doubleGate e f g) (pad S e x) = pad S e (S.gate g x) := by
  rw [pad,pad,doubleGate_enter,S.gate_tile]

theorem unpad [RepDescent.{0}] (x : S (A.reps K))
    (h : ∀ f, S.gate (doubleGate e f (.refl J)) x = x) :
    ∃ y, pad S e y = x := by
  obtain ⟨z,rfl⟩ := S.act_surjective (hatch A e) x
  simp only [gate_hatch,LMS.act_inj] at h
  obtain ⟨y,rfl⟩ := unrep S z h
  exact ⟨y,(S.act_trans ..).symm⟩

theorem pad_rep (x : S A) : pad S e (S.rep J x) = S.rep K x := by
  rw [pad,S.tile_rep,S.gate_rep]

theorem dist_pad (x y : S (A.reps J)) : dist (pad S e x) (pad S e y) = dist x y := by
  simp [pad]

theorem gap_pad (x y : S (A.reps J)) (t : ℝ) :
    gap (pad S e x) (shift (pad S e y) t) = gap x (shift y t) := by
  simp [pad, ← S.gate_shift, ← S.tile_shift]

variable {I' J' K' : Type} [Finite I'] [Finite J'] [Finite K']

omit [Nonempty I] [Nonempty J] in
theorem ofEquiv_prod (p : I ≃ I') (q : J ≃ J') :
    MatIso.ofEquiv (p.prodCongr q) = (MatIso.ofEquiv p).kronecker (.ofEquiv q) := by
  classical
  apply MatIso.ext
  ext ⟨i',j'⟩ ⟨i,j⟩
  simp [MatIso.mat_ofEquiv_apply]
  split_ifs <;> simp_all

variable [Nonempty I'] [Nonempty J'] [Nonempty K']

theorem pad_change (e' : I' × J' ≃ K') (p : I ≃ I') (q : J ≃ J') (r : K ≃ K')
    (h : ∀ i j, r (e (i,j)) = e' (p i,q j)) (x : S (A.reps J)) :
    S.gate (.ofEquiv r) (pad S e x) = pad S e' (S.gate (.ofEquiv q) x) := by
  have : e.trans r = (p.prodCongr q).trans e' := Equiv.ext fun ⟨i,j⟩ => h i j
  rw [pad, ← S.gate_trans, ← MatIso.ofEquiv_trans, this, MatIso.ofEquiv_trans, S.gate_trans,
    ofEquiv_prod,S.gate_tile,pad]

theorem pad_reindex (e' : I' × J ≃ K') (p : I ≃ I') (r : K ≃ K')
    (h : ∀ i j, r (e (i,j)) = e' (p i,j)) (x : S (A.reps J)) :
    S.gate (.ofEquiv r) (pad S e x) = pad S e' x := by
  simpa using pad_change S e e' p (.refl _) r h x

theorem pad_enter (e' : I × J' ≃ K) (q : J ≃ J')
    (h : ∀ i j, e (i,j) = e' (i,q j)) (x : S (A.reps J)) :
    pad S e' (S.gate (.ofEquiv q) x) = pad S e x := by
  simpa using (pad_change S e e' (.refl _) q (.refl _) h x).symm

theorem pad_tile (d : I × (J' × J) ≃ K) (d' : I' × J ≃ K) (p : I × J' ≃ I')
    (h : ∀ i j' j, d (i,j',j) = d' (p (i,j'),j)) (x : S (A.reps J)) :
    pad S d (S.tile J' x) = pad S d' x := by
  rw [pad, S.tile_tile, ← S.gate_trans, ← MatIso.ofEquiv_trans, ← pad]
  simpa using pad_reindex S ((Equiv.prodAssoc ..).trans d) d' p (.refl _)
    (fun ⟨i,j'⟩ j => h i j' j) x

end OAI.ArithmeticGeometry.Langlands.LAND.Geometry
