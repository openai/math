module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Yoke

/-!
# Matrices on tensor powers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
open Matrix
open scoped Kronecker

variable {R S : Type} [CommSemiring R] [CommSemiring S] {l m n : Type}

def mpow (d : ℕ) (x : Matrix m n R) : Matrix (Fin d → m) (Fin d → n) R :=
  of fun i j => ∏ k, x (i k) (j k)

theorem mpow_apply (d : ℕ) (x : Matrix m n R) (i j) :
    mpow d x i j = ∏ k, x (i k) (j k) := rfl

variable (d : ℕ)

@[simp] theorem mpow_one [DecidableEq n] :
    mpow d (1 : Matrix n n R) = 1 := by
  ext
  simp [mpow_apply, one_apply, Finset.prod_boole, ← funext_iff]

theorem mpow_mul [Fintype m] (x : Matrix l m R) (y : Matrix m n R) :
    mpow d (x * y) = mpow d x * mpow d y := by
  ext
  simp [mpow_apply, mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

theorem mpow_map (x : Matrix m n R) (f : R →+* S) :
    mpow d (x.map f) = (mpow d x).map f := by
  ext; simp [mpow_apply]

theorem mpow_smul (x : Matrix m n R) (r : R) :
    mpow d (r • x) = r ^ d • mpow d x := by
  ext; simp [mpow_apply, Finset.prod_mul_distrib]

theorem trace_mpow [Fintype n] (x : Matrix n n R) :
    (mpow d x).trace = x.trace ^ d := by
  simpa [trace, mpow_apply] using
    (Fintype.prod_sum (fun (_ : Fin d) i => x i i)).symm

theorem mpow_zero_degree [DecidableEq n] (x : Matrix n n R) : mpow 0 x = 1 := by
  ext i j
  rw [Subsingleton.elim i j]
  simp [mpow_apply]

theorem mpow_succ (x : Matrix m n R) :
    mpow (d + 1) x = reindex (Fin.consEquiv (fun _ => m)) (Fin.consEquiv (fun _ => n))
      (x ⊗ₖ mpow d x) := by
  ext
  rw [mpow_apply, Fin.prod_univ_succ]
  rfl

variable [Fintype n] [DecidableEq n]

def mpowGL : GL n R →* GL (Fin d → n) R :=
  Units.map (show Matrix n n R →* Matrix _ _ R from ⟨⟨mpow d, mpow_one d⟩, mpow_mul d⟩)

theorem val_mpowGL (x : GL n R) : (mpowGL d x).val = mpow d x.val := rfl

variable {G : Type} [Group G]

def tpow (V : G →* GL n R) : G →* GL (Fin d → n) R :=
  (mpowGL d).comp V

theorem val_tpow (V : G →* GL n R) (g : G) :
    (tpow d V g).val = mpow d (V g).val := rfl

def relabel [Fintype m] [DecidableEq m] (e : n ≃ m) (V : G →* GL n R) :
    G →* GL m R :=
  (Units.map (reindexAlgEquiv R R e).toAlgHom.toMonoidHom).comp V

theorem val_relabel [Fintype m] [DecidableEq m] (e : n ≃ m) (V : G →* GL n R) (g : G) :
    (relabel e V g).val = reindex e e (V g).val := rfl

theorem tpow_zero (V : G →* GL n R) : tpow 0 V = 1 :=
  MonoidHom.ext fun _ => Units.ext (mpow_zero_degree _)

theorem tpow_succ (V : G →* GL n R) :
    tpow (d + 1) V = relabel (Fin.consEquiv (fun _ => n)) (kron V (tpow d V)) :=
  MonoidHom.ext fun _ => Units.ext (mpow_succ _ _)

theorem val_kron [Fintype m] [DecidableEq m]
    (V : G →* GL m R) (W : G →* GL n R) (g : G) :
    (kron V W g).val = (V g).val ⊗ₖ (W g).val := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
