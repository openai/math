module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Torch
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Scope

/-!
# External coefficient linearity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


variable {V : Type} [AddCommGroup V] (R : Type) [Ring R] [Module R V]

variable {L : Type} [CommRing L]

def Lines (a : Act L V) : Prop :=
  ∀ l (r : R) v, a l (r • v) = r • a l v

variable {R} {a : Act L V}

namespace Lines

def endMap (h : Lines R a) : L →+* Module.End R V where
  toFun l := ⟨a l,h l⟩
  map_zero' := LinearMap.ext fun v => DFunLike.congr_fun (act_zero a) v
  map_one' := LinearMap.ext fun v => DFunLike.congr_fun (act_one a) v
  map_add' _ _ := LinearMap.ext (act_add a _ _)
  map_mul' _ _ := LinearMap.ext (act_mul a _ _)

lemma endMap_apply (h : Lines R a) (l v) : h.endMap l v = a l v := rfl

variable {ι κ : Type} [Fintype ι]

lemma mv_smul (h : Lines R a) (M : Matrix κ ι L) (r : R) (v) :
    mv a M (r • v) = r • mv a M v :=
  funext fun _ => by unfold Lines at h; simp only [mv_apply,Pi.smul_apply,h,Finset.smul_sum]

def mvLinear (h : Lines R a) (M : Matrix κ ι L) : (ι → V) →ₗ[R] κ → V :=
  ⟨mv a M,h.mv_smul M⟩

lemma ran_smul (h : Lines R a) {v l} (e : v ∈ ran (a l)) (r : R) :
    r • v ∈ ran (a l) := by
  obtain ⟨w,rfl⟩ := e
  exact ⟨r • w,h l r w⟩

lemma pair_smul {m : Mesh L V} (x : Lines R m.x) (y : Lines R m.y)
    {r s v} (e : v ∈ m.pair r s) (t : R) : t • v ∈ m.pair r s := by
  obtain ⟨_,ha,_,hb,rfl⟩ := AddSubgroup.mem_sup.mp e
  rw [smul_add]
  exact AddSubgroup.add_mem_sup (x.ran_smul ha _) (y.ran_smul hb _)

lemma kernel_smul (h : Lines R a) {s : Scope ι L} {v}
    (e : v ∈ s.kernel a) (r : R) : r • v ∈ s.kernel a := by
  intro i
  rw [h.mv_smul,Pi.smul_apply]
  exact h.ran_smul (e i) _

lemma obs_smul {m : Mesh L V} (x : Lines R m.x) (y : Lines R m.y)
    {s : Scope ι L} {v} (e : v ∈ s.obs m) (r : R) : r • v ∈ s.obs m := by
  constructor <;> intro i <;> rw [x.mv_smul,Pi.smul_apply]
  · exact pair_smul x y (e.1 i) _
  · exact x.ran_smul (e.2 i) _

variable {p : ℕ} [Fact p.Prime]

lemma of_torch {b : Act (Torch p) V}
    (h : ∀ g (r : R) v, b (ignite p g) (r • v) = r • b (ignite p g) v) :
    Lines R b := by
  intro l r v
  let f : V →+ V :=
    { toFun := (r • ·)
      map_zero' := smul_zero _
      map_add' := smul_add _ }
  have : Sync b b f :=
    (torch_clear p).sync (torch_unit p) fun g w => (h g r w).symm
  exact (this _ _).symm

end Lines

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
