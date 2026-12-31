module

public import OAI.NumberTheory.Langlands.AG.BComplex.Homology
public import OAI.NumberTheory.Langlands.AG.BComplex.BaseChange
import OAI.NumberTheory.Langlands.FiniteProjective.AlgebraBasic
import OAI.NumberTheory.Langlands.Submodule

/-! # Split complexes

If `d s d = d` on total modules, cohomology is a direct summand and commutes
with arbitrary base change.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.BComplex

variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
variable {P P' : BComplex R} {Q : BComplex S}

/-- A partial inverse for the differential. -/
def Contract (P : BComplex R) (s : P.M →ₗ[R] P.M) := ∀ x, P.d (s (P.d x)) = P.d x

def Split (P : BComplex R) := ∃ s, P.Contract s

namespace Contract

variable {s : P.M →ₗ[R] P.M} (h : P.Contract s) (n : ℤ)

include h in
theorem cycle (x : P.M) : P.Cy n (P.p n (x - s (P.d x))) := by
  refine ⟨deg_p .., ?_⟩
  nth_rw 1 [show n = (n+1)-1 by simp]
  rw [← p_d,map_sub,h,sub_self,map_zero]

def down : P.M →ₗ[R] P.H n :=
  (P.cls n).comp (((P.p n).comp (LinearMap.id - s.comp P.d)).codRestrict _ (cycle h n))

def up : P.H n →ₗ[R] P.M :=
  lift ((LinearMap.id - P.d.comp s).comp (P.cycles n).subtype)
    (by
      intro x e
      change (x : P.M) - P.d (s x) = 0
      obtain ⟨y,e⟩ := e
      rw [← e,h,sub_self])

lemma down_eq (x) : h.down n x = cl _ (h.cycle n x) := rfl

lemma up_cl (x) (e : P.Cy n x) : h.up n (cl x e) = x - P.d (s x) := rfl

lemma retract (x) : h.down n (h.up n x) = x := by
  obtain ⟨x,e,rfl⟩ := exists_cl x
  rw [up_cl,down_eq,cl_eq]
  simp only [map_sub,e.d,P.d_d,sub_self,map_zero,sub_zero,e.deg.eq]
  exact ⟨-P.p (n-1) (s x), by rw [map_neg, ← P.p_d]; abel⟩

include h

lemma push {i : Map σ P Q} (b : IsBC i.m) :
    ∃ t, Q.Contract t ∧ ∀ x, t (i.m x) = i.m (s x) := by
  refine ⟨_, fun x => ?_, b.lift_apply (i.m.comp s)⟩
  induction x using b.inductionOn with
  | mem => simp [h _]
  | add | smul => simp [*]

lemma bc {i : Map σ P Q} (b : IsBC i.m) : IsBC (i.H n) := by
  obtain ⟨t,g,e⟩ := h.push b
  refine b.of_retract (h.up n) (g.up n) ?_ ⟨_,h.retract n⟩ ?_
  · intro x; obtain ⟨x,a,rfl⟩ := exists_cl x
    simp [up_cl,e]
  rw [eq_top_iff]
  intro y _
  rw [← g.retract n y]
  generalize g.up n y = x
  induction x using b.inductionOn with
  | mem z =>
    rw [show g.down n (i.m z) = i.H n (h.down n z) from cl_congr (by simp [e])]
    exact mem_spanMap trivial
  | add _ _ a b => rw [map_add]; exact add_mem a b
  | smul _ _ a => rw [map_smul]; exact Submodule.smul_mem _ _ a

end Contract

namespace Split

lemma transport (h : P.Split) {k : Hom P P'} (e : k.IsEqv) : P'.Split := by
  obtain ⟨s,h⟩ := h
  obtain ⟨j,_,u⟩ := e
  obtain ⟨a,_,r⟩ := u.symm
  refine ⟨k.m.comp (s.comp j.m) + a, fun x => ?_⟩
  simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, ← j.d_m,k.d_m, h _]
  have E : P'.d x - k.m (j.m (P'.d x)) = P'.d (a (P'.d x)) := by
    simpa using! r (P'.d x)
  rw [← E, ← j.d_m]
  abel

lemma target (h : P.Split) {f : Map σ P Q} (c : f.IsCart) : Q.Split := by
  obtain ⟨_,_,_,b,e,_⟩ := c
  obtain ⟨_,h⟩ := h
  obtain ⟨_,g,_⟩ := h.push b
  exact transport ⟨_,g⟩ e

lemma bc (h : P.Split) {f : Map σ P Q} (c : f.IsCart) (n) : IsBC (f.H n) := by
  obtain ⟨_,i,j,b,e,r⟩ := c
  obtain ⟨_,h⟩ := h
  have E : (j.H n).comp (i.H n) = f.H n :=
    LinearMap.ext fun x => (comp_H ..).symm.trans (r.H x)
  rw [← E]
  exact (IsBC.bijective_iff.mpr (e.qi n)).comp (h.bc _ b)

lemma finite_projective (h : P.Split) (p : P.IsPerf) (n) :
    FiniteProjective R (P.H n) := by
  obtain ⟨_,h⟩ := h
  exact FiniteProjective.retract p (h.up n) (h.down n) (LinearMap.ext (h.retract n))

end Split
end OAI.NumberTheory.Langlands.AG.BComplex
