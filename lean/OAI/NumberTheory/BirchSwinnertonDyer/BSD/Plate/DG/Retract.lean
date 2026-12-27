module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Pure
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Cohomology via a retraction to representatives
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
namespace DG
open Module

variable {A B : DG} [Module ℂ A]

/-- Homotopy retraction onto representatives (`h` needn't be graded). -/
structure Retract (A : DG) [Module ℂ A] (p h : End ℂ A) : Prop where
  graded : Graded A A p
  idem (x) : p (p x) = p x
  cycle (x) : A.Cycle (p x)
  eqn (x) : p x + (A.d (h x) + h (A.d x)) = x

namespace Retract
variable {p h : End ℂ A} (r : A.Retract p h) {x : A} {i : ℤ}

include r

lemma cycle_eq (hx : A.Cycle x) : p x + A.d (h x) = x := by
  simpa [hx.eq] using r.eqn x

lemma d (x) : p (A.d x) = 0 := by
  have e := congrArg A.d (r.eqn x)
  rw [map_add, (r.cycle x).eq, zero_add, map_add, d_d, zero_add] at e
  have f := r.cycle_eq (A.cycle_d x)
  rwa [e, add_eq_right] at f

lemma boundary (hx : A.Boundary x) : p x = 0 := by
  rcases hx with ⟨_, rfl⟩
  exact r.d _


lemma cl_proj (hx : A.Cycle x) : A.cl (p x) (r.cycle x) = A.cl x hx := by
  symm
  exact (cl_eq ..).mpr ⟨_, (sub_eq_iff_eq_add'.mpr (r.cycle_eq hx).symm).symm⟩

lemma boundary_iff (hx : A.Cycle x) : A.Boundary x ↔ p x = 0 := by
  refine ⟨r.boundary, fun e ↦ ⟨h x, ?_⟩⟩
  simpa [e] using r.cycle_eq hx

private def hom : A.Hom A := .mkZero p.toAddMonoidHom r.graded
  (fun x ↦ (r.cycle x).eq.trans (r.d x).symm)

/-- Section of classes. -/
def rep (r : A.Retract p h) : A.H.Hom A :=
  A.classMap.desc (r.hom.comp A.cycles.ι) A.surjective_classMap
    (fun x e ↦ r.boundary ((classMap_eq_zero x).mp e))

lemma rep_cl (x) (hx : A.Cycle x) : r.rep (A.cl x hx) = p x :=
  Hom.desc_apply A.classMap _ _ _ ⟨x, hx⟩

lemma cycle_rep (a) : A.Cycle (r.rep a) := r.rep.cycle (A.cycle_H _)

lemma cl_rep (a) : A.cl _ (r.cycle_rep a) = a := by
  obtain ⟨x, hx, rfl⟩ := A.exists_cl a
  exact (cl_congr (hy := r.cycle x) (r.rep_cl ..)).trans (r.cl_proj hx)

lemma proj_rep (a) : p (r.rep a) = r.rep a := by
  obtain ⟨x, hx, rfl⟩ := A.exists_cl a
  rw [r.rep_cl, r.idem]

lemma rep_injective : Function.Injective r.rep := by
  intro a b e
  rw [← r.cl_rep a, ← r.cl_rep b]
  exact cl_congr e

lemma deg_rep_iff {a} : A.Deg i (r.rep a) ↔ A.H.Deg i a := by
  refine ⟨fun d ↦ ?_, r.rep.deg₀⟩
  rw [← r.cl_rep a]
  exact d.cl _

lemma natural [Module ℂ B] {p' h' : End ℂ B} (r' : B.Retract p' h')
    (f : A.Hom B i) (hc : ∀ x, f (p x) = p' (f x)) (a) :
    f (r.rep a) = r'.rep (f.H a) := by
  obtain ⟨x, hx, rfl⟩ := A.exists_cl a
  rw [r.rep_cl, hc, f.H_cl, r'.rep_cl]

lemma rep_linear [A.Linear ℂ] : r.rep.Linear ℂ := by
  intro z a
  obtain ⟨x, hx, rfl⟩ := A.exists_cl a
  rw [← cl_smul, r.rep_cl, r.rep_cl, map_smul]
  rfl

theorem finite [A.Linear ℂ] (hf : FiniteDimensional ℂ (LinearMap.range p)) :
    FiniteDimensional ℂ A.H :=
  FiniteDimensional.of_injective
    (r.rep_linear.map.codRestrict (LinearMap.range p) (fun a ↦ ⟨_, r.proj_rep a⟩))
    (fun _ _ e ↦ r.rep_injective (congrArg Subtype.val e))

lemma adapted (S : A.Sub) (hs : ∀ x ∈ S, h x ∈ S) : S.Adapted := by
  rw [Sub.adapted_iff]
  intro x hx e
  exact ⟨_, hs x hx, by simpa [r.boundary e] using r.cycle_eq e.cycle⟩

lemma stable (S : A.Sub) (hs : ∀ x ∈ S, h x ∈ S) (x) (hx : x ∈ S) : p x ∈ S := by
  have e := r.eqn x
  rw [← eq_sub_iff_add_eq] at e
  rw [e]
  exact S.sub_mem hx (S.add_mem (S.d_mem (hs _ hx)) (hs _ (S.d_mem hx)))

lemma rep_mem_iff (S : A.Sub) (hs : ∀ x ∈ S, p x ∈ S) {a} :
    r.rep a ∈ S ↔ a ∈ S.hIm := by
  constructor
  · intro ha
    rw [← r.cl_rep a]
    exact S.cl_hIm _ ha
  · intro ha
    obtain ⟨x, hx, hxs, rfl⟩ := Sub.mem_hIm.mp ha
    rw [r.rep_cl]
    exact hs _ hxs

theorem finite_sub [A.Linear ℂ] (hf : FiniteDimensional ℂ (LinearMap.range p))
    (S : A.Sub) [S.Linear ℂ] (hs : ∀ x ∈ S, h x ∈ S) :
    FiniteDimensional ℂ S.dg.H := by
  have := r.finite hf
  exact FiniteDimensional.of_injective (S.ι_linear ℂ).H.map (r.adapted _ hs)

/-- From a splitting on the level of cochains. -/
theorem pure (F G : ℤ → A.Sub)
    (hf : ∀ k x, x ∈ F k → h x ∈ F k)
    (bar : A.Hom A) (invol : Function.Involutive bar)
    (comm : ∀ x, p (bar x) = bar (p x))
    (swap : ∀ k x, bar x ∈ F k ↔ x ∈ G k)
    (split : ∀ i k x, A.Deg i x → ∃ y ∈ F k, ∃ z ∈ G (i+1-k), x=y+z)
    (disjoint : ∀ i k x, A.Deg i x → x ∈ F k → x ∈ G (i+1-k) → x = 0) :
    A.Pure 0 F G := by
  have f k := r.stable _ (hf k)
  have g k x (hx : x ∈ G k) : p x ∈ G k := by
    rw [← swap, ← comm]
    exact f k _ ((swap ..).mpr hx)
  refine ⟨fun k ↦ r.adapted _ (hf k), fun k ↦ ?_, ?_, ?_⟩
  · exact (along_of_bijective invol.bijective (swap k)).adapted.mpr (r.adapted _ (hf k))
  · intro i k a ha
    rw [add_zero]
    obtain ⟨x, hx, dx, rfl⟩ := ha.exists_cl
    obtain ⟨y, hy, z, hz, rfl⟩ := split _ k x dx
    refine ⟨_, (F k).cl_hIm (r.cycle y) (f _ _ hy),
            _, Sub.cl_hIm _ (r.cycle z) (g _ _ hz), ?_⟩
    rw [← cl_add, ← r.cl_proj hx]
    exact cl_congr (map_add ..)
  · intro i k a da ha hb
    apply r.rep_injective
    rw [map_zero]
    rw [add_zero] at hb
    exact disjoint i k _ (r.rep.deg₀ da)
      ((r.rep_mem_iff _ (f _)).mpr ha)
      ((r.rep_mem_iff _ (g _)).mpr hb)

end Retract

section Anti

omit [Module ℂ A]

/-- Restrict purity splitting to anti part of a filtration-preserving operator. -/
lemma Pure.split_neg {r} {F G : ℤ → A.Sub} (h : A.Pure r F G)
    (f : A.Hom A)
    (hf : ∀ p x, x ∈ F p → f x ∈ F p)
    (hg : ∀ p x, x ∈ G p → f x ∈ G p)
    (i p) {x} (dx : A.H.Deg i x) (hx : f.H x = -x) :
    ∃ y z, A.H.Deg i y ∧ y ∈ (F p).hIm ∧ f.H y = -y ∧
      A.H.Deg i z ∧ z ∈ (G (i+r+1-p)).hIm ∧ f.H z = -z ∧ x = y+z := by
  obtain ⟨y, z, dy, hy, dz, hz, rfl⟩ := h.split_deg i p dx
  rw [map_add] at hx
  have e : (f.H y + y) + (f.H z + z) = 0 := by
    rw [add_add_add_comm, hx, neg_add_cancel]
  have u : f.H y + y = 0 := by
    refine h.disjoint i p _ ((f.H.deg₀ dy).add dy) (add_mem (f.hIm (hf p) hy) hy) ?_
    rw [eq_neg_of_add_eq_zero_left e]
    exact neg_mem (add_mem (f.hIm (hg _) hz) hz)
  rw [u, zero_add] at e
  exact ⟨y, z, dy, hy, eq_neg_of_add_eq_zero_left u, dz, hz,
    eq_neg_of_add_eq_zero_left e, rfl⟩

end Anti

end DG
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
