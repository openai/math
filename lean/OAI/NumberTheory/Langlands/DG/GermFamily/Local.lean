module

public import OAI.NumberTheory.Langlands.DG.Pi
public import Mathlib.Order.Filter.Basic

/-!
# Germ dg categories: morphism quotient

Stability saturation will need a soft compactness argument for free hulls.
The germ category of a filtered family gives a model where the infinitary diagram
is present and every object descends. No elementarity necessary (we use the tail
filter, not an ultrafilter!).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open Filter DGCat

structure GermFamily where
  I : Type
  l : Filter I
  C : I → DGCat.{0}

namespace GermFamily

variable (s : GermFamily)

abbrev P := pi s.C
abbrev p := piProj s.C

def rel (x y : s.P.Obj) : Submodule ℚ (s.P.hom x y) where
  carrier := {f | ∀ᶠ i in s.l, (s.p i).map f = 0}
  zero_mem' := .of_forall (fun _ => map_zero _)
  add_mem' h k := (h.and k).mono fun _ ⟨a,b⟩ => by rw [map_add,a,b,add_zero]
  smul_mem' _ _ h := h.mono fun _ a => by rw [map_smul,a,smul_zero]

abbrev V (x y : s.P.Obj) := s.P.hom x y ⧸ s.rel x y

abbrev π {x y} : s.P.hom x y →ₗ[ℚ] s.V x y := (s.rel x y).mkQ

theorem surj {x y} : Function.Surjective (s.π : _ → s.V x y) :=
  Submodule.mkQ_surjective _

theorem eq {x y} {f g : s.P.hom x y} :
    s.π f = s.π g ↔ ∀ᶠ i in s.l, (s.p i).map f = (s.p i).map g := by
  refine (Submodule.Quotient.eq _).trans ?_
  change (∀ᶠ i in s.l, (s.p i).map (f-g) = 0) ↔ _
  simp only [map_sub,sub_eq_zero]

def desc {W : Type} [AddCommGroup W] [Module ℚ W] {x y}
    (u : s.P.hom x y →ₗ[ℚ] W) (h : ∀ f g, s.π f = s.π g → u f = u g) :
    s.V x y →ₗ[ℚ] W :=
  (s.rel x y).liftQ u fun f hf =>
    (h f 0 ((Submodule.Quotient.eq _).mpr (by rwa [sub_zero]))).trans (map_zero _)

-- descended operations, definitionally correct on representatives
theorem p_wt {x y} (f : s.P.hom x y) (i) :
    (s.p i).map ((s.P.hom ..).wt f) =
      ((s.C i).hom ..).wt ((s.p i).map f) := rfl

def wt {x y} : s.V x y →ₗ[ℚ] s.V x y :=
  s.desc (s.π ∘ₗ (s.P.hom ..).wt) fun _ _ h =>
    s.eq.mpr ((s.eq.mp h).mono fun _ e => by rw [p_wt,p_wt,e])

def d {x y} : s.V x y →ₗ[ℚ] s.V x y :=
  s.desc (s.π ∘ₗ (s.P.hom ..).d) fun _ _ h =>
    s.eq.mpr ((s.eq.mp h).mono fun _ e => by rw [← Chain.d,← Chain.d,e])

theorem wt_π {x y} (f : s.P.hom x y) : s.wt (s.π f) = s.π ((s.P.hom ..).wt f) := rfl
theorem d_π {x y} (f : s.P.hom x y) : s.d (s.π f) = s.π ((s.P.hom ..).d f) := rfl

abbrev gr (x y : s.P.Obj) : Gr where
  carrier := s.V x y
  wt := s.wt
  ind W hm ha f := by
    obtain ⟨f,rfl⟩ := s.surj f
    induction f using Gr.induction with
    | pure n f h => exact hm n _ (by rw [wt_π,h,map_smul])
    | add _ _ h k => rw [map_add]; exact ha _ _ h k

theorem deg_π {x y n} {f : s.P.hom x y} :
    @Deg (s.gr x y) n (s.π f) ↔ ∀ᶠ i in s.l, Deg n ((s.p i).map f) := by
  change s.wt _ = _ ↔ _
  rw [wt_π,← map_smul,s.eq]
  simp only [p_wt,map_smul,Deg]

abbrev hom (x y : s.P.Obj) : Ch where
  toGr := s.gr x y
  d := s.d
  d_deg {n f} h := by
    obtain ⟨f,rfl⟩ := s.surj f
    rw [deg_π] at h
    rw [d_π,deg_π]
    exact h.mono fun _ e => (by rw [← Chain.d]; exact e.d)
  dd f := by
    obtain ⟨f,rfl⟩ := s.surj f
    rw [d_π,d_π,Ch.dd,map_zero]

def pr {x y} : Chain (s.P.hom x y) (s.hom x y) where
  val := s.π
  deg h := s.deg_π.mpr (.of_forall (fun i => (s.p i).map.deg h))
  d := s.d_π

def first {x y z} : s.V y z →ₗ[ℚ] s.P.hom x y →ₗ[ℚ] s.V x z :=
  s.desc (s.P.comp.compr₂ s.π) fun _ _ h =>
    LinearMap.ext fun _ =>
      s.eq.mpr ((s.eq.mp h).mono fun _ e => by rw [Strict.map_comp,Strict.map_comp,e])

def comp {x y z} : s.V y z →ₗ[ℚ] s.V x y →ₗ[ℚ] s.V x z :=
  (s.desc s.first.flip (by
    intro f g h
    refine LinearMap.ext ?_
    intro k
    obtain ⟨k,rfl⟩ := s.surj k
    change s.π (s.P.comp k f) = s.π (s.P.comp k g)
    exact s.eq.mpr ((s.eq.mp h).mono fun _ e => by rw [Strict.map_comp,Strict.map_comp,e]))).flip

theorem comp_π {x y z} (g : s.P.hom y z) (f : s.P.hom x y) :
    s.comp (s.π g) (s.π f) = s.π (s.P.comp g f) := rfl

def localCat : DGCat.{0} where
  Obj := s.P.Obj
  hom := s.hom
  id x := s.π (s.P.id x)
  comp := s.comp
  id_deg x := s.pr.deg (s.P.id_deg x)
  d_id x := (s.d_π _).trans (by rw [d_id,map_zero])
  comp_deg {x y z n m g f} hg hf := by
    obtain ⟨g,rfl⟩ := s.surj g
    obtain ⟨f,rfl⟩ := s.surj f
    rw [deg_π] at hg hf
    rw [comp_π,deg_π]
    exact (hg.and hf).mono fun i h => by
      rw [Strict.map_comp]
      exact (s.C i).comp_deg h.1 h.2
  d_comp {x y z n g} f h := by
    obtain ⟨g,rfl⟩ := s.surj g
    obtain ⟨f,rfl⟩ := s.surj f
    rw [deg_π] at h
    rw [comp_π,d_π,d_π,d_π,comp_π,comp_π,← map_smul,← map_add,s.eq]
    exact h.mono fun i e => by
      rw [map_add,map_smul,← Chain.d,Strict.map_comp,Strict.map_comp,Strict.map_comp,
        ← Chain.d,← Chain.d]
      exact (s.C i).d_comp _ e
  id_comp f := by obtain ⟨f,rfl⟩ := s.surj f; rw [comp_π,id_comp]
  comp_id f := by obtain ⟨f,rfl⟩ := s.surj f; rw [comp_π,comp_id]
  assoc h g f := by
    obtain ⟨h,rfl⟩ := s.surj h
    obtain ⟨g,rfl⟩ := s.surj g
    obtain ⟨f,rfl⟩ := s.surj f
    rw [comp_π,comp_π,comp_π,comp_π,assoc]

end GermFamily
end OAI.NumberTheory.Langlands.DG
