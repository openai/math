module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.MH.Slice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Shift

/-!
# Cleanliness for filtered complexes

We call a complex clean here if the conclusions sought of a mixed Hodge
complex hold. We prove cleanliness in the pure case.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function

namespace BSD.Plate.DG.MH
open Hodge

variable {A B C : DG} {i j k : ℤ}
variable [Module ℂ A] [A.Linear ℂ] [Module ℂ B] [B.Linear ℂ]
  [Module ℂ C] [C.Linear ℂ]
variable {M : A.MH} {N : B.MH} {O : C.MH}

/-- The cohomology carries a mixed Hodge structure and the
differential is strict for both Hodge filtrations. -/
structure Clean (M : A.MH) : Prop where
  good : M.coh.Good
  f (p) : (M.F p).Adapted
  g (q) : (M.G q).Adapted

theorem Clean.swap (h : M.Clean) : M.swap.Clean :=
  ⟨h.good.swap_mh,h.g,h.f⟩

/-- Invariance along an identification of cohomology satisfying
`Along` conditions. -/
theorem clean_iff_along (f : A.H.Hom B.H)
    (hw : ∀ r, (M.W r).Along (N.W r) f)
    (hf : ∀ p, (M.F p).Along (N.F p) f)
    (hg : ∀ q, (M.G q).Along (N.G q) f) :
    M.Clean ↔ N.Clean := by
  have e : M.coh.hodge.Reflects N.coh.hodge f :=
    ⟨fun _ => decal_of_along f hw,fun p => (hf p).mem,fun q => (hg q).mem⟩
  have d := e.good_iff (map_add f) (hw 0).bijective
  exact ⟨fun h => ⟨d.mp h.good,fun p => (hf p).adapted.mp (h.f p),
    fun q => (hg q).adapted.mp (h.g q)⟩,fun h => ⟨d.mpr h.good,
    fun p => (hf p).adapted.mpr (h.f p), fun q => (hg q).adapted.mpr (h.g q)⟩⟩

theorem clean_iff_bijective (f : A.Hom B) (hf : Bijective f)
    (e : M.hodge.Reflects N.hodge f) :
    M.Clean ↔ N.Clean :=
  clean_iff_along f.H (fun i => along_of_bijective hf (e.w i))
    (fun i => along_of_bijective hf (e.f i))
    (fun i => along_of_bijective hf (e.g i))

theorem clean_sub_top (M : A.MH) (s : A.Sub) [s.Linear ℂ] (hs : s = ⊤) :
    (M.sub s).Clean ↔ M.Clean :=
  clean_iff_bijective s.ι ⟨s.injective_ι,fun x => ⟨⟨x,by simp [hs]⟩,rfl⟩⟩
    (M.hodge.reflects_comap (s.ι_linear ℂ).map)

/-! ## One weight -/

/-- Weight filtration is concentrated at one weight. -/
def OneWeight (M : A.MH) (r : ℤ) : Prop :=
  ∀ n, M.W n = if r ≤ n then ⊤ else ⊥

namespace OneWeight

variable {r : ℤ}

theorem swap (h : M.OneWeight r) : M.swap.OneWeight r := h

theorem top (h : M.OneWeight r) (e : r ≤ i) : M.W i = ⊤ := by rw [h i,_root_.ite_eq_left e]
theorem bot (h : M.OneWeight r) (e : i < r) : M.W i = ⊥ := by rw [h i,_root_.ite_eq_right (by omega)]

theorem mem (h : M.OneWeight r) {x} (dx : A.H.Deg i x) (n) :
    x ∈ M.coh.W n ↔ i+r ≤ n ∨ x = 0 := by
  rw [coh_w,dx.mem_decal,h,show (i+r ≤ n) ↔ (r ≤ n-i) by omega]
  split <;> simp_all

theorem isPure (h : M.OneWeight r) (i) : (M.coh.slice i).IsPure (i+r) := by
  intro n
  split
  · exact top_le_iff.mp fun x _ => (h.mem x.property n).mpr (.inl ‹_›)
  · exact le_bot_iff.mp fun x hx =>
      (Submodule.mem_bot ..).mpr (Subtype.ext (((h.mem x.property n).mp hx).resolve_left ‹_›))

theorem pure (h : M.OneWeight r) (c : M.Clean) :
    A.Pure r M.F M.G where
  adapted_f := c.f
  adapted_g := c.g
  split i p x dx := by
    have e := (h.isPure i).opp_iff.mp (c.good.slice i).opp p
    obtain ⟨y,hy,z,hz,e⟩ := Submodule.mem_sup.mp (top_le_iff.mpr e (x:=⟨x,dx⟩) Submodule.mem_top)
    exact ⟨y,hy,z,hz,congrArg Subtype.val e.symm⟩
  disjoint i p x dx hf hg := by
    have e := (h.isPure i).sep_iff.mp (c.good.slice i).sep p
    exact congrArg Subtype.val ((Submodule.mem_bot ..).mp (le_bot_iff.mpr e (x:=⟨x,dx⟩) ⟨hf,hg⟩))

theorem clean (h : M.OneWeight r) (b : M.Bounded) (c : A.Pure r M.F M.G) :
    M.Clean := by
  obtain ⟨r',_,_,⟨pb,fb⟩,⟨pt,ft⟩,⟨qb,gb⟩,⟨qt,gt⟩⟩ := bounded_iff.mp b
  have bd := b.coh
    ⟨_,c.ge (p := pt) (q := qt) r'.g_anti (by simp [ft]) (by simp [gt])⟩
    ⟨_,c.le (p := pb) (q := qb) r'.g_anti (by simp [fb]) (by simp [gb])⟩
  refine ⟨bd.good (fun i => ?_),c.adapted_f,c.adapted_g⟩
  refine { toBounded := (M.coh.reflects_slice i).bounded bd Subtype.val_injective
           opp := (h.isPure i).opp_iff.mpr (fun p => top_le_iff.mp ?_)
           sep := (h.isPure i).sep_iff.mpr (fun p => le_bot_iff.mp ?_) }
  · intro x _
    obtain ⟨y,z,dy,hy,dz,hz,e⟩ := c.split_deg i p x.property
    exact Submodule.mem_sup.mpr ⟨⟨y,dy⟩,hy,⟨z,dz⟩,hz,Subtype.ext e.symm⟩
  · rintro x ⟨hf,hg⟩
    exact (Submodule.mem_bot ..).mpr (Subtype.ext (c.disjoint i p _ x.property hf hg))

end OneWeight

/-! ## Zero complex -/

theorem good_subsingleton (M : A.MH) [Subsingleton A] : M.Good where
  w_mono := fun _ _ _ => (Subsingleton.elim _ _).le
  f_anti := fun _ _ _ => (Subsingleton.elim _ _).le
  g_anti := fun _ _ _ => (Subsingleton.elim _ _).le
  w_bot := ⟨0,Subsingleton.elim _ _⟩
  w_top := ⟨0,Subsingleton.elim _ _⟩
  f_bot := ⟨0,Subsingleton.elim _ _⟩
  f_top := ⟨0,Subsingleton.elim _ _⟩
  g_bot := ⟨0,Subsingleton.elim _ _⟩
  g_top := ⟨0,Subsingleton.elim _ _⟩
  opp _ _ := (Subsingleton.elim _ _).le
  sep _ _ := (Subsingleton.elim _ _).le

theorem clean_subsingleton (M : A.MH) [Subsingleton A] : M.Clean := by
  let : Subsingleton A.H :=
    ⟨fun x y => by
      obtain ⟨x,_,rfl⟩ := A.exists_cl x
      obtain ⟨y,_,rfl⟩ := A.exists_cl y
      exact cl_congr (Subsingleton.elim x y)⟩
  have a (s : A.Sub) : s.Adapted :=
    Sub.adapted_iff.mpr fun _ _ _ => ⟨0,s.zero_mem,Subsingleton.elim ..⟩
  exact ⟨good_subsingleton _,fun _ => a _,fun _ => a _⟩

theorem clean_sub_bot (M : A.MH) (s : A.Sub) [s.Linear ℂ] (hs : s = ⊥) :
    (M.sub s).Clean := by
  have z (x : s.dg) : s.ι x = 0 := by simpa [hs] using x.property
  let : Subsingleton s.dg := ⟨fun x y => s.injective_ι ((z x).trans (z y).symm)⟩
  exact clean_subsingleton _

end BSD.Plate.DG.MH

end OAI.NumberTheory.BirchSwinnertonDyer
