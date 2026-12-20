module
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Pairing.Flag
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Pairing.Gleam
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.RuleDefs
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.ExpansionDefs
public import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.Shell
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Basic
import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.Homog
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Basic

/-!
# Potential for the pure pairing

Subtract the constant in free and cross variables to get an Euler polynomial; identify its cross Hessian.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

open Eul
variable {T : Tower} {W : Coh} {m u : Finset ℕ} {x y : HMat ℕ}

def clip (u : Finset ℕ) (x : HMat ℕ) : HMat ℕ :=
  x.onSet (u : Set ℕ)ᶜ

theorem clip_add (x y : HMat ℕ) : clip u (x+y) = clip u x + clip u y :=
  HMat.onSet_add ..

theorem clip_eq (h : x.On m) (hd : Disjoint m u) : clip u x = x := by
  rw [clip, ← h.onSet_eq, HMat.onSet_onSet,
    Set.inter_eq_left.mpr (Set.subset_compl_iff_disjoint_right.mpr (Finset.disjoint_coe.mpr hd))]

theorem clip_union (h : x.On (m ∪ u)) (hd : Disjoint m u) : clip u x = x.onSet m := by
  rw [clip, ← h.onSet_eq, HMat.onSet_onSet, HMat.onSet_onSet,
    Finset.coe_union, Set.union_inter_distrib_right,
    Set.inter_eq_left.mpr (Set.subset_compl_iff_disjoint_right.mpr (Finset.disjoint_coe.mpr hd))]
  simp
  rw [Set.inter_eq_right.mpr Set.subset_union_left]


namespace Spare
variable {F : Pen T W.C} (s : Spare F m u)
include s

theorem clip_eq (hx : x ∈ F.dom) : clip u x = x.onSet m := by
  obtain ⟨_,_,h,_⟩ := s.cover hx
  exact clip_union h.1.on s.disjoint

theorem clip_mem (hx : x ∈ F.dom) : clip u x ∈ F.dom := by
  rw [s.clip_eq hx]
  exact s.mask hx

variable [W.Linear KB] (f : F.Sound W.Bundle)
include f

theorem patch (hx : x ∈ F.dom) :
    ∃ t, Mixed (F.over (mixedDom m u t)) m u t ∧ x ∈ mixedDom m u t ∧ mixedDom m u t ⊆ F.dom := by
  obtain ⟨t,ht,h,hs⟩ := s.cover hx
  refine ⟨t, ?_, h, hs⟩
  exact {
    toEx := f.ex.over hs (s.supp ▸ mixedDom.domain ..)
    toLinear := f.linear.over hs
    supp := s.supp
    dom := rfl
    tail := ht
    disjoint := s.disjoint
    bun _ hz := f.all (hs hz)
  }

variable [T.Laws] [W.Strict] [W.Metric] [W.TensorCompat]

theorem rank_clip [RuleService] (hx : x ∈ F.dom) :
    W.r (F.obj (clip u x)) = W.r (F.obj x) := by
  rw [s.clip_eq hx]
  obtain ⟨_,mixed,h,_⟩ := s.patch f hx
  have r := RuleService.mixed mixed
  exact r.rank r.full.lex (mixedDom.onSet_markers h _) h (by simp)

end Spare


namespace Flag

def potential (A : Flag T W) (u : Finset ℕ) : Poly (HMat ℕ) :=
  fit A.supp A.dom (fun x => A.deg x - A.deg (clip u x))

structure Reads (A : Flag T W) (m u : Finset ℕ) : Prop where
  shell : (A.potential u).Shell A.supp
  eval {x : HMat ℕ} : x ∈ A.dom → A.potential u x = A.deg x - A.deg (clip u x)
  hess {b x y : HMat ℕ} : b ∈ A.dom → x ∈ shifts m u → y ∈ shifts m u →
    (-1/2) * ((d x * d y) • A.potential u) b = q A.deg b x y

variable {A : Flag T W}

open Polynomial in
private theorem second_diag {P : Poly (HMat ℕ)} {b x : HMat ℕ} {B C₁ : ℝ}
    (h : ∀ r : ℚ, P (b+r • x) = P b + r*B - (r:ℝ)^2*C₁) :
    (-1/2) * ((d x ^ 2) • P) b = C₁ := by
  have e : Poly.line b x P = C (P b) + Polynomial.X * C B - Polynomial.X^2 * C C₁ := by
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Rat.cast_injective (α := ℝ))).mono
    rintro _ ⟨r,rfl⟩
    simp
    rw [Rat.cast_smul_eq_qsmul, h]
    ring
  rw [Poly.d_pow_apply,e]
  norm_num [coeff_mul_C]
  ring


private theorem second {P : Poly (HMat ℕ)} {b} {D} (hb : b ∈ D)
    (hq : Quadratic D (shifts m u) A.deg)
    (hp : ∀ z ∈ shifts m u, P (b+z) - P b = diff A.deg b z)
    (hx : x ∈ shifts m u) (hy : y ∈ shifts m u) :
    (-1/2) * ((d x * d y) • P) b = q A.deg b x y := by
  have diag {z} (hz : z ∈ shifts m u) : (-1/2) * ((d z ^ 2) • P) b = q A.deg b z z := by
    apply second_diag (B := diff A.deg b z + q A.deg b z z)
    intro r
    rw [add_sub_assoc, ← hq.on_line hb hz, ← hp _ ((shifts m u).smul_mem r hz)]
    ring
  have hxy := (shifts m u).add_mem hx hy
  have h := diag hxy
  rw [hq.add_left hb hx hy hxy, hq.add_right hb hx hx hy, hq.add_right hb hy hx hy,
    q_comm _ _ y x, map_add,
    show (d x + d y)^2 = d x^2 + d y^2 + d x * d y + d x * d y by ring] at h
  simp only [add_smul, Poly.add_apply] at h
  linear_combination (h - diag hx - diag hy) / 2


theorem Good.reads [T.Laws] [W.Strict] [W.Metric] [W.TensorCompat] [W.Linear KB]
    [ExpansionService] [EnergyService]
    (a : A.Good) (g : Gleam A.F m u) : A.Reads m u := by
  have patch {b} (hb : b ∈ A.dom) :
      ∃ D, b ∈ D ∧ D ⊆ A.dom ∧ Expansion (A.F.over D) m u ∧ Flat (A.F.over D) A.X := by
    obtain ⟨t,M,h,r⟩ := g.patch a.sound hb
    obtain ⟨_,p⟩ := g.pure t
    exact ⟨_,h,r,ExpansionService.expand M (EnergyService.of_pure M p),
      fun _ hy => a.flat.reg (r hy), a.flat.flat.over r⟩
  have mid : StepMid A.supp A.dom (fun x => A.deg x - A.deg (clip u x)) := by
    intro b x hb hx hon
    obtain ⟨_,h,_,e,f⟩ := patch hb
    have hs : x.On (m ∪ u) := g.supp ▸ hon
    have v : d2 A.deg b x x = d2 A.deg (b.onSet m) (x.onSet m) (x.onSet m) :=
      e.second f h ⟨hx,hs⟩
    simp only [clip_add, g.clip_eq hb, clip_union hs g.disjoint]
    unfold d2 diff at v
    linear_combination -v
  obtain ⟨sh,ev⟩ := a.sound.fine.cone.fit_spec mid
  have eq {b} (hb : b ∈ A.dom) :
      A.potential u b = A.deg b - A.deg (clip u b) := ev hb
  refine ⟨sh,eq,?_⟩

  intro b x y hb hx hy
  obtain ⟨_,h,r,e,f⟩ := patch hb
  have quad := e.quad f.lex
  refine second h quad ?_ hx hy
  intro z hz
  rw [eq hb,eq (r (quad.stable h hz)), clip_add, clip_union hz.1.on g.disjoint, hz.2,
    add_zero,diff]
  ring

end Flag
end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
