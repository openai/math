module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Hinge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.FramePalette
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Swing
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Switch
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.StarBed
import OAI.NumberTheory.Langlands.BlochKato.TP.LiftChain

/-!
# Floating the regular part of an arc

DC lemma for TP low-degree compact comparison, based on Synthetic II
arc argument. A compatible family of regular sections on all short
single-color arcs must come (on sufficiently short arcs) from
a bona fide uncut section. Method: use a swing, i.e. a connected
family of compensating pairs with spare joint allowance.

We work with (not necessarily closed) representatives prior to
restriction to the seam.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

namespace Arc

open DC

variable {R : Type} [Ring R]

section
variable {D : Type} [AddCommGroup D] [PartialOrder D]
  {F : Fabric R D} {a d : D}

lemma gap (ha : 0 ≤ a) (x y : (F.w d).space) :
    (F.rf {a} d).f x = (F.rf {a} d).f y ↔
      x.val - y.val ∈ (F.w (d-a)).space := by
  rw [← sub_eq_zero,← map_sub,Fabric.rf_zero,F.den_singleton ha]
  rfl

variable [IsOrderedAddMonoid D]

lemma emerge (ha : 0 ≤ a) (hd : 0 ≤ d)
    (h : (F.w (d-a)).cx.Van 1) (x : (F.w 0).space)
    (c : (F.rf {a} 0).f x ∈ (F.slot {a} 0).cycles 0) :
    ∃ y ∈ F.W d, y - x.val ∈ (F.w (d-a)).space := by
  have v : (F.den {a} d).cx.Van 1 := by rwa [F.den_singleton ha]
  have s : DC.Short _ (F.rf {a} d) := .ofSES (DC.Sub.cut_ses (F.den_le_w {a} d))
  obtain ⟨y,r⟩ := (s.ses_cycles 0 v).surj (((F.up {a} hd).cycles 0) ⟨_,c⟩)
  refine ⟨_,((F.Wcycles d).symm y).property, ?_⟩
  exact (gap ha y.val ⟨x.val,F.mono hd x.property⟩).mp (congrArg Subtype.val r)

lemma cross (hd : 0 ≤ d) (h : F.Monic {d} a) (b) :
    F.w b ⊓ F.w (b+a-d) ≤ F.w (b-d) := by
  have m := (F.monic_iff h.nonneg {d}).mp h (b+a)
  rwa [F.den_singleton hd,F.den_singleton hd,add_sub_cancel_right] at m

end

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

abbrev warp (i j : ℕ) (a : Seam K) : Paint K := seam j i a

variable {P : Packets K} {b : ℕ → ℝ} {i j : ℕ} {F : Fabric R (Paint K)}

section
variable (f : F.Aligned (P.bed b)) (ne : i ≠ j)
include f ne

omit ne f in
lemma cold_single {d : Paint K} (h : (P.bed b).w d j ≤ 0) :
    (P.bed b).Cold {j} d := by
  refine ⟨0,⟨le_rfl,fun r m => (r.lt.ne (m.1.trans m.2.symm)).elim⟩,?_⟩
  simpa using h

private lemma gain {a d : Seam K} {u v}
    (al : P.Allows (d-a) u v) (hu : u + max (b i) (b j) < (a-d).mass)
    (hv : v + max (b i) (b j) < (a-d).flip.mass) :
    (F.w (warp i j d - warp i j a)).cx.Van 1 := by
  simp only [map_sub] at hu hv
  apply f.lower {i,j} _ 1 (by simp [ne])
  simp only [Finset.coe_insert,Finset.coe_singleton]
  apply cold_pair P b (show i ∉ ({j} : Finset ℕ) from by simpa)
    (fun _ => a-d) _ (Finset.mem_singleton_self j) (by simpa using al.neg : P.Allows (a-d) u v)
  · simp [warp,Bed.w,(P.bed b).shift_seam ne.symm, ne.symm,Seam.turn_eq_flip]
    linarith [le_max_left (b i) (b j)]
  · simp [warp,Bed.w,(P.bed b).shift_seam ne.symm, ne]
    linarith [le_max_right (b i) (b j)]
  · simp [pricks,warp]

private lemma weak {a d : Seam K}
    (hu : max (b i) (b j) < (a-d).mass) {x : F.A}
    (hx : x ∈ F.W (warp i j d - warp i j a)) :
    x = 0 := by
  apply congrArg (fun y => y.val.val) (DC.Nonneg.cycle_zero (f.pos.w _) _ (F.Wcycles _ ⟨x,hx⟩))
  apply f.lower {j} _ 0 (by simp)
  simp only [Finset.coe_singleton]
  apply cold_single
  simp [warp,Bed.w,(P.bed b).shift_seam ne.symm,ne]
  rw [map_sub] at hu
  linarith [le_max_right (b i) (b j)]

end

/-- Arc of one color. -/
abbrev Swell (U : OpenNormalSubgroup K) (g : K) (B : ℝ) :=
  {a : Seam K // a.Solid U g ∧ a.Short B}

open Filter

variable {U : OpenNormalSubgroup K} {g : K} {B : ℝ}

/-- Raw slot family. -/
structure Mast (F : Fabric R (Paint K)) (i j : ℕ) (U : OpenNormalSubgroup K) (g : K) (B : ℝ) where
  z : Swell U g B → (F.w 0).space
  cycle (a) : (F.rf {warp i j a.val} 0).f (z a) ∈ (F.slot _ 0).cycles 0
  compat (c a) : c.val ≤ a.val → (z a).val - (z c).val ∈ (F.w (0 - warp i j c.val)).space

namespace Mast
variable (s : Mast F i j U g B)

def Floats (x : F.A) (a : Swell U g B) (b : Seam K) :=
  x ∈ F.W (warp i j b) ∧ x - (s.z a).val ∈ (F.w (warp i j b - warp i j a.val)).space

lemma shrink {x a c} {d e : Seam K}
    (h : s.Floats x a d) (l : c.val ≤ a.val) (t : d ≤ e) (k : 0 ≤ e) :
    s.Floats x c e := by
  refine ⟨F.W_mono (seam_mono j i t) h.1,?_⟩
  rw [← sub_add_sub_cancel x (s.z a).val]
  exact Submodule.add_mem _
    (F.mono (sub_le_sub (seam_mono j i t) (seam_mono j i l)) h.2)
    (F.mono (sub_le_sub (seam_nonneg k) le_rfl) (s.compat c a l))

def Cross (F : Fabric R (Paint K)) (i j : ℕ) :=
  ∀ {c d : Seam K}, 0 ≤ c → 0 ≤ d → HasCompactSupport c → HasCompactSupport d →
    (∀ z, d z = 0 ∨ c z = 0) →
    F.Monic {warp i j c} (warp i j d)

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
lemma disj {c d : Seam K} {δ} (h : c.Apart δ d) (p : 0 < δ) (z) :
    d z = 0 ∨ c z = 0 :=
  or_iff_not_imp_left.mpr fun k => by
    by_contra u
    simpa [p.not_ge] using h u k

theorem float (f : F.Aligned (P.bed b)) (ne : i ≠ j) (hh : P.Hinge U g B)
    (m : Cross F i j) :
    ∃ δ > 0, ∃ x ∈ F.W 0, ∀ a : Swell U g B, a.val.Short δ →
      x - (s.z a).val ∈ (F.w (0 - warp i j a.val)).space := by
  obtain ⟨w⟩ := hh.swing (max (b i) (b j))
  let a k : Swell U g B := ⟨_,w.pos k,w.short k⟩
  choose y fl using show ∀ k, ∃ y, s.Floats y (a k) (w.b k) from by
    intro k
    obtain ⟨_,_,r,u,v⟩ := w.gain k
    exact emerge (seam_nonneg (w.pos k).nonneg) (seam_nonneg (w.neg k).nonneg)
      (gain f ne r u v) _ (s.cycle (a k))
  have locally : IsLocallyConstant y := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro k
    obtain ⟨c,d,h,cs,h',_,gain,e⟩ := w.local_gain k
    let t : Swell U g B := ⟨c,h,cs⟩
    have p : s.Floats (y k) t d :=
      s.shrink (fl k) e.self_of_nhds.1 e.self_of_nhds.2 h'
    filter_upwards [e] with l u
    have q : s.Floats (y l) t d := s.shrink (fl l) u.1 u.2 h'
    apply sub_eq_zero.mp
    refine weak f ne gain ⟨?_,Submodule.sub_mem _ q.1.2 p.1.2⟩
    simpa using Submodule.sub_mem _ q.2 p.2

  let x := y 0
  have fl' (k) : s.Floats x (a k) (w.b k) := by
    rw [show x = y k from locally.apply_eq_of_preconnectedSpace 0 k]
    exact fl k
  have x0 : x ∈ F.W 0 := by
    obtain ⟨k,l,h⟩ := w.separate
    have cr := cross (seam_nonneg (w.neg k).nonneg)
      (m (w.neg k).nonneg (w.neg l).nonneg (w.neg k).compact (w.neg l).compact (disj h zero_lt_one))
      (warp i j (w.b k))
    rw [add_sub_cancel_left,sub_self] at cr
    exact ⟨cr ⟨(fl' k).1.1,(fl' l).1.1⟩,(fl' k).1.2⟩
  obtain ⟨δ,p,t⟩ := w.cover
  refine ⟨δ,p,x,x0,fun c h => ?_⟩
  obtain ⟨k,l,d⟩ := t c.val c.property.1.nonneg c.property.1.mono h
  have cr := cross (seam_nonneg c.property.1.nonneg)
    (m c.property.1.nonneg (w.neg k).nonneg c.property.1.compact (w.neg k).compact (disj d p)) 0
  rw [zero_add] at cr
  exact cr ⟨Submodule.sub_mem _ x0.1 (s.z c).property,
    (s.shrink (fl' k) l le_rfl (w.neg k).nonneg).2⟩

end Mast
end Arc
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
