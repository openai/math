module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.SatMono
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralTensor
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Here
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Objective
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.ShiftSat
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Twist

/-!
# Exposure

A shifted bundle cut out of a neutral one. Exact comparison of
potential and constrained (pressure) degree functionals.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Exposure
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Here]

abbrev tint (s : ℝ) := (W.place none).shift s

def Exposed (s : ℝ) (A : W.C.Ob) (x : W.N.Ob) (g : W.G.Arr) : Prop :=
  ∃ f, W.SatMono f ∧ f.tgt = x.widen ∧ W.η.arr f = g ∧ tint s f.src = A

def cost (s : ℝ) (x : W.N.Ob) (Z : W.G.Cut) :=
  ((W.D x.widen).restrict (· ≤ Z)).shift s

namespace Exposed

variable {s s' : ℝ} {A A' : W.C.Ob} {x y : W.N.Ob} {g g' : W.G.Arr}

theorem id (x : W.N.Ob) : Exposed 0 x.widen x (W.νη.ob x).id :=
  ⟨_, .id (W.bundle_widen x), by simp, W.η.arr_idT _, by simp [tint]⟩

theorem mul (h : Exposed s A x g) (k : Exposed s' A' y g') :
    Exposed (s+s') (A*A') (x*y) (g*g') := by
  obtain ⟨f,h₁,h₂,rfl,rfl⟩ := h
  obtain ⟨j,k₁,k₂,rfl,rfl⟩ := k
  refine ⟨_, h₁.mul k₁, by rw [Arr.tgt_mul,h₂,k₂]; rfl, ?_, ?_⟩
  · rwₒ [W.η.arr_mul]
  · rw [Arr.src_mul]
    exact ((W.place none).shift_mul_shift ..).symm

variable (h : Exposed s A x g)
include h

theorem bundle : W.Bundle A :=
  let ⟨_,m,_,_,e⟩ := h
  e ▸ ((W.place none).bundle_shift s).mpr m.src

theorem on : g :ₒ W.η.ob A ⟶ W.νη.ob x := by
  obtain ⟨f,-,t,rfl,rfl⟩ := h
  rw [tint, Coh.Place.eta_shift]
  exact W.η.arr_on ⟨rfl,t⟩

theorem mono : g.Mono := by
  obtain ⟨_,m,_,rfl,_⟩ := h
  exact m.eta

theorem enlarge {j : W.N.Arr} (hj : j :ₒ x ⟶ y) (hm : j.Mono) :
    Exposed s A y (W.νη.arr j ⊚ g) := by
  have a := W.NIncl.arr_on hj
  have m : W.SatMono (W.NIncl.arr j) := by
    refine ⟨W.NIncl.mono_arrT hm, a.tgt.symm ▸ W.bundle_widen y, ?_⟩
    rw [← W.NIncl.cut_imT, Map.tgt_arr]
    exact W.saturated_widen (by wt)
  obtain ⟨f,k,t,rfl,rfl⟩ := h
  have mid := t.trans a.src.symm
  refine ⟨_, m.comp k mid, ?_, ?_, ?_⟩
  · rw [Arr.tgt_comp]; exact a.tgt
  · exact W.η.arr_compT mid
  · rw [Arr.src_comp]

theorem map {X} (hx : W.Reg A X) : (cost s x g.im).Reg (g.map X) := by
  obtain ⟨f,m,t,rfl,rfl⟩ := h
  rw [tint, Coh.Place.reg_shift] at hx
  exact ⟨hx.map (W.bundle_widen _) ⟨rfl,t⟩, Arr.map_le_im ..⟩

theorem len_map {X} (hx : W.Reg A X) : len (g.map X) = len X :=
  h.mono.len_map (by rw [h.on.src]; exact hx.le)

theorem deg_map {X} (hx : W.Reg A X) :
    (cost s x g.im).deg (g.map X) = W.deg A X := by
  change W.deg x.widen (g.map X) + s * len (g.map X) = _
  rw [h.len_map hx]
  obtain ⟨f,m,t,rfl,rfl⟩ := h
  rw [tint, Coh.Place.reg_shift] at hx
  rw [← t, hx.deg_map_of_mono (by wt) m.mono m.saturated, tint,
    Coh.Place.deg_shift _ _ hx, W.place_weight, one_mul]

theorem comap {Y} (hy : (cost s x g.im).Reg Y) : W.Reg A (g.comap Y) := by
  obtain ⟨f,m,t,rfl,rfl⟩ := h
  have yy : W.Reg x.widen Y := hy.1
  rw [tint, Coh.Place.reg_shift]
  exact yy.comap m.src ⟨rfl,t⟩

omit h [W.Here] in
theorem map_comap {Y} (hy : (cost s x g.im).Reg Y) :
    g.map (g.comap Y) = Y := (g.map_comap Y).trans (inf_of_le_right hy.2)

theorem deg_comap {Y} (hy : (cost s x g.im).Reg Y) :
    W.deg A (g.comap Y) = (cost s x g.im).deg Y := by
  rw [← h.deg_map (h.comap hy), map_comap hy]

theorem pressure {ι : Type} [Fintype ι] (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D A).P (p.map g.comap) t = (cost s x g.im).P p t := by
  have sc (X) (hx : W.Reg A X) :
      (((W.D A).penalize (p.map g.comap)).score (-t) X) =
      ((cost s x g.im).penalize p).score (-t) (g.map X) := by
    have ls : p.loss (g.map X) = (p.map g.comap).loss X := by
      refine Finset.sum_congr rfl fun i _ => congrArg (p.w i * ·) ?_
      simpa [gap_eq] using g.gap_map (show X ≤ g.src.full by rw [h.on.src]; exact hx.le) (p.tgt i)
    unfold Deg.score
    rw [h.len_map hx, Deg.deg_penalize, Deg.deg_penalize, h.deg_map hx, ls]
    rfl
  unfold Deg.P Deg.H
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨X,hx,rfl⟩
    exact ⟨_, h.map hx, (sc X hx).symm⟩
  · rintro _ ⟨Y,hy,rfl⟩
    change (cost s x g.im).Reg Y at hy
    exact ⟨_, h.comap hy, by rw [sc _ (h.comap hy), map_comap hy]⟩

theorem slope : W.slope A = (cost s x g.im).slope := by
  have e : (W.D A).H = (cost s x g.im).H := by
    funext t
    simpa using h.pressure .empty (-t)
  unfold Coh.slope Deg.slope
  rw [e]

omit h in
theorem pre (s : ℝ) {Z} (hz : W.Reg x.widen Z) :
    Exposed s (tint s (W.pre x.widen Z)) x ((W.νη.ob x).incl Z) := by
  refine ⟨W.inc _ Z, ⟨?_,?_,?_⟩, (W.inc_on x.widen Z).tgt, hz.eta_inc, ?_⟩
  · exact W.mono_inc ..
  · rw [(W.inc_on _ _).tgt]; exact hz.bundle
  · rw [(W.inc_on _ _).tgt]; exact hz.saturated_inc
  · rw [(W.inc_on _ _).src]

end Exposed
end OAI.NumberTheory.BSD.RADCOM.C10.Exposure
