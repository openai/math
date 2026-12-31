module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.WavesLocal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeDiff

/-!
# High operators acting on profile fields

Use `Oven.fringe`: families of complex coefficients, with cost `M.cost`
per derivative. Domain (`M` a mesh) and parameters (`P` a pad) can be cut
down by a joint clopen switch (`W`), the `Lined` condition. If not needed
use `.univ`.

Then any `Cooks` operator with these coefficients acts at its advertised
gain:

* On families on the cut, `Cooks.fringe`.
* On the **whole** ambient mesh, families supported in the cut, `Cooks.hem`.
  Uses the guard construction of `Fringe.mul_cut` to get global liftability.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Set Function

variable [Zoom]

section

variable
  {I I₀ : Type} [Reps I I₀] {P : Pad I} {p q : ℝ}
  {A A₀ B B₀ : Type} [Reps A A₀] [Reps B B₀]
  [AddCommGroup A] [Module K A] [Module KC A] [IsScalarTower K KC A]
  [Prices A] [Arcs A] [Cart A]
  [Bins A] [Binned A] [Racked A]
  [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]
  [AddCommGroup B] [Module K B] [Module KC B] [IsScalarTower K KC B]
  [Prices B] [Arcs B] [Cart B]
  [Bins B] [Binned B] [Racked B]
  [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]

/-! ## Coordinates -/

section

variable {f : I → A} {g : I → Belt A → KC} {T : Set I}

theorem Fringe.bin (h : Fringe P p f) (i : Belt A) :
    Fringe P p (fun a => bin i (f a)) :=
  h.linearMap (binL i) (fun _ hx => Racked.price_iff.mp hx i)

theorem Hem.bin (h : Hem P T p f) (i : Belt A) :
    Hem P T p (fun a => bin i (f a)) :=
  h.linearMap (binL i) (fun _ hx => Racked.price_iff.mp hx i)

theorem Fringe.rebin (h : Fringe P p g) :
    Fringe P p (fun a => rebin (g a)) :=
  h.linearMap binEquiv.symm.toLinearMap (fun x hx => Racked.price_iff.mpr fun i => by
    change Price _ (Bins.bin i (Bins.rebin x))
    simpa using hx.apply i)

theorem Racked.fringe_iff :
    Fringe P p f ↔ ∀ i, Fringe P p (fun a => bin i (f a)) :=
  ⟨Fringe.bin, fun h => by
    simpa using Fringe.rebin (g := fun a i => bin i (f a)) (.pi h)⟩

theorem Racked.hem_iff :
    Hem P T p f ↔ ∀ i, Hem P T p (fun a => bin i (f a)) :=
  ⟨Hem.bin, fun h => ⟨fringe_iff.mpr (fun i => (h i).toFringe),
    fun hx hn => bin_ext fun i => by simpa using (h i).vanish hx hn⟩⟩

theorem Hem.rebin (h : Hem P T p g) :
    Hem P T p (fun a => rebin (g a)) :=
  Racked.hem_iff.mpr fun i => by simpa using h.apply i

end

variable {X X₀ : Type} [Reps X X₀] [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀]
  {M : Mesh X} {W : Set (I × X)}

variable [ArcTheory]

/-! ## The oven -/

section

variable (m : M.Cozy) (w : M.Lined P W)
include m w

/-- Oven with profile coefficient class on the cut. -/
def Oven.fringe (m : M.Cozy) (w : M.Lined P W) : Oven I X where
  Holds p c := Fringe ((P.prod M.pad).cut W) p (uncurry c)
  cost := M.cost
  mono := Fringe.mono
  const := Fringe.const
  add := Fringe.add
  mul := Fringe.mul
  diff h hv := Fringe.diff_right_cut h m w hv

@[simp] theorem Oven.fringe_cost :
    (fringe m w).cost = M.cost := rfl

theorem Oven.fringe_holds {c} :
    (fringe m w).Holds p c ↔ Fringe ((P.prod M.pad).cut W) p (uncurry c) :=
  Iff.rfl

theorem Oven.fringe_keeps {f : I → X → A} :
    (fringe m w).Keeps p f ↔ Fringe ((P.prod M.pad).cut W) p (uncurry f) :=
  Racked.fringe_iff.symm

theorem Oven.fringe_tame {i : I} {x : X}
    (hi : i ∈ P.s) (hx : x ∈ M.s) (hxw : (i,x) ∈ W) :
    (fringe m w).Tame i x := by
  intro p c h
  replace h := (fringe_holds m w).mp h
  refine ⟨M.cost, fun s a b => ?_⟩
  have hb := b.mono_right (m.disc hx)
  have r := Pad.Path.pair (.const hi) (m.path hx a hb)
  exact h.arc (r.cut fun _ ht => (w.hood hi hx (hb ht)).mpr hxw)

end

/-! ## Action on families -/

variable {m : M.Cozy} {w : M.Lined P W}
  {F : I → (X → A) → X → B} {f : I → X → A}

theorem Cooks.fringe (h : Cooks (Oven.fringe m w) p F)
    (hf : Fringe ((P.prod M.pad).cut W) q (uncurry f)) :
    Fringe ((P.prod M.pad).cut W) (p+q) (fun a => F a.1 (f a.1) a.2) :=
  (Oven.fringe_keeps m w).mp (h.eval ((Oven.fringe_keeps m w).mpr hf))

theorem Mixes.hem {F} (h : Mixes (Oven.fringe m w) p F)
    (hf : Hem (P.prod M.pad) W q (uncurry f)) :
    Hem (P.prod M.pad) W (p+q) (fun a => F a.1 (f a.1) a.2) := by
  induction h with
  | input i => rw [zero_add]; exact hf.bin i
  | zero => exact .zero
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul hc _ ih =>
    rw [add_assoc]
    exact ((Oven.fringe_holds m w).mp hc).mul_cut ih w.still
  | diff _ hv ih =>
    rw [Oven.fringe_cost, sub_add_eq_add_sub]
    exact ih.diff_right m w hv
  | mono _ hq ih => exact ih.mono (by gcongr)

theorem Cooks.hem (h : Cooks (Oven.fringe m w) p F)
    (hf : Hem (P.prod M.pad) W q (uncurry f)) :
    Hem (P.prod M.pad) W (p+q) (fun a => F a.1 (f a.1) a.2) :=
  Racked.hem_iff.mpr fun i => (h i).hem hf

namespace Cooks

variable {g : I → X → A} {r : ℝ} {i : I} {x : X}

include B₀

theorem add_hem (h : Cooks (Oven.fringe m w) p F)
    (hf : Hem (P.prod M.pad) W q (uncurry f))
    (hg : Hem (P.prod M.pad) W r (uncurry g))
    (hi : i ∈ P.s) (hx : x ∈ M.s) :
    F i (fun y => f i y + g i y) x = F i (f i) x + F i (g i) x := by
  by_cases hw : (i,x) ∈ W
  · exact h.map_add (Oven.fringe_tame _ _ hi hx hw)
      ((hf.toFringe.fixLeft hi).holAt m hx) ((hg.toFringe.fixLeft hi).holAt m hx)
  have hx' : (i,x) ∈ (P.prod M.pad).s := ⟨hi,hx⟩
  rw [show F i (f i) x = 0 from (h.hem hf).vanish hx' hw,
      show F i (g i) x = 0 from (h.hem hg).vanish hx' hw, add_zero]
  have hs := (hf.mono (min_le_left q r)).add (hg.mono (min_le_right q r))
  exact (h.hem (f := fun i y => f i y + g i y) hs).vanish hx' hw

theorem sub_hem (h : Cooks (Oven.fringe m w) p F)
    (hf : Hem (P.prod M.pad) W q (uncurry f))
    (hg : Hem (P.prod M.pad) W r (uncurry g))
    (hi : i ∈ P.s) (hx : x ∈ M.s) :
    F i (fun y => f i y - g i y) x = F i (f i) x - F i (g i) x := by
  have hs := (hf.mono (min_le_left q r)).sub (hg.mono (min_le_right q r))
  rw [eq_sub_iff_add_eq, ← add_hem (f := fun i y => f i y - g i y) h hs hg hi hx]
  simp

end Cooks

end

/-! ## Reindexing -/

variable {I J X A B : Type} [Bins A] [Bins B] {p : ℝ} {F : I → (X → A) → X → B}

section

variable [Add X] [SMul K X] [Prices X] {o : Oven I X} {o' : Oven J X}

theorem Mixes.pull {F : I → (X → A) → X → KC}
    (h : Mixes o p F) (e : J → I) (k : o'.cost ≤ o.cost)
    (r : ∀ ⦃q c⦄, o.Holds q c → o'.Holds q (fun j => c (e j))) :
    Mixes o' p (fun j => F (e j)) := by
  induction h with
  | input => exact .input _
  | zero => exact .zero
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul hc _ ih => exact .mul (r hc) ih
  | diff _ hv ih => exact (ih.diff hv).mono (by gcongr)
  | mono _ hq ih => exact ih.mono hq

theorem Cooks.pull (h : Cooks o p F) (e : J → I) (k : o'.cost ≤ o.cost)
    (r : ∀ ⦃q c⦄, o.Holds q c → o'.Holds q (fun j => c (e j))) :
    Cooks o' p (fun j => F (e j)) :=
  fun i => (h i).pull e k r

end

variable {I₀ J₀ X₀ : Type} [Reps I I₀] [Reps J J₀]
  [Reps X X₀] [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀] [ArcTheory]
  {M : Mesh X} {P : Pad I} {Q : Pad J} {W : Set (I × X)} {V : Set (J × X)}
  {m : M.Cozy} {w : M.Lined P W}

theorem Cooks.pull_fringe (h : Cooks (Oven.fringe m w) p F)
    (v : M.Lined Q V) {e : J → I} (k : Q.Map P e)
    (r : ∀ a ∈ (Q.prod M.pad).s, a ∈ V → (e a.1,a.2) ∈ W) :
    Cooks (Oven.fringe m v) p (fun j => F (e j)) := by
  refine h.pull e (by simp) ?_
  intro q c hc
  have k' : (Q.prod M.pad).Map (P.prod M.pad) (fun a => (e a.1, a.2)) :=
    .pair (k.comp .left) .right
  rw [Oven.fringe_holds] at hc ⊢
  exact hc.comp ((k'.mono_left Pad.cut_le).cut fun a ha => r _ ha.1 ha.2)

theorem Cooks.restrict_fringe (h : Cooks (Oven.fringe m w) p F)
    {P' : Pad I} (k : P' ≤ P) :
    Cooks (Oven.fringe m (w.mono le_rfl k)) p F :=
  h.pull_fringe _ (.of_le k) (fun _ _ hx => hx)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
