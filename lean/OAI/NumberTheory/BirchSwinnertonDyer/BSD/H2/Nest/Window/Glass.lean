module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Nest.Window
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Atlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Pred.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Pred.Chart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Pred.Realize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Lattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic
import Mathlib.Tactic.Linarith

/-!
# Realizing the predicates in each window
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT
open P2.Count (Scale)
open _root_.CategoryTheory CategoryTheory MonoidalCategory

open SharedCat

namespace Nest.Window

open Pane

variable {σ : Scale} {W : Nest σ} (P : Window W) {X Y : Lab σ}

def pred : Pred P.Pane where
  carry x u y := Carries x.state u y.state
  carry_id {_ x y} := Carries.id_iff x.lower y.upper
  comp {_ _ _ x y z} _ _ h k := h.comp k x.lower y.lower z.upper
  zero _ _ := Carries.zero ..
  add := Carries.add
  neg := Carries.neg

theorem carry {x : P.Pane X} {y : P.Pane Y} {u : X ⟶ Y} {f}
    (hf : Lab.Rep u f) :
    P.pred.carry x u y ↔ Emit x.state f y.state :=
  Carries.iff_emit x.lower y.upper hf

theorem split (x : P.Pane X) (y : P.Pane Y) :
    P.pred.Split (X.frame Y) x y (pair x y) :=
  ⟨(P.carry .fst).mpr (x.val.self.fst _), (P.carry .snd).mpr (y.val.self.snd _),
   (P.carry .inl).mpr (x.val.self.inl _), (P.carry .inr).mpr (y.val.self.inr _)⟩

theorem sums : P.pred.Sums := fun _ _ x y => ⟨_,_,_,P.split x y⟩

theorem grade (z : P.Pane (X.prod Y)) :
    P.pred.Grade (X.frame Y) z z.proj z.ker where
  push := by
    intro _ g t
    constructor
    · exact P.pred.comp ((P.carry .fst).mpr (Bath.fst z.val))
    · obtain ⟨f,hf⟩ := Lab.exists_rep g
      rw [P.carry hf, P.carry (Lab.Rep.fst.comp hf)]
      exact (Bath.grade z.val).fst f
  pull := by
    intro _ g t
    obtain ⟨f,hf⟩ := Lab.exists_rep g
    rw [P.carry hf,P.carry (hf.comp Lab.Rep.inr)]
    exact (Bath.emit_inr z.val _ f).symm

theorem trans {u : X ⟶ Y} {f} (hf : Lab.Rep u f) (z : P.Pane (Y.prod X)) :
    P.pred.Trans z ((Y.frame X).swap.shearIso u) (z.shear hf) := by
  obtain ⟨h,k⟩ := z.emitter.carried_shearLeft hf
  exact ⟨h,k⟩

theorem sorts {u : X ⟶ Y} {f} (hf : Lab.Rep u f) (x : P.Pane X) (y : P.Pane Y) :
    P.pred.Sorts x u y ((pair y x).shear hf).ker ((pair y x).shear hf).proj :=
  Pred.sorts_of_grade (P.split y x) (P.trans hf _) (P.grade _)

theorem ranked : P.pred.Ranked weight where
  bot u y := by
    obtain ⟨f,hf⟩ := Lab.exists_rep u
    rw [P.carry hf, state, val_bot, Bath.val_anchor]
    exact y.bounds.high.emit f
  top x u := by
    obtain ⟨f,hf⟩ := Lab.exists_rep u
    rw [P.carry hf, state, state, val_top, Bath.val_zero, ← W.c_zero]
    exact x.bounds.low.emit f
  strictMono h := Pane.strict h
  len_bot _ := weight_bot
  sorts x u y := by
    obtain ⟨f,hf⟩ := Lab.exists_rep u
    refine ⟨_,_,P.sorts hf x y, ?_⟩
    have e : vol y.val + vol x.val =
        vol ((pair y x).shear hf).proj.val + vol ((pair y x).shear hf).ker.val :=
      (Bath.vol_swirl hf x.val y.val).symm.trans (Bath.vol_grade _)
    unfold weight
    linarith only [e]

theorem exists_model : Nonempty (Pred.Model.{0} P.pred weight) :=
  have : Nonempty (Lab σ) := ⟨⟨𝟙_ _⟩⟩
  P.ranked.realize P.sums

def model : Pred.Model.{0} P.pred weight := P.exists_model.some

instance : Length.Complete P.model.C :=
  P.model.complete (fun _ => continuous_weight) (fun _ => close)

def cab : Cabinet (Lab σ) where
  C := P.model.C
  inc := P.model.F

def read : P.cab.Cut X ≃o P.Pane X :=
  P.model.chart.sub.symm

def mark (x : P.cab.Cut X) : W.Bath X.label :=
  (P.read x).val

theorem mem (x : P.cab.Cut X) : P.mark x ∈ P.set X.label := (P.read x).2

theorem bounds (x : P.cab.Cut X) : W.Bounds 0 P.t (P.mark x).val :=
  (P.read x).bounds

def write {x : W.Bath X.label} (hx : x ∈ P.set X.label) : P.cab.Cut X :=
  P.read.symm ⟨x,hx⟩

@[simp] theorem mark_write {x : W.Bath X.label} (hx : x ∈ P.set X.label) :
    P.mark (P.write hx) = x := by simp [write, mark]; rfl

@[simp] theorem mark_le {x y : P.cab.Cut X} : P.mark x ≤ P.mark y ↔ y ≤ x := by
  simp [mark]

@[simp] theorem mark_inj {x y : P.cab.Cut X} : P.mark x = P.mark y ↔ x = y := by
  rw [le_antisymm_iff, mark_le, mark_le, and_comm, ← le_antisymm_iff]

@[simp] theorem mark_bot (X) : P.mark (⊥ : P.cab.Cut X) = shift P.t 0 := by simp [mark]

@[simp] theorem mark_top (X) : P.mark (⊤ : P.cab.Cut X) = 0 := by simp [mark]

@[simp] theorem mark_inf (x y : P.cab.Cut X) : P.mark (x ⊓ y) = P.mark x ⊔ P.mark y := by
  simp [mark]

@[simp] theorem mark_sup (x y : P.cab.Cut X) : P.mark (x ⊔ y) = P.mark x ⊓ P.mark y := by
  simp [mark]

theorem sub_read (x : P.cab.Cut X) : P.model.chart.sub (P.read x) = x :=
  P.read.symm_apply_apply x

theorem size_eq (x : P.cab.Cut X) :
    size x = P.t * X.label.rate - vol (P.mark x) :=
  (congrArg (fun z : P.cab.Cut X => size z) (P.sub_read x)).symm.trans (P.model.size_sub _)

theorem len_eq (X) : len (P.cab.inc.obj X) = P.t * X.label.rate := by
  simpa using P.size_eq (⊤ : P.cab.Cut X)

variable {u : X ⟶ Y} {f : Lab.Map X Y}

theorem le_pull (hf : Lab.Rep u f) (x : P.cab.Cut X) (y : P.cab.Cut Y) :
    x ≤ P.cab.pull u y ↔ Emit (P.mark x).val f (P.mark y).val := by
  refine Iff.trans ?_ (P.carry (x := P.read x) (y := P.read y) hf)
  rw [P.model.chart.carry_iff_le_pull, sub_read, sub_read]
  rfl

theorem vol_mark_dual (x : OrderDual (P.cab.Cut X)) :
    vol (P.mark x.ofDual) = size x := by
  obtain ⟨x,rfl⟩ := OrderDual.toDual.surjective x
  simp [size_toDual, len_eq, size_eq]

theorem mark_sub (x : P.Pane X) : P.mark (P.model.chart.sub x) = x.val :=
  congrArg val (P.read.apply_symm_apply x)

theorem sort (hf : Lab.Rep u f) (x : P.cab.Cut X) (y : P.cab.Cut Y) :
    P.mark (x ⊓ P.cab.pull u y) = (Bath.swirl hf (P.mark x) (P.mark y)).sndGrade ∧
    P.mark (P.cab.push u x ⊔ y) = (Bath.swirl hf (P.mark x) (P.mark y)).fstGrade := by
  have h := P.model.chart.sorts_iff.mp (P.sorts hf (P.read x) (P.read y))
  rw [sub_read, sub_read] at h
  exact ⟨(congrArg P.mark h.1.symm).trans (P.mark_sub _),
    (congrArg P.mark h.2.symm).trans (P.mark_sub _)⟩

theorem pull_test (hf : Lab.Rep u f) (p : W.pt X.label) (hp : Emits p 0)
    (y : P.cab.Cut Y) :
    Emits p (P.mark (P.cab.pull u y)).val ↔ Emit p f (P.mark y).val := by
  have h := (P.sort hf ⊤ y).1
  have hl : W.Lower p := ⟨0,by simpa [Therm.Low] using hp⟩
  rw [inf_of_le_right le_top] at h
  rw [h, Bath.swirl_test hf (P.bounds ⊤).capped (P.bounds y).capped hl, mark_top,
    Bath.val_zero, and_iff_left hp]

theorem scalar (u : X ⟶ Y) {d} (hd : 0 ≤ d) (y : P.cab.Cut Y)
    (hy : P.mark y ≤ shift d 0) :
    P.mark (P.cab.pull u y) ≤ shift d 0 := by
  obtain ⟨f,hf⟩ := Lab.exists_rep u
  rw [← Bath.high_iff] at hy ⊢
  exact (P.pull_test hf _ (W.anchor_emit_zero hd _) y).mpr (hy.emit f)


theorem dist_mark (x y : P.cab.Cut X) :
    dist (P.mark x) (P.mark y) ^ 2 ≤ (P.t + 1) * dist x y := by
  rw [LengthLattice.dist_eq x y, size_eq, size_eq,
    ← (Tight.near _ _).dist_sup_inf, ← mark_inf, ← mark_sup]
  exact Pane.dist_sq_le (P.read.monotone (inf_le_left.trans le_sup_left))

@[fun_prop] theorem continuous_mark (X) : Continuous (P.mark (X := X)) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have h : 0 < P.t + 1 := by have := P.nonneg; positivity
  exact ⟨ε^2 / (P.t+1), by positivity, fun _ he =>
    (sq_lt_sq₀ dist_nonneg hε.le).mp ((P.dist_mark ..).trans_lt ((lt_div_iff₀' h).mp he))⟩

end Nest.Window
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
