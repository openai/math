module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pod.Gens.Syntax
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Chart
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Chorus
public import OAI.NumberTheory.Langlands.AF.AFGraph

/-!
# Polynomial primitives

Generate the pod on a disk. Its primitives are the matrices represented by
moving horizontal graphs.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cantata

open CategoryTheory.Langlands

open FundamentalCurve Cyc
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [Evaluators T.K]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
  {A : Cloud} {G : TFun B.R.N A.N} {F : TFun A.N (FB C)}
  {d : Donor T.K} (f : Cantata d (G.seq F))

local notation "S" => T.atLevel d.joined
local notation "ev" t => AF.seq (AF.seq G.toAF F.toAF) (win t)

def Table {X Y} (x : (S).sys.pred (bip X Y)) (u : Pt d.p → Mor (G X) (G Y)) : Prop :=
  ∀ z t, (ev t).graphSb ((win t).map (F.map (u z))) = f.cut z.val t x

inductive Fret (n : ℕ) : A.N → A.N → Type
  | mk {X Y} (x : (S).sys.pred (bip X Y)) (hx : (T.atLevel (d.rung n)).mem ((S).incl x))
    (u : Pt d.p → Mor (G X) (G Y)) (hu : Table f x u) : Fret n (G X) (G Y)

structure Fingered : Prop where
  lifts (g : ℤ_[d.p]ˣ) : ∃ h ∈ d.good, d.chi h = g
  faithful : F.Faithful
  spin {X} {g} (hg : g ∈ d.good) (x : (S).sys.pred X) (z : Pt d.p) (t : ℝ) :
    f.cut (pow (d.chi g) z.val) t x =
    f.cut z.val t ((T.atLevelAct d.joined).act (1,g⁻¹) x)

namespace Fret

variable {f} {n n' : ℕ} {X Y : A.N}

def out : f.Fret n X Y → Pt d.p → Mor X Y
  | .mk _ _ u _ => u

def lift (h : n ≤ n') : f.Fret n X Y → f.Fret n' X Y
  | .mk x hx u hu => .mk x (T.atLevel_anti (d.rung_anti h) hx) u hu

def rot (k : Fingered f) (g : ℤ_[d.p]ˣ) : f.Fret n X Y → f.Fret n X Y
  | .mk x hx u hu =>
    .mk ((T.atLevelAct d.joined).act (1,(k.lifts g).choose⁻¹) x)
      (T.atLevel_stable _ _ hx)
      (fun z => u ((chart d.p).rot g z))
      (fun z t => by
        rw [hu, ← k.spin (k.lifts g).choose_spec.1, (k.lifts g).choose_spec.2])

lemma reps (k : Fingered f) {g h : ℤ_[d.p]ˣ}
    (he : trunc d.p n g = trunc d.p n h) (p : f.Fret n X Y) (z : Pt d.p) :
    p.out ((chart d.p).rot g z) = p.out ((chart d.p).rot h z) := by
  obtain ⟨x,hx,u,hu⟩ := p
  rw [out]
  apply k.faithful
  apply FB.ext
  intro t
  apply (ev t).graphSb_inj.mp
  rw [hu, hu]
  obtain ⟨g,hg,rfl⟩ := k.lifts g
  obtain ⟨h,hh,rfl⟩ := k.lifts h
  change f.cut (pow _ _) t x = f.cut (pow _ _) t x
  rw [k.spin hg, k.spin hh]
  congr 1
  apply (S).incl.injective
  rw [T.incl_atLevelAct, T.incl_atLevelAct]
  have hr : g⁻¹ * h ∈ d.rung n := by
    refine ⟨d.good.mul_mem (d.good.inv_mem hg) hh, ?_⟩
    change trunc _ _ (d.chi _) = 1
    rw [map_mul, map_inv, map_mul, map_inv, he, inv_mul_cancel]
  rw [show ((1,g⁻¹) : T.Z) = (1,g⁻¹ * h) * (1,h⁻¹) by simp,
    T.D.action.act_mul_app, T.mem_atLevel.mp hx _ hr]

end Fret

def guitar (k : Fingered f) : Pod.Gens A (chart d.p) where
  Prim := f.Fret
  eval p z := A.W.wire.map (p.out z)
  free _ _ _ := A.R.stored.move_passive ..
  lift h := Fret.lift h
  rot g := Fret.rot k g
  eval_lift _ _ _ p _ := by cases p; rfl
  eval_rot _ p _ := by cases p; rfl
  reps n g := ⟨wrap (trunc _ n g), wrap_mem _, fun p z =>
    congrArg _ (p.reps k (trunc_wrap _).symm z)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cantata
