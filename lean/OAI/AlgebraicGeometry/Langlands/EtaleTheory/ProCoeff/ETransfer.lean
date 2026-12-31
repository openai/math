module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adic.GoodPush
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ProSlot
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SheafSplit

/-! # Rational global comparison -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

namespace ProCoeff

open CategoryTheory Function

variable {S : Site} {X Y U : Spc} {ℓ : ℕ} {A B : ProCoeff ℓ X}

namespace Hom

variable (a : A.Hom B)

lemma step_loop (i n) :
    ((a.fiber.step n).H (i+1)).comp ((a.app (n+1)).loop i) =
      ((a.app n).loop i).comp ((B.step n).H i) := by
  ext V u x
  exact ((a.app (n+1)).app u).map_loop _ _ _
    (fun j y => congrArg (fun f => (f.app u).f j y) (a.comm n).symm) i x

def loopTotal (i) : (B.total i).Hom (a.fiber.total (i+1)) where
  app n := ((a.app n).loop i).atX
  comm n x := congrArg (fun f => f.atX x) (a.step_loop i n)

lemma exact_outTotal (i) : Tower.Exact (a.outFiber.total i) (a.total i) :=
  fun n => (a.app n).atX.exact_out i

lemma exact_loopTotal (i) : Tower.Exact (a.total i) (a.loopTotal i) :=
  fun n => (a.app n).atX.exact_loop i

variable (S)

def loopCoh (i) : (B.coh S i).Hom (a.fiber.coh S (i+1)) where
  app n := ((a.app n).loop i).sh S
  comm n := (Psh.Hom.comp_sh ..).symm.trans
    ((congrArg (·.sh S) (a.step_loop i n)).trans (Psh.Hom.comp_sh ..))

lemma outCoh_injective : (a.outFiber.coh S 0).Injective :=
  fun n p => ((a.app n).outFiber.H 0).stalk_injective S p.x
    (fun M => ((a.app n).app M.u).out_injective)

lemma exact_outCoh (i) : Adic.Exact (a.outFiber.coh S i) (a.coh S i) :=
  fun n p => Psh.stalk_exact S ((a.app n).outFiber.H i) ((a.app n).H i) p.x
    (fun M => ((a.app n).app M.u).exact_out i)

lemma exact_loopCoh (i) : Adic.Exact (a.coh S i) (a.loopCoh S i) :=
  fun n p => Psh.stalk_exact S ((a.app n).H i) ((a.app n).loop i) p.x
    (fun M => ((a.app n).app M.u).exact_loop i)

lemma exact_fiberCoh (i) : Adic.Exact (a.loopCoh S i) (a.outFiber.coh S (i+1)) :=
  fun n p => Psh.stalk_exact S ((a.app n).loop i) ((a.app n).outFiber.H (i+1)) p.x
    (fun M => ((a.app n).app M.u).exact_fiber i)

end Hom

variable [Fact ℓ.Prime]

structure Good (A : ProCoeff ℓ X) (S : Site) : Prop where
  descent : A.Descent S
  coh (i) : (A.coh S i).Good

def Null (A : ProCoeff ℓ X) (S : Site) : Prop :=
  ∀ i, (A.coh S i).QZero

lemma Hom.fiber_good (a : A.Hom B) (h : A.Good S) (k : B.Good S) :
    a.fiber.Good S := by
  refine ⟨descent_fiber a h.descent k.descent,fun i => ?_⟩
  cases i with
  | zero =>
    exact Adic.five_good
      ((Adic.bijective_id (A.coh S 0)).surjective.exact_zero)
      ((a.outCoh_injective S).exact_zero)
      (a.exact_outCoh S 0)
      (h.coh _) (h.coh _) (h.coh _) (k.coh _)
  | succ i =>
    exact Adic.five_good (a.exact_loopCoh S i) (a.exact_fiberCoh S i)
      (a.exact_outCoh S _) (h.coh _) (k.coh _) (h.coh _) (k.coh _)

lemma Hom.fiber_null (a : A.Hom B) (h : A.Good S) (k : B.Good S)
    (e : ∀ i, (a.coh S i).QIso) : a.fiber.Null S := by
  intro i p
  refine ⟨fun x y => sub_eq_zero.mp ?_⟩
  generalize x - y = z
  have out : ((a.outFiber.coh S i).pt p).Q z = 0 := by
    apply (e i p).1
    rw [map_zero]
    exact ((a.exact_outCoh S i).Q ((a.fiber_good h k).coh i) p _).mpr ⟨z,rfl⟩
  cases i with
  | zero =>
    exact ((a.outCoh_injective S).Q p) (out.trans (map_zero _).symm)
  | succ i =>
    obtain ⟨b,rfl⟩ := ((a.exact_fiberCoh S i).Q (k.coh _) p z).mp out
    exact ((a.exact_loopCoh S i).Q (h.coh _) p b).mpr ((e i p).2 b)

variable {u : X ⟶ Y}

lemma Good.push (h : A.Good S) (t : Adic.GoodPush ℓ S u) : (A.push u).Good S := by
  obtain ⟨l⟩ := h.descent.ladder u
  exact ⟨h.descent.push u,l.five_total Adic.five_good (fun i j => t.good (h.coh i) j)⟩

lemma Null.push (z : A.Null S) (t : Adic.GoodPush ℓ S u) (h : A.Good S) :
    (A.push u).Null S := by
  obtain ⟨l⟩ := h.descent.ladder u
  exact fun i => l.zero (fun i j => t.good (h.coh i) j) i
    (fun i j _ => t.zero (h.coh i) (z i) j)

def toCoh (A : ProCoeff ℓ X) (p : S.Pt X) (i) :
    (A.total i).Hom ((A.coh S i).pt p) where
  app n := ((A.obj n).H i).η S p.x
  comm n x :=
    congrArg (fun y => y.1 p) (((A.step n).H i).globalize S x)

omit [Fact ℓ.Prime] in
lemma total_split (A : ProCoeff ℓ X) (u : X ⟶ Y) (p : S.Pt Y) (hp : p.Split) (i) :
    ∃ e : (A.total i).Hom (((A.push u).coh S i).pt p), e.Bijective :=
  ⟨((A.push u).toCoh p i).comp (A.toPush u i), fun n =>
    (((A.push u).obj n).H i).split_η p hp |>.comp (A.toPush_bijective u i n)⟩

variable (t : Adic.GoodPush ℓ S u) (p : S.Pt Y) (hp : p.Split)
include t hp

lemma Good.finite (h : A.Good S) (i) : (A.total i).FiniteLevels := by
  obtain ⟨e,he⟩ := A.total_split u p hp i
  intro n
  have := ((h.push t).coh i).finite p n
  exact Finite.of_injective _ (he n).1

lemma Null.total (z : A.Null S) (h : A.Good S) (i) : Subsingleton (A.total i).Q := by
  obtain ⟨e,he⟩ := A.total_split u p hp i
  exact ⟨fun _ _ => he.Q.1 ((z.push t h i p).allEq _ _)⟩

lemma Hom.transfer (a : A.Hom B) (h : A.Good S) (k : B.Good S)
    (e : ∀ i, (a.coh S i).QIso) (i) :
    Bijective (a.total i).Q := by
  have g := a.fiber_good h k
  have z := (a.fiber_null h k e).total t p hp g
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨w,rfl⟩ := ((a.exact_outTotal i).Q (g.finite t p hp i) x).mp hx
    rw [(z i).allEq w 0,map_zero]
  · exact fun y => ((a.exact_loopTotal i).Q (h.finite t p hp i) y).mp
      ((z (i+1)).allEq _ _)

end ProCoeff

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
