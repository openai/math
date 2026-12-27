module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Natural
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Square
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Strict
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Urn.Blend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Nimble

/-!
# Setting up the comparisons

The two comparisons have the same inputs for the price tests; record
the common data in `Outing`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
open P2 P4 BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

variable {α β I J K : Type} [Finite I] [LinearOrder I]
variable [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {C : Context} {P : Primary} {a b : Budget α} {a' b' : Budget β}
variable {A : α → AxBlock ℝ I} {B : α → AxBlock ℝ J} {D : α → AxBlock ℝ K}
variable {x : I} {c : α → ℝ} {e : I ↪ K} {f : J ↪ K}
variable {w v : α → Wrd I}

structure Lane (C : Context) (a : Budget α) (A : α → AxBlock ℝ I)
    (b : Budget α) (D : α → AxBlock ℝ K) where
  F : House C.R a A ⥤ House C.R b D
  O : House C.R a.loose A ⥤ House C.R b.loose D
  S : Shed C.R a A ⥤ Shed C.R b D
  T : Shed C.R a.loose A ⥤ Shed C.R b.loose D
  [addF : F.Additive]
  [addO : O.Additive]
  [addS : S.Additive]
  [addT : T.Additive]
  fo : F ⋙ ease C.R b D = ease C.R a A ⋙ O
  fs : F ⋙ step C.R b D = step C.R a A ⋙ S
  ot : O ⋙ step C.R b.loose D = step C.R a.loose A ⋙ T
  st : S ⋙ (booth C.R b D).relax = (booth C.R a A).relax ⋙ T

attribute [instance] Lane.addF Lane.addO Lane.addS Lane.addT
abbrev Lane.path (l : Lane C a A b D) : Aisle (booth C.R a A) (booth C.R b D) :=
  .strict l.O l.S l.T l.ot l.st

section
variable {P Q P' Q' : Type 1} [Category.{0} P] [Category.{0} Q]
  [Category.{0} P'] [Category.{0} Q']
  [Preadditive P] [Preadditive Q] [Preadditive P'] [Preadditive Q']
variable {T U T' U' : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  [AddCommGroup T'] [Preorder T'] [IsOrderedAddMonoid T']
  [AddCommGroup U'] [Preorder U'] [IsOrderedAddMonoid U']
variable {F : P ⥤ Q} {F' : P' ⥤ Q'} {R : P ⥤ P'} {S : Q ⥤ Q'}
  [F.Additive] [F'.Additive] [R.Additive] [S.Additive]
variable {X : Sh I T (Obj P)} {Y : Sh K U (Obj Q)}
  {X' : Sh I T' (Obj P')} {Y' : Sh K U' (Obj Q')}
variable {τ : TMap T U} {τ' : TMap T' U'} {r : TMap T T'} {s : TMap U U'}

structure Junction (f : Txn (Obj.change F) τ X Y) (f' : Txn (Obj.change F') τ' X' Y')
    (x : Txn (Obj.change R) r X X') (y : Txn (Obj.change S) s Y Y') : Prop where
  strict : F ⋙ S = R ⋙ F'
  deg d : τ' (r d) = s (τ d)
  square (d) (hc : Concentrated X d) :
    eqToHom (pivot strict _) ≫ (Obj.change F').map (x.app d).hom ≫
      (f'.app _).hom ≫ (Γ _).map (homOfLE (deg d).le) =
      (Obj.change S).map (f.app d).hom ≫ (y.app _).hom

end

abbrev overshoot (rate : a.LinLe b) (s : Cut (Ctrl a.loose.u ℝ)) :=
  s.onIndex id rate.loose.lin

structure Outing (e : I ↪ K) (u : Bill C P a A x c) (z : Bill C P b D (e x) c)
    extends Lane C a A b D where
  rate : a.LinLe b
  τ : TMap (OTb a.loose I) (OTb b.loose K)
  rays : τ.Rays (blankRays a I) (blankRays b K)
  wide {d} : u.Wide d → z.Wide (τ d)
  width d : (τ d).width (e x) = Ctrl.reindex id rate.loose.lin (d.width x)
  arch (s) : τ.Arranges [iarch x s] [iarch (e x) (overshoot rate s)]
  txn : Txn (Obj.change O) τ u.X z.X
  blank : Txn (Obj.change O) τ u.blank z.blank
  door (s) : Screen txn blank [iarch x s] [iarch (e x) (overshoot rate s)]
    (u.exit s) (z.exit (overshoot rate s))
  basis : ∃ t : TMap (OTb a I) (OTb b K), ∃ paper : Txn (Obj.change F) t u.paper z.paper,
    Junction (R := ease C.R a A) (S := ease C.R b D) paper blank u.paperTxn z.paperTxn

namespace Outing
section
variable (u : Bill C P a A x c) (z : Bill C P b D (e x) c)

lemma exit_test (rate : a.LinLe b) (s) :
    TestOps C a.loose b.loose A D e [iarch x s] [iarch (e x) (overshoot rate s)]
      (u.exitOp s) (z.exitOp (overshoot rate s)) := by
  rw [← archCuts (b := a.loose), ← archCuts (b := b.loose)]
  exact TestOps.of_works (u.exit_works s) (z.exit_works (overshoot rate s))
    (fun _ => rfl) (fun _ _ _ => rfl)

private lemma jump_test {c'} (v : Bill C P a A x c') (y : Bill C P b D (e x) c')
    (le : c ≤ c') :
    TestOps C a.loose b.loose A D e [] [] (u.jumpOp v) (z.jumpOp y) :=
  TestOps.of_works (u.jump_works v le) (z.jump_works y le)
    (fun _ => rfl) (fun _ _ _ => rfl)

end

section
omit [Finite I] [LinearOrder I] [Finite K] [LinearOrder K]
variable (u : Bill C P a A x c) (z : Bill C P b D (e x) c)

lemma reference (R : Realization) [R.World] (b : Budget α) :
    0 ≤ mass (Ctrl.const b.u R.ref) := fun _ => R.b_pos.le.trans R.width_ref.ge

lemma off (y) (h : y ∉ Set.range e) : z.margin y ≤ 0 := by
  classical
  rw [Draft.margin_apply,ite_eq_right (fun h' => h ⟨x,h'⟩)]

lemma along (rate : a.LinLe b) :
    z.margin ∘ e ≤ fun y => Ctrl.reindex id rate.loose.lin (u.margin y) := by
  classical
  intro y
  dsimp only [Function.comp_apply]
  rw [Draft.margin_apply,Draft.margin_apply,e.injective.eq_iff]
  split <;> exact le_rfl

end

end Outing
open Outing

namespace Stretch
variable (s : Stretch C A D e a b) (u : Bill C P a A x c) (z : Bill C P b D (e x) c)

abbrev loose := s.reindex id s.rate.loose

abbrev lane : Lane C a A b D where
  F := s.F
  O := s.loose.F
  addO := inferInstanceAs s.loose.F.Additive
  S := moveShed C.R id s.rate.le (fun i => (s.sub i).subset)
  T := moveShed C.R id s.rate.loose.le (fun i => (s.sub i).subset)
  fo := rfl
  fs := rfl
  ot := rfl
  st := rfl

lemma junction (hw : C.model.Valid a A w) (q : β → α)
    (m : (a.comp q).LinLe a') (n : (b.comp q).LinLe b') (le : a'.LinLe b') :
    Junction (s.txn hw) ((s.reindex q le).txn (hw.reindex q m))
      (C.model.reindex hw q m) (C.model.reindex (s.valid hw) q n) :=
  ⟨s.strict q m n le,s.τ_sq q m n le,s.square hw q m n le⟩

omit [Finite I] [LinearOrder I] [Finite K] [LinearOrder K] in
lemma arch (p : Cut (Ctrl a.loose.u ℝ)) :
    s.loose.τ.Arranges [iarch x p] [iarch (e x) (overshoot s.rate p)] :=
  Urn.arranges_beacon C.R id s.rate.loose e x p

@[instance_reducible] def outing : Outing e u z where
  toLane := s.lane
  rate := s.rate
  τ := s.loose.τ
  rays := (Twist.reindexMap_rays _ _).trans (Twist.inflateMap_rays _ _ _)
  wide h := (Twist.wideWith_inflate_iff ..).mpr
    ⟨(h.reindex id s.rate.loose.lin).mono (along u z s.rate),
      fun y h => (off z y h).trans (reference _ _)⟩
  width d := (Twist.width_inflate _ _ _ _).trans (d.width_reindex ..)
  arch := s.arch
  txn := s.loose.txn u.valid
  blank := s.loose.txn u.blankValid
  door p := s.loose.screen (s.arch p) (exit_test u z s.rate p)
  basis := ⟨s.τ,s.txn u.paperValid,
    s.junction u.paperValid id a.linLe_loose b.linLe_loose s.rate.loose⟩

lemma jump {c'} (v : Bill C P a A x c') (y : Bill C P b D (e x) c') (le : c ≤ c') :
    (s.outing u z).txn.NatRel (s.outing v y).txn (u.jump v) (z.jump y) :=
  (s.loose.screen (fun _ => Iff.rfl) (jump_test u z v y le)).nil

end Stretch

namespace Hitch
variable (s : Hitch C A B D e f) (g : Guest C a B)
variable (u : Bill C P a A x c) (z : Bill C P a D (e x) c)

abbrev shedF : Shed C.R a A ⥤ Shed C.R a D :=
  (VP.tensor (fun i => (patch C.R).cross (s.fork i))).right ((step C.R a B).obj g.Y)

omit [Finite I] [LinearOrder I] [Finite K] [LinearOrder K] in
lemma strict_step : s.F g ⋙ step C.R a D = step C.R a A ⋙ s.shedF g :=
  PlotHom.strict_tensor_right (drain C.R true)
    (fun _ _ h => vein_patch C.R h) (fun _ _ h => vein_patch C.R h) (fun _ _ h => vein_patch C.R h)
    (fun i => C.R.live.cross (s.fork i)) (fun i => (patch C.R).cross (s.fork i)) g.Y

abbrev lane : Lane C a A a D where
  F := s.F g
  O := s.F g.ease
  S := s.shedF g
  T := s.shedF g.ease
  fo := s.strict g id a.linLe_loose
  fs := s.strict_step g
  ot := s.strict_step g.ease
  st := rfl

lemma junction (hw : C.model.Valid a A w) (q : β → α) (m : (a.comp q).LinLe a') :
    Junction (s.txn g hw) ((s.pull q).txn (g.reindex q m) (hw.reindex q m))
      (C.model.reindex hw q m) (C.model.reindex (s.valid hw) q m) :=
  ⟨s.strict g q m,s.τ_sq g q m,s.square g hw q m⟩

section
omit [Finite I] [LinearOrder I] [Finite K] [LinearOrder K]

lemma wide {d : OTb a.loose I} (h : u.Wide d) : z.Wide (s.τ g.ease d) := by
  rcases isEmpty_or_nonempty α with hemi|⟨⟨i⟩⟩
  · generalize s.τ g.ease d = w
    have nw : w.Null := by
      intro j k
      have : w.seam.atPair j k = 0 := Ctrl.ext (funext fun i => isEmptyElim i)
      rw [this]; exact zero_mem _
    exact nw.wideWith_iff.mpr (fun _ i => isEmptyElim i)
  · have dj := (s.h i).disjoint (s.k i) (s.sep i)
    refine Twist.WideWith.boxplus_inflate e f dj _ (h.mono (along u z .rfl))
      (g.ease.wide.mono ?_) (fun y h _ => (off z y h).trans (reference _ _))
    exact fun y => off z (f y) (Set.disjoint_left.mp dj.symm (Set.mem_range_self y))

lemma width (d : OTb a I) : (s.τ g d).width (e x) = d.width x := by
  rcases isEmpty_or_nonempty α with hemi|⟨⟨i⟩⟩
  · exact Ctrl.ext (funext fun i => isEmptyElim i)
  · exact Twist.width_boxplus_inflate e f ((s.h i).disjoint (s.k i) (s.sep i)) x

private lemma arranged {T U V : Type}
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
    {t : TMap₂ T U V} {ps qs} (h : t.Arranges ps [] qs) (d : U) :
    (t.right d).Arranges ps qs := by
  intro y
  have k := h y
  rw [List.map_nil,List.append_nil] at k
  exact k

lemma arch (p : Cut (Ctrl a.u ℝ)) :
    (s.τ g).Arranges [iarch x p] [iarch (e x) p] := by
  exact arranged (Urn.arranges_beacon_left C.R a e f x p) g.d

end

lemma door (p : Cut (Ctrl a.loose.u ℝ)) :
    Screen (s.txn g.ease u.valid) (s.txn g.ease u.blankValid)
      [iarch x p] [iarch (e x) p] (u.exit p) (z.exit p) :=
  s.screen g.ease (Urn.arranges_beacon_left C.R a.loose e f x p) (exit_test u z .rfl p)

@[instance_reducible] def outing : Outing e u z where
  toLane := s.lane g
  rate := .rfl
  τ := s.τ g.ease
  rays := Twist.joinMap_right_rays _ _ _ _ _
  wide := s.wide g u z
  width := s.width g.ease
  arch := s.arch g.ease
  txn := s.txn g.ease u.valid
  blank := s.txn g.ease u.blankValid
  door := s.door g u z
  basis := ⟨s.τ g,s.txn g u.paperValid,s.junction g u.paperValid id a.linLe_loose⟩

lemma jump {c'} (v : Bill C P a A x c') (y : Bill C P a D (e x) c') (le : c ≤ c') :
    (s.outing g u z).txn.NatRel (s.outing g v y).txn (u.jump v) (z.jump y) :=
  (s.screen g.ease (fun _ => Iff.rfl) (jump_test u z v y le)).nil

end Hitch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
