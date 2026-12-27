module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.EvalPlus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Glow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stack.Arcs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Divider

/-!
# Exact translation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement

open _root_.CategoryTheory CategoryTheory Limits _root_.MeasureTheory MeasureTheory Filter
open Common.Hodge SharedCat QSlot P2
open scoped ENNReal NNReal Cut
variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
variable (M : Refinement R z p p) (n : ℕ)
variable {I : Type} [Finite I] [LinearOrder I] (B : AxBlock (Axis z) I)
local notation "Q[" n "," B "]" => R.apply _ (M.palettePlus n (AxBlock.s B))
set_option quotPrecheck false in
local notation "X[" n "," B "]" => ((M.fplus n).mat B)
local notation "T" => Twist I (RefinedPole p) Seam
open Sounder Grid

lemma deck : Deck X[n,B] :=
  ⟨(M.fplus n).frame _,_,((M.fplus n).isPMat _).toIsSheaf⟩

variable (i : I) (b : SimpleFunc (Phase p) (TiltInt p)) (k : Cut (Duration p))

local notation "d" => Duration.valuationCut b
local notation "m" => k + Duration.valuationCut b


omit [Finite I] [LinearOrder I] in
lemma split : Splice (durationPin i d : Cut T) (durationPin i k) (durationPin i m) :=
  (_root_.map_add _ k d).symm

omit [LinearOrder I] in
lemma reach (gs : List (Cut T)) :
    Restr X[n,B] (gs++[durationPin i m]) (gs++[durationPin i k]) :=
  Step.self.mp (((split i b k).entry gs 0).step)

lemma pulse_hop [Subsingleton I] (hn : n = 1) (hb : ∀ᵐ q, b q ≠ 0) (x : T) :
    Stack.Bounces Q[n,B] (M.pulse n B i b) (live_duration m) (M.reach n B i b k []) x :=
  fun _ => M.pulse_rebound n B b ⟨i,x⟩ hn hb k _

lemma pulse_bounce (e : Unit ↪ I) (hn : n = 1) (hb : ∀ᵐ q, b q ≠ 0)
    {v} (ne : Place.finite (ratPlace p) ≠ v)
    {ws gs} (pg : List.Forall₂ (Peg v) ws gs)
    (nd : (ws++[e ()]).Nodup) (full : ∀ j, j ∈ ws++[e ()]) (x : T) :
    Stack.Bounces Q[n,B] (M.pulse n B (e ()) b)
      ((live_duration m).res (Grid.append _ _ gs)) (M.reach n B (e ()) b k gs) x := by
  obtain ⟨bs,hbs,eq⟩ := Stack.unpeg_other e () pg nd full

  have c (a : Cut (Duration p)) :
      Twist.extCut (S := Seam) e (durationPin () a) = durationPin (e ()) a := by
    rw [durationPin_eq,Twist.extCut_unary]; rfl
  have C (a : Cut (Duration p)) :
      gs ++ [durationPin (e ()) a] = bs.map (Twist.extCut (other e)) ++
        [durationPin () a].map (Twist.extCut e) := by simp [eq,c]
  have L := (M.rectLinks n e (other e) (B.part_sub _) (B.part_sub _)
    (B.part_disjoint (disjoint_other e))).resolve (M.deck n _) (M.deck n _) (M.deck n _)
      ne (disjoint_other e) (cover_other e)
      (pinned_duration () m).held (pinned_duration () k).held hbs (C m) (C k)
      (M.reach n _ () b k []) (M.reach n B (e ()) b k gs) x
  intro N x'
  refine L.bounces ((M.phaseSetting n _).regular_exp _ _) ((M.phaseSetting n _).regular_exp _ _)
    ?_ ?_ (M.pulse_hop n _ () b k hn hb _) x'
  · exact congrArg (fun x => [x]) (c _).symm
  · intro u hu
    exact M.pulse_rel n _ _ b _ c (M.window_stack_right n _ _ _ _ _ hu ())


lemma pulse_bounce' (hn : n = 1) (hb : ∀ᵐ q, b q ≠ 0)
    {v} (ne : Place.finite (ratPlace p) ≠ v)
    {ws gs} (pg : List.Forall₂ (Peg v) ws gs)
    (nd : (ws++[i]).Nodup) (full : ∀ j, j ∈ ws++[i]) (x : T) :
    Stack.Bounces Q[n,B] (M.pulse n B i b)
      ((live_duration m).res (Grid.append _ _ gs)) (M.reach n B i b k gs) x := by
  obtain ⟨e,rfl⟩ : ∃ e : Unit ↪ I, i = e () :=
    ⟨⟨fun _ => i, Function.injective_of_subsingleton _⟩,rfl⟩
  intro N y
  exact M.pulse_bounce n B b k e hn hb ne pg nd full x y

omit [Finite I] [LinearOrder I] in
lemma readsProbe : ReadsIso Q[n,B] := by
     intro _ _ hx hy
     exact R.apply_reflects hx hy

omit [Finite I] [LinearOrder I] in
lemma readsRed (h : 1 ≤ n) : ReadsIso (Obj.change (M.redOver h B.s)) := by
     intro _ _ hx hy f hf
     exact R.baseChange_reflects (pow_dvd_pow _ h) (fun _ => M.red_mem h) hx hy f n (by simp) hf


def solution : Prop :=
  ∃ f, (split i b k).Divides [] (M.pulse n B i b) (live_duration m) f ∧ IsIso f.asNat

lemma pre (hb : ∀ᵐ q, b q ≠ 0) :
    ∃ f, (split i b k).Divides [] (M.pulse n B i b) (live_duration m) f :=
  (split i b k).divide [] _ _ (live_duration d) (M.pulse_zero n B i b hb)
    ((M.phaseSetting n B).regular_duration i k) ((M.phaseSetting n B).regular_duration i d)

lemma solve_modp (hn : n = 1) (hb : ∀ᵐ q, b q ≠ 0) :
    M.solution n B i b k := by
  obtain ⟨f,h⟩ := M.pre n B i b k hb
  refine ⟨f,h,ReadsIso.check (M.readsProbe n B) f ((M.setting n B).mat
    ((M.phaseSetting n B).regular_duration i k)) (Eventually.of_forall (fun x => ?_))⟩
  let S := M.sounder n B
  let v : Place ℚ := .infinite Classical.ofNonempty
  have ne : Place.finite (ratPlace p) ≠ v := by simp [v]
  refine h.mesh S (M.beacon n B) v (gate_duration i d) (gate_duration i k)
    (M.reach n B i b k) x (fun j hj => by simp [durationPin_eq,hj]) ?_
  intro gs ws pg nd full
  exact M.pulse_bounce' n B i b k hn hb ne pg nd full x

private lemma no {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    {C : Type*} [Category* C] [Preadditive C] [HasCokernels C]
    {X : U ⥤ C} {ps qs} {u}
    (h : (1 : TowerEnd X ps) = 0) (l : Live X ps qs)
    (f : Sat (QSlot X qs) (QSlot X qs) u) : IsIso f.asNat := by
  have a := congrArg (TowerEnd.slot _ l) h
  rw [_root_.map_one, _root_.map_zero] at a
  have e x : 𝟙 ((QSlot X qs).obj x) = 0 :=
    congrArg (fun b : End (QSlot X qs) => b.app x) a
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun x => ?_)
  exact ⟨0,(comp_zero).trans (e x).symm, (zero_comp).trans (e _).symm⟩

lemma solve (hb : ∀ᵐ q, b q ≠ 0) :
    M.solution n B i b k := by
  obtain ⟨f,h⟩ := M.pre n B i b k hb
  refine ⟨f,h,?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · have H := M.charFlick 0 B i
    exact no (qs := [] ++ [durationPin i k]) ((pow_zero _).symm.trans H) (live_duration k) f
  obtain ⟨g,hg,ig⟩ := M.solve_modp 1 B i b k rfl hb

  change 1 ≤ n at hn
  have r j u : Regular X[j,B] ([]++[durationPin i u]) :=
    (M.phaseSetting j B).regular_duration i u
  exact h.ascends (M.readsRed n B hn) ((M.fplus n).isPMat B)
    ((M.fplus 1).isPMat B).toIsSheaf.toIsWeak
    (M.redTxn hn B) hg (r n m) (r n k) (r 1 m) (r 1 k) (r 1 d)
    ((M.setting n B).mat (r n k)) ((M.setting n B).mat (r n d))
    (M.pulse_rel n B i b _ (fun _ => rfl) (M.window_red hn B i)) ig


lemma pulse_duration (hb : ∀ᵐ q, b q ≠ 0) :
    (M.pulse n B i b).Duration (durationPin i d) := by
  have h' (k) (ps) (e : ps = [] ++ [durationPin i k])
      (l : Live X[n,B] [expPin p i 1] ps) :
      ∃ f : Sat (QSlot X[n,B] ps) (QSlot X[n,B] ps) (-(durationPin i d).val),
        IsIso f.asNat ∧ (f.relax (neg_nonpos.mpr (durationPin i d).prop)).nat =
          TowerEnd.slot ps l (M.pulse n B i b) := by
    subst ps
    obtain ⟨f,h,iso⟩ := M.solve n B i b k hb
    exact ⟨f,iso,h.relax l⟩
  intro t
  have eq : ∃ k, level [(expPin p i 1 : Cut T)] t = [] ++ [durationPin i k] := by
    change ∃ k, [t • expPin p i 1] = [(durationPin i k : Cut T)]
    rw [← map_nsmul]
    exact ⟨_,rfl⟩
  exact h' _ _ eq.choose_spec _

def raw : PhaseActions p n X[n,B] where
  toPhaseEvents := M.flame n B
  act i := M.glow n B i
  act_on i _ hs _ _ h := (M.heart n B i).paste_on _ hs h
  duration := M.pulse_duration n B
  act_comm := M.glow_comm n B
  joint_act_comm a i s _ := (M.phaseSetting n B).comm_axes_single
    ((M.flame_measured n B).joint_interlock a s) i (fun _ => Iff.rfl) _
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
