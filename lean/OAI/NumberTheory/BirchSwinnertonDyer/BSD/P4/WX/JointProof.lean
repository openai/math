module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.QuoteCalc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy.RepDay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack.KronList
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Capture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Weft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.SpectatorUnit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RankProof

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open scoped ENNReal
namespace BSD.P4
open P2 Log SharedCat



/-!
Joint Kronecker products are represented by disjoint stacks in a single
arithmetic window. Thus we read their rank from any sensor by the full-box
formula.
-/

namespace WX
variable {C : Context} (W : WX C) {J : Type} [Fintype J] [LinearOrder J]


/-- Subset of axes on minimal support. -/
abbrev axisLimb (e : J ↪ W.I) : W.Limb where
  I := J
  B i := C.model.block (e.trans (W.k i))
  allows i := C.model.allows_block fun _ => (W.allows i).mem _
  e := e
  sub i := ⟨W.spread_subset i (Set.range_comp_subset_range e (W.k i)), fun _ => rfl⟩

lemma axisLimb_apart {K : Type} [Fintype K] [LinearOrder K]
    (e : J ↪ W.I) (f : K ↪ W.I) (h : ∀ j k, e j ≠ f k) :
    (W.axisLimb e).Apart (W.axisLimb f) := by
  intro i
  apply C.model.spread_disjoint ((W.axisLimb e).allows i).range_subset
    ((W.axisLimb f).allows i).range_subset
  rw [Set.disjoint_left]
  rintro _ ⟨j,rfl⟩ ⟨k,hk⟩
  exact h j k ((W.k i).injective hk.symm)

namespace Joint

open Bead LegTwist
variable (s : Spec) (h : W.b.Light) (b : W.b.Bounded)

private abbrev q (r : W.I) : Cut W.T := W.beadCut h r s

private abbrev box (rs : List W.I) : W.Box :=
  ⟨⟨fun _ => 1, rs.map (q W s h)⟩, base W.ref⟩

private lemma mark (r : W.I) : Mark true r (q W s h r) :=
  .leg (W.beadFibre h s) rfl

private lemma forest (rs : List W.I) (hn : rs.Nodup) : W.Forest true (rs.map (q W s h)) :=
  ⟨_,0, .of_map _ id _ (by simpa) (fun _ _ => .mark (mark ..))⟩

private lemma solid (rs : List W.I) (hn : rs.Nodup) :
    (box W s b.light rs).Solid :=
  (W.loose_bounded _ b).solid (.one _ W.allows) (forest W s _ rs hn)

private lemma pruning (rs : List W.I) (hn : rs.Nodup) (hfull : ∀ r, r ∈ rs) (t : W.Probe) :
    Sense.Pruning (t.cuts W.dial (rs.map (q W s h))) ∅ (s.leg.charge ^ Fintype.card W.I) := by
  let p := (t.tw W.dial).cut ∘ q W s h
  have tag (r) : Mark true r (p r) :=
    (W.tw_forestMap t true).mark (mark ..)
  have fee (r) : Sense.Pruning.charge r (p r) = s.leg.charge := by
    rw [show p r = _ from W.tw_legCut t r (W.beadFibre h s), Sense.Pruning.charge_leg]
    change (1 • s.leg).charge = _
    rw [one_smul]
  rw [Sonde.cuts, List.map_map]
  simpa [fee] using Sense.Pruning.box rs hn (s := ∅) (by simp [hfull]) p (fun r _ => tag r)

private abbrev Sq (R : Type*) := Σ a : Log.Shape, Matrix a a R

private def proj {R : Type*} [Ring R] (X : Raw R) : Sq R := ⟨_, X.proj⟩

private def kr {R : Type*} [Ring R] (x y : Sq R) : Sq R :=
  ⟨_,mkron x.2 y.2⟩

private def many (C : Context) (s : Spec) (xs : List C.model.axes) : Sq C.R.A :=
  ⟨_, Pack.kronList (fun x => (s.on C x).S.proj) xs⟩

private def Good (rs : List W.I) : Prop :=
  ∃ (v : W.vp), Nonempty (RepBy (box W s b.light rs).sec v) ∧
    ∀ i, proj ((VP.eval i).obj v) = many C s (rs.map (fun r => W.beadX r i))

private lemma q_map (L : W.Limb) (r : L.I) :
    L.step.tm.cut (q L.wx s h r) = q W s h (L.e r) :=
  L.step.tm_beadCut ..

private lemma peel {L M : W.Limb} (a : L.Apart M) (r : L.I) (rs : List M.I) :
    Limb.PeelBox L M (box L.wx s h [r]) (box M.wx s h rs)
      (box W s h (L.e r :: rs.map M.e)) where
  apart := a
  scalar := rfl
  word := rfl
  ps := by
    apply List.Perm.of_eq
    change L.step.tm.cut (q L.wx s h r) ::
      ((rs.map (q M.wx s h)).map M.step.tm.cut) =
      q W s h (L.e r) :: ((rs.map M.e).map (q W s h))
    rw [q_map, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left (fun i _ => q_map ..)
  d := by
    change (L.joinMap M).left (base W.ref) (base W.ref) = _
    rw [Limb.joinMap_left_base]
    exact M.step.tm_base

private lemma loc (L : W.Limb) (i) (r : L.I) :
    W.beadX (L.e r) i = L.wx.beadX r i :=
  Subtype.ext ((L.sub i).eq _)

private lemma glue {L M : W.Limb} (a : L.Apart M) (r : L.I) (rs : List M.I)
    (hn : (L.e r :: rs.map M.e).Nodup)
    (g : Good M.wx s b rs) :
    Good W s b (L.e r :: rs.map M.e) := by
  obtain ⟨v,⟨t⟩,hv⟩ := g
  have hm : rs.Nodup := .of_map M.e (List.nodup_cons.mp hn).2
  have h := b.light
  let u := L.wx.beadVP h r s 1 (.clear _)
  let p : RepBy (box L.wx s h [r]).sec u :=
    L.wx.beadBoxRep h r s 1 1 (L.wx.loose_bounded _ b)
  let e := (peel W s h a r rs).iso
    (solid L.wx s b [r] (by simp)).blank
    (solid M.wx s b rs hm).blank
    (solid W s b _ hn).blank
  refine ⟨a.tensor.obj u v, ⟨(p.day t a.tensor).pre e.symm⟩, fun i => ?_⟩
  rw [List.map_cons, List.map_map, loc W L,
    show (fun x => W.beadX x i) ∘ M.e = (fun y => M.wx.beadX y i) from funext (loc W M i)]
  exact congrArg (kr (proj (s.on C (L.wx.beadX r i)).S)) (hv i)

private lemma good (rs : List W.I) (hn : rs.Nodup) :
    Good W s b rs := by
  generalize he : rs.length = n
  induction n generalizing W with
  | zero =>
      have : rs = [] := List.length_eq_zero_iff.mp he
      subst rs
      exact ⟨_, ⟨W.unitRep (.clear _)⟩, fun _ => rfl⟩
  | succ n ih =>
      cases rs with
      | nil => simp at he
      | cons r rs =>
        classical
        let e : Unit ↪ W.I := ⟨fun _ => r,fun _ _ _ => Subsingleton.elim ..⟩
        let f : {x // x ∈ rs} ↪ W.I := ⟨_,Subtype.val_injective⟩
        let L := W.axisLimb e
        let M := W.axisLimb f
        have a : L.Apart M := W.axisLimb_apart e f fun _ k h =>
          (List.nodup_cons.mp hn).1 ((show r = k.val from h) ▸ k.prop)
        have E : r :: rs = L.e () :: rs.attach.map M.e :=
          congrArg (List.cons r) (List.attach_map_subtype_val rs).symm
        rw [E] at hn ⊢
        apply glue W s b a () rs.attach hn
        exact ih M.wx b _ (.of_map M.e (List.nodup_cons.mp hn).2) (by change rs.attach.length = _; simpa using he)


private def size (C : Context) (m : Sq C.R.A) : ℝ :=
  C.R.rankA.mat m.2

include b in
private lemma full (i : W.α) (rs : List W.I) (hn : rs.Nodup) (hf : ∀ r, r ∈ rs) :
    size C (many C s (rs.map (fun r => W.beadX r i))) =
      (s.leg.charge / C.R.b) ^ Fintype.card W.I := by
  obtain ⟨v,⟨t⟩,hv⟩ := good W s b rs hn
  let z : W.Probe := Sonde.mk i ⟨2,Nat.prime_two⟩ 1
  have r := Box.rank_full (solid W s b rs hn) z (show (1 : ℕ) ≠ 0 from one_ne_zero)
    (pruning W s b.light rs hn hf z) (t.change (VP.eval i))
  rw [← hv, div_pow]
  refine r.trans ?_
  have hw : Fintype.card ((box W s b.light rs).w z.i).ι = 1 := by
    change Fintype.card Unit = 1
    simp
  rw [hw, Nat.cast_one, one_mul]

theorem result (s : Spec) (C : Context) (l : List C.model.axes) (hl : l.Nodup) :
    (C.R.W.logRankA C.R.W_dim).mat (Pack.kronList (fun x => (s.on C x).S.proj) l) =
      (s.leg.charge / C.R.b) ^ l.length := by
  let k : Fin l.length ↪ ℝ := (⟨l.get,hl.injective_get⟩ : Fin l.length ↪ C.model.axes).trans
    ⟨_,Subtype.val_injective⟩
  let V : WX C := ⟨Unit, Fin l.length, Budget.basic 0, fun _ => C.model.block k,
    fun _ => C.model.allows_block (fun j => (l.get j).prop)⟩
  have h := full V s (Budget.bounded_basic_const _) () (List.finRange l.length)
    (List.nodup_finRange _) (List.mem_finRange)
  change size C (many C s ((List.finRange l.length).map l.get)) =
    _ ^ Fintype.card (Fin l.length) at h
  rw [List.map_get_finRange, Fintype.card_fin] at h
  exact h

end Joint
end WX
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
