module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Yard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selvage.Shears
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.IsGuard.Incidence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Post
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Expected.Sum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingCover
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Rules
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Stage.Step
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selvage.DecayLemmas
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selvage.Fade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Slot.SlotRegular
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts


namespace BSD.P3.Selvage
open SharedCat P2

variable {C : Type*} [Category* C] [Abelian C]

section
open _root_.CochainComplex CochainComplex mappingCone
variable (X Y : CochainComplex C ℤ)

def sndZero : mappingCone (0 : X ⟶ Y) ⟶ Y where
  f := sndX _
  comm' := by
    rintro n _ rfl
    simp [d_sndX]

def fstZero : mappingCone (0 : X ⟶ Y) ⟶ X⟦(1 : ℤ)⟧ where
  f := fstX _
  comm' := by
    rintro n _ rfl
    simp [d_fstX]

def inlZero : X⟦(1 : ℤ)⟧ ⟶ mappingCone (0 : X ⟶ Y) where
  f := inlX _
  comm' := by
    rintro n _ rfl
    simp [inlX_d]

def coneZero :
    mappingCone (0 : X ⟶ Y) ≅ X⟦(1 : ℤ)⟧ ⊞ Y where
  hom := biprod.lift (fstZero X Y) (sndZero X Y)
  inv := biprod.desc (inlZero X Y) (inr _)
  hom_inv_id := by
    rw [biprod.lift_desc]
    ext n
    exact fstX_inlX_add _ _
  inv_hom_id := by
    apply biprod.hom_ext'
    all_goals apply biprod.hom_ext
    all_goals simp
    all_goals ext
    · exact inlX_fstX _ _
    · exact inlX_sndX _ _
    · exact inr_f_fstX _ _
    · exact inr_f_sndX _ _

end

open _root_.HomologicalComplex HomologicalComplex

lemma for_summand {X Y : CochainComplex C ℤ} (r : Retract X Y)
    {n} (h : Y.ExactAt n) : X.ExactAt n := by
  rw [exactAt_iff_isZero_homology] at h ⊢
  exact IsZero.of_mono (r.map (homologyFunctor C _ n)).i h

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {R S : ChDiagram T C} {ps : List (Cut T)} {g : Cut T}

/-- Imposing a chainwise-zero cut and using the range on the result. -/
theorem read_range (e : DQRel (KSlot R ps) S) (k : QSlot.Killed S g) (u : ℤ)
    (lo : ∀ d, ((KSlot R (g :: ps)).obj d).IsGE (-1))
    (hi : ∀ d, ((KSlot R (g :: ps)).obj d).IsLE u)
    (d : T) :
    ((KSlot R ps).obj d).IsGE 0 ∧ ((KSlot R ps).obj d).IsLE u := by
  have t (x : T) :
      QRel ((KSlot R (g :: ps)).obj x) ((S.obj (x - g.val))⟦(1 : ℤ)⟧ ⊞ S.obj x) := by
    apply (DQRel.app ((DQRel.iso (KSlot.append R [g] ps)).trans (KSlot.dqrel e [g])) x).trans
    apply (QRel.iso (Slot.oneAt g S x)).trans
    rw [show S.map (Slot.up g x) = 0 from k x]
    exact .iso (coneZero _ _)
  rw [(e.app d).isGE, (e.app d).isLE]
  constructor
  · rw [CochainComplex.isGE_iff]
    intro n hn
    have h := (CochainComplex.isGE_iff _ _).mp
      (((t _).isGE _).mp (lo (d + g.val))) (n - 1) (by lia)
    rw [add_sub_cancel_right] at h
    rw [exactAt_iff_isZero_homology]
    apply (((homologyFunctor C _ (0 : ℤ)).shiftIso 1 (n - 1) n (by lia)).app (S.obj d)).isZero_iff.mp
    change IsZero (((S.obj d)⟦(1 : ℤ)⟧).homology (n - 1))
    rw [← exactAt_iff_isZero_homology]
    exact for_summand ⟨biprod.inl, biprod.fst, by simp⟩ h
  · rw [CochainComplex.isLE_iff]
    intro n hn
    exact for_summand ⟨biprod.inr, biprod.snd, by simp⟩ ((CochainComplex.isLE_iff _ _).mp
      (((t _).isLE _).mp (hi d)) n hn)

end BSD.P3.Selvage

namespace BSD.P3.Track.Stage
open P2 SharedCat
open scoped RootOrder

variable {I : Type} [Fintype I] [LinearOrder I]
variable {C A : Type*} [Category* C] [Preadditive C]
variable [Category* A] [Abelian A] [LengthInf A]

variable {p : Nat.Primes} {b : ℝ}
variable {X : Sh (Option I) (Root I) (Obj C)}
variable {r : Pole} {c : ℝ} {P : Obj C ⥤ A}
variable [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
variable {a : RayData (Option I) ℝ (Root I)}
variable (h : Stage b X r c P a)

variable {i j : I} {s t : Cut Seam}

section Edges


variable (p)
include h

/-- The possible pure constituents of a stamp when we take compact tabs. -/
inductive Petal (i : I) : Cut (Root I) → Prop where
  | pin (q : Cut Pole) : Petal i (unaryCut (some i) q)
  | tab {s : Cut Seam} (hs : edge s.val) : Petal i (seamCut (some i) none s)

open Twist

omit h [Fintype I] [LinearOrder I] in
lemma Petal.arr {x : Cut (Root I)} (hx : Petal i x)
    {d : Option I → ℕ} (hd : d none < d (some i)) :
    ArrowOK MarkPred (EdgePred (fun s => edge s.val)) d (some i) x := by
  cases hx with
  | pin => exact .mark ⟨_, rfl⟩
  | tab hs => exact .edge none hd ⟨_, hs, rfl⟩

variable {x y : Cut (Root I)}

theorem petal_pair (ij : i ≠ j) (hx : Petal i x) (hy : Petal j y) :
    Expected (RΓ X) [x, y, seat p b] := by
  apply h.priced.frame.forest .edgeFrame
  refine ⟨[some i, some j, none], (Option.elim · 0 (fun _ => 1)), ?_⟩
  rw [seat_wet]
  exact .cons (hx.arr (by simp)) (by simp [ij])
    (.cons (hy.arr (by simp)) (by simp)
      (.cons (.mark ⟨_, rfl⟩) (by simp) .nil))

theorem compact_petal (ij : i ≠ j) (hs : edge s.val) (hy : Petal i y) :
    Expected (RΓ X) [seamCut (some i) (some j) s, y, seat p b] := by
  rw [← seamCut_rev]
  apply h.priced.frame.forest .edgeFrame
  refine ⟨[some j, some i, none], (Option.elim · 0 (fun k => if k = i then 1 else 2)), ?_⟩
  rw [seat_wet]
  exact .cons (.edge (some i) (by simp [ij.symm])
    ⟨_, ForestSite.rev_edge Pole ℝ hs, rfl⟩) (by simp [ij.symm])
    (.cons (hy.arr (by simp)) (by simp)
      (.cons (.mark ⟨_, rfl⟩) (by simp) .nil))

theorem compact_cone {g : Cut (Root I)} (hr : FrameRule x y g)
    (exp : Expected (RΓ X) [y, g, seat p b]) :
    Expected (RΓ X) [x, y, seat p b] := by
  obtain ⟨_, e, k⟩ := Slot.killed_model g [x, y] [x, y, seat p b] X
    (h.priced.frame.regular_pair h.sh hr) (h.priced.frame.killed_pair h.sh hr)
    (List.sublist_append_left _ [seat p b]).subperm
  let q := DQRel.iso ((KSlot.perm (RΓ X)
    (List.Perm.trans (.swap ..) (.cons _ (.swap ..)))) ≪≫ KSlot.append _ [x] [y, g, seat p b])
  let n := Nat.card (Option I) - (3 : ℤ)
  have lo (d) : ((KSlot (RΓ X) [g, x, y, seat p b]).obj d).IsGE (-1) :=
    ((q.app d).isGE _).mpr (KSlot.lowerCorners (b := 0) (fun _ _ => exp.ge _))
  have hi (d) : ((KSlot (RΓ X) [g, x, y, seat p b]).obj d).IsLE n :=
    ((q.app d).isLE _).mpr (KSlot.upperCorners (fun _ _ => exp.le _))
  have := Selvage.read_range e k n lo hi
  exact ⟨fun d => (this d).1, fun d => (this d).2⟩

theorem compact_edges (ij : i ≠ j) (hs : edge s.val) (ht : edge t.val)
    (ha : apart s.val t.val) :
    Expected (RΓ X) [seamCut (some i) (some j) s, seamCut (some i) (some j) t, seat p b] := by
  obtain ⟨g, hg⟩ := ForestSite.costs (P := Pole) ℝ hs ht ha
  apply h.compact_cone p (.costEdges (by simp [ij]) hs ht ha hg)
  rw [← seamCut_rev]
  exact h.compact_petal p ij.symm (ForestSite.rev_edge Pole ℝ ht) (.pin _)

variable {u v : Stamp}

omit h in
lemma expected_stamp {ps : List (Cut (Root I))} (hu : edge u.2.val)
    (e : ∀ {x}, Petal i x → Expected (RΓ X) (x :: ps)) :
    Expected (RΓ X) (stamp i u :: ps) := by
  rw [← pin_tab u, map_add, stamp_pin, stamp_tab]
  exact (e (.pin _)).plus (e (.tab hu))

theorem stamps (ij : i ≠ j) (hu : edge u.2.val) (hv : edge v.2.val) :
    Expected (RΓ X) [stamp i u, stamp j v, seat p b] := by
  refine expected_stamp hu fun hx => Expected.perm (expected_stamp hv ?_) (.swap ..)
  exact fun hy => h.petal_pair p ij.symm hy hx

theorem compact_stamp (ij : i ≠ j) (hs : edge s.val) (hu : edge u.2.val) :
    Expected (RΓ X) [seamCut (some i) (some j) s, stamp i u, seat p b] := by
  refine Expected.perm (expected_stamp hu ?_) (.swap ..)
  exact fun hy => (h.compact_petal p ij hs hy).perm (.swap ..)

end Edges

local notation "V" => yard b p X P

section Measure

/-!
Degree bounds and guard tests on measured seat slot from tests
on the longer original slot (with seat cut appended).
-/

variable {ps qs : List (Cut (Root I))}

/-- Slot range expected upon pinning: use the number of free axes. -/
def Tame (Z : Sh (Option I) (Root I) A) (ps : List (Cut (Root I))) : Prop :=
  ∀ (d : Root I) (n : ℤ), n < 0 ∨ Nat.card I - (ps.length : ℤ) < n →
    ((KSlot (RΓ Z) ps).obj d).ExactAt n

omit [LengthInf A] in
theorem Tame.perm {Z : Sh (Option I) (Root I) A} (hz : Tame Z ps) (e : ps.Perm qs) :
    Tame Z qs := fun d n hn =>
  (((DQRel.iso (KSlot.perm _ e)).app d).exactAt n).mp (hz d n (e.length_eq.symm ▸ hn))

include h

theorem tame (ht : Expected (RΓ X) (ps ++ [seat p b])) : Tame V ps := by
  have s := Sends.push P (QSlot X [seat p b])
  intro d n hn
  have e := ((h.regular p).slot_rel_append ps).app d
  rcases hn with hn | hn
  · exact (CochainComplex.isGE_iff _ _).mp (s.ge ((e.isGE _).mp (ht.ge d))) n hn
  · apply (CochainComplex.isLE_iff _ _).mp (s.le ((e.isLE _).mp (ht.le d))) n
    simpa using hn

theorem rule_guard {x y g : Cut (Root I)} (test : Rule x y g) :
    IsGuard (RΓ V) [x, y] g := by
  apply IsGuard.push
  refine IsGuard.of_slot_rel ?_ ((h.regular p).slot_rel_append [x, y])
  cases test with
  | aug k u v => exact (h.priced.frame.guardSlot k [seat p b]).grow_pair u v

theorem acyclic_seat (ha : SlotAcyclic (RΓ X) (ps ++ [seat p b])) : SlotAcyclic (RΓ V) ps :=
  SlotAcyclic.push P fun d => (((h.regular p).slot_rel_append ps).app d).acyclic.mp (ha d)

end Measure

section Prune

/-!
Contacts on noncompact cuts, by smooth truncation in the
measured sheaf.
-/

variable {ps : List (Cut (Root I))}

open Selvage

lemma apart_core (ha : Separated s.val t.val) (u v) :
    apart (core s u).val (core t v).val := by
  obtain ⟨_, _, _, _, hs, ht, ha⟩ := ha
  intro z
  exact (ha z).imp
    (fun e => le_antisymm ((((core_le s u) z).trans (hs z)).trans e.le) ((core s u).2 z))
    (fun e => le_antisymm ((((core_le t v) z).trans (ht z)).trans e.le) ((core t v).2 z))

include h

theorem prune (hc : ∀ u, Tame V (seamCut (some i) (some j) (core s u) :: ps)) :
    Tame V (seamCut (some i) (some j) s :: ps) := fun d n hn =>
  ((h.fund p).decay_seam (.inl (by simp)) s).seam_exact fun u => hc u d n hn

theorem tame_stamp {v : Stamp} (ij : i ≠ j) (s) (hv : edge v.2.val) :
    Tame V [seamCut (some i) (some j) s, stamp i v] :=
  h.prune fun u => h.tame (h.compact_stamp p ij (core_compact s u) hv)

theorem tame_pair (ij : i ≠ j) (ha : Separated s.val t.val) :
    Tame V [seamCut (some i) (some j) s, seamCut (some i) (some j) t] := by
  refine h.prune fun u => Tame.perm (h.prune fun v => ?_) (.swap ..)
  exact h.tame (h.compact_edges p ij (core_compact t v) (core_compact s u)
    (Apart.symm (apart_core ha u v)))

end Prune

section Chinese

/-!
Disjoint tracked pins on one phase piece in the measured slot.
-/

variable {ps : List (Cut (Root I))}

variable {E Z : Sh (Option I) (Root I) A}

omit [LengthInf A] in
theorem detects_piece (hr : Retract E Z) :
    SlotDetects (fun _ : Unit => RΓ Z) (RΓ E) :=
  fun ps n _ _ f hk => Selvage.slot_retract hr ps n f (hk ())

include h
variable {n : ℕ} {B : PhaseBlock p n}
variable (hr : Retract E (yard b p X P)) (hw : ∀ ps, IsGuard (RΓ E) ps (wedge b B))
include hr

theorem piece_acyclic (hz : SlotAcyclic (RΓ X) (ps ++ [seat p b])) :
    SlotAcyclic (RΓ E) ps :=
  (detects_piece hr).slotAcyclic (fun _ => h.acyclic_seat hz)

theorem piece_apart (k : Option I) {q u : Cut Pole} (ha : apart q.val u.val) :
    SlotAcyclic (RΓ E) [unaryCut k q, unaryCut k u] :=
  h.piece_acyclic hr ((h.cr k ha).subperm (List.sublist_append_left ..).subperm)

theorem piece_rule {x y g : Cut (Root I)} (test : Rule x y g) :
    IsGuard (RΓ E) [x, y] g :=
  (detects_piece hr).guard fun _ => h.rule_guard test

include hw

/-- Chinese remainder on one piece for the tracking lifts of two disjoint pins. -/
theorem piece_sep {x y : Stamp} (sep : Sep b B i x y) :
    SlotAcyclic (RΓ E) [stamp i x, stamp i y] := by
  rw [← pin_tab x, ← pin_tab y, map_add, map_add]
  apply SlotAcyclic.add
  · refine SlotAcyclic.perm (SlotAcyclic.add ?_ ?_) (.swap ..)
    · rw [stamp_pin, stamp_pin]
      exact h.piece_apart hr (some i) (Apart.symm sep.ap)
    · exact h.piece_acyclic hr (h.away_edge i sep.yc sep.xaw)
  · refine SlotAcyclic.perm (SlotAcyclic.add ?_ ?_) (.swap ..)
    · exact (h.piece_acyclic hr (ps := [_, _]) (h.away_edge i sep.xc sep.yaw)).perm (.swap ..)
    · refine SlotAcyclic.perm ?_ (.swap ..)
      obtain ⟨q, hq, inc⟩ := sep.edge
      apply (h.piece_rule hr inc).acyclic
      apply (hw _).acyclic
      exact (h.piece_apart hr none (Apart.symm hq)).subperm (List.sublist_append_left _ [_, _]).subperm

end Chinese

section Final

/-!
The frame of the recovered sheaf: checking the rules via lifts.
-/

variable {E : ∀ {n}, PhaseBlock p n → Sh (Option I) (Root I) A}
variable {Y : Sh I (Fine p I) A}
variable (hr : ∀ {n} (B : PhaseBlock p n), Nonempty (Retract (E B) (yard b p X P)))
variable (hw : ∀ {n} (B : PhaseBlock p n) ps, IsGuard (RΓ (E B)) ps (wedge b B))
variable (hl : Selvage.Liftable b E Y)
variable {x y g : Cut (Fine p I)}

open Filter

include h hr hl

lemma trial_guard (test : CanRule b x y g) : IsGuard (RΓ Y) [x, y] g := by
  obtain ⟨_, _, _, hx, hy, hg, t⟩ := test
  apply hl.guard (.cons hx (.cons hy .nil)) hg
  filter_upwards [t] with k tk B
  obtain ⟨_, le, inc⟩ := tk B
  obtain ⟨rB⟩ := hr B
  exact (h.piece_rule rB inc).mono le

include hw in
lemma trial_cr : Chinese (RΓ Y) := by
  intro i u v ha d n
  obtain ⟨_, _, hx, hy, t⟩ := lift_pair h.pos.le i u v ha
  apply hl.exact_at (.cons hx (.cons hy .nil))
  filter_upwards [t] with k tk B D
  obtain ⟨rB⟩ := hr B
  exact h.piece_sep rB (hw B) (tk B) D n

omit h [LengthInf A] [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P] in
lemma trial_tame {ps ps'} (l : List.Forall₂ (Lifts b) ps ps')
    (ht : ∀ᶠ k in mesh, ∀ B, Tame V (ps'.map (· k B))) :
    Expected (RΓ Y) ps := by
  have ok {n : ℤ} (d) (hn : n < 0 ∨ Nat.card I - (ps.length : ℤ) < n) :
      ((KSlot (RΓ Y) ps).obj d).ExactAt n := by
    apply hl.exact_at l
    filter_upwards [ht] with k hk B D
    obtain ⟨rB⟩ := hr B
    exact (detects_piece rB).exactAt (fun _ => hk B D n (by rwa [List.length_map, ← l.length_eq]))
  exact ⟨fun d => (CochainComplex.isGE_iff ..).mpr fun _ hn => ok d (.inl hn),
    fun d => (CochainComplex.isLE_iff ..).mpr fun _ hn => ok d (.inr hn)⟩

omit h hr hl [LinearOrder I] in
lemma unary_edge (b) (i : I) (u : Cut (RefinedPole p)) :
    ∃ x : Run p Stamp, Lifts b (unaryCut i u) (fun k B => stamp i (x k B)) ∧
      ∀ᶠ k in mesh, ∀ B, edge (x k B).2.val := by
  obtain ⟨x, hx⟩ := exists_follows b ((RefinedPole.nonneg_iff _).mp u.property).2
  refine ⟨_, lift_unary i u hx, ?_⟩
  filter_upwards [hx.good] with k hk B
  change edge (0 + (x k B).2).val
  rw [zero_add]
  exact (hk B).active.compact

lemma trial_single (one : OneCut x) : Expected (RΓ Y) [x] := by
  cases one with
  | unary i u =>
    obtain ⟨x, hx, -⟩ := unary_edge b i u
    apply trial_tame hr hl (.cons hx .nil)
    exact Eventually.of_forall fun k B => h.tame (ps := [_]) (h.stamp_expected p i (x k B))
  | @seam i j _ s =>
    apply trial_tame hr hl (.cons (lift_seam p b i j s) .nil)
    refine Eventually.of_forall fun _ _ => h.tame ?_
    simpa using h.plain_expected p (seamCut i j s)

lemma trial_contact (test : Contact x y) : Expected (RΓ Y) [x, y] := by
  cases test with
  | @unary i j ij u v =>
    obtain ⟨_, hx, ex⟩ := unary_edge b i u
    obtain ⟨_, hy, ey⟩ := unary_edge b j v
    apply trial_tame hr hl (.cons hx (.cons hy .nil))
    filter_upwards [ex, ey] with k mx my B
    exact h.tame (ps := [_, _]) (h.stamps p ij (mx B) (my B))
  | @seam i j ij s u =>
    obtain ⟨_, hx, ex⟩ := unary_edge b i u
    apply trial_tame hr hl (.cons (lift_seam p b i j s) (.cons hx .nil))
    filter_upwards [ex] with k mx B
    exact h.tame_stamp ij s (mx B)
  | @separated i j ij s t ha =>
    apply trial_tame hr hl (.cons (lift_seam p b i j s) (.cons (lift_seam p b i j t) .nil))
    exact Eventually.of_forall fun _ _ => h.tame_pair ij ha

include hw

theorem trial_compact : IsFrame 0 0 CompactRule (RΓ Y) where
  toInertia := hl.inertia
  cr := h.trial_cr hr hw hl
  single := h.trial_single hr hl
  contact := h.trial_contact hr hl
  pair t := h.trial_contact hr hl (t.contact (fun _ _ => Seam.separated_of_compact))
  guard t := h.trial_guard hr hl (canRule_frame b t.frame)

/-- Frame tests for the recovered sheaf.
Also guards for the broader collection of rules lifted to incidence
rules on the approximants. -/
public theorem trial :
    IsFrame 0 0 FrameRule (RΓ Y) ∧
      ∀ x y g, CanRule b x y g → IsGuard (RΓ Y) [x, y] g :=
  ⟨(h.trial_compact hr hw hl).of_compact
    (fun _ _ _ t => h.trial_guard hr hl (canRule_frame b t)), fun _ _ _ => h.trial_guard hr hl⟩

end Final

end BSD.P3.Track.Stage

end OAI.NumberTheory.BirchSwinnertonDyer
