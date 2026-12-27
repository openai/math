module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Spy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EdgeWalk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BoardFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WZone.ZoneColors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlacePins

/-! # Channels and windows for transport -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 SharedCat Surf Patch _root_.CategoryTheory CategoryTheory Limits LegTwist
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type}
variable [Finite I] [LinearOrder I] (S : Sense R p I)
variable {ps qs : List (Cut (SBase p I))} {rs : List (Cut (STw p I))}
variable {x y i : I} {E D : Cut Seam}

open WZone
lemma absorb (v : Place ℚ) {q : Cut Pole} (h : WZone.Over v q) (g : Cut Pole) :
    ∃ a b : Cut Pole, a+b=g ∧ WZone.Over v (q+a) ∧ apart (q+a).val b.val := by
  have ha := h.add (over_of_off fun _ => clip_off ⊤ g)
  refine ⟨_,_,Cut.add_diff (clip_le _ _),ha,fun z => ?_⟩
  induction z using PlaceOver.lab_cases v with
  | off z hz => exact .inl (ha.off hz)
  | onLab w =>
    right
    rw [Cut.coe_diff,Pole.sub_apply,clip_lab,ite_eq_left,sub_self]
    trivial

variable {S}

abbrev AtHere (p : Nat.Primes) := WZone.Over (.finite (ratPlace p))

lemma Moored.exists_here (m : S.Moored rs i) :
    ∃ q, AtHere p q ∧ S.Killed rs (STw.ordPin p i q) := by
  obtain ⟨t,h⟩ := m.exists_width
  rw [← ordPin_duration] at h
  exact ⟨_,⟨_,le_rfl⟩,h⟩

lemma Killed.moored_here {q} (h : S.Killed rs (STw.ordPin p i q)) (hq : AtHere p q) :
    S.Moored rs i := by
  obtain ⟨t,hq⟩ := hq
  apply Killed.moored_width (d := t)
  rw [← ordPin_duration]
  exact h.mono ((STw.ordPin _ _).monotone' hq)

lemma rev_compact (hc : E.val.Compact) : (revCut E).val.Compact := by
  have h : (WKey.edge false true E).WF := ⟨by decide,hc⟩
  exact ((WKey.wf_rev ..).mpr h).2

lemma Moored.across (hne : x ≠ y) (hc : E.val.Compact)
    (he : S.Killed rs (edgeCut x y E)) (m : S.Moored rs x) : S.Moored rs y := by
  obtain ⟨t,h⟩ := m.exists_width
  rw [← ordPin_duration] at h
  obtain ⟨s,hs⟩ := RefinesPole.exists_costPin Pole _ (Seam.Capped.of_edge hc)
    (.finite (ratPlace p)) t
  exact (S.killed_pin_guard hne he h (g := WKey.duration _ s) hs).moored_here ⟨_,le_rfl⟩

abbrev Holds (rs : List (Cut (STw p I))) (is : List I) :=
  LegTwist.Rooted true (fun e => e.val.Compact) rs is

omit [Finite I] [LinearOrder I] in section

lemma mark_exp (p : Nat.Primes) (i : I) (d) : Mark true i (STw.exp p i d) :=
  .pin ⟨RefinedPole.exponent p d,map_nonneg _ d.2⟩

variable {a b : Cut (STw p I)}

lemma holds_pair (hne : x ≠ y) (ha : Mark true x a) (hb : Mark true y b) :
    Holds [a,b] [x,y] :=
  ⟨fun _ => 0, by simp [hne], .cons (.mark ha) (.cons (.mark hb) .nil)⟩

lemma holds_edge_right (hne : x ≠ y) (hc : E.val.Compact)
    (hb : Mark true y b) : Holds [b,edgeCut x y E] [y,x] := by
  classical
  refine ⟨fun i => if i = x then 1 else 0, by simp [hne.symm],
    .cons (.mark hb) (.cons (.edge y ?_ (.seam _ hc)) .nil)⟩
  simp [hne.symm]

lemma holds_edge_left (hne : x ≠ y) (hc : E.val.Compact)
    (ha : Mark true x a) : Holds [a,edgeCut x y E] [x,y] := by
  rw [← edgeCut_rev]
  exact holds_edge_right hne.symm (rev_compact hc) ha

end

variable {is js : List I} {a : Cut (STw p I)}
variable (S)

lemma regular_holds (h : Holds rs is) (X) : QSlot.Regular (S.X X) rs :=
  (S.isPMat X).toIsSheaf.regular ((S.flexEdge X).clean h.forest)

lemma clearView_holds (h : Holds rs js) (sub : js ⊆ is) : S.ClearView rs is := by
  obtain ⟨ρ,h⟩ := h
  exact fun X i hi => (S.regular_holds
    ⟨ρ,h.cons (.mark (mark_exp p i 1)) (fun hj => hi (sub hj))⟩ X).head

lemma clearView_edge (hne : x ≠ y) (hc : E.val.Compact) (hi : i ∈ [x,y])
    (ha : Mark true i a) : S.ClearView [a,edgeCut x y E] [x,y] := by
  simp at hi
  rcases hi with rfl|rfl
  · exact S.clearView_holds (holds_edge_left hne hc ha) (fun _ => id)
  · exact S.clearView_holds (holds_edge_right hne hc ha) (List.Perm.swap ..).subset

lemma regular_channel (hne : x ≠ y) (hc : E.val.Compact) (hi : i ∈ [x,y])
    (q) (X) : QSlot.Regular (S.X X) [STw.ordPin p i q, edgeCut x y E] := by
  rw [STw.ordPin_apply]
  simp at hi
  rcases hi with rfl|rfl
  · exact S.regular_holds (holds_edge_left hne hc (.pin _)) X
  · exact S.regular_holds (holds_edge_right hne hc (.pin _)) X

structure Channel (x y) (E : Cut Seam) (ps : List (Cut (SBase p I))) : Prop where
  left : S.Moored (shallow ps) x
  right : S.Moored (shallow ps) y
  edge : S.Killed (shallow ps) (edgeCut x y E)

variable {S}

lemma Channel.harbor (c : S.Channel x y E ps) : S.Harbor [x,y] ps := by
  intro i hi; simp at hi
  rcases hi with rfl|rfl
  · exact c.left
  · exact c.right

lemma Channel.wade (c : S.Channel x y E ps) : S.Wade x y E ps :=
  c.edge.wade c.left c.right

lemma Channel.res (c : S.Channel x y E ps) (k : S.Restr (shallow ps) (shallow qs)) :
    S.Channel x y E qs :=
  ⟨c.left.res k,c.right.res k,c.edge.res k⟩

lemma Channel.edge_mono (c : S.Channel x y D ps) (he : D ≤ E) : S.Channel x y E ps :=
  ⟨c.left,c.right,c.edge.mono ((TMap.ofHom (pair x y)).cut.monotone' he)⟩

lemma channel_of (hne : x ≠ y) (hc : E.val.Compact) (hi : i ∈ [x,y])
    (he : S.Killed (shallow ps) (edgeCut x y E)) (hm : S.Moored (shallow ps) i) :
    S.Channel x y E ps := by
  simp at hi
  rcases hi with rfl|rfl
  · exact ⟨hm, hm.across hne hc he, he⟩
  · exact ⟨hm.across hne.symm (rev_compact hc) (by rwa [edgeCut_rev]), hm, he⟩

variable (S)

abbrev race (x y : I) (E : Cut Seam) (i : I) (n : ℕ) :
    List (Cut (SBase p I)) :=
  [n • S.unet.c i, seamCut x y E]

omit [R.World] [Finite I] [LinearOrder I] in
lemma shallow_race (x y : I) (E : Cut Seam) (i : I) (n) :
    shallow (S.race x y E i n) = [STw.exp p i n, edgeCut x y E] := by
  rw [race,nsmul_unet_c]
  rfl

lemma flood_race (x y : I) (E : Cut Seam) (i : I) (n) :
    S.Flood (shallow (S.race x y E i n)) i n := by
  rw [shallow_race]
  exact S.killed List.mem_cons_self

lemma channel_race (hne : x ≠ y) (hc : E.val.Compact) (hi : i ∈ [x,y]) (n) :
    S.Channel x y E (S.race x y E i n) :=
  channel_of hne hc hi (S.killed (by rw [shallow_race]; simp)) (S.flood_race _ _ _ _ _).moored

lemma clearView_race (hne : x ≠ y) (hc : E.val.Compact) (hi : i ∈ [x,y]) (n) :
    S.ClearView (shallow (S.race x y E i n)) [x,y] := by
  rw [shallow_race]
  exact S.clearView_edge hne hc hi (mark_exp ..)

lemma restr_race (h : S.Killed rs (edgeCut x y E)) {n} (f : S.Flood rs i n) :
    S.Restr (shallow (S.race x y E i n)) rs := by
  rw [shallow_race]
  simp [h,f.killed]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
