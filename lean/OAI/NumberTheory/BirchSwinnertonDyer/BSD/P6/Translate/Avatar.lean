module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate.Layout
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Roster.Badge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RailCoherence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Crossings


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Limits SharedCat Log P2 P3.Vol P4 BSD.Bound

namespace P6.Translate


set_option maxHeartbeats 30000
open Epoch Time

namespace Stage

variable (X : Stage) {I J : Type} {b : Bgt I} {c : Bgt J} {r : J → I}

abbrev hop (h : b.Change c r) := X.zone.step r h.param
abbrev specHop (h : b.Change c r) := X.specZone.step r h.param
abbrev starHop (h : b.Change c r) := X.starZone.step r h.param

lemma specValid (u : I → ℝ) (i : Bool) :
    (X.specWX u).Valid (X.specTray u i).w :=
  X.C.model.valid (Budget.light_basic _) (X.specWX u).allows (.const ..)

lemma specBlank (u : I → ℝ) (i : Bool) : (X.specTray u i).Blank := by
  refine ((X.specWX u).loose_ord _).blankG (X.specValid u i)
    (P2.Rooted.cons_mark ?_ (.pin _) List.not_mem_nil).forest
  exact .nil

lemma specMatch (h : b.Change c r) (i : Bool) :
    (X.specHop h).MatchTray (X.specTray b.u i) (X.specTray c.u i) := by
  refine ⟨X.specZone.step_word .., ?_⟩
  rw [specTray, List.map_cons]
  change List.Perm [_] [_]
  rw [List.perm_singleton,List.singleton_inj]
  exact Marker.tm ..

lemma hop_mark (h : b.Change c r) :
    (X.hop h).tm.cut (X.mark b) = X.mark c :=
  Marker.tm ..

lemma inr_mark :
    (X.inr b).tm.cut (X.specMark b.u) = X.mark b :=
  Marker.tm ..

lemma inl_hop (h : b.Change c r) :
    (X.inl b).tm.trans (X.hop h).tm =
      (X.starHop h).tm.trans (X.inl c).tm := by
  rw [← WX.Step.trans_tm, ← WX.Step.trans_tm]
  rfl

end Stage

namespace Spot

variable {X : Stage} (A : Spot X) {I J : Type} {b : Bgt I} {c : Bgt J} {r : J → I}

lemma ribs_pull (h : b.Change c r) :
    (A.ribs b).map (X.hop h).tm.cut = A.ribs c := by
  rw [A.ribs_image b false, List.map_map]
  change List.map ((X.inl b).tm.trans (X.hop h).tm).cut _ = _
  rw [X.inl_hop]
  change List.map ((X.inl c).tm.cut ∘ (X.starHop h).tm.cut) _ = _
  rw [← List.map_map, A.ribs_image c false]
  exact congrArg (fun ps => ps.map (X.inl c).tm.cut)
    (congrArg WX.Tray.ps ((A.roster b false).tray_pull h))

lemma cuts_pull (h : b.Change c r) :
    (A.cuts b).map (X.hop h).tm.cut = A.cuts c := by
  rw [cuts_eq, A.cuts_eq c, List.map_cons, A.ribs_pull h, X.hop_mark]

end Spot

/-- The paired star, before giving it a spectator sample. -/
structure Avatar (X : Stage) where
  a : Spot X
  tag : Bool

abbrev Spot.atTag {X : Stage} (A : Spot X) (i : Bool) : Avatar X := ⟨A,i⟩

namespace Avatar

variable {X : Stage} (A : Avatar X) {I J : Type} (b : Bgt I) {c : Bgt J} {r : J → I}

abbrev roster := A.a.roster b A.tag

abbrev solo : I → Wrd X.axes := (X.inl b).word (A.roster b).w

abbrev guest : Wrd X.axes := (X.specAtom A.tag).reaxis X.right

abbrev score : I → Wrd X.axes := fun j => A.guest * A.solo b j

abbrev weft : WX.Limb.Weft (X.limb b) (X.spectator b) (A.roster b).w
    (X.specTray b.u A.tag).w (A.score b) :=
  (WX.Limb.Weft.pure (X.split.apart X.zone b.u).symm (X.specValid b.u A.tag)
    (A.roster b).blank.valid).swap

lemma valid : (X.W b).Valid (A.score b) := (A.weft b).final

abbrev tray : (X.W b).Tray := ⟨A.score b,A.a.cuts b⟩

lemma blank : (A.tray b).Blank :=
  A.a.cuts_blank (A.valid b)

abbrev stitch : X.split.Stitch X.zone b.u (A.roster b).tray
    (X.specTray b.u A.tag) (A.tray b) :=
  ⟨A.weft b, (A.roster b).blank, X.specBlank b.u A.tag, A.blank b, by
    intro p
    change _ ∈ A.a.cuts b ↔ _ ∈ _ ∨ _ ∈ [(X.inr b).tm.cut _]
    rw [A.a.cuts_eq,A.a.ribs_image b A.tag, X.inr_mark, List.mem_cons,List.mem_singleton,or_comm]
    rfl⟩

variable {b}

lemma matchesTray (h : b.Change c r) :
    (X.hop h).MatchTray (A.tray b) (A.tray c) :=
  ⟨X.zone.step_word ..,(A.a.cuts_pull h).symm ▸ List.Perm.refl _⟩

lemma stepStitch (h : b.Change c r) :
    StepStitch h.param (A.stitch b) (A.stitch c) :=
  ⟨(A.roster b).matchTray h, X.specMatch h _, A.matchesTray h, by
    intros
    subst_vars
    rfl⟩

end Avatar

/-! ## Guest sample -/

section

universe h
variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  [Finite K] [LinearOrder K]
variable {T U V : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {P Q R : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
  [Preadditive P] [Preadditive Q] [Preadditive R]
variable {X : Sh I T (Obj P)} {Y : Sh J U (Obj Q)} {Z : Sh K V (Obj R)}
variable {F : P ⥤ Q} [F.Additive] {G : Q ⥤ R} [G.Additive]
variable {τ : TMap T U} {σ : TMap U V} {ρ : TMap T V}
variable {S : Txn (Obj.change F) τ X Y} {M : Txn (Obj.change G) σ Y Z}

private lemma carry {L : Txn (Obj.change (F ⋙ G)) ρ X Z}
    (h : L.Same (S.trans M)) {t x} (r : RepAt X t x) (le : σ (τ t) ≤ ρ t) :
    M.repMap (r.viaTxn S) (r.viaTxn L) le = 𝟙 _ := by
  have f := h.tm; subst ρ
  have k : (S.trans M).Same (S.chain M) :=
    .change _ (Obj.change_comp F G).symm
  rw [(h.trans k).eq,Txn.viaTxn_chain]
  erw [Txn.repMap_self,Txn.repIso_viaTxn]
  rfl

end

namespace Stage

variable (X : Stage) {I J : Type} {b : Bgt I} {c : Bgt J} {r : J → I}

abbrev guestTxn (h : b.Change c r) (i : Bool) :
    Txn (Obj.change (X.C.exactPull {X.y} h.param)) (X.specHop h).tm
      (X.specSlot b.u i) (X.specSlot c.u i) :=
  (X.specZone.inkAlong h.param).txn (X.specBlank b.u i) (X.specBlank c.u i) (X.specMatch h i)

lemma guestTxn_twice (h : b.Change c r) (i : Bool) :
    (X.guestTxn (amplify c) i).Same
      ((X.guestTxn (amplify b) i).trans (X.guestTxn h i)) :=
  X.specZone.inkAlong_same_trans (amplify b).param h.param _ _ _
    (X.specMatch (amplify b) i) (X.specMatch h i)

end Stage

namespace Scenario

variable {X : Stage} (S : Scenario X) {I J : Type} (b : Bgt I) {c : Bgt J} {r : J → I}

abbrev guestPos := (X.specHop (Stage.amplify b)).tm S.d

abbrev guest (i : Bool) : X.specCat b := (X.copySpec b).obj (S.spec i)

abbrev sample (i : Bool) : RepAt (X.specSlot b.u i) (S.guestPos b) (S.guest b i) :=
  (S.badge i).viaTxn (X.guestTxn (Stage.amplify b) i)

variable {b}

lemma guestPos_hop (h : b.Change c r) :
    (X.specHop h).tm (S.guestPos b) = S.guestPos c :=
  congrArg (fun t : TMap _ _ => t S.d) (X.guestTxn_twice h false).tm.symm

lemma sample_pull (h : b.Change c r) (i : Bool) :
    (X.guestTxn h i).repMap (S.sample b i) (S.sample c i) (S.guestPos_hop h).le = 𝟙 _ :=
  carry (S := X.guestTxn (Stage.amplify b) i) (M := X.guestTxn h i)
    (L := X.guestTxn (Stage.amplify c) i) (X.guestTxn_twice h i) (S.badge i)
    (S.guestPos_hop h).le

abbrev softSample (P : Rail b.u) (i : Bool) := P.lighten X.specZone (S.sample b i)

end Scenario

/-! ## Paired borders -/

variable {I J : Type}

namespace Avatar

variable {X : Stage} (A : Avatar X) (b : Bgt I) {c : Bgt J} {r : J → I}

abbrev integral := (A.tray b).slot

abbrev ink := (X.zone.ink b.u).slot (A.score b) (A.a.cuts b)

abbrev stack :
    Stack (X.inkJoin b).day (X.split.tm X.zone b.u)
      (A.roster b).film (X.specSlot b.u A.tag) (A.ink b) :=
  (X.zone.inkPair X.split b.u).stack (A.stitch b)

abbrev Gate (d t : Rise b.u) : Prop := (A.roster b).Gate d t

variable {b}

lemma Gate.pull {A : Avatar X} {d t : Rise b.u} (g : A.Gate b d t) (h : b.Change c r) :
    A.Gate c (d.pull r h.param) (t.pull r h.param) :=
  Roster.Gate.pull g h

abbrev txn (h : b.Change c r) :
    Txn (Obj.change (X.C.exactPull X.t h.param)) (X.hop h).tm (A.ink b) (A.ink c) :=
  (X.zone.inkAlong h.param).txn (A.blank b) (A.blank c) (A.matchesTray h)

abbrev pm (p : Spend b) := (p.rail.paint X.zone).slot (A.score b) (A.a.cuts b)

lemma regular (p : Spend b) : Mer.Regular (X.W b).punct (A.pm p) :=
  A.a.regular p.rail (A.valid b)

abbrev softStack (p : Spend b) := (p.rail.pair X.zone X.split).stack (A.stitch b)

abbrev softTxn {p : Spend b} {q : Spend c} (h : p.Change q r) :
    Txn (Obj.change (h.pass.pull X.C X.t)) (X.hop h.budget).tm (A.pm p) (A.pm q) :=
  (h.pass.along X.zone).txn (A.blank b) (A.blank c) (A.matchesTray h.budget)

end Avatar

namespace Scenario

variable {X : Stage} (S : Scenario X) (A : Avatar X) (b : Bgt I) {c : Bgt J} {r : J → I}

abbrev border : TMap (X.starZone.wx b.u).T (X.W b).T :=
  (X.split.tm X.zone b.u).right (S.guestPos b)

lemma border_lin : (S.border b).lin = (X.inl b).tm.lin := rfl

abbrev pos (d t : Rise b.u) (m : Finset Bool) := S.border b ((A.roster b).hat d t m)
abbrev crown (d t : Rise b.u) := S.pos A b d t Finset.univ

lemma pos_mono {d t d' t' : Rise b.u} {m m' : Finset Bool}
    (hd : d' ≤ d) (ht : t ≤ t') (hm : m ⊆ m') :
    S.pos A b d t m ≤ S.pos A b d' t' m' :=
  (S.border b).monotone ((A.roster b).hat_mono hd ht hm)

variable {b}

lemma border_hop (h : b.Change c r) (z) :
    (X.hop h).tm (S.border b z) = S.border c ((X.starHop h).tm z) := by
  refine (X.split.step_tm X.zone h.param z (S.guestPos b)).trans ?_
  exact congrArg _ (S.guestPos_hop h)

lemma pos_hop (h : b.Change c r) (d t : Rise b.u) (m) :
    (X.hop h).tm (S.pos A b d t m) =
      S.pos A c (d.pull r h.param) (t.pull r h.param) m :=
  (S.border_hop h _).trans (congrArg _ ((A.roster b).hat_pull h d t m))

/-- Pair object, and its constant copy. -/
abbrev obj : X.Play := S.point A.tag A.a

abbrev copy (b : Bgt I) : X.playCat b := (X.copy b).obj (S.obj A)

lemma copy_eq (b : Bgt I) :
    S.copy A b = (X.join b).obj (A.roster b).y (S.guest b A.tag) := rfl

abbrev hem (p : Spend b) (d : Rise b.u) : X.canvas p :=
  (X.playPrec p).obj (S.copy A b) d

abbrev π (p : Spend b) (d d' : Rise b.u) : S.hem A p d ⟶ S.hem A p d' :=
  (X.playPrec p).π (S.copy A b) d d'

abbrev zip (p : Spend b) (d : Rise b.u) :=
  X.pmZip p (A.roster b).y (S.guest b A.tag) d

end Scenario
end P6.Translate
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
