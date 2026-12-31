module

public import Mathlib.Algebra.Colimit.DirectLimit

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Cover

/-! # The pure Čech colimit -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

open Deck

variable {L M N : Type} [Field L] [Field M] [Field N]
  {R : Subring L} {S : Subring M} {T : Subring N}
  {A A' : Deck L} {B B' : Deck M}

structure Index (R : Subring L) where
  deck : Deck L
  ok : deck.Covers R

namespace Index

instance : Nonempty (Index R) :=
  ⟨⟨⟨Unit,fun _ => R⟩,fun _ => .refl,fun _ h => ⟨(),h⟩⟩⟩

instance : Preorder (Index R) where
  le i j := ∃ f, i.deck.Sub j.deck f
  le_refl _ := ⟨_,Deck.Sub.refl _⟩
  le_trans _ _ _ := by rintro ⟨_,h⟩ ⟨_,g⟩; exact ⟨_,h.trans g⟩

instance : IsDirectedOrder (Index R) :=
  ⟨fun i j => ⟨⟨_,i.ok.product j.ok⟩,⟨_,sub_fst⟩,_,sub_snd⟩⟩

def pick {i j : Index R} (h : i ≤ j) := Exists.choose h

lemma sub {i j : Index R} (h : i ≤ j) : i.deck.Sub j.deck (pick h) := Exists.choose_spec h

variable (R) (n : ℕ)

abbrev vals (i : Index R) := (i.deck.cech R).H n

def step (i j) (h : i ≤ j) : vals R n i →+ vals R n j :=
  (sub h).move R n

instance : DirectedSystem (fun i => vals R n i) (fun i j h => step R n i j h) where
  map_self i x := (Deck.Sub.same (sub (le_refl i)) _ x).trans (Deck.Sub.refl_move x)
  map_map _ _ _ h k x := ((sub h).trans_move (sub k) x).symm.trans (Deck.Sub.same _ (sub (h.trans k)) x)

end Index

def H (R : Subring L) (n : ℕ) : Ab :=
  .of (DirectLimit (fun i => Index.vals R n i) (Index.step R n))

variable {n : ℕ}

def Deck.Covers.germ (h : A.Covers R) : (A.cech R).H n →+ H R n :=
  .mk' (fun x => ⟦⟨⟨_,h⟩,x⟩⟧) (fun _ _ => (DirectLimit.add_def ..).symm)

lemma H.represent (c : H R n) : ∃ (A : Deck L) (h : A.Covers R), ∃ x, h.germ x = c :=
  DirectLimit.induction _ (fun i x => ⟨_,i.ok,x,rfl⟩) c

lemma Deck.Covers.kill (h : A.Covers R) {x : (A.cech R).H n} (e : h.germ x = 0) :
    ∃ (B : Deck L), B.Covers R ∧ ∃ f, ∃ (s : A.Sub B f), s.move R n x = 0 := by
  obtain ⟨i,k,g⟩ := (DirectLimit.exists_eq_zero _).mp e
  exact ⟨_,i.ok,_,Index.sub k,g⟩

lemma Deck.Sub.germ {f} (s : A.Sub A' f) (h : A.Covers R) (k : A'.Covers R)
    (x : (A.cech R).H n) :
    k.germ (s.move R n x) = h.germ x := by
  have le : (⟨_,h⟩ : Index R) ≤ ⟨_,k⟩ := ⟨_,s⟩
  rw [s.same (Index.sub le)]
  exact (DirectLimit.eq_of_le (f := Index.step R n) ⟨⟨_,h⟩,x⟩ _ le).symm

lemma Deck.Dominates.descend (d : A'.Dominates A) (h : A.Covers R) (k : A'.Covers R)
    (x : (A.cech R).H n) : ∃ y, k.germ y = h.germ x := by
  obtain ⟨y,e⟩ := (d.qi R n).2 (sub_snd.move R n x)
  exact ⟨y,((sub_fst.germ k (k.product h) y).symm.trans (congrArg _ e)).trans
    (sub_snd.germ h (k.product h) x)⟩

namespace Place
variable {p : Place L M} (hp : R ≤ p.pre S)

def stage (h : A.Covers R) : (A.cech R).H n →+ H S n :=
  (h.send hp).germ.comp ((A.send_reads hp).hom n)

lemma stage_reads {f} (r : A.Reads B p R S f) (h : A.Covers R) (k : B.Covers S)
    (x : (A.cech R).H n) :
    stage hp h x = k.germ (r.hom n x) := by
  have s : (A.send p S).Sub B (fun i => ⟨f i,fun _ m => (r.patch i m).1⟩) :=
    fun i => sup_le (k.base i) (p.send_le (r.patch i))
  have e := (A.send_reads hp).before_hom s x
  exact ((congrArg k.germ e).trans (s.germ (h.send hp) k _)).symm

lemma stage_compat (i j : Index R) (le : i ≤ j) (x : Index.vals R n i) :
    stage hp i.ok x = stage hp j.ok (Index.step R n i j le x) := by
  rw [stage_reads hp ((j.deck.send_reads hp).after (Index.sub le)) _ (j.ok.send hp),
    (j.deck.send_reads hp).after_hom (Index.sub le)]
  rfl

def act : H R n →+ H S n :=
  .mk' (DirectLimit.lift _ _ (stage_compat hp))
    (DirectLimit.lift_add (fun i => stage hp i.ok) _)

lemma act_reads {f} (r : A.Reads B p R S f) (h : A.Covers R) (k : B.Covers S)
    (x : (A.cech R).H n) :
    act hp (h.germ x) = k.germ (r.hom n x) := stage_reads hp r h k x

lemma then_act {q : Place M N} (hq : S ≤ q.pre T) (e : R ≤ (p.thenDo q).pre T)
    (x : H R n) :
    act e x = act hq (act hp x) := by
  obtain ⟨A,h,y,rfl⟩ := H.represent x
  rw [act_reads hp (A.send_reads hp) h (h.send hp),
    act_reads hq ((A.send p S).send_reads hq) _ ((h.send hp).send hq),
    act_reads e ((A.send_reads hp).thenDo ((A.send p S).send_reads hq)) h ((h.send hp).send hq),
    (A.send_reads hp).then_hom ((A.send p S).send_reads hq)]

lemma id_act (e : R ≤ (id L).pre R) (x : H R n) : act e x = x := by
  obtain ⟨A,h,y,rfl⟩ := H.represent x
  rw [act_reads e ((Deck.Sub.refl A).reads R) h h]
  exact congrArg h.germ (Deck.Sub.refl_move y)

lemma germ_congr {q : Place L M} (hq : R ≤ q.pre S) (h : A.Covers R)
    (eR : R ≤ p.equalizer q) (e : ∀ i, A i ≤ p.equalizer q)
    (x : (A.cech R).H n) :
    act hp (h.germ x) = act hq (h.germ x) := by
  have s : A.Reads (A.send p S) q R S Subtype.val :=
    ⟨hq,fun i _ m => ⟨(e _ m).2.1,by rw [← (e _ m).2.2]; exact ((A.send_reads hp).patch i m).2⟩⟩
  rw [act_reads hp (A.send_reads hp) h (h.send hp), act_reads hq s h (h.send hp)]
  apply congrArg
  induction x using Cx.induction with
  | cls x hx =>
    unfold Deck.Reads.hom
    rw [Cx.Hom.H_cls,Cx.Hom.H_cls]
    apply Cx.cls_congr
    exact Subtype.ext (funext fun w =>
      (join_le eR (fun _ => e _) (x.property (w.map _))).2.2)

lemma act_congr {q : Place L M} (hq : R ≤ q.pre S) (e : ⊤ ≤ p.equalizer q)
    (x : H R n) : act hp x = act hq x := by
  obtain ⟨_,h,y,rfl⟩ := H.represent x
  exact germ_congr hp hq h (le_top.trans e) (fun _ => le_top.trans e) y

lemma then_eq {q : Place M N} (hq : S ≤ q.pre T) {r : Place L N} (hr : R ≤ r.pre T)
    (e : ⊤ ≤ (p.thenDo q).equalizer r) (x : H R n) :
    act hq (act hp x) = act hr x := by
  have hc : R ≤ (p.thenDo q).pre T := by rw [then_pre]; exact hp.trans (p.ahead hq)
  rw [← then_act hp hq hc, act_congr hc hr e]

lemma full_mem (f : L →+* M) (R : Subring L) : R ≤ (full f).pre (R.map f) :=
  fun _ m => ⟨trivial,_,m,rfl⟩

end Place

lemma valuation_zero (R : ValuationSubring L) (n) : Subsingleton (H R.toSubring n) := by
  suffices ∀ x : H R.toSubring n, x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
  intro x
  obtain ⟨_,h,y,rfl⟩ := H.represent x
  obtain ⟨i,hi⟩ := h.hit R le_rfl
  rw [(disk_split i hi n).allEq y 0, map_zero]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann
