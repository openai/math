module
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Syn.Table
import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Syn.Boundary
import OAI.NumberTheory.BSD.RADCOM.Pencil.WordAPI
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Valid

/-!
# Tests from a complete palette

The universal page labels all Single pens. Suppose every admissible label
is realized by some Single pen. Choose one realization per Edge. Their
width domains are still too small: extend each pen to positive-sum diagonal
widths by two-spike vanishing. Then use strict word products.

On every batch these products peer with words of the original pens on
the PD domain, hence the quaternionic moment identities are read directly
from the traces of the universal page.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Ori.Syn

open Sheet Pen Eul Loop Loop.Moves Shapes
open scoped Quaternion RealInnerProductSpace

/-! ## Moment calculation (abstract) -/

def faceOf (e : Edge) : Face := ⟨e.a,e.b,e.ne⟩

section
variable {κ : Type*} [Deck κ] {P : Page κ} {a : Compass κ}
variable (live : LivePage P a)
include live

lemma mark_of_reads {e E : Edge} {x : Tile κ}
    (hf : x.face = faceOf e) (hv : a.val P (fwd x.kind) = e.q)
    (hr : e.Reads E) :
    ∃ m : Mark κ, m.edge = x ∧ src m.blue = color E.a ∧ tgt m.blue = color E.b ∧
      m.inRow = .unitRow E.a ∧ m.outRow = .unitRow E.b ∧ a.val P m.blue = E.q := by
  have s : src (fwd x.kind) = color e.a := (hf ▸ x.color_a).symm
  have t : tgt (fwd x.kind) = color e.b := (hf ▸ x.color_b).symm
  have i : (fwd x).inRow = .unitRow e.a := by simp [fwd,hf,faceOf]
  have o : (fwd x).outRow = .unitRow e.b := by simp [fwd,hf,faceOf]
  rcases hr with rfl|rfl
  · exact ⟨fwd x,rfl,s,t,i,o,hv⟩
  · exact ⟨rv (fwd x),rfl,t,s,o,i,(live.val_rv (fwd x.kind)).trans (congrArg star hv)⟩

lemma trace_re {w : List (Move κ)} {c} (hw : Walk c w c) :
    -2 * ((w.map (a.val P)).prod).re = - trace P w := by
  change -2 * (a.token.eval _ _).re = _
  rw [live.alive.eval_re hw]
  ring

lemma moments {J : PSys} {x : Edge → Tile κ}
    (hf : ∀ e, (x e).face = faceOf e)
    (hv : ∀ e, a.val P (fwd (x e).kind) = e.q)
    (agree : ∀ l : List Edge, Pattern (l.map x) → J l.toFinset = P (l.map x)) :
    Moments J := by
  have read {e E} := mark_of_reads (E:=E) live (hf e) (hv e)
  have supp (e) : (x e).supp = e.supp := congrArg Face.supp (hf e)
  have single (e) : J {e} = P [x e] := by simpa using agree [e] (by simp)
  constructor
  · intro e s t
    rw [single]
    have := live.diag (x e) s t
    rw [hf] at this
    exact this
  · intro e E he hc
    obtain ⟨m,em,sm,tm,im,om,vm⟩ := read he
    have := trace_re live (show Walk (color E.a) [m.blue] (color E.a) from
      ⟨(tm.trans hc).symm,sm⟩)
    rw [live.trace_one, neg_neg, im, om, em] at this
    rw [single, br_comm]
    simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,vm] using this.symm
  · intro e f E F dj he hf cef cfe
    obtain ⟨m,em,sm,tm,im,om,vm⟩ := read he
    obtain ⟨n,en,sn,tn,in',on',vn⟩ := read hf
    have := trace_re live (show Walk (color E.a) [n.blue,m.blue] (color E.a) from
      ⟨(tn.trans cfe).symm,sn.trans (tm.trans cef).symm,sm⟩)
    rw [live.trace_two _ _ (by rw [en,em,supp,supp]; exact dj.symm), neg_neg,
      im,om,in',on',en,em] at this
    have ag : J {e,f} = P [x f,x e] := by
      rw [show ({e,f} : Finset Edge) = [f,e].toFinset by ext; simp [or_comm]]
      exact agree [f,e] (by simp [supp,dj.symm])
    have ops : br E.b F.a * br F.b E.a = br E.a F.b * br F.a E.b := by
      rw [br_comm E.b,br_comm F.b,mul_comm]
    rw [ag,ops]
    simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,vm,vn]
      using this.symm
  · intro e f g E F G d₁ d₂ d₃ he hf hg cef cfg cge
    obtain ⟨m,em,sm,tm,im,om,vm⟩ := read he
    obtain ⟨n,en,sn,tn,in',on',vn⟩ := read hf
    obtain ⟨p,ep,sp,tp,ip,op,vp⟩ := read hg
    have pat : Pattern [x g,x f,x e] := by simp [supp,d₁.symm,d₂.symm,d₃.symm]
    have := trace_re live (show Walk (color E.a) [p.blue,n.blue,m.blue] (color E.a) from
      ⟨(tp.trans cge).symm, sp.trans (tn.trans cfg).symm, sn.trans (tm.trans cef).symm,sm⟩)
    rw [live.trace_three _ _ _ (by rwa [ep,en,em]), neg_neg,
      im,om,in',on',ip,op,ep,en,em] at this
    have ag : J {e,f,g} = P [x g,x f,x e] := by
      rw [show ({e,f,g} : Finset Edge) = [g,f,e].toFinset by
        ext; simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
          List.mem_cons, List.not_mem_nil]; tauto]
      exact agree [g,f,e] pat
    have ops : br E.b F.a * br F.b G.a * br G.b E.a =
        br E.a G.b * (br G.a F.b * br F.a E.b) := by
      rw [br_comm E.b,br_comm F.b,br_comm G.b,mul_comm,mul_comm (br F.a E.b)]
    rw [ag,ops,mul_assoc G.q]
    simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,vm,vn,vp]
      using this.symm

end

/-! ## Strict words -/

variable {T : Tower} {C : Sheet} [C.Linear KB] [C.Tensor]
variable [T.Laws] [Pen.Laws] [C.Reg] [C.Compatible KB] [C.Biexact]

lemma strict_tests [WordService] [C.Tag] (B : Edge → Pen T C)
    (fine : ∀ e, (B e).Fine)
    (supp : ∀ e, (B e).supp = e.supp)
    (diag : ∀ e (a b : ℚ), 0 < a+b → (faceOf e).diag a b ∈ (B e).dom) :
    ∃ Y : Tests T C, Y.Valid ∧ Y.Tagged ∧ Y ∅ = constant T 1 ∧
      ∀ e, (Y {e}).Peer (B e) := by
  let Z (e : Edge) := (B e).tag e.a
  let dye (e : Edge) : Set ℝ := {(e.a : ℝ)}
  let P (S : Finset Edge) :=
    if h : S.Nonempty then Z h.choose else constant T 1
  have p0 : P ∅ = constant T 1 := by simp [P]
  have p1 (e) : P {e} = Z e := by
    have hn : ({e} : Finset Edge).Nonempty := by simp
    have : hn.choose = e := Finset.mem_singleton.mp hn.choose_spec
    simp only [P,dite_eq_left hn,this]
  have pfresh (e) : (P {e}).Fine := p1 e ▸ (fine e).tag _
  have psupp (e) : (P {e}).supp = e.supp := by rw [p1]; exact supp e
  have input {S} (h : Batch S) : WordInput P dye S (fun _ => True) := {
    closed := wordClosed_true
    unit := by rw [p0]; exact constant_isOne
    ex _ := (pfresh _).ex
    linear _ := (pfresh _).linear
    valued _ _ _ := trivial
    nonempty _ := (pfresh _).nonempty
    colors _ := by rw [p1]; exact colors_tag ..
    ink _ := Set.singleton_nonempty _
    disjoint hi hj hij := by rw [psupp,psupp]; exact h hi hj hij
    separate {i j} hi hj hij := by
      have ne : i.a ≠ j.a := fun e =>
        Finset.disjoint_left.mp (h hi hj hij) i.a_mem (e.symm ▸ j.a_mem)
      simpa [dye] }
  refine ⟨Pen.word P dye, ?_, ?_, (word_empty ..).trans p0, ?_⟩
  · exact {
      fine h := (input h).word_sound.fine
      supp h := by simp_rw [(input h).word_supp, psupp]; rfl
      diag e {a b} hab := by
        rw [word_singleton,p1]
        have := diag e a b hab
        rw [Face.diag_rat] at this
        exact this
      product hs ht d :=
        (input (hs.union ht d)).word_strict.product
          Finset.subset_union_left Finset.subset_union_right (disjoint_of_footprint d)
      emp := (input Batch.empty).word_strict.unit }
  · exact fun _ h => (input h).word_strict.colors (by rfl)
  · intro e
    rw [word_singleton,p1]
    exact (show (B e).Peer (Z e) from
      ⟨fine e,(fine e).tag _,rfl,_,iso_tag ..⟩).symm

variable [C.Length]

lemma test_peers {Y : Tests T C} (valid : Y.Valid) (emp : Y ∅ = constant T 1)
    {x : Edge → Tile (Kind T C)}
    (peers : ∀ e, (Y {e}).Peer (ink (x e)))
    (l : List Edge) (p : Pattern (l.map x)) :
    Batch l.toFinset ∧ (Y l.toFinset).Peer (word (l.map x)) := by
  induction l with
  | nil => exact ⟨Batch.empty, Peer.of_eq (valid.fine Batch.empty) emp⟩
  | cons e l ih =>
    obtain ⟨d,p⟩ := pattern_cons.mp p
    obtain ⟨b,peer⟩ := ih p
    have dj : Disjoint (footprint {e}) (footprint l.toFinset) := by
      rw [← valid.supp (Batch.singleton e), ← valid.supp b, (peers e).supp, peer.supp,
        ink_supp, word_supp]
      exact d
    have be := Batch.singleton e
    have batch := be.union b dj
    rw [List.toFinset_cons,Finset.insert_eq]
    refine ⟨batch, ?_⟩
    have j := (valid.product be b dj).toJoint
    exact (Peer.joint_prod (valid.fine be) (valid.fine b) j (valid.fine batch)).trans
      ((peers e).prod peer j.disjoint)

/-! ## Boundary extension from the universal page -/

variable [C.Ranked] [C.Rectangle] [C.ProductLength]
variable {a : Compass (Kind T C)} (live : LivePage page a)
include live

lemma boundary {x : Tile (Kind T C)} (unit : ‖label a x.kind‖ = 1) :
    ∃ B : Pen T C, B.Peer (ink x) ∧
      ∀ r s : ℚ, 0 < r+s → x.face.diag r s ∈ B.dom := by
  obtain ⟨y,he,d⟩ := Tile.fresh x.kind x.supp
  have hs : x.face.shape = y.face.shape := by rw [x.shape_face,y.shape_face,he]
  have spike := live.spike (x:=fwd x) (y:=fwd y) d.symm (by simp [fwd,he]) (by simp [fwd,he])
    (by simpa only [fwd,Move.blue_mk,he] using live.trace_back_unit unit)
  obtain ⟨B,hb,sb,_,eq,diag⟩ := extend_diag (ink_single x) (ink_single y) hs d.symm
    (fun r s => by
      rw [← (word_pair d.symm).ep_rank]
      exact spike r s)
  exact ⟨B, Peer.of_eqOn_inter hb (ink_single x).fine sb
    (eq.mono Set.inter_subset_right), diag⟩

/-- Good tests from realization of every unit label on every shape. -/
public theorem tests [WordService] [C.Tag]
    (full : ∀ c d q, ‖q‖ = 1 → Has a c d q) :
    ∃ Y : Tests T C, Y.Good ∧ Y.Tagged := by
  have place_edge (e : Edge) :
      ∃ x : Tile (Kind T C), x.face = faceOf e ∧ label a x.kind = e.q := by
    obtain ⟨k,s,v⟩ := full (color e.a) (color e.b) e.q e.unit
    exact ⟨k.atFace (f:=faceOf e) s.symm,rfl,v⟩
  choose x hf hv using place_edge
  have unit (e) : ‖label a (x e).kind‖ = 1 := by rw [hv,e.unit]
  choose B peer diag using fun e => boundary live (unit e)
  obtain ⟨Y,valid,tag,emp,peers⟩ := strict_tests B (fun e => (peer e).left)
    (fun e => (peer e).supp.trans (congrArg Face.supp (hf e)))
    (fun e => hf e ▸ diag e)
  exact ⟨Y,valid.good (moments live hf hv fun l p =>
    (test_peers valid emp (fun e => (peers e).trans (peer e)) l p).2.ep_rank),tag⟩

end OAI.NumberTheory.BSD.RADCOM.Ori.Syn
