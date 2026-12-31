module

public import OAI.NumberTheory.Langlands.ED.Section.Full
public import OAI.NumberTheory.Langlands.ED.CoreExtension
import OAI.NumberTheory.Langlands.ED.PencilBasic
import OAI.NumberTheory.Langlands.ED.Section.Branch
import OAI.NumberTheory.Langlands.AFExact

/-!
# Section functors on positives

`LinearSection` means exact linear. Essential surjectivity of restriction
completes the equivalence.

Realize the target, perform Kan extension, then lift the result back
to the target. For kernel-closed targets use copresentations to do
this. Restore scalars by full faithfulness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Section

open scoped Ac
open Division Division.Laws

variable {d : Type} [Fintype d] [Division] [Laws] {C : Ac} [Abel C] {R : Ac}
  {J : Deck d C} {D : Set (Width d)}
  {X Y Z : C}

open Mor bip

structure LinearSection (T : Target R) (F : Frag (J.Pos D) R) : Prop extends Exact T F where
  scalar (a) {X : C} (hx : J.Pos D X) :
    F.map ((J.scalar a).app X) = T.scalar a (F X)

variable {T : Target R} {F : Frag (J.Pos D) R} {A : Diagram d R}

lemma Exact.pair (h : Exact T F) (ht : T.Effective)
    {U V W} (hu : U ∈ D) (hv : V ∈ D) (hw : W ∈ D)
    {a b : Arrow U V} {c e : Arrow V W}
    (s : ShortExactA (lift (J.line.map a) (J.line.map b))
      (desc (-J.line.map e) (J.line.map c))) :
    T.short (lift ((J.restrict F).map a) ((J.restrict F).map b))
      (desc (-(J.restrict F).map e) ((J.restrict F).map c)) := by
  have hy : J.Pos D _ := .line hv
  apply ht.iso (h.short (.line hu) (.line hw) s) (.refl _)
    (F.bipIso hy hy (hy.bip hy)) (.refl _)
  · rw [F.lift_bipIso _ _ _ (.line hu)]; exact (aid_seq _).symm
  · rw [← F.bipIso_desc hy hy (hy.bip hy) (.line hw), F.neg hy (.line hw)]
    exact seq_aid _

theorem LinearSection.restrict (h : LinearSection T F) (hd : Front D) (ht : T.Effective) :
    IsCore T D (J.restrict F) where
  id _ := restrict_id F
  comp _ _ _ := restrict_comp F
  add _ _ := restrict_add F
  scalar W hw a := by
    simp only [Deck.restrict, J.scalar_line, h.scalar a (.line hw)]
  pencil _ hw i := h.toExact.pair ht hw (hd.step hw i) (hd.step (hd.step hw i) i)
    (J.axis_short _ i)

lemma Exact.linear (h : Exact T F) (hd : Front D) (ht : T.Effective) (ha : IsCore T D A)
    (i : A.IsoOn (J.restrict F) D) :
    LinearSection T F := by
  obtain ⟨u,n⟩ := i.exists_iso
  refine ⟨h, ?_⟩
  intro a X hx
  have nat : F.Natural F (fun X => F.map ((J.scalar a).app X)) := by
    intro X Y hx hy f
    rw [← F.seq hx hy hy, ← F.seq hx hx hy]
    exact congrArg F.map ((J.scalar a).natural f)
  have nat' : F.Natural F (fun X => T.scalar a (F X)) := by
    intro _ _ _ _ _
    exact (ht.natural ..).symm
  apply h.faithful hd ht nat nat' _ hx
  intro W hw
  rw [← J.scalar_line]
  show (J.restrict F).map _ = T.scalar a ((J.restrict F) W)
  apply (u W hw).hom_isIso.cancel_left.mp
  rw [← n hw hw, ha.scalar W hw, ht.natural]

section Image

variable (r : T.Realization)

/-- Target contains the image of every positive, once it contains the lines. -/
lemma lands (hd : Front D) (F : Frag (J.Pos D) r.cat) (h : Exact (ab _) F)
    (lines : ∀ W ∈ D, ∃ X, Nonempty (IsoA (r.j X) (F (J.line W))))
    (hx : J.Pos D X) : ∃ Z, Nonempty (IsoA (r.j Z) (F X)) := by
  have ret {X Y} (hy : J.Pos D Y) (i : Mor X Y) (p : Mor Y X) (e : i ≫ₐ p = aid X)
      (ih : ∃ Z, Nonempty (IsoA (r.j Z) (F Y))) :
      ∃ Z, Nonempty (IsoA (r.j Z) (F X)) := by
    obtain ⟨_,⟨a⟩⟩ := ih
    apply r.retract (F.map i ≫ₐ a.inv) (a.hom ≫ₐ F.map p)
    rw [Mor.seq_assoc, IsoA.inv_hom_seq, F.split (hy.retract i p e) hy e]
  rcases r.ext_or_ker with ext | ker
  · induction hx with
    | line hw => exact lines _ hw
    | retract hy i p e ih => exact ret hy i p e ih
    | @extension X Y Z hx hz i p s ih jh =>
      obtain ⟨_,⟨a⟩⟩ := ih
      obtain ⟨_,⟨b⟩⟩ := jh
      apply ext (a.hom ≫ₐ F.map i) (F.map p ≫ₐ b.inv)
      exact ShortExactA.of_iso (h.short hx hz s) a.symm (.refl _) b.symm (by simp) (by simp)
  · have sums {W} (hw : W ∈ D) (n : ℕ) :
        ∃ X, Nonempty (IsoA (r.j X) (F (copies (J.line W) n))) := by
      induction n with
      | zero =>
        change ∃ X, Nonempty (IsoA (r.j X) (F 0))
        exact ret (.line hw) 0 0 (by rw [zero_seq, aid_zero]) (lines _ hw)
      | succ n ih =>
        have hv := (J.closed_pos D).copies (.line hw) n
        obtain ⟨_,⟨a⟩⟩ := lines _ hw
        obtain ⟨_,⟨b⟩⟩ := ih
        exact ⟨_, ⟨(r.j.bipIso _ _).trans ((bip.iso a b).trans
          (F.bipIso (.line hw) hv ((J.closed_pos D).bip (.line hw) hv)).symm)⟩⟩
    obtain ⟨W,hw⟩ := hd.ne
    have embed {X} (hx : J.Pos D X) :
        ∃ (Y Z : C) (i : Mor X Y) (p : Mor Y Z) (B : R),
          ShortExactA (F.map i) (F.map p) ∧ J.Pos D Z ∧ Nonempty (IsoA (r.j B) (F Y)) := by
      obtain ⟨n,k,i,Z,p,hz,s⟩ := J.embed hx.vb W
      have hv := hd.add hw (forward_ample.nsmul n)
      have hz' := hx.cok hd ((J.closed_pos D).copies (.line hv) k) hz s
      obtain ⟨_,e⟩ := sums hv k
      exact ⟨_,_,_,_,_, h.short hx hz' s,hz',e⟩
    obtain ⟨_,_,i,p,_,s,hz,⟨a⟩⟩ := embed hx
    obtain ⟨_,_,j,_,_,t,_,⟨b⟩⟩ := embed hz
    have ex : ExactA (F.map i) (F.map p ≫ₐ F.map j) := by
      rw [ExactA.seq_mono t.monic]
      exact s.exact
    apply ker (F.map i ≫ₐ a.inv) (a.hom ≫ₐ (F.map p ≫ₐ F.map j) ≫ₐ b.inv)
      (s.monic.seq a.inv_monic)
    exact ex.of_iso (.refl _) a.symm b.symm (by simp) (by simp)

omit [Laws] in
lemma reflect_iso {B : Diagram d R}
    (h : (A.post r.j).IsoOn (B.post r.j) D) : A.IsoOn B D := by
  obtain ⟨u,v,n,_,e⟩ := h
  choose a ha using fun W => (r.bijective (A W) (B W)).2 (u W)
  apply Diagram.Natural.isoOn (u := a)
  · intro W V hw hv f
    apply (r.bijective _ _).1
    rw [r.j.map_seq, r.j.map_seq, ha, ha]
    exact n hw hv f
  · intro W hw
    obtain ⟨b,hb⟩ := (r.bijective (B W) (A W)).2 (v W)
    refine ⟨b, (r.bijective _ _).1 ?_, (r.bijective _ _).1 ?_⟩
    · rw [r.j.map_seq, ha, hb, r.j.map_aid]
      exact (e W hw).1
    · rw [r.j.map_seq, ha, hb, r.j.map_aid]
      exact (e W hw).2

omit [Laws] in
lemma realize_pen (hd : Front D) (ha : IsCore T D A) : Pen D (A.post r.j) where
  front := hd
  id hw := by simp [Diagram.post, ha.id _ hw]
  comp hu hv hw f g := by simp [Diagram.post, ha.comp hu hv hw]
  add hu hv f g := by simp [Diagram.post, ha.add hu hv]
  short hw i := by
    apply ((r.short_iff _ _).mp (ha.pencil _ hw i)).of_iso (.refl _) (r.j.bipIso _ _) (.refl _)
    · simp [Diagram.post, r.j.bipIso_lift]
    · simp only [Diagram.post]
      rw [← r.j.map_neg, ← r.j.bipIso_desc]
      simp

end Image

/-- Essential surjectivity of restriction to lines. -/
theorem lift_section (J : Deck d C) (hd : Front D) (ht : T.Effective)
    (ha : IsCore T D A) :
    ∃ F : Frag (J.Pos D) R, LinearSection T F ∧ A.IsoOn (J.restrict F) D := by
  obtain ⟨r⟩ := ht.realization
  have pen := realize_pen r hd ha
  obtain ⟨K⟩ := Kan.exists_kan J pen
  have iso : (J.restrict K.pos).IsoOn (A.post r.j) D :=
    K.ε_natural.isoOn (fun _ hw => K.ε_iso pen hw)
  obtain ⟨F,u,v,m,n,e⟩ := K.pos.transport r.j r.bijective
    (fun _ => lands r hd _ (K.exact pen) (fun W hw => ⟨A W, iso.symm.app hw⟩))
  let b X (hx : J.Pos D X) : IsoA (K.pos X) (r.j (F X)) :=
    ⟨_, _, (e _ hx).2, (e _ hx).1⟩
  have iso' : A.IsoOn (J.restrict F) D := reflect_iso r (iso.symm.trans
    (.mk (fun _ hw => b _ (.line hw)) (fun _ _ hw hv _ => n (.line hw) (.line hv) _)))
  have ex : Exact T F := by
    constructor
    intro X Y Z hx hz i p s
    have hy := hx.extension hz s
    exact (r.short_iff _ _).mpr (ShortExactA.of_iso ((K.exact pen).short hx hz s)
      (b X hx) (b Y hy) (b Z hz) (n hx hy i) (n hy hz p))
  exact ⟨F, ex.linear hd ht ha iso', iso'⟩

end OAI.NumberTheory.Langlands.ED.Section
