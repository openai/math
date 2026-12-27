module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.State
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Triple

/-!
# Primitive data for the snake links

`Deck`: bundles and wires with triangle / disjoint-square relations
(read on any smaller slot). This yields single systems, pair spans,
and triple data.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

/-- Disjoint vertex sets; for two edges. -/
structure Skew (e f : Edge ℝ) : Prop where
  tt : e.1 ≠ f.1
  th : e.1 ≠ f.2
  ht : e.2 ≠ f.1
  hh : e.2 ≠ f.2

lemma Skew.symm {e f} (h : Skew e f) : Skew f e :=
  ⟨h.tt.symm,h.ht.symm,h.th.symm,h.hh.symm⟩

lemma Ahead.skew {I J : Finset ℝ} (p : Ahead I J) {i i' j j'}
    (hi : i ∈ I) (hi' : i' ∈ I) (hj : j ∈ J) (hj' : j' ∈ J) :
    Skew (i,i') (j,j') :=
  ⟨(p hi hj).ne,(p hi hj').ne,(p hi' hj).ne,(p hi' hj').ne⟩

/-- Guarded triangle, either composition order. -/
inductive Theme.Turn (T : Theme) : Edge ℝ → Edge ℝ → Edge ℝ → Prop
  | horn {x y z} : T.scene.guard (x,z) (y,z) (x,y) → Turn T (x,y) (y,z) (x,z)
  | horn' {x y z} : T.scene.guard (x,z) (y,z) (x,y) → Turn T (y,z) (x,y) (x,z)
  | span {x y z} : T.scene.guard (x,y) (y,z) (x,z) → Turn T (x,y) (y,z) (x,z)
  | span' {x y z} : T.scene.guard (x,y) (y,z) (x,z) → Turn T (y,z) (x,y) (x,z)

/-- System of bundles on marking states. -/
structure Deck (T : Theme) (s : Finset ℝ) (C : Type*) [Category* C] [Abelian C] where
  v : State T s → Bundle T.scene C
  play {e σ τ} : Run e σ τ → On [e] (v σ) (v τ)
  tri {e f g} (t : T.Turn e f g) {σ τ υ : State T s}
    (b : Bend σ.arity τ.arity υ.arity)
    {l : Run e σ τ} {m : Run f τ υ} {n : Run g σ υ}
    {F} {he : T.scene.Covers F [e]} {hf : T.scene.Covers F [f]} {hg : T.scene.Covers F [g]} :
    (play l).ar F he ≫ (play m).ar F hf = (play n).ar F hg
  sq {e f} (p : Skew e f) {σ τ τ' υ : State T s}
    (b : Bend σ.arity τ.arity υ.arity)
    (b' : Bend σ.arity τ'.arity υ.arity)
    {l : Run e σ τ} {m : Run f τ υ} {l' : Run f σ τ'} {m' : Run e τ' υ}
    {F} {he : T.scene.Covers F [e]} {hf : T.scene.Covers F [f]} :
    (play l).ar F he ≫ (play m).ar F hf = (play l').ar F hf ≫ (play m').ar F he

namespace Deck

variable {T : Theme} {s K : Finset ℝ} {C : Type*} [Category* C] [Abelian C]

/-- Single positive markings on `K`. -/
abbrev pos (D : Deck T s C) (u : K ⊆ T.posLists) (v : K ⊆ s) :
    PosSys T.scene C K where
  v hx := D.v (.pos ⟨u hx,v hx⟩)
  t _ _ lt := D.play (.pos lt)
  guard _ _ _ hx hy hz := T.pos_guard (u hx) (u hy) (u hz)
  tri hx hy hz xy yz _ _ _ _ :=
    by apply D.tri (.horn (T.pos_guard (u hx) (u hy) (u hz) xy yz)); exact .first

abbrev l (D : Deck T T.L C) : PosSys T.scene C T.L := D.pos T.L_pos (Finset.Subset.refl _)
abbrev b (D : Deck T T.B C) : PosSys T.scene C T.B := D.pos T.B_pos (Finset.Subset.refl _)

abbrev a (D : Deck T T.A C) : NegSys T.scene C T.A where
  v ha := D.v (.a ha)
  t _ _ lt := D.play (.neg lt)
  guard := @Theme.neg_guard T
  tri hx hy hz xy yz _ _ _ _ := by apply D.tri (.horn' (T.neg_guard hx hy hz xy yz)); exact .first

abbrev vac (D : Deck T s C) := D.v .vac

lemma guardL (T : Theme) : T.scene.Tri T.L :=
  fun _ _ _ hx hy hz => T.pos_guard (T.L_pos hx) (T.L_pos hy) (T.L_pos hz)

lemma guardA (T : Theme) : T.scene.Tri T.A := @Theme.neg_guard T

lemma guardB (T : Theme) : T.scene.Tri T.B :=
  fun _ _ _ hx hy hz => T.pos_guard (T.B_pos hx) (T.B_pos hy) (T.B_pos hz)

section BA
variable (D : Deck T T.BA C)

abbrev ba : NGrid T.scene C T.A T.B where
  disj := T.trio.ab.disjoint
  guardIn := guardA T
  guardOut := guardB T
  row hi :=
    { v := fun ha => D.v (.ba' hi ha)
      guard := guardA T
      t := fun _ _ lt => D.play (.baA lt)
      tri := fun ha hb hc ab bc _ _ _ _ => by
        apply D.tri (.horn' (guardA T ha hb hc ab bc)); exact .first }
  t hi hj ij :=
    { v := fun _ => D.play (.baB ij)
      sq := fun ha hb _ _ _ _ => by
        apply D.sq (T.trio.ab.skew ha hb hi hj).symm <;> exact .first }
  tri hi hj hk ij jk _ _ _ _ _ _ := by
    apply D.tri (.horn (guardB T hi hj hk ij jk)); exact .first

abbrev coeval : Coeval D.ba (PosSys.const D.vac (guardB T)) where
  cap hi :=
    { t := fun _ => D.play .eta
      guard := fun ha hb ab => T.aab ha hb ab hi
      tri := fun ha hb ab _ _ _ _ => by
        apply D.tri (.horn' (T.aab ha hb ab hi)); exact .second }
  guard := T.abb
  mix hi hj ij ha _ _ _ _ := by
    change _ = 𝟙 _ ≫ _
    rw [Category.id_comp]
    apply D.tri (.span (T.abb hi hj ij ha)); exact .second

end BA

section AL
variable (D : Deck T T.AL C)

abbrev al : PGrid T.scene C T.L T.A where
  disj := T.trio.la.disjoint
  guardIn := guardL T
  guardOut := guardA T
  row ha :=
    { v := fun hx => D.v (.al' ha hx)
      guard := guardL T
      t := fun _ _ lt => D.play (.alL lt)
      tri := fun hx hy hz xy yz _ _ _ _ => by
        apply D.tri (.horn (guardL T hx hy hz xy yz)); exact .first }
  t ha hb ab :=
    { v := fun _ => D.play (.alA ab)
      sq := fun hx hy _ _ _ _ => by
        apply D.sq (T.trio.la.skew hx hy ha hb).symm <;> exact .first }
  tri ha hb hc ab bc _ _ _ _ _ _ := by
    apply D.tri (.horn' (guardA T ha hb hc ab bc)); exact .first

abbrev eval : Eval D.al (NegSys.const D.vac (guardA T)) where
  cap ha :=
    { t := fun _ => D.play .ev
      guard := fun hx hy xy => T.lla hx hy xy ha
      tri := fun hx hy xy _ _ _ _ => by
        apply D.tri (.horn (T.lla hx hy xy ha)); exact .first }
  guard := T.laa
  mix ha hb ab hx _ _ _ _ := by
    change _ = _ ≫ 𝟙 _
    rw [Category.comp_id]
    apply D.tri (.span' (T.laa ha hb ab hx)); exact .first

end AL

section BAL
variable (D : Deck T T.all C) {i : ℝ}

abbrev triRow (hi : i ∈ T.B) : PGrid T.scene C T.L T.A where
  disj := T.trio.la.disjoint
  guardIn := guardL T
  guardOut := guardA T
  row ha :=
    { v := fun hx => D.v (.tri' hi ha hx)
      guard := guardL T
      t := fun _ _ lt => D.play (.triL lt)
      tri := fun hx hy hz xy yz _ _ _ _ => by
        apply D.tri (.horn (guardL T hx hy hz xy yz)); exact .first }
  t ha hb ab :=
    { v := fun _ => D.play (.triA ab)
      sq := fun hx hy _ _ _ _ => by
        apply D.sq (T.trio.la.skew hx hy ha hb).symm <;> exact .first }
  tri ha hb hc ab bc _ _ _ _ _ _ := by
    apply D.tri (.horn' (guardA T ha hb hc ab bc)); exact .first

abbrev triEval (hi : i ∈ T.B) : Eval (D.triRow hi)
    (NegSys.const (D.v (.pos' (T.B_pos hi))) (guardA T)) where
  cap ha :=
    { t := fun _ => D.play .evB
      guard := fun hx hy xy => T.lla hx hy xy ha
      tri := fun hx hy xy _ _ _ _ => by
        apply D.tri (.horn (T.lla hx hy xy ha)); exact .first }
  guard := T.laa
  mix ha hb ab hx _ _ _ _ := by
    change _ = _ ≫ 𝟙 _
    rw [Category.comp_id]
    apply D.tri (.span' (T.laa ha hb ab hx)); exact .first

end BAL

variable (D : Deck T T.all C)

abbrev triple : Triple T.scene C T.L T.A T.B where
  la := T.trio.la.disjoint
  ab := T.trio.ab.disjoint
  lb hx hi := T.trio.lb hx hi
  ga := guardA T
  aab := T.aab
  abb := T.abb
  lab := T.lab
  joint := D.pos (Finset.Subset.refl _) T.pos_all
  row := D.triRow
  ev := D.triEval
  t hi hj ij _ :=
    { v := fun _ => D.play (.triB ij)
      sq := fun hx hy _ _ _ _ => by
        apply D.sq (T.trio.lb.skew hx hy hi hj).symm <;> exact .first }
  co hi ha :=
    { v := fun _ => D.play .etaL
      sq := fun hx hy _ _ _ _ => by
        have h := T.trio.la.union_right T.trio.lb
        apply D.sq (h.skew hx hy (T.A_BA ha) (T.B_BA hi)).symm
        · exact .second
        · exact .first }
  t_tri hi hj hk ij jk _ _ _ _ _ _ := by
    apply D.tri (.horn (guardB T hi hj hk ij jk)); exact .first
  t_sq hi hj _ ha hb _ _ _ _ _ := by
    apply D.sq (T.trio.ab.skew ha hb hi hj).symm <;> exact .first
  t_ev hi hj _ ha hx _ _ _ := by
    have h := T.trio.lb.union_left T.trio.ab
    apply D.sq (h.skew (T.L_AL hx) (T.A_AL ha) hi hj).symm
    · exact .first
    · exact .second
  co_a hi ha hb ab _ _ _ _ _ := by
    apply D.tri (.horn' (T.aab ha hb ab hi)); exact .second
  co_b hi hj ij ha _ _ _ _ _ := by
    apply D.tri (.span (T.abb hi hj ij ha)); exact .second
  snake hi ha hx _ _ _ _ := by
    apply D.tri (.span' (T.lab hx ha hi)); exact .snake

end Deck
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
