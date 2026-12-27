module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Test.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalClosure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.MacroGlobal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Voice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Iso

/-!
# Naturality and the effective column on a band
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Seed.Voice

open P2 P3 Columns Log SharedCat _root_.CategoryTheory CategoryTheory Category Limits Preadditive

variable {R : Realization} [R.World] {p : Nat.Primes}
    (S : Sense R p Unit) (v : Voice) (D : Pole)

/-- If also the reverse rows act on sensors, the effective
    columns jointly split. -/
lemma epi_alpha (h : ∀ j : v.m, S.Rings v.w 1 (Coord.row ℤ j)) :
    Epi (v.alpha S D) := by
  let f (j : v.m) := S.chordX v.w 1 (Coord.row ℤ j)
  have rf (j) : S.Writes (WKey.InArch ∅) (ps := []) (f j)
      (fun _ => (Coord.row ℤ j).castInt ℤ_[p]) := by
    have a : (WAtom.coeff v.w 1 (Coord.row ℤ j)).op.Heard S [] := ⟨h j,by simp⟩
    exact a.writes _ (by simp)
  have rc (j) : S.Writes (WKey.InArch ∅) (ps := []) (v.sing S j).nat
      (fun _ => Coord.col ℤ_[p] j) := by
    have a : (v.op j).Heard S [] := ⟨v.ready S j, by simp [op]⟩
    exact a.writes (by simp [op]) (by simp [op])
  have e : ∑ j, f j ≫ (v.sing S j).nat = 𝟙 _ :=
    (Sense.Writes.sum (fun j => (rf j).comp (rc j)) _).eq .id
      (S.accurate_arch (ps := []) (fun _ h => nomatch h)) (by intro _ _; simp)
  refine @IsSplitEpi.epi _ _ _ _ _ ?_
  refine IsSplitEpi.mk' ⟨Amp.col (sensor S) v.m
    (fun j => (view S D).map (f j) ≫ (door S D).inv), ?_⟩
  have : (view S D).Additive := ⟨(S.screenF D).map_add⟩
  rw [Amp.col,sum_comp,← (view S D).map_id,← e,Functor.map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [assoc,pin_alpha,assoc,Iso.inv_hom_id_assoc,(view S D).map_comp]

end BSD.P4.Seed.Voice

namespace BSD.P4.Mixed.Test
open P2 P3 Columns Log Seed _root_.CategoryTheory CategoryTheory Category Limits SharedCat
open scoped _root_.Matrix
variable {R : Realization} [R.World] (u : Test R)

abbrev room := focus R u.r.x u.p u.n

private lemma pole : (0 : Odd.Backdrop).pole = 0 := Pole.uniform_zero

omit [R.World] in
lemma dover : (0 : Odd.Backdrop).atDepth u.r.s = u.r.D := by
  simp [Odd.Backdrop.atDepth,pole,Band.D,Band.s,Pole.H]

omit [R.World] in
lemma atPane : File u.p (AP u.r.s u.r.t) u.r.D := by
  rw [← u.dover]
  exact file_atDepth ..

variable (a b : UW)

abbrev slide := peek u.room (u.r.w a) u.r.s u.r.t u.r.D

lemma plate : u.V a = imageSubobject (u.slide a) :=
  R.plate_read (unitBlock u.r.x) u.p u.n (u.r.w a) u.atPane

abbrev rolls (M : Matrix b.ι a.ι ℤ) := u.room.Rings (u.r.w a) (u.r.w b) M

lemma alpha (A : Primary) :
    imageSubobject ((Voice.mk A u.r.c).alpha u.room u.r.D ≫ u.slide (.plus A)) = u.J A.obj :=
  congrArg (fun f => imageSubobject f) (Voice.alpha_peek u.room ⟨A,u.r.c⟩ u.atPane le_rfl)

lemma effective (A : Primary) :
    u.J A.obj ≤ u.V (.plus A) := by
  rw [u.plate,← u.alpha]
  exact imageSubobject_comp_le ..

lemma full (A : Primary) (hw : A.obj.DRWeights 0 0) :
    u.V (.plus A) = u.J A.obj := by
  have epi : Epi ((Voice.mk A u.r.c).alpha u.room u.r.D) :=
    Voice.epi_alpha _ _ _ fun _ =>
      (WOp.weights_avail (.atom (.plus A) ()) (1 : WW Unit) () u.r.c hw
        (.trivial _) _).ready _
  rw [u.plate,← u.alpha,Subobject.image_comp,
      Subobject.image_eq_top_iff.mpr epi,Subobject.push_top]

/-! Naturality -/

abbrev chord (M : Matrix b.ι a.ι ℤ) := u.room.chordX (u.r.w a) (u.r.w b) M

abbrev echo (M : Matrix b.ι a.ι ℤ) :=
  (u.room.screenF u.r.D).map (u.chord a b M)

section
variable (f : Matrix b.ι a.ι ℤ) (hf : a.coeff.IsKEquivariant b.coeff f)
include hf

lemma rolls_k : u.rolls a b f :=
  (WOp.geo_avail a b () u.r.c hf.geo).ready _

lemma square_k :
    u.slide a ≫ u.mat f = u.echo a b f ≫ u.slide b := by
  refine u.room.slide_chord_k (w := u.r.w a) (x := u.r.w b)
    f ?_ (u.rolls_k a b _ hf) u.atPane
  intro p g hg
  erw [WW.coeff_act_focus,WW.coeff_act_focus]
  exact hf p g hg

lemma natural :
    (u.V a).push (u.mat f) ≤ u.V b := by
  erw [u.plate, u.plate, ← Subobject.image_comp, u.square_k a b f hf]
  exact imageSubobject_comp_le ..

end
variable (f : a.coeff ⟶ b.coeff)

lemma rolls_map : u.rolls a b f.matrix :=
  u.rolls_k a b _ f.isEquivariant.isKEquivariant

lemma square :
    u.slide a ≫ u.mat f.matrix = u.echo a b f.matrix ≫ u.slide b :=
  u.square_k a b _ f.isEquivariant.isKEquivariant

end BSD.P4.Mixed.Test

end OAI.NumberTheory.BirchSwinnertonDyer
