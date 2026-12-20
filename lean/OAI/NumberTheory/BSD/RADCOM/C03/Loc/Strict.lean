module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.LineStrict
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Red

/-!
# Strict shift action

Shift preserves all additive, tag, subobject and quotient operations
strictly. Reduction also strictly preserves tag.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place
open Sheet Arr Ob

variable {W : Coh} [W.Strict] (v : W.Place) (t : ℝ)
  {A B : W.C.Ob} {U V : W.C.Cut} {f g : W.C.Arr}

instance : (v.shiftMap t).StrictAdd := (v.isLine t).strictAdd
instance : (v.shiftMap t).StrictTag := (v.isLine t).strictTag
instance : (v.shiftMap t).StrictSub := by
  have := (v.bundle_line t).flat.flatCylinder
  exact (v.isLine t).strictSub
instance : (v.shiftMap t).StrictQuot := by
  have := (v.bundle_line t).flat.flatCylinder
  exact (v.isLine t).strictQuot

theorem shift_plus (A B : W.C.Ob) :
    v.shift t (A ⊞ B) = v.shift t A ⊞ v.shift t B :=
  (v.shiftMap t).ob_plusT A B

theorem shiftArr_plus (f g : W.C.Arr) :
    v.shiftArr t (f ⊞ g) = v.shiftArr t f ⊞ v.shiftArr t g :=
  (v.shiftMap t).arr_plusT f g

theorem shiftArr_fst (A B : W.C.Ob) :
    v.shiftArr t (A.fst B) = (v.shift t A).fst (v.shift t B) :=
  (v.shiftMap t).arr_fstT A B

theorem shiftArr_snd (A B : W.C.Ob) :
    v.shiftArr t (A.snd B) = (v.shift t A).snd (v.shift t B) :=
  (v.shiftMap t).arr_sndT A B

theorem shiftArr_inl (A B : W.C.Ob) :
    v.shiftArr t (A.inl B) = (v.shift t A).inl (v.shift t B) :=
  (v.shiftMap t).arr_inlT A B

theorem shiftArr_inr (A B : W.C.Ob) :
    v.shiftArr t (A.inr B) = (v.shift t A).inr (v.shift t B) :=
  (v.shiftMap t).arr_inrT A B

theorem shiftArr_pair (s : f.src = g.src) :
    v.shiftArr t (f.pair g) = (v.shiftArr t f).pair (v.shiftArr t g) :=
  (v.shiftMap t).arr_pairT s

theorem shiftArr_copair (s : f.tgt = g.tgt) :
    v.shiftArr t (f.copair g) = (v.shiftArr t f).copair (v.shiftArr t g) :=
  (v.shiftMap t).arr_copairT s

theorem shift_sub (u : U ≤ A.full) :
    v.shift t (A.sub U) = (v.shift t A).sub (v.shiftCut t U) :=
  (v.shiftMap t).ob_subT u

theorem shiftArr_incl (u : U ≤ A.full) :
    v.shiftArr t (A.incl U) = (v.shift t A).incl (v.shiftCut t U) :=
  (v.shiftMap t).arr_inclT u

theorem shift_quot (u : U ≤ A.full) :
    v.shift t (A.quot U) = (v.shift t A).quot (v.shiftCut t U) :=
  (v.shiftMap t).ob_quotT u

theorem shiftArr_proj (u : U ≤ A.full) :
    v.shiftArr t (A.proj U) = (v.shift t A).proj (v.shiftCut t U) :=
  (v.shiftMap t).arr_projT u

theorem shiftCut_graph (f : W.C.Arr) :
    v.shiftCut t f.graph = (v.shiftArr t f).graph :=
  (v.shiftMap t).cut_graphT f

theorem shiftCut_box (u : U ≤ A.full) (w : V ≤ B.full) :
    v.shiftCut t (A.box B U V) =
      (v.shift t A).box (v.shift t B) (v.shiftCut t U) (v.shiftCut t V) :=
  (v.shiftMap t).cut_boxT u w

theorem shift_tag (A : W.C.Ob) (r) :
    v.shift t (A.tag r) = (v.shift t A).tag r :=
  (v.shiftMap t).ob_tagT A r

theorem shiftArr_enter (A : W.C.Ob) (r) :
    v.shiftArr t (A.enter r) = (v.shift t A).enter r :=
  (v.shiftMap t).arr_enterT A r

theorem redArr_enter (h) (A : W.C.Ob) (r) :
    v.redArr h (A.enter r) = (v.red h A).enter r := by
  rcases lt_or_ge h 0 with n|p
  · rw [v.redArr_of_neg n, v.red_of_neg n]
  have on := v.redArr_on h (enter_on A r)
  have i := v.iso_redArr h (iso_enter A r)
  apply W.force_enter on i
  · have k : W.Tor ((v.red h A).tag r) :=
      (v.tor_red p A).of_epi (enter_on ..) (epi_enter ..)
    rw [← W.η.arr_enterT, k.eta_arr_zero (tgt_enter ..),
      (v.tor_red p _).eta_arr_zero on.tgt, on.src, src_enter]
  · intro n
    rw [v.roof_red h n, v.roof_red h ((W.bundle_iso on i).not.mp n),
      src_comp, src_comp]
    obtain ⟨s, eq⟩ := W.roof_tag A r
    refine ⟨s, ?_⟩
    rw [comp_assoc, eq, ← comp_assoc (v.redArr h _),
      v.redArr_reduce h (enter_on ..), comp_assoc]

theorem red_tag (h) (A : W.C.Ob) (r) :
    v.red h (A.tag r) = (v.red h A).tag r := by
  simpa using congrArg Arr.tgt (v.redArr_enter h A r)

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
