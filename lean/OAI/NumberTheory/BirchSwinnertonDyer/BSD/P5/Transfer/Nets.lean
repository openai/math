module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Buoy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.Model.Puncture

/-!
# The finite prefix sequence

A high pole gives a split exact sequence
  E → B → P,
where B is all open bands from the pole bound to depth j,
and P the prefix through that cut. We present B as the image
of a window mask on the local streams, and P by the prefix mask.
The inclusion and quotient are `R` and `cross`. They have components
read and boundary in band coordinates. See especially
`R_cross`, `R_r`, `s_cross` and `total`.

This is a truncation of the split exact sequence with B up to
unbounded depth and P the full port. The chosen retraction already
depends only on the truncated bands. We package this and the rest
of the splitting data in Net.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol CategoryTheory Panel

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
variable {I J : Type} {T : Profile I}

open P4 Wide Laurent
variable {V : Type} {h : V → ℝ} {s : Sea T h}
  {X : Sounding C s} {x : Caps s} {p j : Cut T}

/-- Truncation deep enough to reach every band. -/
def Caps.Visible (x : Caps s) (j : Cut T) : Prop :=
  ∀ i v, -x.pick i v ≤ j i

namespace Buoy

variable (M : Buoy X) (hx : X.High x)

abbrev face (j : Cut T) := M.Y.pref j

structure Net (hx : X.High x) where
  r : M.L ⟶ X.E x
  s : M.Y ⟶ M.L
  expand_r : M.expand hx ≫ r = 𝟙 _
  s_canvas : s ≫ M.canvas x = s
  s_proj : s ≫ M.proj = 𝟙 _
  add : r ≫ M.expand hx + M.canvas x ≫ M.proj ≫ s = M.canvas x
  canvas_r : M.canvas x ≫ r = r
  pref_r {j : Cut T} (hd : M.Past j) : M.L.pref j ≫ r = r
  pref_s {j : Cut T} (hd : M.Past j) (vis : x.Visible j) :
    M.face j ≫ s ≫ M.L.pref j = s ≫ M.L.pref j

attribute [reassoc] Net.expand_r Net.s_canvas Net.s_proj Net.canvas_r Net.pref_r Net.pref_s

include hx in
private theorem edge (i : I) :
    (M.model i).Edge (x.pole i) (fun v => -x.pick i v) where
  high := hx i
  closed _ hv := x.closed i hv
  edge _ := by simp

private theorem has_net : Nonempty (M.Net hx) := by
  let t i := (M.model i).tailSplit (X.frame i) (M.edge hx i)
  have ht : Splitting.LiteralTame (tameSys C) T t :=
    M.tame.tailSplit X.tame x.small (M.edge hx)
  refine ⟨⟨enter _ (called_right ((DSeq.Tame.proj M.tame.LA _).comp ht.r)),
    enter _ (called_drop (ht.s.comp (.incl M.tame.LA _))
      (((Moderate.const T 2).mul (M.tame.cost x.small (M.edge hx))).add (.const T 0))
      (fun i => ((M.model i).tailSplit_s_drop (X.frame i) (M.edge hx i)).comp
        (DSeq.incl_drop _ _))), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine lit_ext (fun i => ?_)
    rw [comp_mat,expand_mat,enter_mat,id_lit,← DSeq.mat_comp,← Category.assoc]
    exact congrArg DSeq.Hom.mat (t i).i_r
  · refine lit_ext (fun i => ?_)
    rw [comp_mat,enter_mat,canvas,mask_lit,← DSeq.mat_comp,Category.assoc,DSeq.incl_mask]
  · refine lit_ext (fun i => ?_)
    rw [comp_mat,enter_mat,proj_mat,id_lit,← DSeq.mat_comp,Category.assoc]
    exact congrArg DSeq.Hom.mat (t i).s_p
  · refine lit_ext (fun i => ?_)
    simp only [add_mat,comp_mat,enter_mat,expand_mat,canvas,mask_lit,proj_mat,
      ← DSeq.mat_comp,← DSeq.mat_add,lit_eq]
    let L := (X.wide i).LA (s.s i)
    have a := ((t i).into (L.proj _)) =≫ L.incl _
    simp only [L, Preadditive.add_comp,Category.assoc,Model.tailIn_incl,Model.tailOut,
      DSeq.proj_incl_assoc,DSeq.proj_incl] at a
    simpa only [Category.assoc] using! a
  · refine lit_ext (fun i => ?_)
    rw [comp_mat,enter_mat,canvas,mask_lit,← DSeq.mat_comp,DSeq.mask_proj_assoc]
  · intro j hd
    refine lit_ext (fun i => ?_)
    rw [comp_mat,enter_mat,pref_lit,← DSeq.mat_comp,lit_eq]
    apply DSeq.ιCore_ext
    intro z
    by_cases h : z.2 < j i
    · rw [DSeq.ιCore_mask_assoc _ _ h]
    rw [DSeq.ιCore_mask_zero_assoc _ _ h,Limits.zero_comp]
    by_cases g : (M.model i).here (fun v => -x.pick i v) z
    · rw [DSeq.ιCore_proj_assoc _ _ g]
      exact ((M.model i).tailSplit_r_tail (X.frame i) _ z
        ((hd i).trans (le_of_not_gt h)) g).symm
    · rw [DSeq.ιCore_proj_zero_assoc _ _ g,Limits.zero_comp]
  · intro j hd vis
    refine lit_ext (fun i => ?_)
    rw [comp_mat,comp_mat,enter_mat,face,pref_lit,pref_lit,← DSeq.mat_comp,
      ← DSeq.mat_comp,lit_eq]
    apply DSeq.Hom.Allows.mask_head
    exact ((M.model i).tailSplit_s_allows (X.frame i) _
      ((M.model i).pos.trans_le (hd i)) (vis i)).comp ((DSeq.incl_drop _ _).allows (by simp))

@[no_expose] def net (hx : X.High x) : M.Net hx := Classical.choice (M.has_net hx)

/-! The finite prefix sequence. -/

def win (x : Caps s) (j : Cut T) := M.canvas x ≫ M.L.pref j

def R (hx : X.High x) (j : Cut T) : X.E x ⟶ M.L := M.expand hx ≫ M.L.pref j

def cross (x : Caps s) (j : Cut T) : M.L ⟶ M.Y :=
  M.win x j ≫ M.proj ≫ M.face j

theorem win_eq (x j) :
    M.win x j = M.L.mask (fun i z => -x.pick i z.1 ≤ z.2 ∧ z.2 < j i) :=
  mask_mask ..

@[reassoc] theorem win_win (x j) :
    M.win x j ≫ M.win x j = M.win x j := by rw [win_eq,mask_idem]

@[reassoc] theorem win_cross (x j) :
    M.win x j ≫ M.cross x j = M.cross x j := by rw [cross,win_win_assoc]

@[reassoc] theorem expand_win (j) :
    M.expand hx ≫ M.win x j = M.R hx j := by rw [win,expand_canvas_assoc,R]

@[reassoc] theorem R_win (j) :
    M.R hx j ≫ M.win x j = M.R hx j := by rw [← expand_win,Category.assoc,win_win]

@[reassoc] theorem pref_proj (hd : M.Past j) :
    M.L.pref j ≫ M.proj ≫ M.face j = M.proj ≫ M.face j := by
  refine lit_ext (fun i => ?_)
  rw [comp_mat,comp_mat,proj_mat,face,pref_lit,pref_lit,← DSeq.mat_comp,← DSeq.mat_comp,
    lit_eq]
  exact ((M.model i).proj_allows (hd i)).mask_head

theorem cross_eq (hd : M.Past j) (x) :
    M.cross x j = M.canvas x ≫ M.proj ≫ M.face j := by
  rw [cross,win,Category.assoc,pref_proj M hd]

@[reassoc] theorem R_cross (hd : M.Past j) :
    M.R hx j ≫ M.cross x j = 0 := by
  rw [cross,R_win_assoc,R,Category.assoc,pref_proj M hd,
    expand_proj_assoc,Limits.zero_comp]

namespace Net
variable {M hx} (N : M.Net hx)

@[reassoc] theorem win_r (hd : M.Past j) :
    M.win x j ≫ N.r = N.r := by rw [win,Category.assoc,N.pref_r hd,canvas_r]

@[reassoc] theorem R_r (hd : M.Past j) :
    M.R hx j ≫ N.r = 𝟙 _ := by rw [R,Category.assoc,N.pref_r hd,expand_r]

def lift (j : Cut T) := N.s ≫ M.L.pref j

@[reassoc] theorem lift_win (j) :
    N.lift j ≫ M.win x j = N.lift j := by
  have : N.lift j = N.s ≫ M.win x j := by rw [win,s_canvas_assoc,lift]
  rw [this,Category.assoc,win_win]

@[reassoc] theorem s_cross (hd : M.Past j) :
    N.lift j ≫ M.cross x j = M.face j := by
  rw [cross,lift_win_assoc,lift,Category.assoc,pref_proj M hd,s_proj_assoc]

theorem total (hd : M.Past j) (vis : x.Visible j) :
    N.r ≫ M.R hx j + M.cross x j ≫ N.lift j = M.win x j := by
  rw [R,M.cross_eq hd,lift,Category.assoc,Category.assoc,N.pref_s hd vis,win]
  simpa only [Preadditive.add_comp,Category.assoc] using N.add =≫ M.L.pref j

end Net

/-! Components. -/

section
variable (v : s.Channel)

def each (p j : Cut T) : X.B v (-p) j ⟶ M.L := M.raw v _ _ ≫ M.wire v
def hit (p j : Cut T) : M.L ⟶ X.B v (-p) j := M.tap v ≫ M.take v _ _

@[reassoc] theorem wire_tap : M.wire v ≫ M.tap v = 𝟙 _ := by
  refine lit_ext (fun i => ?_)
  rw [comp_mat,wire,tap,wire_mat,tap_mat,Mat.inj_proj_self,id_mat]
  rfl

@[reassoc] theorem each_hit (p j) : M.each v p j ≫ M.hit v p j = 𝟙 _ := by
  rw [each,hit,Category.assoc,wire_tap_assoc,raw_take]

variable (hp : ∀ i, x.pick i (v i) = p i)
include hp

@[reassoc] theorem wire_win (j) :
    M.wire v ≫ M.win x j = M.take v (-p) j ≫ M.each v p j := by
  rw [each,take_raw_assoc,win_eq,tail,pref,mask_mask_assoc]
  refine mat_ext (fun i y z => ?_)
  rw [comp_mask,mask_comp]
  obtain rfl|h := eq_or_ne y ⟨v i,z⟩
  · rw [hp]; rfl
  rw [wire,wire_mat,Mat.inj_ne _ _ h]
  simp

@[reassoc] theorem win_tap (j) :
    M.win x j ≫ M.tap v = M.hit v p j ≫ M.raw v (-p) j := by
  rw [hit,Category.assoc,take_raw,win_eq,tail,pref,mask_mask]
  refine mat_ext (fun i y z => ?_)
  rw [comp_mask,mask_comp]
  obtain rfl|h := eq_or_ne z ⟨v i,y⟩
  · rw [hp]; rfl
  rw [tap,tap_mat,Mat.proj_ne _ _ h]
  simp

@[reassoc] theorem each_win (j) : M.each v p j ≫ M.win x j = M.each v p j := by
  rw [each,Category.assoc,M.wire_win v hp,raw_take_assoc,each]

@[reassoc] theorem win_hit (j) : M.win x j ≫ M.hit v p j = M.hit v p j := by
  rw [hit,M.win_tap_assoc v hp,raw_take,Category.comp_id,hit]

@[reassoc] theorem each_cross (j) :
    M.each v p j ≫ M.cross x j = M.boundary v p j := by
  rw [cross,M.each_win_assoc v hp,each,boundary,project,Category.assoc,
    Category.assoc,face]

@[reassoc] theorem R_hit (j) :
    M.R hx j ≫ M.hit v p j =
    X.read v (k := -p) j hx (by simp [hp]) := by
  rw [← expand_win,Category.assoc,M.win_hit v hp,hit,← Category.assoc,← ex,ex_take]

end

end Buoy

section
variable {F G L : Panel C T}

/-- Split quotient presentation of the image of an idempotent. -/
structure Cleaves (i : F ⟶ G) (d : G ⟶ L) (p : L ⟶ L) : Prop where
  stable : d ≫ p = d
  kill : i ≫ d = 0
  split : ∃ r s, i ≫ r = 𝟙 _ ∧ s ≫ d = p ∧ r ≫ i + d ≫ s = 𝟙 G

/-- Induce the requested projector. -/
theorem Cleaves.adjust {i : F ⟶ G} {d : G ⟶ L} {p : L ⟶ L}
    (h : Cleaves i d p)
    (q : G ⟶ F) (hQ : i ≫ q = 𝟙 _) :
    ∃ t : L ⟶ G, t ≫ d = p ∧ p ≫ t = t ∧
      d ≫ t = 𝟙 _ - q ≫ i := by
  obtain ⟨r,s,_,a,b⟩ := h.split
  have pid : p ≫ p = p := by
    calc
      _ = (s ≫ d) ≫ p := by rw [a]
      _ = p := by rw [Category.assoc,h.stable,a]
  refine ⟨p ≫ s ≫ (𝟙 _ - q ≫ i), ?_, by rw [← Category.assoc,pid], ?_⟩
  · rw [Category.assoc, Category.assoc, Preadditive.sub_comp,Category.id_comp,
      Category.assoc,h.kill,Limits.comp_zero,sub_zero,a,pid]
  · rw [reassoc_of% h.stable,← Category.assoc,
      show d ≫ s = 𝟙 _ - r ≫ i from eq_sub_of_add_eq' b]
    rw [Preadditive.sub_comp,Category.id_comp,Category.assoc,Preadditive.comp_sub i]
    rw [Category.comp_id,reassoc_of% hQ,sub_self,Limits.comp_zero,sub_zero]
end

namespace Buoy
variable (M : Buoy X)

@[reassoc] theorem hit_each (v : s.Channel) (hp : ∀ i, x.pick i (v i) = p i)
    (hs : ∀ i w, w ≠ v i → j i = -x.pick i w) :
    M.hit v p j ≫ M.each v p j = M.win x j := by
  refine lit_ext (fun i => ?_)
  let W := Model.Single.frame (M.coords i) (v i) ((-p) i) (j i)
  have a : (M.hit v p j).mat i = W.window.mat := rfl
  have b : (M.each v p j).mat i = W.lift.mat := rfl
  rw [comp_mat,a,b,← DSeq.mat_comp,W.mask,win_eq,mask_lit,lit_eq]
  refine congrArg ((X.wide i).LA (s.s i)).mask (funext ?_)
  rintro ⟨w,z⟩
  apply propext
  change (w = _ ∧ -p i ≤ z ∧ z < j i) ↔ (-x.pick i w ≤ z ∧ z < j i)
  obtain rfl|hne := eq_or_ne w (v i)
  · simp [hp]
  · simp only [hne,false_and,false_iff]
    rw [hs i _ hne]
    exact fun h => h.2.not_ge h.1

theorem cleaves (v : s.Channel) (hp : ∀ i, x.pick i (v i) = p i)
    (hs : ∀ i w, w ≠ v i → j i = -x.pick i w)
    (hd : M.Past j) (vis : x.Visible j) (hx : X.High x) :
    Cleaves (X.read v (k := -p) j hx (by simp [hp])) (M.boundary v p j) (M.face j) := by
  constructor
  · simp only [boundary,face,Category.assoc,pref_idem]
  · rw [← M.R_hit hx v hp,← M.each_cross v hp,Category.assoc,
      M.hit_each_assoc v hp hs,win_cross,M.R_cross hx hd]
  · let N := M.net hx
    refine ⟨M.each v p j ≫ N.r,N.lift j ≫ M.hit v p j,?_,?_,?_⟩
    · rw [← M.R_hit hx v hp,Category.assoc,M.hit_each_assoc v hp hs,
        N.win_r hd,N.R_r hd]
    · rw [← M.each_cross v hp,Category.assoc,M.hit_each_assoc v hp hs,
        win_cross,N.s_cross hd]
    · have e := M.each v p j ≫= N.total hd vis =≫ M.hit v p j
      rw [← M.R_hit hx v hp, ← M.each_cross v hp]
      simpa only [Preadditive.comp_add,Preadditive.add_comp,Category.assoc,
        M.win_hit v hp,each_hit] using e

private lemma single_other (p j : Cut T) (i) (w) (h : w ≠ s.arch i) :
    j i = -(s.triple p (-j) (-j)).pick i w := by
  have a : w.val ≠ (s.arch i).val := fun e => h (Subtype.ext e)
  simp [Caps.pick,Caps.pickAt,a]

theorem single (hd : M.Past j) (hp : -p ≤ j)
    (hx : X.High (s.triple p (-j) (-j))) :
    Cleaves (X.readA hx j) (M.boundary s.arch p j) (M.face j) := by
  refine M.cleaves s.arch (p := p) (Caps.pick_arch _) (single_other p j) hd ?_ hx
  intro i w
  obtain rfl|h := eq_or_ne w (s.arch i)
  · rw [Caps.pick_arch]; exact hp i
  · exact le_of_eq (single_other p j i w h).symm

end Buoy
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
