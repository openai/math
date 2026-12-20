module

public import OAI.NumberTheory.BSD.C06.Transfer.Semantic.Cylinder
public import OAI.NumberTheory.BSD.C06.Transfer.Semantic.SubquotTransport

/-!
# Cells, conditioned models, windows

A cell on d is a pair of Syn cuts lo ≤ hi there.
Its conditioning of M is another model L, given on x by restricting
M(d⊗x) to the cell between lo and hi (extended by cylinder).
This is only up to canonical iso. To avoid casts and simplify
compositions, allow any witness to conditioning, called a window:
a family of partial surjections onto L(x) with domain the upper cut
and kernel the lower cut.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Subquot

variable {C : Stage} {A B X Y D E : C.Obj}

theorem trans_prod (q : A.Subquot X) (p : X.Subquot D)
    (r : B.Subquot Y) (s : Y.Subquot E) :
    (q.trans p).prod (r.trans s) = (q.prod r).trans (p.prod s) := by
  apply ext
  intro a d
  simp only [prod_r, trans_r]
  constructor
  · rintro ⟨⟨x, h, k⟩, y, m, n⟩
    exact ⟨(x,y),⟨h,m⟩,k,n⟩
  · rintro ⟨_,⟨h,m⟩,k,n⟩
    exact ⟨⟨_,h,k⟩,_,m,n⟩

theorem iso_prod (e : A ≅ₒ X) (d : B ≅ₒ Y) :
    (iso e).prod (iso d) = iso (e.prod d) := by
  apply ext
  intro a x
  rw [prod_r, iso_r, iso_r, iso_r]
  symm; exact Prod.ext_iff

theorem sq_iso {e : A ≅ₒ X} {d : B ≅ₒ Y} {f : A ⟶ₒ B} {g : X ⟶ₒ Y}
    (h : d.hom ∘ₒ f = g ∘ₒ e.hom) :
    (iso e).Sq (iso d) f g := by
  intro a x
  change e a = x → d (f a) = g x
  rintro rfl
  exact DFunLike.congr_fun h a

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Subquot

namespace OAI.NumberTheory.BSD.Transfer

open ShaFiniteness ShaFiniteness.AddSeed ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

variable {S : AddSeed}

@[ext]
structure Cell (d : S.Obj) where
  lo : Syn d
  hi : Syn d
  le : lo ≤ hi

namespace Cell

variable {d d' : S.Obj}

def whole (d : S.Obj) : Cell d := ⟨⊥, ⊤, bot_le⟩

@[simp] theorem lo_whole : (whole d).lo = ⊥ := rfl
@[simp] theorem hi_whole : (whole d).hi = ⊤ := rfl

variable {C : Stage} (A : Cell d) (M : S.Model C)

def move (e : d ≅ₚ d') : Cell d' :=
  ⟨Syn.move e A.lo, Syn.move e A.hi, (Syn.move e).monotone A.le⟩

@[simp] theorem lo_move (e : d ≅ₚ d') : (A.move e).lo = Syn.move e A.lo := rfl
@[simp] theorem hi_move (e : d ≅ₚ d') : (A.move e).hi = Syn.move e A.hi := rfl

def mass : ℝ := len (A.hi.eval M) - len (A.lo.eval M)

theorem mass_nonneg : 0 ≤ A.mass M := sub_nonneg.mpr (len_mono (A.le M))

@[simp] theorem mass_whole : (whole d).mass M = (M.obj d).vol := by simp [mass]

@[simp] theorem mass_move (e : d ≅ₚ d') : (A.move e).mass M = A.mass M := by simp [mass]

variable [S.Tensor]

/-- A witness to conditioning at A. -/
structure Window (L : S.Model C) where
  q (x : S.Obj) : (M.obj (d ⊗ₚ x)).Subquot (L.obj x)
  bot (x) : (q x).pull ⊥ = (A.lo.cyl x).eval M
  top (x) : (q x).pull ⊤ = (A.hi.cyl x).eval M
  sq {x y : S.Obj} (f : x ⟶ₚ y) :
    (q x).Sq (q y) (M.map (S.id d ⊗ₘₚ f)) (L.map f)

namespace Window

variable {A M} {L : S.Model C} (w : A.Window M L)
variable {x y : S.Obj}

include w in
theorem rk (f : x ⟶ₚ y) :
    (L.map f).rk =
      gap (((A.hi.cyl x).map (S.id d ⊗ₘₚ f)).eval M) ((A.lo.cyl y).eval M) := by
  rw [Hom.rk_eq, ← show gap (L.map f).range ⊥ = len (L.map f).range from ?_, ← (w.q y).gap_pull,
    (w.sq f).pull_range, w.top, w.bot]
  · rw [sup_comm, gap_sup]
    rfl
  · simp [gap]

include w in
theorem vol (x : S.Obj) : (L.obj x).vol = A.mass (rear M x) := by
  rw [← len_top, ← (w.q x).len_pull, w.top, w.bot]
  rfl

include w in
theorem vol_unit [S.Sized] : (L.obj S.unit).vol = A.mass M := by
  rw [w.vol]
  unfold mass
  rw [← A.hi.naturalIso (rearUnit M), ← A.lo.naturalIso (rearUnit M)]
  simp

include w in
theorem scaleTo [S.Sized] {M' L' : S.Model C} (w' : A.Window M' L') {c : ℝ} (h : M.ScaleTo M' c) :
    L.ScaleTo L' c := ⟨fun f => by rw [w.rk, w'.rk, h.gap]⟩

theorem sqIso (e : x ≅ₚ y) :
    (w.q x).SqIso (w.q y)
      (M.mapIso ((AddSeed.Iso.refl d).tens e)) (L.mapIso e) := by
  refine .of_hom (w.sq e.hom) ?_
  rw [← M.mapIso_symm, ← L.mapIso_symm]
  exact w.sq e.inv

/-! ## Uniqueness -/

theorem exists_iso {L' : S.Model C} (w' : A.Window M L') :
    ∃ e : L.NatIso L', ∀ x, (w.q x).SqIso (w'.q x) (.refl _) (e.app x) := by
  have hex (x) : ∃ i, (w.q x).SqIso (w'.q x) (.refl _) i :=
    ⟨_, (w.q x).sqIso_inducedIso _ _ (by simp [w.bot, w'.bot]) (by simp [w.top, w'.top])⟩
  choose i hi using hex
  exact ⟨⟨i, fun f => ((hi _).hom.comp (w.sq f)).unique ((w'.sq f).comp (hi _).hom)⟩, hi⟩

/-! ## Moving windows -/

def move (e : d ≅ₚ d') : (A.move e).Window M L where
  q x := (Subquot.iso (M.mapIso (e.tens (.refl x))).symm).trans (w.q x)
  bot x := by rw [Subquot.trans_pull, w.bot, Subquot.iso_pull, Obj.Iso.symm_symm]; rfl
  top x := by rw [Subquot.trans_pull, w.top, Subquot.iso_pull, Obj.Iso.symm_symm]; rfl
  sq f := (Subquot.sq_iso ((frontIso M e).symm.naturality f)).vcomp (w.sq f)

theorem move_q (e : d ≅ₚ d') (x) :
    (w.move e).q x = (Subquot.iso (M.mapIso (e.tens (.refl x))).symm).trans (w.q x) := rfl

variable [S.Sized]

private theorem unassoc_cut (Z : Syn d) (x y) :
    (M.mapIso (S.associator d x y)).symm.cut ((Z.cyl (x ⊗ₚ y)).eval M) =
      (Z.cyl x).eval (rear M y) := by
  rw [← Z.cyl_assoc, Syn.eval_move, Obj.Iso.symm_cut_cut]
  rfl

/-- Evaluating the window after sticking an extra factor on the right. -/
def shift (y : S.Obj) : A.Window (rear M y) (rear L y) where
  q x := (Subquot.iso (M.mapIso (S.associator d x y))).trans (w.q (x ⊗ₚ y))
  bot x := by rw [Subquot.trans_pull, w.bot, Subquot.iso_pull, unassoc_cut]
  top x := by rw [Subquot.trans_pull, w.top, Subquot.iso_pull, unassoc_cut]
  sq f := (Subquot.sq_iso ((frontRear M d y).naturality f)).vcomp (w.sq (f ⊗ₘₚ S.id y))

theorem shift_q (y x) :
    (w.shift y).q x =
      (Subquot.iso (M.mapIso (S.associator d x y))).trans (w.q (x ⊗ₚ y)) := rfl

end Window

def wholeWindow (d : S.Obj) : (whole d).Window M (front M d) where
  q _ := .refl _
  bot _ := Subquot.refl_pull _
  top _ := Subquot.refl_pull _
  sq _ := Subquot.sq_refl _

theorem wholeWindow_q (d x) : (wholeWindow M d).q x = .refl (M.obj (d ⊗ₚ x)) := rfl

omit [S.Tensor] in
def map (f : d ⟶ₚ d') : Cell d' :=
  ⟨A.lo.map f, A.hi.map f, Syn.map_mono _ A.le⟩

def Window.map {A : Cell d} {M L : S.Model C} (w : A.Window M L)
    (f : d ⟶ₚ d') (hf : ∀ x, Function.Injective (M.map (f ⊗ₘₚ S.id x))) :
    (A.map f).Window M L where
  q x := (Subquot.mono _ (hf x)).trans (w.q x)
  bot x := by rw [Subquot.trans_pull, Subquot.mono_pull, w.bot]; rfl
  top x := by rw [Subquot.trans_pull, Subquot.mono_pull, w.top]; rfl
  sq g := by
    refine Subquot.Sq.vcomp ?_ (w.sq g)
    intro a b
    simp only [Subquot.mono_r]
    rintro rfl
    exact (frontMap M f).naturality_apply g b

/-! ## Standard window -/

variable [S.Sized]

/-- Conditioning by the cell. -/
@[implicit_reducible]
def grade : S.Model C := (A.lo.boundary M).interval (A.hi.boundary M)

theorem grade_obj (x) : (A.grade M).obj x =
    ((A.lo.cyl x).eval M).interval ((A.hi.cyl x).eval M) := rfl

theorem grade_map {x y : S.Obj} (f : x ⟶ₚ y) : (A.grade M).map f =
    (M.map (S.id d ⊗ₘₚ f)).intervalMap
      ((A.lo.cyl x).eval M) ((A.hi.cyl x).eval M)
      ((A.lo.cyl y).eval M) ((A.hi.cyl y).eval M)
      (A.lo.cyl_respects f M) (A.hi.cyl_respects f M) := rfl

def window : A.Window M (A.grade M) where
  q x := .interval ((A.lo.cyl x).eval M) ((A.hi.cyl x).eval M)
  bot x := by
    rw [Subquot.pull_interval, Cut.pre_bot]
    exact inf_eq_right.mpr (Syn.cyl_mono A.le x M)
  top _ := by rw [Subquot.pull_interval, Cut.pre_top]
  sq f := Subquot.sq_intervalMap _ _ _ _ _ (A.lo.cyl_respects f M) (A.hi.cyl_respects f M)

theorem window_q (x) :
    (A.window M).q x = .interval ((A.lo.cyl x).eval M) ((A.hi.cyl x).eval M) := rfl


section Transport

variable {ι : Type 1} {C : ι → Stage} {D : Stage} {P : Transport C D} [P.Exact]
  {M : ∀ i, S.Model (C i)} {N : S.Model D} (l : P.ModelLink M N)

@[xfer]
def linkGrade : P.ModelLink (fun i => A.grade (M i)) (A.grade N) where
  atObj x := (l.atObj (d ⊗ₚ x)).interval ((A.lo.cyl x).rel l) ((A.hi.cyl x).rel l)
  rel_map {x y} f :=
    (l.rel_map (S.id d ⊗ₘₚ f)).intervalMap
      ((A.lo.cyl x).rel l) ((A.hi.cyl x).rel l)
      ((A.lo.cyl y).rel l) ((A.hi.cyl y).rel l)
      (fun _ => A.lo.cyl_respects f _) (fun _ => A.hi.cyl_respects f _)

@[xfer]
theorem rel_window_q (x : S.Obj) :
    (l.atObj _).relSubquot ((A.linkGrade l).atObj x)
      (fun i => (A.window (M i)).q x) ((A.window N).q x) :=
  ((A.lo.cyl x).rel l).interval_subquot ((A.hi.cyl x).rel l)

end Transport

end Cell

end OAI.NumberTheory.BSD.Transfer
