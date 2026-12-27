module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.SubArrow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Port

/-!
Exact sequences in a coordinate. Evaluation kernel and meets
of cuts. Linear widths as used in length tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C]
variable {I : Type*}

attribute [local instance 2000] Preorder.smallCategory

open SharedCat
open BirchSwinnertonDyer.CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject hiding inf inf_le_left inf_le_right le_inf sup sInf sInf_le le_sInf sSup sSup_le le_sSup
variable [Abelian C]


variable {P W : Type*}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W] [Mass P W]
  [Flexible P] [Fine P]

variable {a b c d : P}

namespace Arced

variable {o : W} {F : Arc P ⥤ C} (hF : Arced o F)
include hF

theorem kernel_eval (g : a ≤ b) :
    kernelSubobject (F.go (evalLE g)) = imageSubobject (F.go (secLE g)) := by
  rcases le_total 0 (mass a + o) with w|w
  · exact (hF.ses_eval g w).kernel
  · have := hF.eval_split g w
    rw [kernel_mono (F.go (evalLE g)),image_eq_bot_iff.mpr ((hF.sec_zero w).eq_of_src _ _)]

theorem kernel_obs (g : a ≤ b) :
    kernelSubobject (F.go (obsLE g)) = imageSubobject (F.go (connLE g)) := by
  rcases le_total (mass b + o) 0 with w|w
  · exact (hF.ses_conn g w).kernel
  · have := hF.conn_split g w
    rw [image_epi (F.go (connLE g)),kernel_eq_top_iff.mpr ((hF.obs_zero w).eq_of_tgt _ _)]

theorem kernel_conn (g : a ≤ b) :
    kernelSubobject (F.go (connLE g)) = imageSubobject (F.go (evalLE g)) := by
  rcases le_total 0 (mass a + o) with w|w
  · rw [image_epi _ (hF.ses_eval g w).epi,
      kernel_eq_top_iff.mpr ((hF.obs_zero w).eq_of_tgt _ _)]
  rcases le_total (mass b + o) 0 with w'|w'
  · rw [kernel_mono _ (hF.ses_conn g w').mono,
      image_eq_bot_iff.mpr ((hF.sec_zero w').eq_of_src _ _)]
  exact (hF.ses_mid g w w').kernel

end Arced

theorem slot_mono_le {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    {a b c d : P}
    (h : b ⊓ c = a) (k : b ≤ d) (f : c ≤ d) :
    slot a b (h.ge.trans inf_le_left) ≤ slot c d f :=
  ⟨h.ge.trans inf_le_right,k⟩

theorem Arced.slot_mono {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W] [Mass P W]
    [Flexible P] [Fine P] {a b c d : P}
    {o : W} {F : Arc P ⥤ C} (hF : Arced o F)
    (h : b ⊓ c = a) (k : b ≤ d) (f : c ≤ d) :
    Mono (F.go (slot_mono_le h k f)) := by
  have t : Tile a b c (b ⊔ c) := ⟨h,rfl⟩
  rw [F.go_via _ t.shift (incLE t.cd (sup_le k f))]
  have := hF.excision t
  have := (hF.ses_slot t.cd (sup_le k f)).mono
  infer_instance

variable {o : I → W} {F : Net (I → Arc P) C}
variable {i : I} {s x y z : I → Arc P}

namespace ArcLaw
variable (hF : ArcLaw o F)
include hF

theorem kernel_eval (g : a ≤ b)
    (hx : Loc i s x (sec a)) (hy : Loc i s y (sec b)) (hz : Loc i s z (slot a b g)) :
    kernelSubobject (F.go (hy.le hz (evalLE g))) =
      imageSubobject (F.go (hx.le hy (secLE g))) := by
  subst hx hy hz; exact (hF i s).kernel_eval g

theorem kernel_conn (g : a ≤ b)
    (hx : Loc i s x (sec b)) (hy : Loc i s y (slot a b g)) (hz : Loc i s z (obs a)) :
    kernelSubobject (F.go (hy.le hz (connLE g))) =
      imageSubobject (F.go (hx.le hy (evalLE g))) := by
  subst hx hy hz; exact (hF i s).kernel_conn g

theorem kernel_obs (g : a ≤ b)
    (hx : Loc i s x (slot a b g)) (hy : Loc i s y (obs a)) (hz : Loc i s z (obs b)) :
    kernelSubobject (F.go (hy.le hz (obsLE g))) =
      imageSubobject (F.go (hx.le hy (connLE g))) := by
  subst hx hy hz; exact (hF i s).kernel_obs g


theorem slot_mono (h : b ⊓ c = a) (k : b ≤ d) (f : c ≤ d)
    (hx : Loc i s x (slot a b (h.ge.trans inf_le_left))) (hy : Loc i s y (slot c d f)) :
    Mono (F.go (hx.le hy (slot_mono_le h k f))) := by
  subst hx hy; exact (hF i s).slot_mono h k f

end ArcLaw

section
variable {A : Type*} [Preorder A]

/-- Single-axis input image. -/
def input (F : Net (I → A) C) (x : I → A) (i) {a} (g : a ≤ x i) : Subobject (F.obj x) :=
  imageSubobject (F.go (put_le_self g))

/-- Single-axis output kernel. -/
def output (F : Net (I → A) C) (x : I → A) (i) {a} (g : x i ≤ a) : Subobject (F.obj x) :=
  kernelSubobject (F.go (le_put g))

variable {F : Net (I → A) C} {x y : I → A} {a b : A} {j : I}

theorem input_eq (h : Loc i x y a) {g : a ≤ x i} :
    input F x i g = imageSubobject (F.go (h.le .self g)) := by subst h; rfl

theorem output_eq (h : Loc i x y a) {g : x i ≤ a} :
    output F x i g = kernelSubobject (F.go (Loc.le .self h g)) := by subst h; rfl

theorem input_le (h : a ≤ b) {g : a ≤ x i} {k : b ≤ x i} :
    input F x i g ≤ input F x i k :=
  image_go_le F (put_mono i x h)

theorem output_le (h : a ≤ b) {g : x i ≤ a} {k : x i ≤ b} :
    output F x i g ≤ output F x i k :=
  kernel_go_le F (put_mono i x h)

theorem input_top (h : a = x i) {g : a ≤ x i} : input F x i g = ⊤ := by
  have := go_iso F (Loc.self' h.symm).eq.symm
  exact image_epi _

theorem output_bot (h : a = x i) {g : x i ≤ a} : output F x i g = ⊥ := by
  have := go_iso F (Loc.self' h.symm).eq
  exact kernel_mono _

theorem input_map (h : x ≤ y) (k : a ≤ b) {g : a ≤ x i} {g' : b ≤ y i} :
    MapsTo (F.go h) (input F x i g) (input F y i g') :=
  image_map ((F.go_go ..).trans (F.go_via _ (put_le i h k) _))

theorem output_map (h : x ≤ y) (k : a ≤ b) {g : x i ≤ a} {g' : y i ≤ b} :
    MapsTo (F.go h) (output F x i g) (output F y i g') :=
  kernel_map ((F.go_go ..).trans (F.go_via _ _ (put_le i h k)))

variable {s : I → A} {c : A} (h : i ≠ j)
  (hx : Loc j s x a) (hy : Loc j s y b)
  (f : (axis F j).obj a ⟶ (axis F j).obj b)
include h

theorem input_slide {g : c ≤ x i} {k : c ≤ y i} :
    MapsTo (slide hx hy f) (input F x i g) (input F y i k) :=
  image_slide (hx.put_both h c) (hy.put_both h c) hx hy
    (put_le_self (g.trans (hx.away h).le)) f

theorem push_input_slide [IsSplitEpi f] {g : c ≤ x i} {k : c ≤ y i} :
    push (slide hx hy f) (input F x i g) = input F y i k :=
  push_slide hx hy f (input_slide h hx hy f) (fun t => input_slide h hy hx t)

theorem pull_input_slide [IsSplitMono f] {g : c ≤ x i} {k : c ≤ y i} :
    pull (slide hx hy f) (input F y i k) = input F x i g :=
  pull_slide hx hy f (input_slide h hx hy f) (fun t => input_slide h hy hx t)

theorem output_slide {g : x i ≤ c} {k : y i ≤ c} :
    MapsTo (slide hx hy f) (output F x i g) (output F y i k) :=
  kernel_slide hx hy (hx.put_both h c) (hy.put_both h c)
    (le_put ((hx.away h).ge.trans g)) f

theorem push_output_slide [IsSplitEpi f] {g : x i ≤ c} {k : y i ≤ c} :
    push (slide hx hy f) (output F x i g) = output F y i k :=
  push_slide hx hy f (output_slide h hx hy f) (fun t => output_slide h hy hx t)

theorem pull_output_slide [IsSplitMono f] {g : x i ≤ c} {k : y i ≤ c} :
    pull (slide hx hy f) (output F y i k) = output F x i g :=
  pull_slide hx hy f (output_slide h hx hy f) (fun t => output_slide h hy hx t)


end

namespace ArcLaw
variable (hF : ArcLaw o F)
include hF

theorem eval_kernel_at (e : x i = sec b) (g : a ≤ b)
    (hy : Loc i x y (slot a b g)) :
    kernelSubobject (F.go ((Loc.self' e).le hy (evalLE g))) =
      input F x i ((secLE g).trans e.ge) :=
  hF.kernel_eval g (lp ..) (.self' e) hy

theorem input_eval (e : x i = sec b) (g : a ≤ b) :
    input F x i ((secLE g).trans e.ge) =
      output F x i (e.le.trans (evalLE g)) :=
  (hF.eval_kernel_at e g (lp ..)).symm

/-- Pull back a section cut under a section increase along the axis. -/
theorem pull_input_here (hx : Loc i s x (sec b)) (hy : Loc i s y (sec d))
    (eq : b ⊓ c = a) (g : b ≤ d) (k : c ≤ d) :
    pull (F.go (hx.le hy (secLE g))) (input F y i ((secLE k).trans hy.here.ge)) =
      input F x i ((secLE (eq.ge.trans inf_le_left)).trans hx.here.ge) := by
  rw [hF.input_eval hy.here k,hF.input_eval hx.here (eq.ge.trans inf_le_left),
    output_eq (hy.turn (lp ..)),
    output_eq (hx.turn (lp ..))]
  exact kernel_go_square F _ (hF.slot_mono eq g k (lp ..) (lp ..))

/-- Meet of two section cuts. -/
theorem input_inf (e : x i = sec d) (eq : b ⊓ c = a) (g : b ≤ d) (k : c ≤ d) :
    input F x i ((secLE g).trans e.ge) ⊓ input F x i ((secLE k).trans e.ge) =
      input F x i ((secLE ((eq.ge.trans inf_le_left).trans g)).trans e.ge) := by
  have L := lp i x (sec b)
  rw [input_eq L, ← push_pull, hF.pull_input_here L (.self' e) eq g k,
    input_eq (L.turn (lp ..)), push_go]
  rfl

end ArcLaw

section
variable {Q : Type*} [Lattice Q]

/-- Some shape conditions ensuring monicity. -/
inductive Straight : Arc Q → Arc Q → Prop
  | refl (x : Arc Q) : Straight x x
  | sec {a b : Q} (g : a ≤ b) : Straight (sec a) (sec b)
  | slot {a b c d : Q} (eq : b ⊓ c = a) (g : b ≤ d) (k : c ≤ d) :
      Straight (slot a b (eq.ge.trans inf_le_left)) (slot c d k)

theorem Straight.le {x y : Arc Q} (h : Straight x y) : x ≤ y := by
  cases h with
  | refl => exact le_rfl
  | sec g => exact g
  | slot eq g k => exact ⟨eq.ge.trans inf_le_right,g⟩

def Aligned (x y : I → Arc Q) : Prop := ∀ i, Straight (x i) (y i)

variable {x y x' y' : I → Arc Q}

theorem Aligned.refl (x : I → Arc Q) : Aligned x x := fun _ => .refl _

theorem Aligned.le (h : Aligned x y) : x ≤ y := fun i => (h i).le

theorem Aligned.sections {a b : I → Q} (g : a ≤ b) :
    Aligned (sections a) (sections b) := fun i => .sec (g i)

theorem Aligned.loc (h : Aligned x y) {a b} (hx : Loc i x x' a) (hy : Loc i y y' b)
    (g : Straight a b) : Aligned x' y' := by
  intro j
  by_cases e : j = i
  · rw [e,hx.here,hy.here]; exact g
  · rw [hx.away e,hy.away e]; exact h j

end

theorem Arced.mono {o : W} {F : Arc P ⥤ C} (hF : Arced o F) {x y} (h : Straight x y) :
    Mono (F.go h.le) := by
  cases h with
  | refl => rw [F.go_refl]; infer_instance
  | sec g =>
    have := hF.sec_split g
    change Mono (F.go (secLE g)); infer_instance
  | slot eq g k => exact hF.slot_mono eq g k

variable [Finite I]

theorem ArcLaw.mono (hF : ArcLaw o F) (h : Aligned x y) : Mono (F.go h.le) := by
  apply all_go _ (fun l => Mono (F.go l))
  · rw [F.go_refl]; infer_instance
  · intro _ _ _ l u _ _
    rw [← F.go_go l u]; infer_instance
  · exact fun i s => (hF i s).mono (h i)

theorem ArcLaw.pull_input (hF : ArcLaw o F) (h : Aligned x y)
    (ex : x i = sec b) (ey : y i = sec d) (eq : b ⊓ c = a) (k : c ≤ d) :
    pull (F.go h.le) (input F y i ((secLE k).trans ey.ge)) =
      input F x i ((secLE (eq.ge.trans inf_le_left)).trans ex.ge) := by
  have g : b ≤ d := ex.ge.trans ((h.le i).trans ey.le)
  rw [hF.input_eval ey k,hF.input_eval ex (eq.ge.trans inf_le_left)]
  have q := h.loc (lp i x _) (lp ..) (.slot eq g k)
  exact kernel_go_square F q.le (hF.mono q)

end BSD.P2.Rect


namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C]
variable {I : Type*}

attribute [local instance 2000] Preorder.smallCategory

open SharedCat
open BirchSwinnertonDyer.CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject hiding inf inf_le_left inf_le_right le_inf sup sInf sInf_le le_sInf sSup sSup_le le_sSup
variable [Abelian C]


section
variable {A : Type*} [Preorder A] {F : Net (I → A) C} {i j : I}

/-- Kernel of the composite when peeling off a split-monic or split-epic axis. -/
theorem kernel_slide_comp {a b : A} {s t x x' y y' : I → A}
    (hx : Loc i s x a) (hy : Loc i s y b) (hx' : Loc i t x' a) (hy' : Loc i t y' b)
    (g : s ≤ t) (f : (axis F i).obj a ⟶ (axis F i).obj b)
    (split : IsSplitMono f ∨ IsSplitEpi f) :
    kernelSubobject (slide hx hy f ≫ F.go (hy.le_same hy' g)) =
      kernelSubobject (slide hx hy f) ⊔ kernelSubobject (F.go (hx.le_same hx' g)) := by
  rw [kernel_comp]
  rcases split with m|e
  · rw [pull_kernel_slide hx hy hx' hy' g, kernel_mono (slide hx hy f),bot_sup_eq]
  · rw [← push_kernel_slide hx hy hx' hy' g f, pull_push]

theorem kernel_joint_go {x : I → A} {a b}
    (h : i ≠ j) (g : x i ≤ a) (k : x j ≤ b)
    (split : IsSplitMono ((axis F i).go g) ∨ IsSplitEpi ((axis F i).go g)) :
    kernelSubobject (F.go (le_put_of (le_put g) k)) =
      output F x i g ⊔ output F x j k := by
  have hx := ls i x
  have hy := lp i x a
  have r := kernel_slide_comp hx hy (hx.put_both h.symm b) (hy.put_both h.symm b)
    (le_put k) ((axis F i).go g) split
  rw [slide_go,F.go_go] at r
  exact r

end

variable {P W : Type*}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W] [Mass P W]
  [Flexible P] [Fine P]
variable {o : I → W} {V : Net (I → P) C} {F : Net (I → Arc P) C}
  {a b c d : P} {i j : I}

namespace ArcLaw

variable (hF : ArcLaw o F) {x y : I → Arc P} {A B A' B' : Port P}
include hF

theorem axis_eval_split (e : Reads x i A) :
    IsSplitMono ((axis F i).go e.slot) ∨ IsSplitEpi ((axis F i).go e.slot) := by
  have g := Same.go (axis F i) e.eq.symm rfl A.eval e.slot
  rcases le_total (mass A.lo + o i) 0 with w|w
  · exact .inl (g.splitMono ((hF.on_axis i).eval_split _ w))
  · exact .inr (g.splitEpi ((hF.on_axis i).ses_eval _ w).splitEpi)

theorem joint (h : i ≠ j) (e : Reads x i A) (f : Reads x j B) :
    kernelSubobject (F.go (e.joint f)) = input F x i e.lo ⊔ input F x j f.lo := by
  rw [hF.input_eval e.eq A.le, hF.input_eval f.eq B.le]
  exact kernel_joint_go h e.slot f.slot (hF.axis_eval_split e)

theorem pull_joint [Finite I] (h : i ≠ j) (e : Reads x i A) (f : Reads x j B)
    (e' : Reads y i A') (f' : Reads y j B') (g : Aligned x y)
    (a : A.hi ⊓ A'.lo = A.lo) (b : B.hi ⊓ B'.lo = B.lo) :
    pull (F.go g.le) (input F y i e'.lo ⊔ input F y j f'.lo) =
      input F x i e.lo ⊔ input F x j f.lo := by
  rw [← hF.joint h e f,← hF.joint h e' f']
  have GA : A.hi ≤ A'.hi := e.eq.ge.trans ((g.le i).trans e'.eq.le)
  have GB : B.hi ≤ B'.hi := f.eq.ge.trans ((g.le j).trans f'.eq.le)
  have p := (g.loc (lp i x A.slot) (lp i y A'.slot) (.slot a GA _)).loc
    (lp j _ B.slot) (lp j _ B'.slot) (.slot b GB _)
  exact kernel_go_square F p.le (hF.mono p)

theorem joint_one (h : i ≠ j) (e : Reads x i A) (f : Reads x j B) :
    pull (F.go e.eval)
        (input F (put i x A.slot) j (f.put_other h.symm _).lo) =
      input F x i e.lo ⊔ input F x j f.lo := by
  rw [← hF.joint h e f, hF.input_eval (f.put_other h.symm _).eq B.le]
  exact pull_go F _ _

theorem joint_inf {D : Port P} (h : i ≠ j) (e : Reads x i A)
    (f : Reads x j B) (f' : Reads x j B') (g : Reads x j D) (eq : B.lo ⊓ B'.lo = D.lo) :
    (input F x i e.lo ⊔ input F x j f.lo) ⊓
        (input F x i e.lo ⊔ input F x j f'.lo) =
      input F x i e.lo ⊔ input F x j g.lo := by
  rw [← hF.joint_one h e f, ← hF.joint_one h e f', ← hF.joint_one h e g, ← pull_inf]
  rw [hF.input_inf (f.put_other h.symm _).eq eq B.le (f'.lo.trans f.eq.le)]

end ArcLaw

theorem Arced.zero_of_rep {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W] [Mass P W]
    [Flexible P] [Fine P]
    {o o' : W} {F G : Arc P ⥤ C}
    (hF : Arced o F) (hG : Arced o' G)
    (α : F ⟶ G) (z : Zoom P o) (x) (zero : α.app (sec (z.rep x)) = 0) :
    α.app x = 0 := by
  have s {a b} (g : a ≤ b) (w : α.app (sec (z.atSlot g).s) = 0) :
      α.app (slot a b g) = 0 := by
    have := hF.rep_iso (z.atSlot g)
    have := hG.excision (z.atSlot g).fromSlot
    have e : α.app (slot _ _ (z.atSlot g).fromSlot.cd) = 0 := by
      rw [← cancel_epi (F.go (z.atSlot g).arrow),α.go_naturality,w,zero_comp,comp_zero]
    rw [← cancel_mono (G.go (z.atSlot g).fromSlot.shift), ← α.go_naturality,e,comp_zero,zero_comp]
  cases x with
  | sec => exact zero
  | slot _ _ g => exact s g zero
  | obs a =>
    have := hF.crit_conn (z.le_top a) (z.cap a)
    rw [← cancel_epi (F.go (connLE (z.le_top a))), α.go_naturality,
      s (z.le_top a) zero, zero_comp,comp_zero]

theorem Arced.zero_shift {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W] [Mass P W]
    [Flexible P] [Fine P]
    {o' : W} {F G : Arc P ⥤ C}
    (hG : Arced o' G) (α : F ⟶ G) {A B : Port P} (h : A.Shift B)
    (zero : α.app B.slot = 0) : α.app A.slot = 0 := by
  have : IsIso (G.go h.slot) := hG.excision h.tile
  rw [← cancel_mono (G.go h.slot), ← α.go_naturality,zero,comp_zero,zero_comp]

variable {o' : I → W} {G : Net (I → Arc P) C}

/-- The slot version of seam through-vanishing, at specified increments on a pair. -/
def PortZero (α : F ⟶ G) (i j : I) (p q : P) : Prop :=
  ∀ {x} {A B : Port P}, x i = A.slot → x j = B.slot →
    A.inc = p → B.inc = q → α.app x = 0

theorem PortZero.image_le (hG : ArcLaw o' G) (h : i ≠ j) {α : F ⟶ G}
    {x} {A B : Port P} (v : PortZero α i j A.inc B.inc)
    (e : Reads x i A) (f : Reads x j B) :
    imageSubobject (α.app x) ≤ input G x i e.lo ⊔ input G x j f.lo := by
  rw [← hG.joint h e f, image_le_kernel_iff, ← α.go_naturality]
  have g : α.app (put j (put i x A.slot) B.slot) = 0 :=
    v (A := A) (B := B) (by simp [h]) (by simp) rfl rfl
  rw [g,comp_zero]

theorem portZero_of_image [Finite I] (hF : ArcLaw o F) (hG : ArcLaw o' G)
    (h : i ≠ j) (α : F ⟶ G) {p q : P}
    (v : ∀ {A B : Port P} {C : I → P}
      (e : Reads (sections C) i A) (f : Reads (sections C) j B),
      A.inc = p → B.inc = q →
      imageSubobject (α.app (sections C)) ≤
        input G (sections C) i e.lo ⊔ input G (sections C) j f.lo) :
    PortZero α i j p q := by
  rintro x A B hx hy rfl rfl
  obtain ⟨A',ha,wa⟩ := A.exists_wide (o i)
  obtain ⟨B',hb,wb⟩ := B.exists_wide (o j)
  let z : ∀ k, Zoom P (o k) := fun k => Classical.ofNonempty
  let C := put j (put i (reps z x) A'.hi) B'.hi
  have e : Reads (sections C) i A' := .sections (by simp [C,h])
  have f : Reads (sections C) j B' := .sections (by simp [C])
  have m := v e f ha.inc hb.inc
  rw [← hG.joint h e f, image_le_kernel_iff, ← α.go_naturality] at m
  have := hF.joint_epi h e f wa wb
  have s : α.app (put j (put i (sections C) A'.slot) B'.slot) = 0 := by
    rw [← cancel_epi (F.go (e.joint f)),m,comp_zero]
  refine replace_all (fun y => α.app y = 0) s ?_
  intro k t
  by_cases l : k = i
  · subst k
    rw [put_ne _ _ _ h,put_self,hx]
    exact (hG i t).zero_shift (lineNat α i t) ha
  by_cases r : k = j
  · subst k
    rw [put_self,hy]
    exact (hG j t).zero_shift (lineNat α j t) hb
  have key : put j (put i (sections C) A'.slot) B'.slot k = sec ((z k).rep (x k)) :=
    by simp [r,l,sections,C,reps]
  rw [key]
  exact (hF k t).zero_of_rep (hG k t) (lineNat α k t) (z k) (x k)

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
