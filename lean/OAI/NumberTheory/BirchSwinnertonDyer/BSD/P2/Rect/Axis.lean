module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Lines
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
Coordinatewise arc calculations. To record an index as on a given
line, use `Loc i s x a`. Substitution and rewriting work with this.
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


section
variable {A : Type*}

/-- x is on the line through s in direction i, at a. -/
def Loc (i : I) (s x : I → A) (a : A) : Prop := x = put i s a

namespace Loc

variable {i : I} {s t x y : I → A} {a b : A}

theorem eq (h : Loc i s x a) : x = put i s a := h

theorem here (h : Loc i s x a) : x i = a := by subst h; simp

theorem away (h : Loc i s x a) {j} (g : j ≠ i) : x j = s j := by subst h; simp [g]

theorem mk (h : x i = a) (w : ∀ j, j ≠ i → x j = s j) : Loc i s x a := by
  funext j
  by_cases e : j = i
  · simp [e,h]
  · simp [e,w j e]

theorem iff : Loc i s x a ↔ x i = a ∧ ∀ j, j ≠ i → x j = s j :=
  ⟨fun h => ⟨h.here,fun _ => h.away⟩, fun h => mk h.1 h.2⟩

theorem self : Loc i s s (s i) := (put_rfl ..).symm

theorem self' (e : s i = a) : Loc i s s a := e ▸ self

theorem turn (h : Loc i s x a) (g : Loc i s y b) : Loc i x y b := by
  subst h g; unfold Loc; simp

theorem trans (h : Loc i s x a) (g : Loc i x y b) : Loc i s y b := by
  subst h g; unfold Loc; simp

theorem put_here (h : Loc i s x a) (b : A) : Loc i s (put i x b) b := h.trans rfl

/-- Move another coordinate of both base and index. -/
theorem put_both (h : Loc i s x a) {j} (g : j ≠ i) (b : A) :
    Loc i (put j s b) (put j x b) a := by subst h; exact put_comm g ..

/-- Across the other sides of an axis-aligned square. -/
theorem across (h : Loc i s x a) (g : Loc i t y a) {j} (e : j ≠ i) (k : Loc j s t b) :
    Loc j x y b := by subst h g k; exact put_comm (Ne.symm e) ..


theorem map {B : Type*} (f : I → A → B) (h : Loc i s x a) :
    Loc i (fun j => f j (s j)) (fun j => f j (x j)) (f i a) := by subst h; exact put_map ..

variable [Preorder A]

theorem sec (h : Loc i s x a) : Loc i (sections s) (sections x) (sec a) := h.map _

theorem le_of (h : Loc i s x a) (g : Loc i t y b) (st : s ≤ t) (e : a ≤ b) :
    x ≤ y := by subst h g; exact put_le _ st e

theorem le (h : Loc i s x a) (g : Loc i s y b) (e : a ≤ b) :
    x ≤ y := h.le_of g le_rfl e

theorem le_same (h : Loc i s x a) (g : Loc i t y a) (st : s ≤ t) :
    x ≤ y := h.le_of g st le_rfl

end Loc

theorem lp (i : I) (s : I → A) (a) : Loc i s (put i s a) a := rfl
theorem ls (i : I) (s : I → A) : Loc i s s (s i) := .self

variable [Preorder A] {i : I} {x y : I → A} {a : A}

theorem le_put (g : x i ≤ a) : x ≤ put i x a := (ls i x).le rfl g
theorem put_le_self (g : a ≤ x i) : put i x a ≤ x := (lp i x a).le .self g
theorem le_put_of (h : x ≤ y) (g : x i ≤ a) : x ≤ put i y a := (ls i x).le_of rfl h g
theorem put_le_of (h : x ≤ y) (g : a ≤ y i) : put i x a ≤ y := (lp i x a).le_of .self h g

variable [Finite I] (F : Net (I → A) C)


theorem iso_go (h : x ≤ y)
    (w : ∀ i s, IsIso ((line F i s).go (h i))) : IsIso (F.go h) := by
  apply all_go h (fun k => IsIso (F.go k))
  · rw [F.go_refl]; infer_instance
  · intro _ _ _ l u _ _
    rw [← F.go_go l u]; infer_instance
  · exact w

theorem splitMono_go (h : x ≤ y)
    (w : ∀ i s, IsSplitMono ((line F i s).go (h i))) : IsSplitMono (F.go h) := by
  apply all_go h (fun k => IsSplitMono (F.go k))
  · rw [F.go_refl]; infer_instance
  · intro _ _ _ l u _ _
    rw [← F.go_go l u]; infer_instance
  · exact w

theorem splitEpi_go (h : x ≤ y)
    (w : ∀ i s, IsSplitEpi ((line F i s).go (h i))) : IsSplitEpi (F.go h) := by
  apply all_go h (fun k => IsSplitEpi (F.go k))
  · rw [F.go_refl]; infer_instance
  · intro _ _ _ l u _ _
    rw [← F.go_go l u]; infer_instance
  · exact w

end

namespace Same
variable {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'}

theorem eq_zero [HasZeroMorphisms C] (h : Same f g) (w : f = 0) : g = 0 := by cases h; exact w

theorem splitMono (h : Same f g) (w : IsSplitMono f) : IsSplitMono g := by cases h; exact w

theorem splitEpi (h : Same f g) (w : IsSplitEpi f) : IsSplitEpi g := by cases h; exact w

end Same

variable [Preadditive C] {P W : Type*}

/-- If one coordinate arrow goes through a zero object, the whole arrow is zero. -/
theorem ArcLaw.zero [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [AddCommGroup W] [Lattice W]
    [IsOrderedAddMonoid W] [Mass P W] {o : I → W} {F : Net (I → Arc P) C} [Flexible P]
    {i : I} :
    (hF : ArcLaw o F) → ∀ {x y : I → Arc P} (g : x ≤ y),
      (w : (line F i x).go (g i) = 0) → F.go g = 0 := by
  intro _ x y g w
  have k := Same.go F (put_rfl i x) rfl (put_mono i x (g i)) (le_put (g i))
  rw [F.go_via _ (le_put (g i)) (put_le_of g le_rfl),k.eq_zero w, zero_comp]

variable [AddCommGroup P] [Lattice P]

theorem BoxLaw.duo [IsOrderedAddMonoid P] [AddCommGroup W] [Lattice W]
    [IsOrderedAddMonoid W] [Mass P W] {o : I → W} {V : Net (I → P) C}
    [Flexible P] {a b c d : P} {i : I}
    (hV : BoxLaw o V) {s x y z} (t : Tile a b c d)
    (hx : Loc i s x b) (hy : Loc i s y c) (hz : Loc i s z d)
    (w : mass a + o i = 0) :
    Duo (V.go (hx.le hz t.bd)) (V.go (hy.le hz t.cd)) := by
  subst hx hy hz; exact (hV i s).duo t w

namespace ArcLaw

theorem slot_zero [IsOrderedAddMonoid P] [AddCommGroup W] [Lattice W]
    [IsOrderedAddMonoid W] [Mass P W] {o : I → W} {F : Net (I → Arc P) C}
    [Flexible P] {a b : P} {i : I} (hF : ArcLaw o F) {x : I → Arc P}
    {g : a ≤ b} (e : x i = slot a b g) (w : mass (b-a) = 0) :
    IsZero (F.obj x) := by rw [(Loc.self' e).eq]; exact (hF i x).slot_zero g w

theorem excision [IsOrderedAddMonoid P] [AddCommGroup W] [Lattice W]
    [IsOrderedAddMonoid W] [Mass P W] {o : I → W} {F : Net (I → Arc P) C}
    [Flexible P] {a b c d : P} {i : I} (hF : ArcLaw o F) {s x y : I → Arc P}
    (g : Tile a b c d)
    (hx : Loc i s x (slot a b g.ab)) (hy : Loc i s y (slot c d g.cd)) :
    IsIso (F.go (hx.le hy g.shift)) := by
  subst hx hy; exact (hF i s).excision g

theorem ses_slot [IsOrderedAddMonoid P] [AddCommGroup W] [Lattice W]
    [IsOrderedAddMonoid W] [Mass P W] {o : I → W} {F : Net (I → Arc P) C}
    [Flexible P] {a b c : P} {i : I} (hF : ArcLaw o F) {s x y z : I → Arc P}
    (g : a ≤ b) (k : b ≤ c)
    (hx : Loc i s x (slot a b g)) (hy : Loc i s y (slot a c (g.trans k)))
    (hz : Loc i s z (slot b c k)) :
    Ses (F.go (hx.le hy (incLE g k))) (F.go (hy.le hz (dropLE g k))) := by
  subst hx hy hz; exact (hF i s).ses_slot g k

theorem crit_eval [IsOrderedAddMonoid P] [AddCommGroup W] [Lattice W]
    [IsOrderedAddMonoid W] [Mass P W] {o : I → W} {F : Net (I → Arc P) C}
    [Flexible P] {a b : P} {i : I} (hF : ArcLaw o F) {s x y : I → Arc P}
    (g : a ≤ b)
    (hx : Loc i s x (sec b)) (hy : Loc i s y (slot a b g))
    (w : mass (b-a) = (mass b + o i)⁺) :
    IsIso (F.go (hx.le hy (evalLE g))) := by
  subst hx hy; exact (hF i s).crit_eval g w

theorem crit_conn [IsOrderedAddMonoid P] [AddCommGroup W] [Lattice W]
    [IsOrderedAddMonoid W] [Mass P W] {o : I → W} {F : Net (I → Arc P) C}
    [Flexible P] {a b : P} {i : I} (hF : ArcLaw o F) {s x y : I → Arc P}
    (g : a ≤ b)
    (hx : Loc i s x (slot a b g)) (hy : Loc i s y (obs a))
    (w : mass (b-a) = (mass a + o i)⁻) :
    IsIso (F.go (hx.le hy (connLE g))) := by
  subst hx hy; exact (hF i s).crit_conn g w

variable [IsOrderedAddMonoid P] [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W]
    {o : I → W} {F : Net (I → Arc P) C}

theorem sec_zero [Flexible P] {a : P} {i : I} (hF : ArcLaw o F) {x : I → Arc P}
    (e : x i = sec a) (w : mass a + o i ≤ 0) : IsZero (F.obj x) := by
  rw [(Loc.self' e).eq]; exact (hF i x).sec_zero w

theorem obs_zero [Flexible P] {a : P} {i : I} (hF : ArcLaw o F) {x : I → Arc P}
    (e : x i = obs a) (w : 0 ≤ mass a + o i) : IsZero (F.obj x) := by
  rw [(Loc.self' e).eq]; exact (hF i x).obs_zero w

theorem duo [Flexible P] {a b c d : P} {i : I} (hF : ArcLaw o F) {s x y z : I → Arc P}
    (g : Tile a b c d)
    (hx : Loc i s x (slot a b g.ab)) (hy : Loc i s y (slot a d g.ad))
    (hz : Loc i s z (slot a c g.ac)) :
    Duo (F.go (hx.le hy (incLE g.ab g.bd))) (F.go (hz.le hy (incLE g.ac g.cd))) := by
  subst hx hy hz; exact (hF i s).duo g

theorem eval_iso [Flexible P] {a b : P} {i : I} (hF : ArcLaw o F) {s x y : I → Arc P}
    (g : a ≤ b)
    (hx : Loc i s x (sec b)) (hy : Loc i s y (slot a b g))
    (w : mass a + o i = 0) :
    IsIso (F.go (hx.le hy (evalLE g))) := by
  subst hx hy; exact (hF i s).eval_iso g w

theorem conn_iso [Flexible P] {a b : P} {i : I} (hF : ArcLaw o F) {s x y : I → Arc P}
    (g : a ≤ b)
    (hx : Loc i s x (slot a b g)) (hy : Loc i s y (obs a))
    (w : mass b + o i = 0) :
    IsIso (F.go (hx.le hy (connLE g))) := by
  subst hx hy; exact (hF i s).conn_iso g w

variable [Flexible P] {a b c d : P} {i : I}
variable (hF : ArcLaw o F) {s x y z : I → Arc P}
include hF

theorem via_diag (g : x ≤ y) (l : x i ≤ slot a a le_rfl) (r : slot a a le_rfl ≤ y i) :
    F.go g = 0 := hF.zero g ((hF i x).via_diag l r)

theorem null (g : x ≤ y) (hx : x i = sec b) (hy : y i = obs a) :
    F.go g = 0 := by
  refine hF.zero (i := i) g ?_
  exact (Same.go (line F i x) hx hy (g i) (sec_le_obs b a)).symm.eq_zero ((hF i x).null ..)

theorem ses_eval (g : a ≤ b)
    (hx : Loc i s x (sec a)) (hy : Loc i s y (sec b))
    (hz : Loc i s z (slot a b g))
    (w : 0 ≤ mass a + o i) :
    Ses (F.go (hx.le hy (secLE g))) (F.go (hy.le hz (evalLE g))) := by
  subst hx hy hz; exact (hF i s).ses_eval g w

theorem ses_conn (g : a ≤ b)
    (hx : Loc i s x (slot a b g)) (hy : Loc i s y (obs a))
    (hz : Loc i s z (obs b))
    (w : mass b + o i ≤ 0) :
    Ses (F.go (hx.le hy (connLE g))) (F.go (hy.le hz (obsLE g))) := by
  subst hx hy hz; exact (hF i s).ses_conn g w

theorem ses_mid [Fine P] (g : a ≤ b)
    (hx : Loc i s x (sec b)) (hy : Loc i s y (slot a b g))
    (hz : Loc i s z (obs a))
    (w : mass a + o i ≤ 0) (wb : 0 ≤ mass b + o i) :
    Ses (F.go (hx.le hy (evalLE g))) (F.go (hy.le hz (connLE g))) := by
  subst hx hy hz; exact (hF i s).ses_mid g w wb

theorem sec_split (g : a ≤ b)
    (hx : Loc i s x (sec a)) (hy : Loc i s y (sec b)) :
    IsSplitMono (F.go (hx.le hy (secLE g))) := by
  subst hx hy; exact (hF i s).sec_split g

theorem eval_split [Fine P] (g : a ≤ b)
    (hx : Loc i s x (sec b)) (hy : Loc i s y (slot a b g))
    (w : mass a + o i ≤ 0) :
    IsSplitMono (F.go (hx.le hy (evalLE g))) := by
  subst hx hy; exact (hF i s).eval_split g w

theorem conn_split [Fine P] (g : a ≤ b)
    (hx : Loc i s x (slot a b g)) (hy : Loc i s y (obs a))
    (w : 0 ≤ mass b + o i) :
    IsSplitEpi (F.go (hx.le hy (connLE g))) := by
  subst hx hy; exact (hF i s).conn_split g w

end ArcLaw

end BSD.P2.Rect

/-!
Splits on an individual axis lift to splits natural in all other axes.
This also gives scaling isomorphisms for points of the same width.
-/

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C]
variable {I : Type*}

attribute [local instance 2000] Preorder.smallCategory



section
variable {D : Type*} [Category* D] [Preadditive C]

theorem Duo.of_app {F G H : D ⥤ C} {i : F ⟶ H} {j : G ⟶ H}
    (h : ∀ X, Duo (i.app X) (j.app X)) : Duo i j :=
  ⟨⟨fun X => (h X).fst, fun _ _ f => ((h _).fst_natural _ _ _ _
        (i.naturality f).symm (j.naturality f).symm).symm⟩,
   ⟨fun X => (h X).snd, fun _ _ f => ((h _).snd_natural _ _ _ _
        (i.naturality f).symm (j.naturality f).symm).symm⟩,
   by constructor <;> ext <;> simp; exact (h _).sums.total⟩

theorem Ses.of_app {F G H K : D ⥤ C} {i : F ⟶ G} {q : G ⟶ H}
    (h : ∀ X, Ses (i.app X) (q.app X)) (j : K ⟶ G) (e : IsIso (j ≫ q)) :
    Ses i q :=
  let d : Duo i j := Duo.of_app fun X => (h X).duo _ ((j ≫ q).isIso_iff_isIso_app.mp e X)
  d.ses_of_iso _ (by ext X; exact (h X).zero) e

variable {P W : Type*} [AddCommGroup P] [Lattice P]

theorem Binary.of_eval [IsOrderedAddMonoid P] [AddCommGroup W] [Lattice W]
    [IsOrderedAddMonoid W] [Mass P W] {o : W}
    {V : P ⥤ D ⥤ C}
    (h : ∀ X, Binary o (V ⋙ (evaluation D C).obj X)) : Binary o V where
  zero _ w := Functor.isZero _ (fun X => (h X).zero _ w)
  duo t w := Duo.of_app (fun X => (h X).duo t w)
  same g w := (NatTrans.isIso_iff_isIso_app _).mpr (fun X => (h X).same g w)

section

variable [IsOrderedAddMonoid P] [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W]
    [Flexible P] {o : W}

theorem Arced.of_eval {F : Arc P ⥤ D ⥤ C}
    (h : ∀ X, Arced o (F ⋙ (evaluation D C).obj X)) : Arced o F where
  null b a := by ext X; exact (h X).null ..
  slot_zero g w := Functor.isZero _ (fun X => (h X).slot_zero g w)
  excision t := (NatTrans.isIso_iff_isIso_app _).mpr (fun X => (h X).excision t)
  crit_eval g w := (NatTrans.isIso_iff_isIso_app _).mpr (fun X => (h X).crit_eval g w)
  crit_conn g w := (NatTrans.isIso_iff_isIso_app _).mpr (fun X => (h X).crit_conn g w)
  ses_slot {a b c} g k := by
    obtain ⟨p,hp,w⟩ := fresh_wide o b (sub_nonneg.mpr (g.trans k))
    have t := hp.tile_add
    have t' := (hp.mono_left (sub_nonneg.mpr k) (sub_le_sub_left g c)).tile_add
    obtain ⟨r,s,u,m⟩ := critical_tile t'.cd w
    have : IsIso (F.go t.shift) :=
      (NatTrans.isIso_iff_isIso_app _).mpr (fun X => (h X).excision t)
    have : IsIso (F.go t'.shift) :=
      (NatTrans.isIso_iff_isIso_app _).mpr (fun X => (h X).excision t')
    have e : sec s ≤ slot _ _ t.cd := u.bd
    apply Ses.of_app (q := F.go (dropLE g k)) (fun X => (h X).ses_slot g k) (F.go e ≫ inv (F.go t.shift))
    apply iso_left (g := F.go t'.shift) (by infer_instance)
    rw [Category.assoc,F.go_go,F.go_via _ t.shift (dropLE (add_le_add_left g p) t'.cd),
      Category.assoc,IsIso.inv_hom_id_assoc,F.go_go,F.go_via _ (evalLE u.ab) u.shift]
    exact iso_comp ((NatTrans.isIso_iff_isIso_app _).mpr (fun X => (h X).eval_iso _ m))
      ((NatTrans.isIso_iff_isIso_app _).mpr (fun X => (h X).excision u))

theorem Binary.iso_nonneg {V : P ⥤ C} (h : Binary o V) {a b : P}
    (ha : 0 ≤ mass a + o) (eq : mass a + o = mass b + o) :
    Nonempty (V.obj a ≅ V.obj b) := by
  let d := a ⊔ b
  have l : 0 ≤ d-a := sub_nonneg.mpr le_sup_left
  have r : 0 ≤ d-b := sub_nonneg.mpr le_sup_right
  obtain ⟨p,g,m⟩ := fresh (add_nonneg l r) ha
  have t := (g.mono_left l (le_add_of_nonneg_right r)).tile_sub
  have u := (g.mono_left r (le_add_of_nonneg_left l)).tile_sub
  have s := h.duo t (by rw [width_sub,m,sub_self])
  have s' := h.duo u (by rw [width_sub,m,eq,sub_self])
  have := s.exchange s'
  exact ⟨asIso (V.go t.cd ≫ s'.snd)⟩

theorem Binary.iso {V : P ⥤ C} (h : Binary o V) {a b : P}
    (eq : (mass a + o)⁺ = (mass b + o)⁺) : Nonempty (V.obj a ≅ V.obj b) := by
  obtain ⟨x,l,p⟩ := exists_cap o a
  obtain ⟨y,r,q⟩ := exists_cap o b
  have := h.same l (by rw [p,posPart_eq_self.mpr (posPart_nonneg _)])
  have := h.same r (by rw [q,posPart_eq_self.mpr (posPart_nonneg _)])
  obtain ⟨e⟩ := h.iso_nonneg (p.symm ▸ posPart_nonneg _) ((p.trans eq).trans q.symm)
  exact ⟨asIso (V.go l) ≪≫ e ≪≫ (asIso (V.go r)).symm⟩

/-- Effective size of an arc. -/
def Arc.span (o : W) : Arc P → W
  | sec a => (mass a + o)⁺
  | slot a b _ => mass (b - a)
  | obs a => (mass a + o)⁻

end

@[simp] theorem Arc.span_sec [IsOrderedAddMonoid P] [AddCommGroup W] [Lattice W]
    [IsOrderedAddMonoid W] [Mass P W] [Flexible P] {o : W}
    (a : P) : span o (sec a) = (mass a + o)⁺ := rfl

@[simp] theorem Arc.span_slot [IsOrderedAddMonoid P] [AddCommGroup W] [Lattice W]
    [IsOrderedAddMonoid W] [Mass P W] [Flexible P] {o : W}
    {a b : P} (g : a ≤ b) : span o (slot a b g) = mass (b-a) := rfl

@[simp] theorem Arc.span_obs [IsOrderedAddMonoid P] [AddCommGroup W] [Lattice W]
    [IsOrderedAddMonoid W] [Mass P W] [Flexible P] {o : W}
    (a : P) : span o (obs a) = (mass a + o)⁻ := rfl

variable [IsOrderedAddMonoid P] [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W]

theorem Zoom.span_rep_slot [Flexible P] {o : W}
    (z : Zoom P o) {a b} (g : a ≤ b) :
    mass (z.rep (slot a b g)) + o = mass (b-a) := by
  rw [← (z.atSlot g).fromSlot.diff,(z.atSlot g).fromRep.diff,gain o,(z.atSlot g).critical,
    sub_zero]
  rfl

theorem Arced.iso_rep [Flexible P] {o : W}
    {F : Arc P ⥤ C} (h : Arced o F) (z : Zoom P o) (x) :
    Nonempty (F.obj x ≅ F.obj (sec (z.rep x))) := by
  have k {a b} (g : a ≤ b) : Nonempty (F.obj (slot a b g) ≅ F.obj (sec (z.atSlot g).s)) :=
    let _ := h.excision (z.atSlot g).fromSlot
    let _ := h.rep_iso (z.atSlot g)
    ⟨asIso (F.go (z.atSlot g).fromSlot.shift) ≪≫ (asIso (F.go (z.atSlot g).arrow)).symm⟩
  cases x with
  | sec => exact ⟨Iso.refl _⟩
  | slot _ _ g => exact k g
  | obs a =>
    obtain ⟨e⟩ := k (z.le_top a)
    have := h.crit_conn (z.le_top a) (z.cap a)
    exact ⟨(asIso (F.go (connLE (z.le_top a)))).symm ≪≫ e⟩

variable [Flexible P] {o : W}

theorem Zoom.span_rep_obs (z : Zoom P o) (a) :
    mass (z.rep (obs a)) + o = (mass a + o)⁻ :=
  (z.span_rep_slot (z.le_top a)).trans (z.cap a)

theorem Zoom.span_rep (z : Zoom P o) (x) :
    (mass (z.rep x) + o)⁺ = x.span o := by
  cases x with
  | sec => rfl
  | slot _ _ g =>
    rw [z.span_rep_slot, span_slot, gain o,posPart_eq_self.mpr]
    exact sub_nonneg.mpr (width_mono o g)
  | obs a => rw [z.span_rep_obs,span_obs,posPart_eq_self.mpr (negPart_nonneg _)]

theorem Arced.iso {F : Arc P ⥤ C} (h : Arced o F) {x y : Arc P} (eq : x.span o = y.span o) :
    Nonempty (F.obj x ≅ F.obj y) := by
  obtain ⟨z⟩ := (inferInstance : Nonempty (Zoom P o))
  obtain ⟨e⟩ := h.iso_rep z x
  obtain ⟨e'⟩ := h.iso_rep z y
  rw [← z.span_rep, ← z.span_rep] at eq
  obtain ⟨f⟩ := h.binary.iso eq
  exact ⟨e ≪≫ f ≪≫ e'.symm⟩

end

section
variable {A : Type*} [Preorder A]

theorem put_mono_left (i : I) (a : A) : Monotone (put i · a) := fun _ _ h => put_le i h le_rfl

/-- The axis functor, with all other axes as functorial parameters. -/
def axis (F : Net (I → A) C) (i : I) : A ⥤ Net (I → A) C where
  obj a := (put_mono_left i a).functor ⋙ F
  map {a b} f :=
    { app := fun s => F.go (put_mono i s f.le)
      naturality := fun s t g =>
        (F.go_go (put_mono_left i a g.le) _).trans
          (F.go_go (put_mono i s f.le) (put_mono_left i b g.le)).symm }
  map_id _ := by ext; exact F.go_refl _
  map_comp _ _ := by ext; exact (F.go_go _ _).symm

variable {F : Net (I → A) C} {i : I} {a b c : A}
variable {s t x y z x' y' : I → A}

/-- Apply an axis arrow at specified points. -/
def slide (hx : Loc i s x a) (hy : Loc i s y b)
    (f : (axis F i).obj a ⟶ (axis F i).obj b) : F.obj x ⟶ F.obj y :=
  eqToHom (congrArg F.obj hx.eq) ≫ f.app s ≫ eqToHom (congrArg F.obj hy.eq.symm)

variable (hx : Loc i s x a) (hy : Loc i s y b) (hz : Loc i s z c)
  (hx' : Loc i t x' a) (hy' : Loc i t y' b)
  (f : (axis F i).obj a ⟶ (axis F i).obj b)

theorem slide_put (s) : slide (lp i s a) (lp i s b) f = f.app s := by
  exact (Category.id_comp _).trans (Category.comp_id _)

theorem slide_same : Same (slide hx hy f) (f.app s) := by
  subst hx hy; exact .of_eq (slide_put ..)

@[simp] theorem slide_go (g : a ≤ b) :
    slide hx hy ((axis F i).go g) = F.go (hx.le hy g) := by
  subst hx hy; exact slide_put ..

@[simp] theorem slide_id : slide hx hx (𝟙 ((axis F i).obj a)) = 𝟙 _ := by
  subst hx; exact slide_put ..

@[reassoc] theorem slide_comp (g : (axis F i).obj b ⟶ (axis F i).obj c) :
    slide hx hy f ≫ slide hy hz g = slide hx hz (f ≫ g) := by
  subst hx hy hz
  rw [slide_put,slide_put,slide_put]; rfl

instance [IsIso f] : IsIso (slide hx hy f) :=
  ⟨slide hy hx (inv f), by rw [slide_comp,IsIso.hom_inv_id,slide_id],
    by rw [slide_comp,IsIso.inv_hom_id,slide_id]⟩

instance [IsSplitMono f] : IsSplitMono (slide hx hy f) :=
  .mk' ⟨slide hy hx (retraction f), by rw [slide_comp, IsSplitMono.id,slide_id]⟩

instance [IsSplitEpi f] : IsSplitEpi (slide hx hy f) :=
  .mk' ⟨slide hy hx (section_ f), by rw [slide_comp, IsSplitEpi.id,slide_id]⟩

@[reassoc] theorem slide_natural (h : s ≤ t) :
    F.go (hx.le_same hx' h) ≫ slide hx' hy' f = slide hx hy f ≫ F.go (hy.le_same hy' h) := by
  subst hx hy hx' hy'
  rw [slide_put,slide_put]; exact f.go_naturality h

theorem Duo.slide [Preadditive C]
    {g : (axis F i).obj a ⟶ (axis F i).obj c}
    {g' : (axis F i).obj b ⟶ (axis F i).obj c}
    (h : Duo g g') : Duo (slide hx hz g) (slide hy hz g') := by
  subst hx hy hz
  rw [slide_put,slide_put]
  exact h.map ((evaluation _ _).obj s)

theorem Ses.slide [Preadditive C]
    {f : (axis F i).obj a ⟶ (axis F i).obj b} {g : (axis F i).obj b ⟶ (axis F i).obj c}
    (h : Ses f g) : Ses (slide hx hy f) (slide hy hz g) := by
  subst hx hy hz
  rw [slide_put,slide_put]
  exact h.map ((evaluation _ _).obj s)

end

variable [Preadditive C]
variable {P W : Type*}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W]
  {o : I → W} {z : ∀ i, Zoom P (o i)}
  {V V' : Net (I → P) C} {F G : Net (I → Arc P) C}

theorem BoxLaw.on_axis (h : BoxLaw o V) (i : I) : Binary (o i) (axis V i) :=
  Binary.of_eval (h i)

variable [Flexible P]

theorem ArcLaw.on_axis (h : ArcLaw o F) (i : I) : Arced (o i) (axis F i) :=
  Arced.of_eval (h i)

variable [Finite I]

theorem BoxLaw.iso (h : BoxLaw o V) {x y}
    (eq : ∀ i, (mass (x i) + o i)⁺ = (mass (y i) + o i)⁺) :
    Nonempty (V.obj x ≅ V.obj y) :=
  replace_all (fun z => Nonempty (V.obj x ≅ V.obj z)) ⟨Iso.refl _⟩ fun i s ⟨e⟩ =>
    ((h i s).iso (eq i)).map (e ≪≫ ·)

theorem ArcLaw.iso (h : ArcLaw o F) {x y : I → Arc P}
    (eq : ∀ i, (x i).span (o i) = (y i).span (o i)) :
    Nonempty (F.obj x ≅ F.obj y) :=
  replace_all (fun z => Nonempty (F.obj x ≅ F.obj z)) ⟨Iso.refl _⟩ fun i s ⟨e⟩ =>
    ((h i s).iso (eq i)).map (e ≪≫ ·)

theorem ArcLaw.iso_reps (h : ArcLaw o F) (z : ∀ i, Zoom P (o i)) (x) :
    Nonempty (F.obj x ≅ F.obj (sections (reps z x))) :=
  h.iso fun i => ((z i).span_rep (x i)).symm

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
