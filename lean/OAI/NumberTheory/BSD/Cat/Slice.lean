module
public import OAI.NumberTheory.BSD.Cat.FunDefs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage

open Obj Function

/-- Data of a full substage with length. See `Slice.Law` for the requirements. -/
@[ext] structure Slice (C : Stage) where
  ok : C.Obj → Prop
  /-- Weight, used on objects satisfying `ok`. -/
  wt : C.Obj → ℝ

namespace Slice

variable {C : Stage} (s : Slice C) {X Y Z : C.Obj}

class Law : Prop where
  ok_zero {X : C.Obj} (h : Subsingleton X) : s.ok X
  ok_inj {X Y : C.Obj} (hy : s.ok Y) (f : X ⟶ₒ Y) (hf : Injective f) : s.ok X
  ok_surj {X Y : C.Obj} (hx : s.ok X) (f : X ⟶ₒ Y) (hf : Surjective f) : s.ok Y
  ok_prod {X Y : C.Obj} (hx : s.ok X) (hy : s.ok Y) : s.ok (X ×ₒ Y)
  wt_nonneg {X : C.Obj} (hx : s.ok X) : 0 ≤ s.wt X
  wt_short {X Y Z : C.Obj} (hy : s.ok Y) {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z} (h : f.Short g) :
    s.wt X + s.wt Z = s.wt Y

export Law (ok_zero ok_inj ok_surj ok_prod wt_nonneg wt_short)

def len (U : X.Cut) : ℝ := s.wt U.sub

def gap (U V : X.Cut) : ℝ := s.len U - s.len (U ⊓ V)

def d1 (U V : X.Cut) : ℝ := s.gap U V + s.gap V U

@[simp] theorem wt_sub (U : X.Cut) : s.wt U.sub = s.len U := rfl

variable [s.Law]

theorem ok_iso (hx : s.ok X) (e : X ≅ₒ Y) : s.ok Y := s.ok_surj hx e.hom e.surjective

theorem ok_sub (hx : s.ok X) (U : X.Cut) : s.ok U.sub :=
  s.ok_inj hx U.incl U.incl_injective

theorem ok_quot (hx : s.ok X) (U : X.Cut) : s.ok U.quot :=
  s.ok_surj hx U.proj U.proj_surjective

theorem ok_interval (hx : s.ok X) (U V : X.Cut) : s.ok (U.interval V) :=
  s.ok_sub (s.ok_quot hx _) _

theorem ok_pi {ι : Type} [Finite ι] {A : ι → C.Obj} (h : ∀ i, s.ok (A i)) : s.ok (C.pi A) := by
  classical
  have H (S : Finset ι) : ∃ (Y : C.Obj) (_ : s.ok Y) (f : C.pi A ⟶ₒ Y),
      ∀ x y, f x = f y → ∀ i ∈ S, x i = y i := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨C.pi (fun z : Empty ↦ nomatch z), s.ok_zero ?_, 0, by simp⟩
      exact ⟨fun x y => funext fun z => nomatch z⟩
    | @insert i S _ ih =>
      obtain ⟨Y, hY, f, hf⟩ := ih
      refine ⟨_, s.ok_prod (h i) hY, (Obj.eval A i).prod f, fun x y e j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact congrArg Prod.fst e
      · exact hf x y (congrArg Prod.snd e) j h
  let := Fintype.ofFinite ι
  obtain ⟨Y, hY, f, hf⟩ := H Finset.univ
  exact s.ok_inj hY f (fun x y e => funext fun i => hf x y e i (Finset.mem_univ i))

theorem wt_zero (h : Subsingleton X) : s.wt X = 0 := by
  apply add_left_cancel (a := s.wt X)
  rw [add_zero]
  exact s.wt_short (s.ok_zero h) (f := X.id) (g := X.id)
    ⟨injective_id, Cut.ext fun x => Subsingleton.elim x (0 : X) ▸ iff_of_true
      (Cut.zero_mem _) (Cut.zero_mem _), surjective_id⟩

theorem wt_quot (hx : s.ok X) (U : X.Cut) : s.wt U.quot = s.wt X - s.len U :=
  eq_sub_of_add_eq' <| s.wt_short hx (f := U.incl) (g := U.proj)
    ⟨U.incl_injective, U.range_incl.trans U.ker_proj.symm, U.proj_surjective⟩

theorem wt_le_of_injective (hy : s.ok Y) (f : X ⟶ₒ Y) (hf : Injective f) :
    s.wt X ≤ s.wt Y :=
  (le_add_of_nonneg_right (s.wt_nonneg (s.ok_quot hy f.range))).trans_eq <|
    s.wt_short hy (f := f) (g := f.range.proj)
      ⟨hf, f.range.ker_proj.symm, f.range.proj_surjective⟩

theorem wt_le_of_surjective (hx : s.ok X) (f : X ⟶ₒ Y) (hf : Surjective f) :
    s.wt Y ≤ s.wt X :=
  (le_add_of_nonneg_left (s.wt_nonneg (s.ok_sub hx f.ker))).trans_eq <|
    s.wt_short hx (f := f.ker.incl) (g := f)
      ⟨f.ker.incl_injective, f.ker.range_incl, hf⟩

theorem wt_eq_of_bijective (hx : s.ok X) (f : X ⟶ₒ Y) (hf : Bijective f) :
    s.wt X = s.wt Y :=
  (s.wt_le_of_injective (s.ok_surj hx f hf.2) f hf.1).antisymm (s.wt_le_of_surjective hx f hf.2)

theorem wt_iso (hx : s.ok X) (e : X ≅ₒ Y) : s.wt X = s.wt Y :=
  s.wt_eq_of_bijective hx e.hom e.bijective

@[simp] theorem len_bot : s.len (⊥ : X.Cut) = 0 :=
  s.wt_zero ⟨fun x y => Subtype.ext ((Cut.mem_bot.mp x.2).trans (Cut.mem_bot.mp y.2).symm)⟩

theorem len_top (hx : s.ok X) : s.len (⊤ : X.Cut) = s.wt X :=
  s.wt_eq_of_bijective (s.ok_sub hx _) (⊤ : X.Cut).incl
    ⟨Cut.incl_injective _, fun x => ⟨⟨x, trivial⟩, rfl⟩⟩

theorem len_mono (hx : s.ok X) : Monotone (s.len (X := X)) := by
  intro U V h
  apply s.wt_le_of_injective (s.ok_sub hx _) (X.id.subMap U V (by simpa))
  intro x y e
  exact U.incl_injective (by simpa using congrArg V.incl e)

theorem len_nonneg (hx : s.ok X) (U : X.Cut) : 0 ≤ s.len U :=
  s.wt_nonneg (s.ok_sub hx U)

theorem len_le_wt (hx : s.ok X) (U : X.Cut) : s.len U ≤ s.wt X :=
  s.wt_le_of_injective hx U.incl U.incl_injective

set_option backward.isDefEq.respectTransparency false in
theorem rank (hx : s.ok X) (f : X ⟶ₒ Y) (U : X.Cut) :
    s.len (f.map U) + s.len (U ⊓ f.ker) = s.len U := by
  let K := U ⊓ f.ker
  rw [add_comm]
  apply s.wt_short (s.ok_sub hx U)
    (f := X.id.subMap K U (by simpa using show K ≤ U from inf_le_left))
    (g := f.subMap U _ le_rfl)
  refine ⟨?_, ?_, ?_⟩
  · intro x y e
    exact K.incl_injective (by simpa using congrArg U.incl e)
  · apply Cut.ext
    intro x
    rw [Hom.mem_range, Hom.mem_ker, ← (f.map U).incl_injective.eq_iff, map_zero,
      Hom.incl_subMap]
    constructor
    · rintro ⟨y, rfl⟩
      simpa using (Hom.mem_ker.mp (show K.incl y ∈ f.ker from y.2.2))
    · intro h
      refine ⟨⟨U.incl x, U.incl_mem x, Hom.mem_ker.mpr h⟩, U.incl_injective ?_⟩
      simp
  · intro y
    obtain ⟨x, hx, e⟩ := Hom.mem_map.mp ((f.map U).incl_mem y)
    exact ⟨⟨x, hx⟩, (f.map U).incl_injective (by simpa using e)⟩

theorem len_map (hx : s.ok X) (f : X ⟶ₒ Y) (U : X.Cut) :
    s.len (f.map U) = s.gap U f.ker :=
  eq_sub_of_add_eq (s.rank hx f U)

theorem len_proj_map (hx : s.ok X) (U V : X.Cut) :
    s.len (U.proj.map V) = s.gap V U := by
  rw [s.len_map hx, U.ker_proj]

theorem wt_interval (hx : s.ok X) (U V : X.Cut) :
    s.wt (U.interval V) = s.gap V U := s.len_proj_map hx U V

theorem len_val (hx : s.ok X) (U V : X.Cut) :
    s.len (U ⊓ V) + s.len (U ⊔ V) = s.len U + s.len V := by
  have hv : V.proj.map V = ⊥ :=
    bot_unique (Hom.map_le.mpr (le_of_eq V.ker_proj.symm))
  have h := s.len_proj_map hx V (U ⊔ V)
  rw [Hom.map_sup, hv, sup_bot_eq, s.len_proj_map hx, gap, gap,
    inf_eq_right.mpr (show V ≤ U ⊔ V from le_sup_right)] at h
  linarith only [h]

def val (hx : s.ok X) : HeckeWeil.AR.Val X.Cut := ⟨s.len, s.len_mono hx, s.len_val hx⟩

@[simp] theorem val_apply (hx : s.ok X) (U : X.Cut) :
    s.val hx U = s.len U := rfl

@[simp] theorem val_gap (hx : s.ok X) (U V : X.Cut) :
    (s.val hx).gap U V = s.gap U V := rfl

@[simp] theorem val_d1 (hx : s.ok X) (U V : X.Cut) :
    (s.val hx).d1 U V = s.d1 U V := rfl

/-! ## The substage -/

structure Mark (α : Type 1) [AddCommGroup α] where
  base : C.Mark α
  ok : s.ok ⟨α, base⟩

namespace Mark

variable {α β : Type 1} [AddCommGroup α] [AddCommGroup β] {s}

abbrev obj (a : s.Mark α) : C.Obj := ⟨α, a.base⟩

open Classical in
def mass (a : s.Mark α) (U : AddSubgroup α) : ℝ :=
  if h : C.adm a.base U then s.len (X := a.obj) ⟨U, h⟩ else 0

omit [s.Law] in
theorem mass_sg (a : s.Mark α) (U : a.obj.Cut) : a.mass U.sg = s.len U :=
  dite_eq_left U.adm

theorem mass_bot (a : s.Mark α) : a.mass ⊥ = 0 :=
  (a.mass_sg ⊥).trans s.len_bot

theorem mass_mono (a : s.Mark α) (U V : a.obj.Cut) (h : U ≤ V) :
    a.mass U.sg ≤ a.mass V.sg := by
  rw [mass_sg, mass_sg]; exact s.len_mono a.ok h

theorem mass_val (a : s.Mark α) (U V : a.obj.Cut) :
    a.mass (U ⊓ V).sg + a.mass (U ⊔ V).sg = a.mass U.sg + a.mass V.sg := by
  simp only [mass_sg]; exact s.len_val a.ok U V

theorem mass_map (a : s.Mark α) (b : s.Mark β) (f : a.obj ⟶ₒ b.obj) (U : a.obj.Cut) :
    b.mass (f.map U).sg + a.mass (U ⊓ f.ker).sg = a.mass U.sg := by
  rw [mass_sg, mass_sg, mass_sg]; exact s.rank a.ok f U

end Mark

/-- Full subcategory with the new length. -/
@[implicit_reducible] def stage : Stage where
  Mark := s.Mark
  adm a := C.adm a.base
  wt a := a.mass
  wire a b := C.wire a.base b.base
  mp a b := ⟨C.mp a.base b.base, s.ok_prod a.ok b.ok⟩
  mPi x := ⟨C.mPi fun i => (x i).base, s.ok_pi (A := fun i => (x i).obj) fun i => (x i).ok⟩
  ms a U h := ⟨C.ms a.base U h, s.ok_sub a.ok ⟨U, h⟩⟩
  mq a U h := ⟨C.mq a.base U h, s.ok_quot a.ok ⟨U, h⟩⟩
  mt a e := ⟨C.mt a.base e, s.ok_iso a.ok (a.obj.transportIso e)⟩
  adm_bot a := C.adm_bot a.base
  adm_top a := C.adm_top a.base
  adm_inf a := C.adm_inf a.base
  adm_sup a := C.adm_sup a.base
  wt_bot a := a.mass_bot
  wt_mono a _ _ h k := a.mass_mono ⟨_, h⟩ ⟨_, k⟩
  wt_val a _ _ h k := a.mass_val ⟨_, h⟩ ⟨_, k⟩
  adm_map hf := C.adm_map hf
  adm_comap hf := C.adm_comap hf
  wt_map {_ _} _ _ {a b _ U} hf hu := a.mass_map b ⟨_, IsHom.wire hf⟩ ⟨U, hu⟩
  wid a := C.wid a.base
  wcomp hf hg := C.wcomp hf hg
  wpair hf hg := C.wpair hf hg
  wfst a b := C.wfst a.base b.base
  wsnd a b := C.wsnd a.base b.base
  weval x := C.weval (fun i => (x i).base)
  wincl a := C.wincl a.base
  wproj a := C.wproj a.base
  wtrans a := C.wtrans a.base

/-! ### Forgetting, wrapping. The underlying operations (`sub`, `quot`,
`map`, `comap`, etc.) give definitional equalities across this boundary.
Prefer `s.cut` over the propositionally equal `s.forget.cut`. -/

@[implicit_reducible] def wrap (X : C.Obj) (h : s.ok X) : s.stage.Obj :=
  ⟨X, ⟨X.mark, h⟩⟩

@[implicit_reducible] def forget : AddFun s.stage C where
  obj x := ⟨x, x.mark.base⟩
  map f := ⟨f, by obtain ⟨U, h⟩ := f.ok; exact ⟨⟨U.sg, U.adm⟩, h⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl

variable {x y z : s.stage.Obj}

theorem ok_forget (x : s.stage.Obj) : s.ok (s.forget.obj x) := x.mark.ok

@[implicit_reducible] def cut : x.Cut ≃o (s.forget.obj x).Cut where
  toFun U := ⟨U.sg, U.adm⟩
  invFun U := ⟨U.sg, U.adm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[implicit_reducible] def wrapCut (hx : s.ok X) : X.Cut ≃o (s.wrap X hx).Cut :=
  (s.cut (x := s.wrap X hx)).symm

def preimage (f : s.forget.obj x ⟶ₒ s.forget.obj y) : x ⟶ₒ y :=
  ⟨f, by obtain ⟨U, h⟩ := f.ok; exact ⟨⟨U.sg, U.adm⟩, h⟩⟩

def preimageIso (e : s.forget.obj x ≅ₒ s.forget.obj y) : x ≅ₒ y :=
  ⟨s.preimage e.hom, e.bijective⟩

def wrapHom (hx : s.ok X) (hy : s.ok Y) (f : X ⟶ₒ Y) : s.wrap X hx ⟶ₒ s.wrap Y hy :=
  s.preimage f

def wrapIso (hx : s.ok X) (hy : s.ok Y) (e : X ≅ₒ Y) : s.wrap X hx ≅ₒ s.wrap Y hy :=
  s.preimageIso e

theorem forget_wrap (X : C.Obj) (hx : s.ok X) : s.forget.obj (s.wrap X hx) = X := rfl

theorem wrap_forget (x : s.stage.Obj) : s.wrap _ (s.ok_forget x) = x := rfl

@[simp] theorem mem_cut (U : x.Cut) (a : s.forget.obj x) :
    a ∈ s.cut U ↔ (a : x) ∈ U := Iff.rfl

@[simp] theorem mem_wrapCut (hx : s.ok X) (U : X.Cut) (a : s.wrap X hx) :
    a ∈ s.wrapCut hx U ↔ (a : X) ∈ U := Iff.rfl

theorem cut_wrapCut (hx : s.ok X) (U : X.Cut) : s.cut (s.wrapCut hx U) = U := rfl
theorem wrapCut_cut (U : x.Cut) : s.wrapCut (s.ok_forget x) (s.cut U) = U := rfl

@[simp] theorem forget_cut (U : x.Cut) : s.forget.cut U = s.cut U :=
  (s.cut U).range_incl

@[simp] theorem forget_map_preimage (f : s.forget.obj x ⟶ₒ s.forget.obj y) :
    s.forget.map (s.preimage f) = f := rfl
@[simp] theorem preimage_forget_map (f : x ⟶ₒ y) : s.preimage (s.forget.map f) = f := rfl

instance : s.forget.Faithful where
  injective_map := congrArg s.preimage

instance : s.forget.Full where
  surjective_map f := ⟨s.preimage f, rfl⟩

theorem forget_exact (f : x ⟶ₒ y) (g : y ⟶ₒ z) :
    (s.forget.map f).Exact (s.forget.map g) ↔ f.Exact g :=
  s.cut.injective.eq_iff (a := f.range) (b := g.ker)

theorem wrapHom_exact (hx : s.ok X) (hy : s.ok Y) (hz : s.ok Z) (f : X ⟶ₒ Y) (g : Y ⟶ₒ Z) :
    (s.wrapHom hx hy f).Exact (s.wrapHom hy hz g) ↔ f.Exact g :=
  (s.forget_exact _ _).symm

instance : s.forget.Exact where
  map_lexact h := ⟨h.1, (s.forget_exact _ _).mpr h.2⟩
  map_rexact h := ⟨(s.forget_exact _ _).mpr h.1, h.2⟩

@[simp] theorem len_cut (U : x.Cut) : s.len (s.cut U) = HeckeWeil.AR.len U :=
  (Mark.mass_sg x.mark (s.cut U)).symm

@[simp] theorem wt_forget (x : s.stage.Obj) : s.wt (s.forget.obj x) = x.vol :=
  (s.len_top (s.ok_forget x)).symm.trans (s.len_cut (⊤ : x.Cut))

@[simp] theorem gap_cut (U V : x.Cut) : s.gap (s.cut U) (s.cut V) = HeckeWeil.AR.gap U V := by
  simp only [gap, ← map_inf, len_cut, HeckeWeil.AR.gap]

@[simp] theorem d1_cut (U V : x.Cut) : s.d1 (s.cut U) (s.cut V) = HeckeWeil.AR.d1 U V := by
  simp only [d1, gap_cut, HeckeWeil.AR.d1]

@[simp] theorem vol_wrap (X : C.Obj) (hx : s.ok X) : (s.wrap X hx).vol = s.wt X :=
  (s.wt_forget _).symm

@[simp] theorem len_wrapCut (hx : s.ok X) (U : X.Cut) :
    HeckeWeil.AR.len (s.wrapCut hx U) = s.len U :=
  (s.len_cut _).symm

@[simp] theorem gap_wrapCut (hx : s.ok X) (U V : X.Cut) :
    HeckeWeil.AR.gap (s.wrapCut hx U) (s.wrapCut hx V) = s.gap U V :=
  (s.gap_cut _ _).symm

@[simp] theorem d1_wrapCut (hx : s.ok X) (U V : X.Cut) :
    HeckeWeil.AR.d1 (s.wrapCut hx U) (s.wrapCut hx V) = s.d1 U V :=
  (s.d1_cut _ _).symm

instance [C.Bounded] : s.stage.Bounded where
  skeleton := by
    obtain ⟨ι, A, h⟩ := Bounded.skeleton (C := C)
    refine ⟨{i : ι // s.ok (A i)}, fun i => s.wrap _ i.2, fun x => ?_⟩
    obtain ⟨i, ⟨e⟩⟩ := h (s.forget.obj x)
    exact ⟨⟨i, s.ok_iso (s.ok_forget x) e⟩, ⟨s.preimageIso e⟩⟩

section lift

variable {D : Stage} (F : AddFun D C) (h : ∀ X, s.ok (F.obj X))

@[implicit_reducible] def lift (h : ∀ X, s.ok (F.obj X)) : AddFun D s.stage where
  obj X := s.wrap _ (h X)
  map f := s.wrapHom _ _ (F.map f)
  map_id X := by rw [F.map_id]; rfl
  map_comp _ _ := by rw [F.map_comp]; rfl
  map_add _ _ := by rw [F.map_add]; rfl

theorem forget_comp_lift : s.forget.comp (s.lift F h) = F := rfl

theorem lift_cut {W : D.Obj} (U : W.Cut) :
    (s.lift F h).cut U = s.wrapCut (h W) (F.cut U) := rfl

instance [F.LExact] : (s.lift F h).LExact where
  map_lexact hfg :=
    ⟨(F.map_lexact hfg).1, (s.forget_exact _ _).mp (F.map_lexact hfg).2⟩

instance [F.RExact] : (s.lift F h).RExact where
  map_rexact hfg :=
    ⟨(s.forget_exact _ _).mp (F.map_rexact hfg).1, (F.map_rexact hfg).2⟩

instance [F.Exact] : (s.lift F h).Exact where

end lift

/-! ### Additional length API -/

theorem wt_prod (hx : s.ok X) (hy : s.ok Y) :
    s.wt (X ×ₒ Y) = s.wt X + s.wt Y :=
  (s.wt_forget (s.wrap X hx ×ₒ s.wrap Y hy)).trans (by simp)

theorem wt_pi {ι : Type} [Fintype ι] {A : ι → C.Obj} (h : ∀ i, s.ok (A i)) :
    s.wt (C.pi A) = ∑ i, s.wt (A i) :=
  (s.wt_forget (s.stage.pi fun i => s.wrap _ (h i))).trans (by simp [Obj.vol_pi])

theorem len_prod (hx : s.ok X) (hy : s.ok Y) (U : X.Cut) (V : Y.Cut) :
    s.len (U.prod V) = s.len U + s.len V :=
  (s.len_cut ((s.wrapCut hx U).prod (s.wrapCut hy V))).trans (by simp)

theorem len_pi {ι : Type} [Fintype ι] {A : ι → C.Obj} (h : ∀ i, s.ok (A i))
    (U : ∀ i, (A i).Cut) : s.len (Cut.pi U) = ∑ i, s.len (U i) :=
  (s.len_cut (Cut.pi fun i => s.wrapCut (h i) (U i))).trans (by simp [Cut.len_pi])

/-! Re-export of the `HeckeWeil.AR.Val` gap API for ease of rewriting. -/

section
omit [s.Law]

theorem gap_eq (U V : X.Cut) : s.gap U V = s.len U - s.len (U ⊓ V) := rfl

theorem gap_of_le {U V : X.Cut} (h : U ≤ V) : s.gap U V = 0 := by
  rw [gap, inf_eq_left.mpr h, sub_self]

theorem gap_of_ge {U V : X.Cut} (h : V ≤ U) : s.gap U V = s.len U - s.len V := by
  rw [gap, inf_eq_right.mpr h]

@[simp] theorem gap_self (U : X.Cut) : s.gap U U = 0 := s.gap_of_le le_rfl

theorem gap_sub_rev (U V : X.Cut) : s.gap U V - s.gap V U = s.len U - s.len V := by
  rw [gap, gap, inf_comm]
  ring

@[simp] theorem gap_inf (U V : X.Cut) : s.gap U (U ⊓ V) = s.gap U V :=
  s.gap_of_ge inf_le_left

@[simp] theorem gap_inf' (U V : X.Cut) : s.gap U (V ⊓ U) = s.gap U V := by
  rw [inf_comm, gap_inf]

theorem d1_eq (U V : X.Cut) : s.d1 U V = s.gap U V + s.gap V U := rfl

theorem d1_comm (U V : X.Cut) : s.d1 U V = s.d1 V U := add_comm ..

@[simp] theorem d1_self (U : X.Cut) : s.d1 U U = 0 := by simp [d1]

theorem d1_of_le {U V : X.Cut} (h : U ≤ V) : s.d1 U V = s.len V - s.len U := by
  rw [d1, s.gap_of_le h, zero_add, s.gap_of_ge h]

theorem d1_of_ge {U V : X.Cut} (h : V ≤ U) : s.d1 U V = s.len U - s.len V :=
  (s.d1_comm ..).trans (s.d1_of_le h)

end

section
variable (hX : s.ok X)
include hX

theorem gap_eq_sup (U V : X.Cut) : s.gap U V = s.len (U ⊔ V) - s.len V :=
  (s.val hX).gap_eq_sup U V

theorem gap_nonneg (U V : X.Cut) : 0 ≤ s.gap U V :=
  (s.val hX).gap_nonneg U V

theorem sub_le_gap (U V : X.Cut) : s.len U - s.len V ≤ s.gap U V :=
  (s.val hX).sub_le_gap U V

theorem gap_sup (U V : X.Cut) : s.gap (U ⊔ V) V = s.gap U V :=
  (s.val hX).gap_sup U V

theorem gap_sup' (U V : X.Cut) : s.gap (V ⊔ U) V = s.gap U V :=
  (s.val hX).gap_sup' U V

theorem gap_mono_left {U V : X.Cut} (h : U ≤ V) (W : X.Cut) : s.gap U W ≤ s.gap V W :=
  (s.val hX).gap_mono_left h W

theorem gap_anti_right (U : X.Cut) {V W : X.Cut} (h : V ≤ W) : s.gap U W ≤ s.gap U V :=
  (s.val hX).gap_anti_right U h

theorem gap_mono {U V W T : X.Cut} (hx : U ≤ V) (hz : T ≤ W) : s.gap U W ≤ s.gap V T :=
  (s.val hX).gap_mono hx hz

theorem gap_triangle (U V W : X.Cut) : s.gap U W ≤ s.gap U V + s.gap V W :=
  (s.val hX).gap_triangle U V W

theorem gap_sort (U V W T : X.Cut) :
    s.gap (U ⊓ V) (W ⊓ T) + s.gap (U ⊔ V) (W ⊔ T) ≤ s.gap U W + s.gap V T :=
  (s.val hX).gap_sort U V W T

theorem gap_inf_le (U V W T : X.Cut) :
    s.gap (U ⊓ V) (W ⊓ T) ≤ s.gap U W + s.gap V T :=
  (s.val hX).gap_inf_le U V W T

theorem gap_sup_le (U V W T : X.Cut) :
    s.gap (U ⊔ V) (W ⊔ T) ≤ s.gap U W + s.gap V T :=
  (s.val hX).gap_sup_le U V W T

theorem d1_eq_sub (U V : X.Cut) : s.d1 U V = s.len (U ⊔ V) - s.len (U ⊓ V) :=
  (s.val hX).d1_eq_sub U V

theorem d1_nonneg (U V : X.Cut) : 0 ≤ s.d1 U V :=
  (s.val hX).d1_nonneg U V

theorem gap_le_d1 (U V : X.Cut) : s.gap U V ≤ s.d1 U V :=
  (s.val hX).gap_le_d1 U V

theorem abs_sub_le_d1 (U V : X.Cut) : |s.len U - s.len V| ≤ s.d1 U V :=
  (s.val hX).abs_sub_le_d1 U V

theorem d1_triangle (U V W : X.Cut) : s.d1 U W ≤ s.d1 U V + s.d1 V W :=
  (s.val hX).d1_triangle U V W

theorem d1_sort (U V W T : X.Cut) :
    s.d1 (U ⊓ V) (W ⊓ T) + s.d1 (U ⊔ V) (W ⊔ T) ≤ s.d1 U W + s.d1 V T :=
  (s.val hX).d1_sort U V W T

theorem d1_inf_le (U V W T : X.Cut) :
    s.d1 (U ⊓ V) (W ⊓ T) ≤ s.d1 U W + s.d1 V T :=
  (s.val hX).d1_inf_le U V W T

theorem d1_sup_le (U V W T : X.Cut) :
    s.d1 (U ⊔ V) (W ⊔ T) ≤ s.d1 U W + s.d1 V T :=
  (s.val hX).d1_sup_le U V W T

theorem gap_inf_right_le (U V W : X.Cut) :
    s.gap (U ⊓ W) (V ⊓ W) ≤ s.gap U V :=
  (s.val hX).gap_inf_right_le U V W

theorem gap_inf_left_le (U V W : X.Cut) :
    s.gap (U ⊓ V) (U ⊓ W) ≤ s.gap V W :=
  (s.val hX).gap_inf_left_le U V W

theorem gap_sup_right_le (U V W : X.Cut) :
    s.gap (U ⊔ W) (V ⊔ W) ≤ s.gap U V :=
  (s.val hX).gap_sup_right_le U V W

theorem gap_sup_left_le (U V W : X.Cut) :
    s.gap (U ⊔ V) (U ⊔ W) ≤ s.gap V W :=
  (s.val hX).gap_sup_left_le U V W

theorem d1_inf_right_le (U V W : X.Cut) :
    s.d1 (U ⊓ W) (V ⊓ W) ≤ s.d1 U V :=
  (s.val hX).d1_inf_right_le U V W

theorem d1_inf_left_le (U V W : X.Cut) :
    s.d1 (U ⊓ V) (U ⊓ W) ≤ s.d1 V W :=
  (s.val hX).d1_inf_left_le U V W

theorem d1_sup_right_le (U V W : X.Cut) :
    s.d1 (U ⊔ W) (V ⊔ W) ≤ s.d1 U V :=
  (s.val hX).d1_sup_right_le U V W

theorem d1_sup_left_le (U V W : X.Cut) :
    s.d1 (U ⊔ V) (U ⊔ W) ≤ s.d1 V W :=
  (s.val hX).d1_sup_left_le U V W

end

theorem gap_map (hx : s.ok X) (f : X ⟶ₒ Y) (U : X.Cut) (V : Y.Cut) :
    s.gap (f.map U) V = s.gap U (f.comap V) := by
  have h : f.ker ≤ f.comap V := f.comap_mono bot_le
  rw [gap, ← Hom.map_inf_comap, s.len_map hx, s.len_map hx, gap, gap, inf_assoc,
    inf_eq_right.mpr h, sub_sub_sub_cancel_right]
  rfl

theorem gap_map_le (hx : s.ok X) (f : X ⟶ₒ Y) (U V : X.Cut) :
    s.gap (f.map U) (f.map V) ≤ s.gap U V :=
  (s.gap_map hx ..).trans_le (s.gap_anti_right hx _ (f.gc.le_u_l _))

theorem d1_map_le (hx : s.ok X) (f : X ⟶ₒ Y) (U V : X.Cut) :
    s.d1 (f.map U) (f.map V) ≤ s.d1 U V :=
  add_le_add (s.gap_map_le hx ..) (s.gap_map_le hx ..)

theorem gap_comap_le (hx : s.ok X) (hy : s.ok Y) (f : X ⟶ₒ Y) (U V : Y.Cut) :
    s.gap (f.comap U) (f.comap V) ≤ s.gap U V :=
  (s.gap_map hx ..).symm.trans_le (s.gap_mono_left hy (f.gc.l_u_le _) _)

theorem d1_comap_le (hx : s.ok X) (hy : s.ok Y) (f : X ⟶ₒ Y) (U V : Y.Cut) :
    s.d1 (f.comap U) (f.comap V) ≤ s.d1 U V :=
  add_le_add (s.gap_comap_le hx hy ..) (s.gap_comap_le hx hy ..)

theorem len_map_le (hx : s.ok X) (f : X ⟶ₒ Y) (U : X.Cut) :
    s.len (f.map U) ≤ s.len U :=
  (s.len_map hx ..).trans_le (sub_le_self _ (s.len_nonneg hx _))

theorem len_map_of_injective (hx : s.ok X) (f : X ⟶ₒ Y) (hf : Injective f) (U : X.Cut) :
    s.len (f.map U) = s.len U := by
  rw [s.len_map hx, Hom.ker_eq_bot.mpr hf, gap, inf_bot_eq, len_bot, sub_zero]

theorem gap_map_of_injective (hx : s.ok X) (f : X ⟶ₒ Y) (hf : Injective f) (U V : X.Cut) :
    s.gap (f.map U) (f.map V) = s.gap U V := by
  rw [s.gap_map hx, Hom.comap_map_of_injective hf]

theorem gap_comap_of_surjective (hx : s.ok X) (f : X ⟶ₒ Y) (hf : Surjective f) (U V : Y.Cut) :
    s.gap (f.comap U) (f.comap V) = s.gap U V := by
  rw [← s.gap_map hx, Hom.map_comap_of_surjective hf]

/-! ### Strict lengths and completeness -/

theorem strict_of_pos
    (h : ∀ {X : C.Obj}, s.ok X → ¬ Subsingleton X → 0 < s.wt X) :
    s.stage.Strict where
  cuts x := by
    constructor
    intro U V lt
    rw [← sub_pos, ← HeckeWeil.AR.gap_of_ge lt.le, ← Cut.vol_interval, ← s.wt_forget]
    apply h (s.ok_forget _)
    intro hs
    apply lt.not_ge
    intro a ha
    exact ((U.cls_eq_zero V) ⟨a, ha⟩).mp (hs.elim _ _)

section
variable [s.stage.Strict]

theorem strictMono_len (hx : s.ok X) : StrictMono (s.len (X := X)) := by
  intro U V h
  simpa only [len_wrapCut] using HeckeWeil.AR.strictMono_len ((s.wrapCut hx).strictMono h)

theorem eq_of_len (hx : s.ok X) {U V : X.Cut} (h : U ≤ V) (e : s.len V ≤ s.len U) :
    U = V := by
  by_contra ne
  exact (s.strictMono_len hx (lt_of_le_of_ne h ne)).not_ge e

theorem eq_of_len_eq (hx : s.ok X) {U V : X.Cut} (h : U ≤ V) (e : s.len U = s.len V) :
    U = V := s.eq_of_len hx h e.ge

theorem len_eq_zero (hx : s.ok X) {U : X.Cut} : s.len U = 0 ↔ U = ⊥ := by
  rw [← s.len_bot (X := X)]
  exact ⟨fun h => (s.eq_of_len_eq hx bot_le h.symm).symm, congrArg _⟩

theorem wt_eq_zero (hx : s.ok X) : s.wt X = 0 ↔ Subsingleton X := by
  refine ⟨?_, s.wt_zero⟩
  rw [← s.len_top hx, s.len_eq_zero hx]
  intro e
  have hz (x : X) : x = 0 := Cut.mem_bot.mp (e.le Cut.mem_top)
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

theorem gap_eq_zero (hx : s.ok X) {U V : X.Cut} :
    s.gap U V = 0 ↔ U ≤ V :=
  ⟨fun h => inf_eq_left.mp (s.eq_of_len_eq hx inf_le_left (sub_eq_zero.mp h).symm), s.gap_of_le⟩

theorem d1_eq_zero (hx : s.ok X) {U V : X.Cut} :
    s.d1 U V = 0 ↔ U = V := by
  rw [d1, add_eq_zero_iff_of_nonneg (s.gap_nonneg hx ..) (s.gap_nonneg hx ..),
    s.gap_eq_zero hx, s.gap_eq_zero hx, le_antisymm_iff]

@[simp] theorem dist_wrapCut (hx : s.ok X) (U V : X.Cut) :
    dist (s.wrapCut hx U) (s.wrapCut hx V) = s.d1 U V :=
  s.d1_wrapCut hx U V

theorem full_iff : s.stage.Full ↔
    ∀ {X : C.Obj}, s.ok X → ∀ (U : ℕ → X.Cut),
      (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, s.d1 (U m) (U n) < ε) →
      ∃ V, ∀ ε > 0, ∃ N, ∀ n ≥ N, s.d1 (U n) V < ε := by
  constructor
  · intro _ X hx U hc
    have h : CauchySeq (fun n ↦ s.wrapCut hx (U n)) := by
      simpa only [Metric.cauchySeq_iff, dist_wrapCut] using hc
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete h
    obtain ⟨V, rfl⟩ := (s.wrapCut hx).surjective v
    exact ⟨V, by simpa only [Metric.tendsto_atTop, dist_wrapCut] using hv⟩
  · intro h
    constructor
    intro x
    apply Metric.complete_of_cauchySeq_tendsto
    intro U hc
    obtain ⟨V, hV⟩ := h (s.ok_forget x) (fun n ↦ s.cut (U n)) <| by
      simp only [d1_cut]
      exact Metric.cauchySeq_iff.mp hc
    obtain ⟨v, rfl⟩ := s.cut.surjective V
    simp only [d1_cut] at hV
    exact ⟨v, Metric.tendsto_atTop.mpr hV⟩

end
end Slice
end OAI.NumberTheory.ShaFiniteness.Stage
