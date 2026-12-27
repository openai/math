module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Push
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Compare

/-!
# Slot bookkeeping with restrictions

Here slot means QSlot. A folio is a list of cuts and a degree.
We use both the page (chart diagram at that folio) and its sections;
restriction along a change of cuts and increase of degree is canonical
whenever it's defined, i.e. factors through projection in the source.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P2
open SharedCat

variable {I T C : Type*}
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C]

structure Folio (T : Type*) [AddCommGroup T] [Preorder T] where
  ps : List (Cut T)
  d : T

namespace Folio

variable (x y z : Folio T)

/-- With these elementary inequalities between folios there will
always be a restriction. -/
structure Sub : Prop where
  le : x.d ≤ y.d
  reach : ∀ p ∈ x.ps, ∃ q ∈ y.ps, x.d - p ≤ y.d - q

instance : Preorder (Folio T) where
  le := Sub
  le_refl _ := ⟨le_rfl, fun p hp => ⟨p,hp,le_rfl⟩⟩
  le_trans a b c h k := by
    refine ⟨h.le.trans k.le, fun p hp => ?_⟩
    obtain ⟨q,hq,l⟩ := h.reach p hp
    obtain ⟨r,hr,t⟩ := k.reach q hq
    exact ⟨r,hr,l.trans t⟩

variable {x y z}

lemma le_of_subset (h : x.d ≤ y.d) (s : x.ps ⊆ y.ps) : x ≤ y :=
  ⟨h, fun p hp => ⟨p,s hp, sub_le_sub_right h _⟩⟩

lemma le_of_part (h : x.d ≤ y.d) (s : ∀ p ∈ x.ps, ∃ q ∈ y.ps, q ≤ p) : x ≤ y :=
  ⟨h, fun p hp => let ⟨q,hq,l⟩ := s p hp; ⟨q,hq,sub_le_sub h l⟩⟩

variable (X : Sh I T C)

/-- Chart-level slot at a folio. -/
abbrev page (x : Folio T) (X : Sh I T C) : Chart I ⥤ C :=
  (QSlot X x.ps).obj x.d

abbrev drop (x : Folio T) (X : Sh I T C) : X.obj x.d ⟶ x.page X :=
  (QSlot.π X x.ps).app x.d

structure Sends (x y : Folio T) : Prop where
  le : x.d ≤ y.d
  factor : ∃ f : x.page X ⟶ y.page X, x.drop X ≫ f = X.map (homOfLE le) ≫ y.drop X

variable {X} {Y Z : Sh I T C}

namespace Sends
variable (h : Sends X x y)

def fwd : x.page X ⟶ y.page X := h.factor.choose

@[reassoc]
lemma fac : x.drop X ≫ h.fwd = X.map (homOfLE h.le) ≫ y.drop X :=
  h.factor.choose_spec

lemma fwd_eq (f) (hf : x.drop X ≫ f = X.map (homOfLE h.le) ≫ y.drop X) :
    h.fwd = f := (cancel_epi (x.drop X)).mp (h.fac.trans hf.symm)

@[simp] lemma fwd_self (h : Sends X x x) : h.fwd = 𝟙 _ := h.fwd_eq _ (by simp)

include h

private lemma fac_comp (k : Sends X y z) :
    x.drop X ≫ h.fwd ≫ k.fwd = X.map (homOfLE (h.le.trans k.le)) ≫ z.drop X := by
  rw [h.fac_assoc, k.fac, ← X.map_comp_assoc]; rfl

lemma trans (k : Sends X y z) : Sends X x z :=
  ⟨_,_,h.fac_comp k⟩

@[reassoc]
lemma fwd_comp (k : Sends X y z) : h.fwd ≫ k.fwd = (h.trans k).fwd :=
  ((h.trans k).fwd_eq _ (h.fac_comp k)).symm

end Sends

variable (X)

lemma sends_of_kills (e : x.d ≤ y.d)
    (hk : QSlot.Kills X x.ps (X.map (homOfLE e) ≫ y.drop X)) : Sends X x y :=
  ⟨e,(QSlot.π_isProjection X _ _).factors _ hk⟩

lemma sends_of_killed (e : x.d ≤ y.d)
    (hk : ∀ p ∈ x.ps, QSlot.Killed (QSlot X y.ps) (p +
      ⟨y.d - x.d, sub_nonneg.mpr e⟩)) : Sends X x y := by
  apply sends_of_kills X e
  intro p hp
  unfold QSlot.inc drop
  rw [← X.map_comp_assoc, NatTrans.naturality, (hk p hp).eq_zero _ ?_, comp_zero]
  change _ + (_ + (y.d - x.d)) ≤ _
  exact le_of_eq (by abel)

lemma sends (h : x ≤ y) : Sends X x y := by
  apply sends_of_killed X h.1
  intro p hp
  obtain ⟨q,hq,i⟩ := h.2 p hp
  apply (QSlot.killed X hq).mono
  change q.1 ≤ p.1 + (y.d - x.d)
  rw [← sub_le_iff_le_add', le_sub_iff_add_le, add_comm,
    ← add_sub_assoc, ← sub_add_eq_add_sub, ← le_sub_iff_add_le]
  exact i

lemma sends_res (e : x.d ≤ y.d)
    (k : ∀ p ∈ x.ps, QSlot.Killed (QSlot X y.ps) p) : Sends X x y :=
  sends_of_killed X e (fun p hp => (k p hp).mono
    (show p.1 ≤ p.1 + (y.d - x.d) from le_add_of_nonneg_right (sub_nonneg.mpr e)))

variable {X}

abbrev pageMap (x : Folio T) (f : X ⟶ Y) : x.page X ⟶ x.page Y :=
  (QSlot.map x.ps f).app x.d

@[reassoc]
lemma Sends.fwd_map (h : Sends X x y) (k : Sends Y x y) (f : X ⟶ Y) :
    h.fwd ≫ y.pageMap f = x.pageMap f ≫ k.fwd := by
  rw [← cancel_epi (x.drop X), h.fac_assoc]
  rw [QSlot.π_map_app, QSlot.π_map_app_assoc, k.fac, NatTrans.naturality_assoc]

variable [Finite I]

/-- Sections. -/
abbrev val (x : Folio T) (X : Sh I T C) := (Γ (QSlot X x.ps)).obj x.d

/-- Coefficient change on sections. -/
abbrev map (x : Folio T) (f : X ⟶ Y) : x.val X ⟶ x.val Y :=
  (Γmap (QSlot.map x.ps f)).app x.d

def Sends.res (h : Sends X x y) : x.val X ⟶ y.val X :=
  (sections ..).map h.fwd

lemma Sends.res_eq (h : Sends X x y) (f)
    (hf : x.drop X ≫ f = X.map (homOfLE h.le) ≫ y.drop X) :
    h.res = (sections ..).map f :=
  congrArg _ (h.fwd_eq f hf)

@[simp]
lemma Sends.res_self (h : Sends X x x) : h.res = 𝟙 _ := by
  rw [res, fwd_self]
  exact (sections ..).map_id _

@[reassoc]
lemma Sends.res_comp (h : Sends X x y) (k : Sends X y z) :
    h.res ≫ k.res = (h.trans k).res :=
  ((sections ..).map_comp ..).symm.trans (congrArg _ (h.fwd_comp k))

@[reassoc]
lemma Sends.res_nat (h : Sends X x y) (k : Sends Y x y) (f : X ⟶ Y) :
    h.res ≫ y.map f = x.map f ≫ k.res :=
  ((sections ..).map_comp ..).symm.trans ((congrArg (sections ..).map (h.fwd_map k f)).trans
    ((sections ..).map_comp ..))

lemma Sends.res_iso (h : Sends X x y) (k : Sends X y x) : IsIso h.res :=
  ⟨⟨k.res, (h.res_comp k).trans (Sends.res_self ..),
    (k.res_comp h).trans (Sends.res_self ..)⟩⟩

@[reassoc]
lemma Sends.π_res (h : Sends X x y) :
    (Γmap (QSlot.π X x.ps)).app x.d ≫ h.res =
    (Γ X).map (homOfLE h.le) ≫ (Γmap (QSlot.π X y.ps)).app y.d :=
  ((sections ..).map_comp ..).symm.trans
    ((congrArg (sections ..).map h.fac).trans ((sections ..).map_comp ..))

lemma Sends.res_of_deg {ps : List (Cut T)} {a b : T}
    (h : Sends X ⟨ps,a⟩ ⟨ps,b⟩) :
    h.res = (Γ (QSlot X ps)).map (homOfLE h.le) :=
  h.res_eq ((QSlot X ps).map _) ((QSlot.π X ps).naturality _).symm

lemma Sends.res_of_proj {ps : List (Cut T)} {a : T}
    (h : Sends X ⟨[],a⟩ ⟨ps,a⟩) :
    h.res = (Γmap (QSlot.π X ps)).app a :=
  h.res_eq ((QSlot.π X ps).app a) <| by
    change 𝟙 _ ≫ _ = X.map (𝟙 a) ≫ (QSlot.π X ps).app a
    rw [X.map_id]

lemma Sends.res_of_nat {ps qs : List (Cut T)} {a : T}
    (h : Sends X ⟨ps,a⟩ ⟨qs,a⟩) (f : QSlot X ps ⟶ QSlot X qs)
    (hf : QSlot.π X ps ≫ f = QSlot.π X qs) :
    h.res = (Γmap f).app a :=
  h.res_eq (f.app a) <| by
    change _ = X.map (𝟙 a) ≫ (QSlot.π X qs).app a
    rw [X.map_id, Category.id_comp]
    exact NatTrans.congr_app hf a

lemma Sends.res_of_res (h : Sends X x y)
    (k : ∀ p ∈ x.ps, QSlot.Killed (QSlot X y.ps) p) :
    h.res = (Γ (QSlot X x.ps)).map (homOfLE h.le) ≫
      (Γmap (QSlot.res X _ _ k)).app y.d := by
  let k₁ : Sends X x ⟨x.ps,y.d⟩ := sends _ (le_of_subset h.le fun _ => id)
  let k₂ : Sends X ⟨x.ps,y.d⟩ y := sends_res X le_rfl k
  cases x; cases y
  rw [← k₁.res_comp k₂, k₁.res_of_deg, k₂.res_of_nat _ (QSlot.π_res X _ _ k)]

lemma map_id (x : Folio T) (X : Sh I T C) : x.map (𝟙 X) = 𝟙 _ := by
  simp [map]

lemma map_comp (x : Folio T) (f : X ⟶ Y) (g : Y ⟶ Z) :
    x.map (f ≫ g) = x.map f ≫ x.map g := by
  simp [map]

abbrev restrict (X : Sh I T C) (h : x ≤ y) : x.val X ⟶ y.val X :=
  (sends X h).res

def values (X : Sh I T C) : Folio T ⥤ C where
  obj x := x.val X
  map f := restrict X f.le
  map_id _ := Sends.res_self _
  map_comp _ _ := (Sends.res_comp _ _).symm

def valuesMap (f : X ⟶ Y) : values X ⟶ values Y where
  app x := x.map f
  naturality _ _ u := Sends.res_nat (sends _ u.le) (sends _ u.le) f

end Folio
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
