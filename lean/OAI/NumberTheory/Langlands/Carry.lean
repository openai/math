module

public import OAI.NumberTheory.Langlands.Law.Pivot.API
public import OAI.NumberTheory.Langlands.AF.SubVia
public import OAI.CategoryTheory.Langlands.SwapRight

/-!
# Carrying PP conditions and expenses to bigger categories
-/

@[expose] public section

noncomputable section

open OAI.CategoryTheory.Langlands

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac
variable {C D A B : Ac.{0}}

theorem Binder.carry {x : C} (V : Binder x) [Abel A] [Abel B]
    {F : AF C A} {G : AF C B} {j : AF A B} (ej : j.Exact)
    (e : AI (F.seq j) G) :
    j.subVia (e.app x) (V.cut F) = V.cut G := by
  have c {x y} (f : Mor x y) :
      j.Carries (e.app x) (e.app y) (F.map f) (G.map f) :=
    e.natural f
  rw [cut,cut,(c _).subVia_pull ej,(c _).subVia_range ej]

abbrev freight (C : Ac.{0}) (j : AF A B) : AF (bx C A) (bx C B) :=
  BoxAc.lift ((BoxAc.box C B).pre (.id _) j)

def Binder.ferry {x : C} {a : A} (V : Binder (packet x a)) (j : AF A B) :
    Binder (packet x (j a)) :=
  V.map (freight C j)

variable [Tensor A] [Tensor B]

def spin.ampIso (F : AF C A) (W : A) :
    AI (amp (spin F) W) (spin (amp F W)) :=
  BoxAc.extendIso ⟨fun x a => tSwapRight (F x) a W,
    fun f g => tSwapRight_nat (F.map f) g (aid W)⟩

def spin.freightIso (F : AF C A) (j : TFun A B) :
    AI ((freight C j.toAF).seq (spin (F.seq j.toAF))) ((spin F).seq j.toAF) :=
  BoxAc.extendIso ⟨fun x a => j.mul (F x) a,
    fun f g => j.mul_nat (F.map f) g⟩

variable [Abel A] [Abel B] {x : C} {a : A}
variable [Measured A] [TensorMeasured A]

theorem Binder.on_amp (V : Binder (packet x a)) (F : AF C A) (W : A) :
    V.on (amp F W) = (tRight W).subVia (tSwapRight _ _ _) (V.on F) :=
  (V.carry (tRight_exact W) (spin.ampIso F W)).symm

omit [Measured A] [TensorMeasured A] in
theorem Binder.ferry_on (V : Binder (packet x a)) (F : AF C A) (j : TFun A B)
    (ej : j.toAF.Exact) :
    (V.ferry j.toAF).on (F.seq j.toAF) =
      j.toAF.subVia (j.mul (F x) a).symm (V.on F) :=
  by
    have h := (V.carry ej (spin.freightIso F j).symm).symm
    change _ = j.toAF.subVia ((spin.freightIso F j).app (BoxAc.box C A x a)).symm _ at h
    rw [spin.freightIso,BoxAc.extendIso_app] at h
    exact h

end OAI.NumberTheory.Langlands.Law

namespace OAI.NumberTheory.Langlands

variable {A B : Ac} [Abel A] [Abel B] [Measured A] [Measured B]

theorem AF.Scales.len_subVia {j : AF A B} {r} (h : j.Scales r)
    {X Y} (i : IsoA (j X) Y) (D : Sb X) :
    (len B).sb (j.subVia i D) = r * (len A).sb D :=
  ((len B).sb_push_monic i.hom_monic _).trans (h.sb_mul D)

theorem AF.Scales.len_quot_subVia {j : AF A B} {r} (h : j.Scales r)
    {X Y} (i : IsoA (j X) Y) (D : Sb X) :
    len B (j.subVia i D).quot = r * len A D.quot := by
  have e := (len B).sb_add_quot (j.subVia i D)
  rw [h.len_subVia,← (len B).iso i,h.len_mul,
     ← (len A).sb_add_quot D,mul_add] at e
  exact add_left_cancel e

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.Law.Pivot
open scoped Ac
variable {C A B : Ac.{0}} [Tensor A] [Tensor B] [Abel A] [Abel B]
variable {F G : AF C A} (v : Pivot F G) {a : A} (V : Binder (packet v.x a))

/-- Cuts defining the expenses. -/
def portD : Sb (v.l ⊗ₒ a) := (v.src ▷ₐ a).pull (V.on F)
def portE : Sb (v.r ⊗ₒ a) := (v.dst ▷ₐ a).push (V.on G)

namespace map
variable [Measured A] [TensorMeasured A] (W : A)

omit [Abel A] [Measured A] [TensorMeasured A] in
private theorem c {X Y} (f : Mor X Y) (a : A) :
    (tRight W).Carries (tSwapRight _ _ _) (tSwapRight _ _ _)
      (f ▷ₐ a) ((f ▷ₐ W) ▷ₐ a) :=
  tSwapRight_nat ..

theorem ampD :
    (v.map (tRight W)).portD V =
      (tRight W).subVia (tSwapRight _ _ _) (v.portD V) := by
  rw [portD,portD,(c ..).subVia_pull (tRight_exact W),← V.on_amp]
  rfl

theorem ampE :
    (v.map (tRight W)).portE V =
      (tRight W).subVia (tSwapRight _ _ _) (v.portE V) := by
  rw [portE,portE,(c ..).subVia_push (tRight_exact W),← V.on_amp]
  rfl

end map

variable [Measured A] [Measured B]

theorem expense_eq : v.expense V = len A (v.portD V).quot + (len A).sb (v.portE V) :=
  rfl

theorem expense_amp [TensorMeasured A] (W : A) :
    (v.map (tRight W)).expense V = len A W * v.expense V := by
  rw [expense_eq,expense_eq,map.ampD,map.ampE,(tRight_scales W).len_quot_subVia,
    (tRight_scales W).len_subVia,mul_add]

theorem low_battery_iff [TensorMeasured A] {W : A} (w : len A W = 1) (d : ℝ) :
    (v.map (tRight W)).Low d ↔ v.Low d := by
  unfold Low
  simp only [expense_amp,w,one_mul]
  rfl

omit [Measured A] in
theorem expense_transport (j : TFun A B) (hj : j.toAF.Exact) :
    (v.map j.toAF).expense (V.ferry j.toAF) =
      len B (j (v.portD V).quot) + len B (j (v.portE V).obj) := by
  have c {X Y} (f : Mor X Y) :
      j.toAF.Carries (j.mul X a).symm (j.mul Y a).symm (f ▷ₐ a) (j.map f ▷ₐ j a) := by
    have e := j.mul_nat f (aid a)
    rw [j.map_aid] at e
    rw [AF.Carries,IsoA.symm_hom,IsoA.symm_hom]
    apply (j.mul X a).hom_isIso.cancel_left.mp
    rw [IsoA.hom_inv_seq,← Mor.seq_assoc,← e,Mor.seq_assoc,IsoA.hom_inv,Mor.seq_aid]
  have d :
      (v.map j.toAF).portD (V.ferry j.toAF) =
      j.toAF.subVia (j.mul _ _).symm (v.portD V) := by
    rw [portD,portD,(c _).subVia_pull hj,← V.ferry_on F j hj]
    rfl
  have p :
      (v.map j.toAF).portE (V.ferry j.toAF) =
      j.toAF.subVia (j.mul _ _).symm (v.portE V) := by
    rw [portE,portE,(c _).subVia_push hj,← V.ferry_on G j hj]
    rfl
  obtain ⟨i,_⟩ := hj.carries_proj d.symm
  obtain ⟨m,_⟩ := hj.carries_incl p.symm
  rw [(len B).iso i,(len B).iso m]
  rfl

theorem expense_ferry (j : TFun A B) (hj : j.toAF.Scales 1) :
    (v.map j.toAF).expense (V.ferry j.toAF) = v.expense V := by
  rw [expense_transport _ _ j hj.exact,hj.len_eq,hj.len_eq]
  rfl

theorem Low.of_map {v : Pivot F G} {d} (j : TFun A B) (hj : j.toAF.Scales 1)
    (h : (v.map j.toAF).Low d) : v.Low d := by
  intro a V
  rw [← hj.len_eq,← v.expense_ferry V j hj]
  exact h _

end OAI.NumberTheory.Langlands.Law.Pivot
