module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Register.Chart

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard Wire Wire.Register

namespace Manifest

variable [M : World] [Arith M] [ChartKit M] {ρ : ★ ℝ} {t : Temp}
variable {a : ★ Arena} {A B C : Wire} {x : A.Register a} {y : B.Register a}

structure Obj (ρ : ★ ℝ) (a : ★ Arena) (t : Temp) (A : Wire) where
  fiber : A.Register a → Prop
  realized : ∃ x, Live ρ t x ∧ fiber = (fun y => Free ρ (.id A) y x)

def Obj.raw (X : Obj ρ a t A) := X.realized.choose

omit [ChartKit M] in
lemma Obj.live (X : Obj ρ a t A) : Live ρ t X.raw := X.realized.choose_spec.1

omit [ChartKit M] in
lemma Obj.fiber_def (X : Obj ρ a t A) (y) : X.fiber y ↔ Free ρ (.id A) y X.raw :=
  iff_of_eq (congrFun X.realized.choose_spec.2 y)

open Classical in
def obj (ρ : ★ ℝ) (t : Temp) (x : A.Register a) : Obj ρ a t A :=
  if h : Live ρ t x then ⟨_,x,h,rfl⟩ else ⟨_,_,live_cold A,rfl⟩

def Arr (f : Hom A B) (X : Obj ρ a t A) (Y : Obj ρ a t B) := Free ρ f X.raw Y.raw

instance : PartialOrder (Obj ρ a t A) where
  le := Arr (.id A)
  le_refl _ := (Obj.live _).free
  le_trans X Y Z h k := by simpa [Arr] using Free.comp k h
  le_antisymm X Y h k := by
    have e : X.fiber = Y.fiber := by
      ext
      rw [Obj.fiber_def,Obj.fiber_def]
      constructor
      · intro p; simpa using Free.comp h p
      · intro p; simpa using Free.comp k p
    cases X; cases Y
    congr

lemma bridges (h : Live ρ t x) :
    Free ρ (.id A) x (obj ρ t x).raw ∧ Free ρ (.id A) (obj ρ t x).raw x := by
  have e (y) : Free ρ (.id A) y (obj ρ t x).raw ↔ Free ρ (.id A) y x := by
    rw [← Obj.fiber_def,obj,dite_eq_left h]
  exact ⟨(e _).mpr h.free, (e _).mp (Obj.live _).free⟩

lemma obj_raw (X : Obj ρ a t A) : obj ρ t X.raw = X :=
  le_antisymm (bridges X.live).2 (bridges X.live).1

lemma from_obj (h : Live ρ t x) {f : Hom A B} {Y : Obj ρ a t B} :
    Arr f (obj ρ t x) Y ↔ Free ρ f x Y.raw := by
  constructor
  · intro p; simpa using Free.comp p (bridges h).1
  · intro p; simpa [Arr] using p.comp (bridges h).2

lemma into_obj (h : Live ρ t y) {f : Hom A B} {X : Obj ρ a t A} :
    Arr f X (obj ρ t y) ↔ Free ρ f X.raw y := by
  constructor
  · intro p; simpa using (bridges h).2.comp p
  · intro p; simpa [Arr] using (bridges h).1.comp p

lemma arr_obj (h : Live ρ t x) (k : Live ρ t y) (f : Hom A B) :
    Arr f (obj ρ t x) (obj ρ t y) ↔ Free ρ f x y := by
  rw [from_obj h]
  constructor
  · intro p; simpa using (bridges k).2.comp p
  · intro p; simpa using (bridges k).1.comp p

variable {X : Obj ρ a t A} {Y : Obj ρ a t B} {Z : Obj ρ a t C}
variable {f f' : Hom A B}

lemma Arr.comp {g : Hom B C} (k : Arr g Y Z) (h : Arr f X Y) : Arr (g.comp f) X Z := Free.comp k h
lemma Arr.add (h : Arr f X Y) (k : Arr f' X Y) : Arr (f+f') X Y := Free.add h k X.live.free

lemma Arr.neg (h : Arr f X Y) : Arr (-f) X Y := by simpa [Arr] using Free.comp h X.live.free_neg

instance : Bot (Obj ρ a t A) := ⟨obj ρ t (cold a t A)⟩
instance : Top (Obj ρ a t A) := ⟨obj ρ t (hot a t A)⟩

lemma arr_bot : Arr f ⊥ Y :=
  (from_obj (live_cold A)).mpr (free_cold Y.live.caps f)

lemma arr_top : Arr f X ⊤ :=
  (into_obj (live_hot B)).mpr (free_hot X.live.caps f)

instance : BoundedOrder (Obj ρ a t A) where
  bot_le _ := arr_bot
  le_top _ := arr_top

def prod (X : Obj ρ a t A) (Y : Obj ρ a t B) :=
  obj ρ t (X.raw.pack Y.raw)

lemma arr_inl : Arr (.inl A B) X (prod X Y) :=
  (into_obj (X.live.pack Y.live)).mpr (X.live.inl _)
lemma arr_inr : Arr (.inr A B) Y (prod X Y) :=
  (into_obj (X.live.pack Y.live)).mpr (Y.live.inr _)
lemma arr_fst : Arr (.fst A B) (prod X Y) X :=
  (from_obj (X.live.pack Y.live)).mpr (X.live.fst _)
lemma arr_snd : Arr (.snd A B) (prod X Y) Y :=
  (from_obj (X.live.pack Y.live)).mpr (Y.live.snd _)

lemma arr_prod_from {h : Hom (A.prod B) C} :
    Arr h (prod X Y) Z ↔ Arr (h.comp (.inl A B)) X Z ∧ Arr (h.comp (.inr A B)) Y Z := by
  constructor
  · exact fun p => ⟨p.comp arr_inl,p.comp arr_inr⟩
  · rintro ⟨p,q⟩
    rw [← Hom.comp_id h,← Hom.split_id,Hom.comp_add,← Hom.comp_assoc,← Hom.comp_assoc]
    exact (p.comp arr_fst).add (q.comp arr_snd)

lemma arr_prod_into {h : Hom C (A.prod B)} :
    Arr h Z (prod X Y) ↔ Arr ((Hom.fst A B).comp h) Z X ∧ Arr ((Hom.snd A B).comp h) Z Y := by
  constructor
  · exact fun p => ⟨arr_fst.comp p, arr_snd.comp p⟩
  · rintro ⟨p,q⟩
    rw [← Hom.id_comp h,← Hom.split_id,Hom.add_comp,Hom.comp_assoc,Hom.comp_assoc]
    exact (arr_inl.comp p).add (arr_inr.comp q)

lemma push_exists (f : Hom A B) (X : Obj ρ a t A) :
    ∃ Y : Obj ρ a t B, ∀ {C} (g : Hom B C) Z, Arr g Y Z ↔ Arr (g.comp f) X Z := by
  let p := f.coprod (.id B)
  have surj : p.Surj := Hom.surj_of_rightInverse (Hom.coprod_inr ..)
  obtain ⟨e,h⟩ := ChartKit.honest surj.ses
  let W := prod X (⊥ : Obj ρ a t B)
  refine ⟨obj ρ t (e.right W.raw),fun g Z => ?_⟩
  rw [from_obj (W.live.right h),W.live.free_from_right h]
  change Arr _ (prod _ _) _ ↔ _
  rw [arr_prod_from,and_iff_left arr_bot,Hom.comp_assoc]
  simp [p]

lemma pull_exists (f : Hom A B) (Y : Obj ρ a t B) :
    ∃ X : Obj ρ a t A, ∀ {C} (g : Hom C A) Z, Arr g Z X ↔ Arr (f.comp g) Z Y := by
  let p := (Hom.id A).prod f
  have inj : p.Inj := Hom.inj_of_leftInverse (Hom.fst_prod ..)
  obtain ⟨e,h⟩ := ChartKit.honest inj.ses
  let W := prod (⊤ : Obj ρ a t A) Y
  refine ⟨obj ρ t (e.left W.raw),fun g Z => ?_⟩
  rw [into_obj (W.live.left h),W.live.free_to_left h]
  change Arr _ _ (prod _ _) ↔ _
  rw [arr_prod_into,and_iff_right arr_top,← Hom.comp_assoc]
  simp [p]

def push (f : Hom A B) (X : Obj ρ a t A) := (push_exists f X).choose
def pull (f : Hom A B) (Y : Obj ρ a t B) := (pull_exists f Y).choose

lemma push_le : push f X ≤ Y ↔ Arr f X Y := by
  change Arr _ _ _ ↔ _
  simpa [push] using (push_exists f X).choose_spec (.id _) Y

lemma le_pull : X ≤ pull f Y ↔ Arr f X Y := by
  change Arr _ _ _ ↔ _
  simpa [pull] using (pull_exists f Y).choose_spec (.id _) X

lemma ses_push {e : Chart A B C} {i : Hom A B} {p : Hom B C} (h : e.Honest i p) :
    push p Y = obj ρ t (e.right Y.raw) := by
  refine eq_of_forall_ge_iff fun W => ?_
  rw [push_le]
  change Arr _ _ _ ↔ Arr _ _ _
  rw [from_obj (Y.live.right h),Y.live.free_from_right h,Hom.id_comp]; rfl

lemma ses_pull {e : Chart A B C} {i : Hom A B} {p : Hom B C} (h : e.Honest i p) :
    pull i Y = obj ρ t (e.left Y.raw) := by
  refine eq_of_forall_le_iff fun W => ?_
  rw [le_pull]
  change Arr _ _ _ ↔ Arr _ _ _
  rw [into_obj (Y.live.left h),Y.live.free_to_left h,Hom.comp_id]; rfl

lemma sup_le (X Y Z : Obj ρ a t A) :
    push ((Hom.id A).coprod (Hom.id A)) (prod X Y) ≤ Z ↔ X ≤ Z ∧ Y ≤ Z := by
  rw [push_le,arr_prod_from,Hom.coprod_inl,Hom.coprod_inr]; rfl

lemma le_inf (X Y Z : Obj ρ a t A) :
    Z ≤ pull ((Hom.id A).prod (Hom.id A)) (prod X Y) ↔ Z ≤ X ∧ Z ≤ Y := by
  rw [le_pull,arr_prod_into,Hom.fst_prod,Hom.snd_prod]; rfl

instance : Lattice (Obj ρ a t A) where
  sup X Y := push ((Hom.id A).coprod (Hom.id A)) (prod X Y)
  le_sup_left X Y := ((sup_le X Y _).mp le_rfl).1
  le_sup_right X Y := ((sup_le X Y _).mp le_rfl).2
  sup_le _ _ _ h k := (sup_le ..).mpr ⟨h,k⟩
  inf X Y := pull ((Hom.id A).prod (Hom.id A)) (prod X Y)
  inf_le_left X Y := ((le_inf X Y _).mp le_rfl).1
  inf_le_right X Y := ((le_inf X Y _).mp le_rfl).2
  le_inf _ _ _ h k := (le_inf ..).mpr ⟨h,k⟩

def size (X : Obj ρ a t A) := zoom (t.unit ρ) (temp t X.raw)

omit [ChartKit M] in
lemma spec (g : t.Good) (x y : A.Register a) :
    zoom (t.unit ρ) (fee (.id A) x y) = 0 ↔ Free ρ (.id A) x y :=
  g.zoom_unit_zero

lemma diff (x y : A.Register a) (t : Temp) (ρ : ★ ℝ) :
    zoom (t.unit ρ) (temp t x) - zoom (t.unit ρ) (temp t y) =
      zoom (t.unit ρ) (fee (.id A) x y) - zoom (t.unit ρ) (fee (.id A) y x) := by
  rw [FeeKit.fee_id,FeeKit.fee_id,← map_sub,← map_sub,FeeKit.D_sub t]

lemma size_obj (g : t.Good) (h : Live ρ t x) : size (obj ρ t x) = zoom (t.unit ρ) (temp t x) := by
  rw [size,← sub_eq_zero,diff,(spec g ..).mpr (bridges h).2,(spec g ..).mpr (bridges h).1,sub_self]

lemma size_strict (r : Huge ρ) (g : t.Good) : StrictMono (fun X : Obj ρ a t A => size X) := by
  intro X Y h
  change size X < size Y
  rw [← sub_pos,size,size,diff,(spec g ..).mpr h.le,sub_zero]
  exact lt_of_le_of_ne (zoom_nonneg (g.huge r).nonneg (FeeKit.nonneg ..))
    (fun p => h.not_ge ((spec g ..).mp p.symm))

def board (a : ★ Arena) (r : Huge ρ) (g : t.Good) : ValuedLattice ρ where
  huge := r
  Obj := Obj ρ a t
  size_ := size
  prod_ := prod
  push_ := push
  pull_ := pull
  Arr_ := Arr
  size_strict_ {_} := size_strict r g
  size_trim_ X := trim_zoom ..
  size_bot_ {A} := (size_obj g (live_cold A)).trans (by rw [FeeKit.cold_temp,map_zero])
  size_top_ {A} := (size_obj g (live_hot A)).trans
    (by rw [FeeKit.hot_temp,g.zoom_width_mul]; rfl)
  size_prod_ X Y := (size_obj g (X.live.pack Y.live)).trans
    (by rw [PackKit.heat,map_add]; rfl)
  arr_id_ _ _ := Iff.rfl
  arr_comp_ := Arr.comp
  arr_zero_ _ _ := Free.zero _ _
  arr_add_ := Arr.add
  arr_neg_ := Arr.neg
  arr_inl_ _ _ := arr_inl
  arr_inr_ _ _ := arr_inr
  arr_fst_ _ _ := arr_fst
  arr_snd_ _ _ := arr_snd
  push_arr_ f f' X Z := (push_exists f X).choose_spec f' Z
  arr_pull_ f f' X Z := (pull_exists f' Z).choose_spec f X
  size_grade_ h Y := by
    obtain ⟨e,k⟩ := ChartKit.honest h
    rw [ses_push k,ses_pull k,size_obj g (Y.live.right k),size_obj g (Y.live.left k),
      ← map_add,ChartKit.sum]; rfl

def bench (a : ★ Arena) (r : Huge ρ) (g : t.Good) : RegisterModel ρ a t where
  toValuedLattice := board a r g
  good := g
  obj := obj ρ t
  covers X := ⟨_,Obj.live X,obj_raw X⟩
  size_obj := size_obj g
  arr_obj := arr_obj
end Manifest

public lemma bench_exists [M : World] [Arith M] [ChartKit M] (a : ★ Arena) {ρ : ★ ℝ} {t : Temp}
    (r : Huge ρ) (g : t.Good) : Nonempty (RegisterModel ρ a t) :=
  ⟨Manifest.bench a r g⟩

end OAI.AlgebraicGeometry.ZilberPink.Grid
