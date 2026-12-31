module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Ruler

/-!
# Strict morphism lemmas
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

namespace Site.Hom

variable {O : Type} [CommRing O] {A B C : Site O}

def id (A : Site O) : A.Hom A where
  map := LinearMap.id
  mul _ _ := rfl
  obj h := h
  t _ _ := rfl
  e := rfl
  L _ := rfl
  Rho _ := rfl
  B _ _ := rfl
  A _ _ _ := rfl

def comp (g : B.Hom C) (f : A.Hom B) : A.Hom C where
  map := g.map.comp f.map
  mul _ _ := by simp [f.mul,g.mul]
  obj h := g.obj (f.obj h)
  t _ _ := by simp [f.t,g.t]
  e := by simp [f.e,g.e]
  L _ := by simp [f.L,g.L]
  Rho _ := by simp [f.Rho,g.Rho]
  B _ _ := by simp [f.B,g.B]
  A _ _ _ := by simp [f.A,g.A]

end Site.Hom

namespace Pre.Hom

variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I} {t u' : Set I}
  {C : Pre O K s} {D : Pre O K t} {E : Pre O K u'}

def id (C : Pre O K s) : C.Hom C where
  incl := Set.Subset.refl _
  site _ := .id _
  map := LinearMap.id
  act _ _ _ := rfl
  outside {i} hi := (hi i.property).elim
  u := rfl
  t _ _ := rfl

variable (f : C.Hom D)

abbrev emb : s ↪ t :=
  ⟨Set.inclusion f.incl, Set.inclusion_injective f.incl⟩

@[simp] lemma coe_emb (i) : (f.emb i).val = i.val := rfl

lemma cases (P : t → Prop) (inl : ∀ i, P (f.emb i)) (out : ∀ j : t, j.val ∉ s → P j) (j : t) :
    P j := by
  by_cases h : j.val ∈ s
  · exact inl ⟨j,h⟩
  · exact out j h

lemma lives {x p} (h : C.Lives p x) : D.Lives p (f.map x) := by
  refine f.cases _ (fun i hi => ?_) (fun j hj _ => f.outside hj _)
  have e := f.act i (C.S i).e x
  rw [(f.site i).e, h i hi] at e
  exact e.symm

def comp (g : D.Hom E) (f : C.Hom D) : C.Hom E where
  incl := f.incl.trans g.incl
  site i := (g.site _).comp (f.site i)
  map := g.map.comp f.map
  act i a x := by
    rw [LinearMap.comp_apply, f.act, g.act]
    rfl
  outside hi x := g.lives (f.lives (C.lives_full x)) _ hi
  u := by simp [f.u,g.u]
  t _ _ := by simp [f.t,g.t]

/-- Extend maps by zero outside the domain sites. -/
def push (a : C.Maps) : D.Maps :=
  fun j => if hj : j.val ∈ s then f.site ⟨j,hj⟩ (a _) else 0

lemma push_emb (a) (i) : f.push a (f.emb i) = f.site i (a i) :=
  dite_eq_left i.property

lemma op (p : Finset s) (a x) :
    f.map (C.op p a x) = D.op (p.map f.emb) (f.push a) (f.map x) := by
  induction p using Finset.induction_on with
  | empty => simp
  | @insert i p hi ih =>
    have h : f.emb i ∉ p.map f.emb := by simpa using hi
    rw [Finset.map_insert,C.op_insert hi,D.op_insert h,Module.End.mul_apply,
      Module.End.mul_apply,f.act,ih,f.push_emb]
    rfl

variable {α : Type} {x y : α → C.V}

lemma gives {p} (h : C.Gives p x y) :
    D.Gives p (fun i => f.map (x i)) (fun i => f.map (y i)) := by
  obtain ⟨q,hq,a,e⟩ := h
  refine ⟨q.map f.emb, fun j hj => ?_, f.push a, fun i => by rw [← f.op, e]⟩
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
  exact hq hi

lemma supply {p u v} (h : C.Supply p u v) : D.Supply p (f.map u) (f.map v) :=
  f.gives h

lemma note_le (h : C.note x ≤ C.note y) :
    D.note (fun i => f.map (x i)) ≤ D.note (fun i => f.map (y i)) :=
  note_le_iff_forall.mpr fun _ _ g => (f.gives (note_le_iff_forall.mp h _ g)).full

lemma note_map_mark (m : α → Mark I) (h : ∀ i, (m i).On s) :
    D.note (fun i => f.map (C.mark (m i))) = D.note (fun i => D.mark (m i)) := by
  apply note_eq_of_finite
  intro β _ g
  obtain ⟨p,hp⟩ := Mark.bounds s (m ∘ g)
  have e (j) : C.mark (m (g j)) = C.op p (C.col (m (g j))) C.u := C.mark_eq p (hp j)
  simp only [Function.comp_def,e,f.op,f.u]
  let r (j : β) : C.Maps := fun i => (C.frame i).r (m (g j) i)
  apply D.note_custom _ _ _ (fun j => f.push (r j))
  · intro j
    exact f.cases _
      (fun i hi => hp j i (fun he => hi (Finset.mem_map.mpr ⟨i,he,rfl⟩)))
      (fun i hi _ => Mark.on_iff.mp (h _) i hi)
  · intro j hj k
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
    rw [f.push_emb]
    change _ * (D.S (Set.inclusion f.incl i)).e = _
    rw [← (f.site i).e, ← (f.site i).mul]
    simp only [col, Frame.ce]
  · intro j hj k l he
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
    rw [coe_emb] at he
    rw [f.push_emb,f.push_emb]
    simp only [col, he]
  · intro j hj k l
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
    rw [f.push_emb,f.push_emb, coe_emb, ← (f.site i).mul]
    simp only [r,col,Frame.rc]
    split
    · exact (f.site i).e
    · exact map_zero _

lemma note_map_label (m : α → Mark I) (x : α → C.V) (h : ∀ i, (m i).On s) :
    D.note (fun i => f.map (C.label (m i) (x i))) =
      D.note (fun i => D.label (m i) (f.map (x i))) := by
  simp only [label,f.t,note_t,f.note_map_mark m h]

lemma bill_map_pair {p : Finset I} (h : (↑p : Set I) ⊆ s) (u v) :
    D.bill (f.map (C.pair p u v)) = D.bill (D.pair p (f.map u) (f.map v)) := by
  apply bill_lin (f.note_map_label (.tag p ·) (fun j => if j = 0 then u else v)
    (Mark.on_tag_of_subset h))
  intro _ _ _ g k hk
  simpa [pair,tag] using congrArg₂ (· + ·) (hk 0) (hk 1)

end Pre.Hom

namespace Charge

variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I} {t : Set I}
  {C : Pre O K s} {D : Pre O K t}

def pull (P : Charge D) (f : C.Hom D) : Charge C where
  h x := P.h (f.map x)
  nn _ := P.nn _
  zero := by rw [map_zero, P.zero]
  unit := by rw [f.u, P.unit]
  prod _ _ := by rw [f.t,P.prod]
  act _ _ _ := by rw [f.act]; exact P.act _ _ _
  tag {p} hp := by
    obtain ⟨d,hd,g⟩ := P.tag (p := p) ⟨hp.1, hp.2.trans f.incl⟩
    exact ⟨d,hd, fun x y hx hy =>
      (P.bill_eq (f.bill_map_pair hp.2 x y)).trans (g _ _ (f.lives hx) (f.lives hy))⟩

end Charge

namespace Room

variable {I k : Type} [NormedField k] [IsUltrametricDist k] {s t u' : Set I}
  {C : Room k s} {D : Room k t} {E : Room k u'}

namespace Hom

def id (C : Room k s) : C.Hom C where
  toHom := .id _
  preserves _ := rfl

def comp (g : D.Hom E) (f : C.Hom D) : C.Hom E where
  toHom := g.toHom.comp f.toHom
  preserves _ := (g.preserves _).trans (f.preserves _)

lemma width (f : C.Hom D) {p : Finset I} (hp : (↑p : Set I) ⊆ s) :
    D.width p = C.width p := by
  unfold Room.width
  rw [← f.preserves, D.h_bill_eq (f.bill_map_pair hp _ _), f.u]

end Hom

variable (D) {S : Pre (o k) k s}

abbrev pull (f : S.Hom D.toPre) : Room k s where
  toPre := S
  charge := D.charge.pull f
  ground a x := by
    change D.h (f.map (a • x)) = _
    rw [map_smul]
    exact D.ground _ _

def pullHom (f : S.Hom D.toPre) : (D.pull f).Hom D where
  toHom := f
  preserves _ := rfl

end Room

end OAI.NumberTheory.Langlands.BlochKato.Price
