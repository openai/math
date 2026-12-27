module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Eff.Add
public import Mathlib.Logic.Small.Basic

/-!
# Effective edges
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Eff

variable {A X Y Z : Obj} {f : Eff X Y} {s : Red A X} {t : Red A Y}

lemma On.ghost (p : f.On s t) (h : f.b = 0) : t.b = 0 := by
  rw [p.sound.beta,h,CM.comp_zero]

lemma edge_exists (h : f.b = 0) :
    ∃ e, ∀ {A} {s : Red A X} {t}, f.On s t → s.b.push e = t.edge := by
  obtain ⟨_,s,t,c,p⟩ := f.rep
  obtain ⟨_,k,hk⟩ := c.kernel
  have z := (p.pre k).sound.zero hk.zero
  obtain ⟨e,d⟩ := hk.back.edge t.edge (by rw [← Red.edge_right _ (p.ghost h), z, Red.edge_zero])
  refine ⟨e, ?_⟩
  intro W a b q
  obtain ⟨_,u,v,l,x,y⟩ := (p.local_iff c ..).mp q
  apply l.sect.push
  rw [CM.push_push,← Red.b_comp,x,Red.b_comp,← CM.push_push,d,
    ← Red.edge_right _ (p.ghost h),← y,Red.edge_right _ (q.ghost h)]

open Classical in
@[no_expose] def edge (f : Eff X Y) : (H Y).Ext (H X) :=
  if h : f.b = 0 then (edge_exists h).choose else 0


lemma On.edge (p : f.On s t) (h : f.b = 0) : s.b.push f.edge = t.edge := by
  rw [Eff.edge,_root_.dite_eq_left h]
  exact (edge_exists h).choose_spec p

lemma edge_of {a : Red X Y} (h : a.b = 0) : (of a).edge = a.edge := by
  simpa using (on_of_id a).edge (by simpa)

lemma edge_raw {a : X ⟶ᵈ Y} (h : Raw.b a = 0) :
    (raw a).edge = Raw.edge a := by
  rw [raw_def, edge_of (by simpa), Red.edge_q]

@[simp] lemma edge_zero : (0 : Eff X Y).edge = 0 := by
  rw [← of_zero, edge_of Red.b_zero, Red.edge_zero]

lemma detect (h : f.b = 0) (k : f.edge = 0) : f = 0 := by
  obtain ⟨_,s,t,c,p⟩ := f.rep
  have z : t = 0 := Red.detect (p.ghost h) (by rw [← p.edge h,k,map_zero])
  subst t
  exact ext c p (zero_on _)

lemma edge_add {g : Eff X Y} (h : f.b = 0) (k : g.b = 0) :
    (f+g).edge = f.edge + g.edge := by
  obtain ⟨_,_,_,_,c,p,q⟩ := common f g
  apply c.sect.push
  rw [(p.add q).edge (by rw [b_add,h,k,zero_add]), map_add,p.edge h,q.edge k,
    Red.edge_add (p.ghost h) (q.ghost k)]

lemma edge_degree (h : f.b = 0) (i) :
    (proj X (i-1)).push f.edge = (proj Y i).pull f.edge := by
  obtain ⟨_,s,_,c,p⟩ := f.rep
  apply c.sect.push
  rw [CM.push_push, CM.push_pull,← s.degree, ← CM.push_push,p.edge h,
    Red.edge_degree (p.ghost h)]

lemma edge_left (h : f.b = 0) (g : Eff Y Z) :
    (f ≫ᵉ g).edge = g.b.pull f.edge := by
  obtain ⟨_,_,_,_,c,p,q⟩ := chain f g
  apply c.sect.push
  rw [(p.comp q).edge (by simp [h]), CM.push_pull,p.edge h,q.sound.jet (p.ghost h)]

lemma edge_right (f : Eff X Y) {g : Eff Y Z} (k : g.b = 0) :
    (f ≫ᵉ g).edge = f.b.push g.edge := by
  obtain ⟨_,_,_,_,c,p,q⟩ := chain f g
  apply c.sect.push
  rw [(p.comp q).edge (by simp [k]), CM.push_push,← p.sound.beta,q.edge k]


lemma epi {u : Eff A X} (hu : u.b.Sect) (z : u ≫ᵉ f = 0) : f = 0 := by
  have h : f.b = 0 := hu.cancel (by rw [← b_comp,z,b_zero,CM.comp_zero])
  exact detect h (hu.push (by rw [← edge_right _ h,z,edge_zero,map_zero]))

/-- Effective arrow spaces are small by realization and edges. -/
instance : Small.{0} (Eff X Y) := by
  let a (v : H Y ⇒ᶜ H X) : Eff X Y := Classical.epsilon fun g => g.b = v
  have e (g : Eff X Y) : (a g.b).b = g.b :=
    Classical.epsilon_spec (show ∃ a : Eff X Y, a.b = g.b from ⟨g,rfl⟩)
  refine small_of_injective (f := fun g : Eff X Y => (g.b,(g - a g.b).edge)) ?_
  intro f g h
  obtain ⟨h,k⟩ := Prod.mk.inj h
  have w : (f-g).b = 0 := by simp [h]
  apply sub_eq_zero.mp
  apply detect w
  have d := edge_add w (show (g - a g.b).b = 0 by simp [e])
  rw [h] at k
  rw [← add_sub_assoc, sub_add_cancel, k] at d
  simpa using d.symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Eff
