module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Eff.Ghost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Cross

/-!
# Right tensor

Tensor with a spectator on the right.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside

open Cord

variable {X Y Z A K : Obj}

namespace Red

@[no_expose] def right (s : Red X Y) (Z) : Red (X.tensor Z) (Y.tensor Z) :=
  q (s.rep.tensorRight Z)

lemma right_q (s : X ⟶ᵈ Y) (Z) : (q s).right Z = q (s.tensorRight Z) := by
  have z : q ((q s).rep - s) = 0 := by simp
  obtain ⟨h,k⟩ := q_zero.mp z
  have : q (((q s).rep - s).tensorRight Z) = 0 := by
    apply q_zero.mpr
    constructor
    · rw [Raw.b_right,h,CM.zero_right]
    · apply CM.pull_inj (cross_bij Y Z)
      rw [← Raw.edge_right_tensor h,k,map_zero,map_zero,map_zero]
  simpa [Dia.Hom.tensorRight_eq,sub_eq_zero,right] using this

lemma b_right (s : Red X Y) (Z) : (s.right Z).b = s.b.right Z := by
  obtain ⟨s,rfl⟩ := surj s; rw [right_q,b_q,b_q,Raw.b_right]

lemma edge_right_tensor {s : Red X Y} (h : s.b = 0) (Z) :
    (cross X Z).push (Ext.tensorRight (H Z) s.edge) =
    (cross Y Z).pull (s.right Z).edge := by
  obtain ⟨s,rfl⟩ := surj s
  rw [b_q] at h
  rw [right_q,edge_q,edge_q]
  exact Raw.edge_right_tensor h Z

lemma comp_right (s : Red A X) (t : Red X Y) (Z) :
    (s ≫ʳ t).right Z = s.right Z ≫ʳ t.right Z := by
  obtain ⟨s,rfl⟩ := surj s; obtain ⟨t,rfl⟩ := surj t
  simp [right_q]

lemma add_right (s t : Red X Y) (Z) :
    (s+t).right Z = s.right Z + t.right Z := by
  obtain ⟨s,rfl⟩ := surj s; obtain ⟨t,rfl⟩ := surj t
  rw [← map_add,right_q,right_q,right_q]
  simp [Dia.Hom.tensorRight_eq]

@[simp] lemma zero_right (Z) : (0 : Red X Y).right Z = 0 := by
  rw [← map_zero q,right_q]
  simp [Dia.Hom.tensorRight_eq]

@[simp] lemma id_right (X Z) : (id X).right Z = id _ := by simp [id,right_q]

lemma Cover.right {s : Red A X} (hs : s.Cover) (Z) : (s.right Z).Cover := by
  rw [Cover,b_right]; exact hs.sect.right Z

lemma Ker.right {k : Red K A} {s : Red A X} (h : Ker k s) (Z) :
    Ker (k.right Z) (s.right Z) where
  zero := by rw [← comp_right,h.zero,zero_right]
  back := by rw [b_right,b_right]; exact h.back.right Z

end Red

namespace Eff

private lemma right_exists (f : Eff X Y) (Z : Obj) :
    ∃ g : Eff (X.tensor Z) (Y.tensor Z),
      ∀ {A} {a : Red A X} {c}, f.On a c → g.On (a.right Z) (c.right Z) := by
  obtain ⟨_,s,t,hs,p⟩ := f.rep
  obtain ⟨_,k,hk⟩ := hs.kernel
  have z : k.right Z ≫ʳ t.right Z = 0 := by
    rw [← Red.comp_right,(p.pre k).sound.zero hk.zero,Red.zero_right]
  obtain ⟨_,h⟩ := (hk.right Z).good z
  obtain ⟨g,q,-⟩ := of_good (hs.right Z) h
  refine ⟨g,fun r => ?_⟩
  obtain ⟨_,u,v,i,e,d⟩ := (p.local_iff hs ..).mp r
  exact (q.local_iff (hs.right Z) ..).mpr ⟨_,_,v.right Z,i.right Z,
    by rw [← Red.comp_right,e,Red.comp_right],
    by rw [← Red.comp_right,d,Red.comp_right]⟩

@[no_expose] def right (f : Eff X Y) (Z) : Eff (X.tensor Z) (Y.tensor Z) :=
  (right_exists f Z).choose

lemma On.right {f : Eff X Y} {s : Red A X} {t} (p : f.On s t) (Z) :
    (f.right Z).On (s.right Z) (t.right Z) :=
  (right_exists f Z).choose_spec p

lemma b_right (f : Eff X Y) (Z) : (f.right Z).b = f.b.right Z := by
  obtain ⟨_,s,t,c,p⟩ := f.rep
  apply (c.right Z).sect.cancel
  rw [← (p.right Z).sound.beta,Red.b_right,Red.b_right,p.sound.beta,CM.comp_right]


lemma edge_right_tensor {f : Eff X Y} (h : f.b = 0) (Z) :
    (cross X Z).push (Ext.tensorRight (H Z) f.edge) =
    (cross Y Z).pull (f.right Z).edge := by
  obtain ⟨_,s,t,c,p⟩ := f.rep
  have hr : (f.right Z).b = 0 := by rw [b_right,h,CM.zero_right]
  apply (c.right Z).sect.push
  rw [CM.push_pull,(p.right Z).edge hr,
    CM.push_push,Red.b_right,CM.right_nat, ← CM.push_push,
    ← CM.tensorRight_push,p.edge h]
  exact Red.edge_right_tensor (p.ghost h) Z

lemma of_right (s : Red X Y) (Z) : (of s).right Z = of (s.right Z) :=
  ext ((Red.cover_id X).right Z) ((on_of_id _).right Z) (by
    rw [Red.id_right]; exact on_of_id _)

lemma raw_right (s : X ⟶ᵈ Y) (Z) :
    (raw s).right Z = raw (s.tensorRight Z) := by simp [raw_def,of_right,Red.right_q]

lemma comp_right (f : Eff A X) (g : Eff X Y) (Z) :
    (f ≫ᵉ g).right Z = f.right Z ≫ᵉ g.right Z := by
  obtain ⟨_,_,_,_,c,p,q⟩ := chain f g
  exact ext (c.right Z) ((p.comp q).right Z) ((p.right Z).comp (q.right Z))

lemma add_right (f g : Eff X Y) (Z) : (f+g).right Z = f.right Z + g.right Z := by
  obtain ⟨_,_,_,_,c,p,q⟩ := common f g
  apply ext (c.right Z) ((p.add q).right Z)
  rw [Red.add_right]; exact (p.right Z).add (q.right Z)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Eff
