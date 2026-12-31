module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cx.One
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cx.Gap

/-! # Mapping fiber and its long exact sequence -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cx

open Function

variable {A B C A' B' C' : Cx}

/-- Acyclic complex. -/
def Acyclic (A : Cx) : Prop := ∀ i, Subsingleton (A.H i)

namespace Hom

variable (f : A.Hom B)

/-- The mapping fiber (shifted mapping cone). -/
@[instance_reducible]
def fiber : Cx where
  X i := .of (A.X i × B.shift.X i)
  d i := AddMonoidHom.mk'
    (fun x => (A.d i x.1, B.shift.d i x.2 + f.f i x.1)) (by
      rintro ⟨x,y⟩ ⟨x',y'⟩
      exact Prod.ext (map_add ..) (by
        change B.shift.d i (y+y') + f.f i (x+x') = (_+_)+(_+_)
        rw [map_add, map_add, add_add_add_comm]))
  d_d i x := Prod.ext (A.d_d ..) (by
    change B.shift.d _ (B.shift.d i x.2 + f.f i x.1) + f.f _ (A.d i x.1) = 0
    rw [map_add, d_d, zero_add]
    change -(B.d i _) + _ = 0
    rw [f.comm, neg_add_cancel])

def inFiber : B.shift.Hom f.fiber where
  f _ := AddMonoidHom.mk' (fun x => (0,x)) (fun _ _ => Prod.ext (zero_add _).symm rfl)
  comm i x := Prod.ext (map_zero _) (by
    change B.shift.d i x + f.f i 0 = B.shift.d i x
    rw [map_zero, add_zero])

def outFiber : f.fiber.Hom A where
  f _ := AddMonoidHom.fst _ _
  comm _ _ := rfl

lemma fiberSES : SES f.inFiber f.outFiber :=
  fun _ => {
    inj := fun _ _ e => congrArg Prod.snd e
    exact := fun x => ⟨fun h => ⟨x.2, Prod.ext h.symm rfl⟩, by rintro ⟨y,rfl⟩; rfl⟩
    surj := fun x => ⟨(x,0), rfl⟩ }

def mapFiber (f' : A'.Hom B') (u : A.Hom A') (v : B.Hom B')
    (h : ∀ i x, f'.f i (u.f i x) = v.f i (f.f i x)) : f.fiber.Hom f'.fiber where
  f i := AddMonoidHom.prodMap (u.f i) (v.shift.f i)
  comm i x := Prod.ext (u.comm ..) (by
    change B'.shift.d i (v.shift.f i x.2) + f'.f i (u.f i x.1) =
      v.shift.f _ (B.shift.d i x.2 + f.f i x.1)
    rw [comm, h, map_add]
    rfl)

lemma δ_fiber (i c) : B.unshiftH i (f.fiberSES.δ i c) = f.H i c := by
  induction c using Cx.induction with
  | cls x hx =>
    rw [f.fiberSES.δ_cls x hx (x,0) (f.f i x) rfl]
    · rfl
    · exact Prod.ext hx.symm (by
        change f.f i x = B.shift.d i 0 + _
        rw [map_zero, zero_add])

/-- Map back into the fiber. -/
def loop (i : ℕ) : B.H i →+ f.fiber.H (i+1) :=
  (f.inFiber.H _).comp (AddEquiv.ofBijective _ (B.unshiftH_bijective i)).symm.toAddMonoidHom

lemma loop_unshift (i c) : f.loop i (B.unshiftH i c) = f.inFiber.H _ c :=
  congrArg _ ((AddEquiv.ofBijective _ (B.unshiftH_bijective i)).symm_apply_apply c)

lemma out_injective : Injective (f.outFiber.H 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y,rfl⟩ := (f.fiberSES.exact_middle 0 x).mp hx
  rw [Subsingleton.elim y 0, map_zero]

lemma exact_out (i) : Exact (f.outFiber.H i) (f.H i) := by
  intro x
  rw [← δ_fiber, ← f.fiberSES.exact_right i x]
  exact ⟨(injective_iff_map_eq_zero _).mp (B.unshiftH_bijective i).1 _, fun h => by rw [h, map_zero]⟩

lemma exact_loop (i) : Exact (f.H i) (f.loop i) := by
  intro x
  obtain ⟨y,rfl⟩ := (B.unshiftH_bijective i).2 x
  rw [loop_unshift, f.fiberSES.exact_left i y]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z,(f.δ_fiber i z).symm⟩
  · rintro ⟨z,e⟩
    exact ⟨z,(B.unshiftH_bijective i).1 ((f.δ_fiber i z).trans e)⟩

lemma exact_fiber (i) : Exact (f.loop i) (f.outFiber.H (i+1)) := by
  intro x
  rw [f.fiberSES.exact_middle _ x]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,f.loop_unshift i y⟩
  · rintro ⟨y,rfl⟩
    exact ⟨_,rfl⟩

lemma gap_fiber (i) : f.Gap i ↔ Subsingleton (f.fiber.H i) := by
  constructor
  · intro h
    refine ⟨fun x y => sub_eq_zero.mp ?_⟩
    generalize x-y = z
    have e : f.outFiber.H i z = 0 :=
      h.inj (by rw [map_zero]; exact (f.exact_out i).apply_apply_eq_zero z)
    cases i with
    | zero => exact f.out_injective (by rw [e, map_zero])
    | succ i =>
      obtain ⟨z,rfl⟩ := (f.exact_fiber i z).mp e
      exact (f.exact_loop i z).mpr (h.surj rfl z)
  · intro h
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨x,rfl⟩ := (f.exact_out i x).mp hx
      rw [Subsingleton.elim x 0, map_zero]
    · rintro j rfl y
      exact (f.exact_loop j y).mp (h.allEq _ _)

lemma qi_fiber : f.QI ↔ f.fiber.Acyclic := by
  rw [qi_iff]
  exact forall_congr' fun i => gap_fiber f i

variable (f' : A'.Hom B') (u : A.Hom A') (v : B.Hom B')
    (h : ∀ i x, f'.f i (u.f i x) = v.f i (f.f i x))

lemma out_map (i x) :
    f'.outFiber.H i ((f.mapFiber f' u v h).H i x) = u.H i (f.outFiber.H i x) :=
  by apply comm_H; intro; intros; rfl

lemma map_loop (i x) :
    (f.mapFiber f' u v h).H _ (f.loop i x) = f'.loop i (v.H i x) := by
  obtain ⟨x,rfl⟩ := (B.unshiftH_bijective i).2 x
  rw [loop_unshift, ← unshiftH_shift, loop_unshift]
  apply comm_H; intro i x; exact Prod.ext (map_zero (u.f i)) rfl

lemma qi_of_acyclic (a : A.Acyclic) (b : B.Acyclic) : f.QI :=
  fun i => ⟨fun _ _ _ => (a i).allEq _ _, fun _ => ⟨0,(b i).allEq _ _⟩⟩

end Hom

namespace SES

variable {f : A.Hom B} {g : B.Hom C} {f' : A'.Hom B'} {g' : B'.Hom C'}
    {u : A.Hom A'} {v : B.Hom B'} {w : C.Hom C'}
    (s : SES f g) (s' : SES f' g')
    (hu : ∀ i x, f'.f i (u.f i x) = v.f i (f.f i x))
    (hv : ∀ i y, g'.f i (v.f i y) = w.f i (g.f i y))

include s s' hu hv

lemma qi_middle (ha : u.QI) (hc : w.QI) : v.QI := by
  rw [Hom.qi_iff] at *
  exact fun i => s.gap s' hu hv (ha i) (hc i)

lemma qi_left (hb : v.QI) (hc : w.QI) : u.QI := by
  intro i
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have e : f.H i x = 0 := (hb i).1 (by rw [← comm_H hu, hx, map_zero, map_zero])
    cases i with
    | zero => exact s.injective (by rw [e, map_zero])
    | succ i =>
      obtain ⟨y,rfl⟩ := (s.exact_left i x).mp e
      rw [← s.naturality s' u v w hu hv] at hx
      obtain ⟨z,hz⟩ := (s'.exact_right i _).mp hx
      obtain ⟨z,rfl⟩ := (hb i).2 z
      rw [comm_H hv] at hz
      exact (s.exact_right i y).mpr ⟨z,(hc i).1 hz⟩
  · intro x
    obtain ⟨y,hy⟩ := (hb i).2 (f'.H i x)
    have e : g.H i y = 0 := (hc i).1 (by
      rw [← comm_H hv, hy, map_zero]
      exact (s'.exact_middle i).apply_apply_eq_zero x)
    obtain ⟨z,rfl⟩ := (s.exact_middle i y).mp e
    rw [← comm_H hu] at hy
    cases i with
    | zero => exact ⟨z,s'.injective hy⟩
    | succ i =>
      obtain ⟨t,ht⟩ := (s'.exact_left i (x - u.H _ z)).mp (by rw [map_sub, hy, sub_self])
      obtain ⟨t,rfl⟩ := (hc i).2 t
      rw [s.naturality s' u v w hu hv] at ht
      exact ⟨s.δ i t + z, by rw [map_add, ht, sub_add_cancel]⟩

lemma qi_right (ha : u.QI) (hb : v.QI) : w.QI := by
  intro i
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have e : s.δ i x = 0 := (ha _).1 (by
      rw [← s.naturality s' u v w hu hv, hx, map_zero, map_zero])
    obtain ⟨y,rfl⟩ := (s.exact_right i x).mp e
    rw [← comm_H hv] at hx
    obtain ⟨z,hz⟩ := (s'.exact_middle i _).mp hx
    obtain ⟨z,rfl⟩ := (ha i).2 z
    rw [comm_H hu] at hz
    exact (s.exact_middle i y).mpr ⟨z,(hb i).1 hz⟩
  · intro x
    obtain ⟨y,hy⟩ := (ha _).2 (s'.δ i x)
    have e : f.H _ y = 0 := (hb _).1 (by
      rw [← comm_H hu, hy, map_zero]
      exact (s'.exact_left i).apply_apply_eq_zero x)
    obtain ⟨z,rfl⟩ := (s.exact_left i y).mp e
    rw [← s.naturality s' u v w hu hv] at hy
    obtain ⟨t,ht⟩ := (s'.exact_right i (x - w.H _ z)).mp (by rw [map_sub, hy, sub_self])
    obtain ⟨t,rfl⟩ := (hb i).2 t
    rw [comm_H hv] at ht
    exact ⟨g.H i t + z, by rw [map_add, ht, sub_add_cancel]⟩

end SES
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cx
