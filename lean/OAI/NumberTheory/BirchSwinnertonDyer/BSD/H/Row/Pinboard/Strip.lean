module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard.Action
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Interlace

/-!
# Resource classes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard

open Pulse Mat
open scoped Classical

variable {J K I : Type} [Field K] {m : Hub J K} {r : Pulse m}
  {P Q R P' Q' : Slot} {A B C D : Shape J}
  {F : Col m A} {G : Col m B} {H : Col m C} {L : Col m D}

structure Bundle (r : Pulse m) (I : Type) where
  slot : Slot
  sheet : Sheet r I slot

instance : Preorder (Bundle r I) where
  le x y := Cut x.sheet y.sheet
  le_refl _ := Cut.refl _
  le_trans _ _ _ := Cut.trans

/-- Classes up to mutual local restriction. -/
def Strip (r : Pulse m) (I : Type) := Antisymmetrization (Bundle r I) (· ≤ ·)

instance : PartialOrder (Strip r I) := by unfold Strip; infer_instance

def Sheet.cl (x : Sheet r I P) : Strip r I :=
  toAntisymmetrization (α:=Bundle r I) (· ≤ ·) ⟨P,x⟩

@[elab_as_elim] theorem Strip.ind {p : Strip r I → Prop} (z : Strip r I)
    (h : ∀ P (x : Sheet r I P), p x.cl) : p z :=
  Antisymmetrization.ind (· ≤ ·) (fun w => h w.slot w.sheet) z

theorem cut {x : Sheet r I P} {y : Sheet r I Q} :
    x.cl ≤ y.cl ↔ Cut x y := Iff.rfl

namespace Sheet

variable (x : Sheet r I P) (y : Sheet r I Q)

/-- Identify sheets by reversible changes. Matrix u goes x→y. -/
theorem align (a b : P ≃ Q) {u v} (hu : y.F.Free x.F u) (hv : y.G.Free x.G v)
    (u' : u.tr ◆ u = 1) (v' : v.tr ◆ v = 1)
    (h : ∀ s, y s = u ◆ x (s.via a b) ◆ v.tr) :
    x.cl = y.cl := by
  apply le_antisymm _ (cut.mpr (.route a b hu hv.tr h))
  rw [cut]
  apply Cut.route a.symm b.symm hu.tr hv
  intro s; rw [h]; simp [v']
  rw [← mm_assoc,u',one_mm]

theorem perm (a b : P ≃ Q) (e : Reindex x.a y.a) (f : Reindex x.b y.b)
    (he : y.F.Free x.F (e.mat K)) (hf : y.G.Free x.G (f.mat K))
    (h : ∀ s, e.mat K ◆ x (s.via a b) = y s ◆ f.mat K) :
    x.cl = y.cl := by
  apply align _ _ a b he hf (by simp) (by simp)
  intro; rw [← mm_assoc,h]; simp

private theorem comm : (x.join y).cl = (y.join x).cl := by
  let a := Slot.swap P Q
  refine perm _ _ a a _ _ (x.F.free_swap y.F) (x.G.free_swap y.G) ?_
  intro s
  by_cases h : ∃ t u, Stitch.cat t u = s
  · obtain ⟨t,u,rfl⟩ := h
    rw [Stitch.cat_swap,join_cat,join_cat,Reindex.swap_nat]
  have k : ¬∃ t u, Stitch.cat t u = s.via a a := by
    rintro ⟨t,u,p⟩
    exact h ⟨u,t,((Stitch.via_eq ..).mp p.symm |>.trans (Stitch.cat_swap u t)).symm⟩
  rw [join_zero _ _ h,join_zero _ _ k,mm_zero,zero_mm]

private theorem unit : (join (P:=0) 1 x).cl = x.cl :=
  perm _ _ (Slot.erase P) (Slot.erase P) _ _
    (x.F.free_unitL _) (x.G.free_unitL _) (fun s => by
      rw [Stitch.cat_zero,join_cat]
      exact Reindex.unitL_nat _)

private theorem assoc (z : Sheet r I R) :
    ((x.join y).join z).cl = (x.join (y.join z)).cl := by
  let a := Slot.assoc P Q R
  refine perm _ _ a a _ _ (x.F.free_assoc y.F z.F) (x.G.free_assoc y.G z.G) ?_
  intro s
  by_cases h : ∃ t u v, Stitch.cat t (Stitch.cat u v) = s
  · obtain ⟨t,u,v,rfl⟩ := h
    rw [Stitch.cat_assoc,join_cat,join_cat,join_cat,join_cat]
    exact Reindex.assoc_nat ..
  have hl : (x.join y).join z (s.via a a) = 0 := by
    by_contra k
    obtain ⟨w,v,e,f,_⟩ := support _ _ k
    obtain ⟨t,u,rfl,-⟩ := support _ _ f
    apply h
    exact ⟨t,u,v,by rw [(Stitch.via_eq ..).mp e.symm, ← Stitch.cat_assoc,Stitch.via_symm]⟩
  have hr : x.join (y.join z) s = 0 := by
    by_contra k
    obtain ⟨t,w,e,_,f⟩ := support _ _ k
    obtain ⟨u,v,rfl,-⟩ := support _ _ f
    exact h ⟨t,u,v,e⟩
  rw [hl,hr,mm_zero,zero_mm]

end Sheet

theorem join_mono {x : Sheet r I P} {x' : Sheet r I P'} {y : Sheet r I Q} {y' : Sheet r I Q'}
    (h : x.cl ≤ x'.cl) (k : y.cl ≤ y'.cl) :
    (x.join y).cl ≤ (x'.join y').cl := by
  apply (cut.mpr ((cut.mp h).tail y)).trans
  rw [Sheet.comm x',Sheet.comm x']
  exact cut.mpr ((cut.mp k).tail x')

instance : One (Strip r I) := ⟨(1 : Sheet r I 0).cl⟩

instance : Mul (Strip r I) := ⟨Quotient.lift₂
  (fun a b => (a.sheet.join b.sheet).cl)
  (fun _ _ _ _ h k => le_antisymm (join_mono h.1 k.1) (join_mono h.2 k.2))⟩

@[simp] theorem Sheet.cl_join (x : Sheet r I P) (y : Sheet r I Q) :
    (x.join y).cl = x.cl * y.cl := rfl

@[simp] theorem Sheet.cl_one : (1 : Sheet r I 0).cl = 1 := rfl

namespace Strip

instance : CommMonoid (Strip r I) where
  mul_comm x y := by
    induction x using Strip.ind; induction y using Strip.ind; exact Sheet.comm ..
  one_mul x := by induction x using Strip.ind; exact Sheet.unit _
  mul_one x := by induction x using Strip.ind; exact (Sheet.comm ..).trans (Sheet.unit _)
  mul_assoc x y z := by
    induction x using Strip.ind; induction y using Strip.ind; induction z using Strip.ind
    exact Sheet.assoc ..

instance : IsOrderedMonoid (Strip r I) where
  mul_le_mul_left x y h z := by
    induction x using Strip.ind; induction y using Strip.ind; induction z using Strip.ind
    exact join_mono h le_rfl

def degree : Strip r I → ℕ := Quotient.lift
  (fun a => Fintype.card a.slot) (fun _ _ h => Cut.card h.1)

theorem degree_mul (x y : Strip r I) : (x*y).degree = x.degree + y.degree := by
  induction x using Strip.ind; induction y using Strip.ind; exact Fintype.card_sum

@[simp] theorem degree_cl (x : Sheet r I P) : x.cl.degree = Fintype.card P := rfl

/-- Block addition, for a given degree. -/
inductive Stair : Strip r I → Strip r I → Strip r I → Prop
  | of {P : Slot} (x y : Sheet r I P) : Stair x.cl y.cl (x.pair y).cl

variable {x y z x' y' z' : Strip r I}

theorem Stair.mono (h : Stair x y z) (k : Stair x' y' z')
    (a : x ≤ x') (b : y ≤ y') : z ≤ z' := by
  cases h; cases k; exact Cut.pair a b

theorem Stair.unique (h : Stair x y z) (k : Stair x y z') : z = z' :=
  le_antisymm (h.mono k le_rfl le_rfl) (k.mono h le_rfl le_rfl)

theorem Stair.times (h : Stair x y z) (w : Strip r I) : Stair (x*w) (y*w) (z*w) := by
  obtain ⟨x,y⟩ := h
  induction w using Strip.ind; rename_i w
  simp only [← Sheet.cl_join]
  convert Stair.of (x.join w) (y.join w) using 1
  refine Sheet.align _ _ (.refl _) (.refl _) (x.F.free_splitR y.F w.F)
    (x.G.free_splitR y.G w.G) (splitR_cancel ..) (splitR_cancel ..) ?_
  intro s; rw [Stitch.via_refl]
  change bidi (x.join w s) (y.join w s) = _
  by_cases e : ∃ t u, Stitch.cat t u = s
  · obtain ⟨t,u,rfl⟩ := e; rw [Sheet.join_cat,Sheet.join_cat,Sheet.join_cat]
    exact (splitR_bidi ..).symm
  rw [Sheet.join_zero _ _ e,Sheet.join_zero _ _ e,Sheet.join_zero _ _ e,zero_mm,
    mm_zero,bidi_zero]

end Strip
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard
