module

public import OAI.NumberTheory.Langlands.DG.Cell.FibCo
public import OAI.NumberTheory.Langlands.DG.Cell.PreSolve
public import OAI.NumberTheory.Langlands.DG.Cell.Task.TaskSolve

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


open CategoryTheory Diag

variable {L : Shape} {C : DGCat} {D : DGCat} {F : Strict C D}
  {r : L.Hom K}

inductive Pins (r : L.Hom K) : ∀ {i j}, K.edge i j → Prop where
  | pt (i) : Pins r (K.point i)
  | map {i j} (a : L.edge i j) : Pins r (r.map a)

abbrev pinsBase (r : L.Hom K) : Base K := ⟨Pins r, .pt⟩

def kernel (F : Strict C D) (X Y) : Submodule ℚ (C.hom X Y) :=
  (@F.map X Y).val.ker

abbrev kerBand (F : Strict C D) (x y : K.Obj → C.Obj) : Band x y :=
  fun i j => kernel F (x i) (y j)

theorem ker_comp (F : Strict C D) {X Y Z} {b : C.hom Y Z}
    (h : b ∈ kernel F Y Z) (a : C.hom X Y) :
    C.comp b a ∈ kernel F X Z := by
  change F.map b = 0 at h
  change F.map (C.comp b a) = 0
  rw [F.map_comp,h,map_zero,LinearMap.zero_apply]

section constraints

variable {x y : K.Obj → C.Obj} {p p' : K.Co C x y} {n : ℤ}

theorem Holds.over {U} (h : Holds (pinsBase r) U n p p') :
    overMap r p' = overMap r p := by
  apply ext_co
  intro _ _ a
  rw [val_over,val_over,h.fixed (.map a)]

theorem Holds.push {B} (h : Holds B (kerBand F x y) n p p') :
    pushMap F p' = pushMap F p := by
  rw [← sub_eq_zero, ← map_sub]
  refine ext_co fun {_ _} a => ?_
  rw [val_push,map_zero,LinearMap.zero_apply]
  exact h.band a

theorem vanishes_over (h : overMap r p = 0) {i j} (a : L.edge i j) :
    val p (r.map a) = 0 := by rw [← val_over,h,map_zero,LinearMap.zero_apply]

theorem vanishes_push (h : pushMap F p = 0) {i j} (a : K.edge i j) :
    val p a ∈ kernel F (x i) (y j) := by
  change F.map (val p a) = 0
  rw [← val_push,h,map_zero,LinearMap.zero_apply]

end constraints

variable {x : K.Obj → C.Obj} {g : Diag K C} {v : ∀ i, C.Z (g.ob i) (x i)}

def slide (g : Diag K C) (v : ∀ i, C.Z (g.ob i) (x i)) : Task x g.ob x where
  src := .fixed _ g
  tgt := .id _
  vert := v
  test i j := C.preChain (v i) (x j)
  formula _ j _ := (sub_eq_self.mpr (map_zero (C.comp (v j).1))).symm

/-- Curvature and cycle equations. -/
def Solves (g : Diag K C) (p : K.Co C x x) (q : K.Co C g.ob x) : Prop :=
  curve p = 0 ∧ twist g.tau p 0 q = 0

variable {o : K.Co C x x} {l : K.Co C g.ob x}

theorem slide_fixed (ho : Solves ((r.pull C).obj g) (overMap r o) (overMap r l))
    (i : (slide g v).Initial o l) :
    (pinsBase r).In (both (curve o) ((slide g v).err o l)) := by
  intro _ _ _ e
  cases e with
  | pt => exact ⟨reduced_curve i.deg i.reduced _,i.err_red _⟩
  | map a =>
    refine ⟨vanishes_over ?_ a,vanishes_over ?_ a⟩

    · exact (both_curve (.id C) r.raw o).symm.trans ho.1
    · exact (both_twist (.id C) r.raw g.tau o 0 l).trans ho.2

theorem slide_fill (iso : ∀ i, IsIso (C.π (v i)))
    (hp : Solves ((F.post K).obj g) (pushMap F o) (pushMap F l))
    (h : (slide g v).Initial o l)
    {i j t} {a : K.edge i j}
    (H : Ready (both (curve o) ((slide g v).err o l)) t a) :
    Solvable ((slide g v).test i j) (kernel F (x i) (x j)) (kernel F (g.ob i) (x j))
      (1+t) (val (curve o) a) (val ((slide g v).err o l) a) := by
  refine pre_solve (fun Y => kernel F Y (x j)) (fun b => ker_comp F b)
    (v i) (iso i) (h.obstruction H) (vanishes_push ?_ a) (vanishes_push ?_ a)
  · exact (both_curve F K.rid o).symm.trans hp.1
  · exact (both_twist F K.rid g.tau o 0 l).trans hp.2

theorem slide_solve (m : r.Mono) (h : F.Fib)
    (iso : ∀ i, IsIso (C.π (v i)))
    {p₁ : L.Co C (over r x) (over r x)} {q₁ : L.Co C (over r g.ob) (over r x)}
    {p₂ : K.Co D (push F x) (push F x)} {q₂ : K.Co D (push F g.ob) (push F x)}
    (ho : (slide (x := over r x) ((r.pull C).obj g) (fun i => v (r.obj i))).Solution p₁ q₁)
    (hp : (slide (x := push F x) ((F.post K).obj g) (fun i => F.zmap (v i))).Solution p₂ q₂)
    (wo : pushMap F p₁ = overMap r p₂)
    (wl : pushMap F q₁ = overMap r q₂) :
    ∃ p q, (slide g v).Solution p q ∧
      overMap r p = p₁ ∧ overMap r q = q₁ ∧ pushMap F p = p₂ ∧ pushMap F q = q₂ := by
  obtain ⟨a,da,ra,rfl,rfl⟩ := lift_points m h ho.deg hp.deg wo (fun _ => 0)
    (fun _ => Deg.zero ..) ho.reduced (fun i => (hp.reduced i).trans (map_zero _).symm)
  obtain ⟨b,db,vb,rfl,rfl⟩ := lift_points (x := g.ob) m h ho.deg₂ hp.deg₂ wl
    (fun i => (v i).1) (fun i => (v i).2.1) ho.pt hp.pt
  have init : (slide g v).Initial a b := ⟨da,ra,db,vb⟩
  refine (Task.solve (B := pinsBase r) (U := kerBand F x x) (V := kerBand F g.ob x)
    init ?_ ?_).elim ?_

  · intro _ _ i hu hv
    refine slide_fixed ?_ i
    rw [hu.over,hv.over]
    exact ⟨ho.eqn,ho.closed⟩
  · intro _ _ i hu hv
    refine slide_fill iso ?_ i
    rw [hu.push,hv.push]
    exact ⟨hp.eqn,hp.closed⟩
  · rintro p ⟨q,s,hu,hv⟩
    exact ⟨p,q,s,hu.over,hv.over,hu.push,hv.push⟩

end Cell
end OAI.NumberTheory.Langlands.DG
