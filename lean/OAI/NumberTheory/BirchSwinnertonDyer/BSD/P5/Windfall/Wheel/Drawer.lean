module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CatalogPort
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Bill

/-! # Choosing a spectator and rectangle -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
open _root_.CategoryTheory CategoryTheory Limits P2 P4 SharedCat Log BSD.Bound
open scoped SharedCat.Cut

def axis (x : Bool) : Unit ↪ Bool := ⟨fun _ => x, Function.injective_of_subsingleton _⟩

variable {α : Type} {b : Budget α}
open Twist


lemma across (R : Realization) (d : OTb b Unit) (i : α) :
    (inflateTw R b (axis false) d).width true i = R.b := by
  simp [inflateTw,width_inflate_outside _ _ _ (show true ∉ Set.range (axis false) by simp [axis])]

lemma rectangle (R : Realization) (d : OTb b Unit) (z : OTb b Bool)
    (hz : z.seam = 0) (hn : 0 ≤ z) :
    ∃ a s, inflateTw R b (axis false) d + z = joinTw R b (axis false) (axis true) a s ∧
      0 ≤ s.width () := by
  let t := inflateTw R b (axis false) d + z
  let j x : OTb b Unit := unary () (t.pole x)
  have sd : d.seam = 0 := by ext ⟨⟩ ⟨⟩; simp [SeamTuple.diagonal]
  have seam : t.seam = 0 := by simp [t,inflateTw,hz,sd]
  refine ⟨j false,j true,?_,?_⟩
  · let k x := Twist.inflate (Ctrl.const b.u R.ref) (axis x) (j x)
    have h x : (k x).pole x = t.pole x := by
      simpa [k,j,axis] using pole_inflate (Ctrl.const b.u R.ref) (axis x) (j x) ()
    have d x y (n : x ≠ y) : (k x).pole y = _ :=
      pole_inflate_outside _ _ _ (by simp [axis,n.symm])
    change t = boxplus _ (k false) (k true)
    ext : 1
    · funext x; cases x <;> simp [boxplus,h,d]
    · simp [seam,k,j,boxplus]
  · have p : 0 ≤ t.width true :=
      (show 0 ≤ (inflateTw R b (axis false) d).width true from fun i => by
        rw [across]; exact R.b_pos.le).trans
        (width_mono (le_add_of_nonneg_right hn) _)
    simpa [j,width,seam] using p

structure Drawer (C : Context) (U A B : AxBlock ℝ Unit) (D : AxBlock ℝ Bool) : Prop where
  grew : U.Sub (axis false) D
  same : U.s = D.s
  left : A.Sub (axis false) D
  right : B.Sub (axis true) D
  sep : Disjoint A.s B.s
  room : Roomy C A 4
  ok : C.model.Allows B
  total : Roomy C D 4

lemma drawer {C : Context} {U : AxBlock ℝ Unit} (h : Roomy C U 5) :
    ∃ A B D, Drawer C U A B D := by
  obtain ⟨k,f⟩ := h.spare
  let y := (k 0).val
  have n : U.k () ≠ y := fun e => (f 0).1 ⟨_,e⟩
  let p := C.model.pool y
  have split : ∀ i, C.model.pool (U.k i) ⊆ U.s \ p := fun _ _ m =>
    ⟨h.allows.pool _ m, Set.disjoint_left.mp
      (C.model.pool_disjoint (h.allows.mem ()) (k 0).property n) m⟩
  let A := { U with s := U.s \ p, mem := fun i => split i (C.model.mem_pool _) }
  let B : AxBlock ℝ Unit :=
    { k := ⟨fun _ => y, Function.injective_of_subsingleton _⟩
      s := p, mem := fun _ => C.model.mem_pool _ }
  let g (b : Bool) := cond b y (U.k ())
  have inj : Function.Injective g := by
    intro i j
    cases i <;> cases j <;> simp [g,n,Ne.symm n]
  let D : AxBlock ℝ Bool :=
    { k := ⟨g,inj⟩
      s := U.s
      mem := by
        rintro (_|_)
        · exact U.mem ()
        · exact (f 0).2 (C.model.mem_pool _) }
  let l := (Fin.succEmb 4).trans k
  have ly i : (l i).val ≠ y := fun e => i.succ_ne_zero (k.injective (Subtype.ext e))
  refine ⟨A,B,D,⟨subset_rfl,fun _ => rfl⟩,rfl,⟨Set.sdiff_subset,fun _ => rfl⟩,
    ⟨(f 0).2,fun _ => rfl⟩,Set.disjoint_sdiff_left,
    ⟨⟨h.allows.mem, split⟩,l, fun i => ⟨(f _).1,fun _ m => ⟨(f _).2 m,Set.disjoint_left.mp
      (C.model.pool_disjoint (l i).property (k 0).property (ly i)) m⟩⟩⟩,
    ⟨fun _ => (k 0).property,fun _ => subset_rfl⟩,⟨?_,?_⟩,l,fun i => ⟨?_,(f _).2⟩⟩
  · rintro (_|_)
    · exact h.allows.mem ()
    · exact (k 0).property
  · rintro (_|_)
    · exact h.allows.pool ()
    · exact (f 0).2
  · rintro ⟨(_|_),e⟩
    · exact (f _).1 ⟨(),e⟩
    · exact ly i e.symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
