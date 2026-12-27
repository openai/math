module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.RawBounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.HDefs

/-!
# The box of terms in a chosen degree
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory

variable {X Y : Land} {A B C : Box X} {i j k : ℤ}

/-- The `i`th term as a box concentrated in degree zero. -/
@[instance_reducible]
def slice (A : Box X) (i : ℤ) : Box X where
  stalk x := DG.single ((A.stalk x).slice i)
  Gl _ f s := A.Gl f (fun y ↦ (s y).val)
  law := {
    bdd := ⟨0, fun _ ↦ (DG.single_single _ _).ge⟩
    gl_zero _ f := A.gl_zero f
    gl_add _ _ _ _ h k := h.add k
    gl_neg _ _ _ h := h.neg
    gl_d _ f _ _ := A.gl_zero f
    gl_part := by
      intro _ f s h k
      by_cases e : k = 0
      · exact h.congr fun _ ↦ by beta_reduce; rw [DG.single_part,_root_.ite_eq_left e]
      · exact (A.gl_zero f).congr fun _ ↦ by beta_reduce; rw [DG.single_part,_root_.ite_eq_right e]; rfl
    gl_res _ _ _ h _ g := h.res g
    descent _ _ _ h := A.descent _ h
    sep _ _ _ h P k y e :=
      h.sep P (fun _ g eg t ↦ k g eg fun z ↦ Subtype.ext (t z)) y (congrArg Subtype.val e)
    realize _ f P k y a := by
      have ha : (A.stalk (f y)).sliceProj i a.val = a := Subtype.ext a.prop
      rw [← ha]
      refine A.realize f (fun y m ↦ P y ((A.stalk _).sliceProj i m)) ?_ y _
      exact fun _ g eg t h ↦ k g eg (fun z ↦ (A.stalk _).sliceProj i (t z)) (h.part i)
  }

theorem slice_stalk (x) : (A.slice i).stalk x = DG.single ((A.stalk x).slice i) := rfl
theorem slice_gl {f : Y ⟶ X} {s} :
    (A.slice i).Gl f s ↔ A.Gl f (fun y ↦ (s y).val) := Iff.rfl

theorem pull_slice (f : Y ⟶ X) : pull f (A.slice i) = (pull f A).slice i := rfl

theorem rawSingle_slice (A : Box X) (i) : (A.slice i).RawSingle 0 :=
  fun _ ↦ DG.single_single _ _

def sliceIn (A : Box X) (i : ℤ) : (A.slice i).raw A :=
  raw.ofDeg (i:=i) (fun _ a ↦ a.val) (fun _ _ _ ↦ rfl)
    (by
      intro x k a d
      by_cases e : k = 0
      · rw [e,zero_add]; exact a.prop
      · rw [(A.rawSingle_slice i x).vanishes e d]; exact DG.deg_zero ..)
    (fun _ _ _ h ↦ h)

def sliceProj (A : Box X) (i : ℤ) : A.raw (A.slice i) :=
  raw.ofDeg (i:=-i) (fun x ↦ (A.stalk x).sliceProj i) (fun _ ↦ map_add _)
    (by
      intro x k a d
      by_cases e : i = k
      · rw [show k + -i = 0 by omega]; exact A.rawSingle_slice i x _
      · have z : (A.stalk x).sliceProj i a = 0 := Subtype.ext (d.eq_zero e)
        rw [z]; exact DG.deg_zero ..)
    (fun _ _ _ h ↦ h.part i)

@[simp] theorem sliceIn_apply (x a) : A.sliceIn i x a = a.val := rfl
@[simp] theorem sliceProj_apply (x a) : A.sliceProj i x a = (A.stalk x).sliceProj i a := rfl

theorem deg_sliceIn (A : Box X) (i) :
    ((A.slice i).raw A).Deg i (A.sliceIn i) :=
  raw.deg_ofDeg ..

theorem deg_sliceProj (A : Box X) (i) :
    (A.raw (A.slice i)).Deg (-i) (A.sliceProj i) :=
  raw.deg_ofDeg ..

@[simp] theorem sliceProj_sliceIn : (A.sliceProj i).comp (A.sliceIn i) = rid (A.slice i) :=
  raw.ext' fun _ a ↦ Subtype.ext a.prop

theorem sliceIn_sliceProj : (A.sliceIn i).comp (A.sliceProj i) = A.singlepart i :=
  rfl

theorem rp_sliceIn (f : Y ⟶ X) : rp f (A.sliceIn i) = (pull f A).sliceIn i := rfl
theorem rp_sliceProj (f : Y ⟶ X) : rp f (A.sliceProj i) = (pull f A).sliceProj i := rfl

theorem monic_sliceIn (A : Box X) (i) : (A.sliceIn i).Monic :=
  RawMap.monic_of_split _ sliceProj_sliceIn

theorem epic_sliceProj (A : Box X) (i) : (A.sliceProj i).Epic :=
  RawMap.epic_of_split _ sliceProj_sliceIn

theorem RawZeroD.closed_sliceIn (h : A.RawZeroD) (i) : (A.sliceIn i).Closed i :=
  ⟨A.deg_sliceIn i, (A.rawSingle_slice i).zeroD.cycle_raw h _⟩

theorem RawZeroD.closed_sliceProj (h : A.RawZeroD) (i) : (A.sliceProj i).Closed (-i) :=
  ⟨A.deg_sliceProj i, h.cycle_raw (A.rawSingle_slice i).zeroD _⟩

theorem RawSingle.closed_raw (a : A.RawSingle i) (b : B.RawSingle j) (u : A.raw B) :
    u.Closed (j-i) :=
  ⟨a.raw b u, a.zeroD.cycle_raw b.zeroD _⟩

/-- Take the `(j,i)` matrix entry of a raw map. -/
def sliceMap (i j : ℤ) : A.raw B →+ (A.slice i).raw (B.slice j) where
  toFun u := (B.sliceProj j).comp (u.comp (A.sliceIn i))
  map_zero' := by simp
  map_add' _ _ := by simp

variable {u : A.raw B} {v : B.raw C} {n : ℤ}

theorem sliceMap_apply (x a) :
    sliceMap i j u x a = (B.stalk x).sliceProj j (u x a.val) := rfl

theorem closed_sliceMap (i j) (u : A.raw B) : (sliceMap i j u).Closed 0 :=
  (A.rawSingle_slice i).closed_raw (B.rawSingle_slice j) _

@[simp] theorem sliceMap_rid : sliceMap i i (rid A) = rid (A.slice i) :=
  sliceProj_sliceIn

theorem val_sliceMap (du : (A.raw B).Deg n u) (e : i+n = j) (x a) :
    (sliceMap i j u x a).val = u x a.val := by
  subst j
  exact raw.deg_iff'.mp du x a.prop

theorem sliceIn_sliceMap (du : (A.raw B).Deg n u) (e : i+n = j) :
    (B.sliceIn j).comp (sliceMap i j u) = u.comp (A.sliceIn i) :=
  raw.ext' (val_sliceMap du e)

theorem sliceMap_proj (du : (A.raw B).Deg n u) (e : i+n = j) (x a) :
    sliceMap i j u x ((A.stalk x).sliceProj i a) = (B.stalk x).sliceProj j (u x a) := by
  refine Subtype.ext ?_
  rw [val_sliceMap du e,DG.coe_sliceProj,DG.coe_sliceProj,(raw.deg_iff'.mp du x).part,
    show j-n=i by omega]

theorem sliceMap_sliceProj (du : (A.raw B).Deg n u) (e : i+n = j) :
    (sliceMap i j u).comp (A.sliceProj i) = (B.sliceProj j).comp u :=
  raw.ext' (sliceMap_proj du e)

theorem sliceMap_comp_right (du : (A.raw B).Deg n u) (e : i+n = j) :
    sliceMap i k (v.comp u) = (sliceMap j k v).comp (sliceMap i j u) := by
  refine raw.ext' fun x a ↦ ?_
  change _ = (C.stalk x).sliceProj _ (v x (sliceMap i j u x a).val)
  rw [val_sliceMap du e]
  rfl

theorem sliceMap_comp_left (dv : (B.raw C).Deg n v) (e : j+n = k) :
    sliceMap i k (v.comp u) = (sliceMap j k v).comp (sliceMap i j u) :=
  raw.ext' fun x a ↦ (sliceMap_proj dv e x (u x a.val)).symm

theorem rp_sliceMap (f : Y ⟶ X) : rp f (sliceMap i j u) = sliceMap i j (rp f u) := rfl

theorem RawMap.Monic.slice (m : u.Monic) (du : (A.raw B).Deg n u) (e : i+n = j) :
    (sliceMap i j u).Monic := by
  intro x a b h
  apply Subtype.ext
  apply m x
  rw [← val_sliceMap du e,← val_sliceMap du e,h]

theorem RawMap.Epic.slice (m : u.Epic) (du : (A.raw B).Deg n u) (e : i+n = j) :
    (sliceMap i j u).Epic := by
  intro x b
  obtain ⟨a,r⟩ := m x b.val
  exact ⟨(A.stalk x).sliceProj i a, by rw [sliceMap_proj du e,r]; exact Subtype.ext b.prop⟩

theorem RawMap.Bij.slice (m : u.Bij) (du : (A.raw B).Deg n u) (e : i+n = j) :
    (sliceMap i j u).Bij :=
  (m.monic.slice du e).bij (m.epic.slice du e)

theorem RawMap.Exact.slice {l} (s : u.Exact v)
    (du : (A.raw B).Deg n u) (dv : (B.raw C).Deg l v) (e : i+n = j) (e' : j+l = k) :
    (sliceMap i j u).Exact (sliceMap j k v) := by
  intro x b
  constructor
  · intro h
    have z : v x b.val = 0 := by rw [← val_sliceMap dv e',h]; rfl
    obtain ⟨a,r⟩ := (s x _).mp z
    exact ⟨(A.stalk x).sliceProj i a, by rw [sliceMap_proj du e,r]; exact Subtype.ext b.prop⟩
  · rintro ⟨a,rfl⟩
    apply Subtype.ext
    rw [val_sliceMap dv e', val_sliceMap du e]
    exact (s x).apply_apply_eq_zero _

theorem RawMap.SES.slice (s : u.SES v) (i) :
    (sliceMap i i u).SES (sliceMap i i v) :=
  ⟨closed_sliceMap .., closed_sliceMap .., s.monic.slice s.left.deg (add_zero _),
    s.exact.slice s.left.deg s.right.deg (add_zero _) (add_zero _),
    s.epic.slice s.right.deg (add_zero _)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
