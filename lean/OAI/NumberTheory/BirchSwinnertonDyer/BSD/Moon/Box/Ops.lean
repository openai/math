module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.RawOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGFiber

/-!
# Changes of differential, raising, binary sums, and acting on single degrees
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

namespace Box

variable {X Y : Land} {A B C : Box X} {i j : ℤ} {u : A.raw B}

/-- Raise (cohomological) degrees by i, with Koszul sign on differential. -/
@[instance_reducible]
def raise (A : Box X) (i : ℤ) : Box X where
  stalk x := (A.stalk x).raise i
  Gl := A.Gl
  law := {
    bdd := by obtain ⟨j,h⟩ := A.bdd; exact ⟨_, fun x ↦ (h x).raise i⟩
    gl_zero := A.gl_zero
    gl_add := A.gl_add
    gl_neg := A.gl_neg
    gl_d _ _ _ hs := hs.d.tw i
    gl_part _ _ _ hs _ := hs.part _
    gl_res := A.gl_res
    descent := A.descent
    realize := A.realize
    sep := A.sep
  }

theorem RawGE.raise (h : A.RawGE i) (j) : (A.raise j).RawGE (i+j) :=
  fun x ↦ (h x).raise j

theorem RawLE.raise (h : A.RawLE i) (j) : (A.raise j).RawLE (i+j) :=
  fun x ↦ (h x).raise j

theorem RawSingle.raise (h : A.RawSingle i) (j) : (A.raise j).RawSingle (i+j) :=
  fun x a ↦ ((A.stalk x).raiser j).deg (h x a)

section

variable (A) (i)

/-- Raising as closed map of degree i. -/
def raiser : A.raw (A.raise i) :=
  raw.ofHom (fun x ↦ (A.stalk x).raiser i) fun _ _ _ hs ↦ hs

/-- Inverse to raising. -/
def lower : (A.raise i).raw A :=
  raw.ofHom (fun x ↦ (A.stalk x).lower i) fun _ _ _ hs ↦ hs

theorem raiser_apply (x a) : A.raiser i x a = a := rfl
theorem lower_apply (x a) : A.lower i x a = a := rfl

theorem closed_raiser : (A.raiser i).Closed i := raw.closed_ofHom ..
theorem closed_lower : (A.lower i).Closed (-i) := raw.closed_ofHom ..

theorem bij_raiser : (A.raiser i).Bij := fun _ ↦ Function.bijective_id
theorem bij_lower : (A.lower i).Bij := fun _ ↦ Function.bijective_id

@[simp] theorem raiser_lower : (A.raiser i).comp (A.lower i) = rid (A.raise i) := rfl
@[simp] theorem lower_raiser : (A.lower i).comp (A.raiser i) = rid A := rfl

end

/-- Differential as closed map of degree 1. -/
def differential (A : Box X) : A.raw A :=
  raw.ofHom (fun x ↦ (A.stalk x).differential) fun _ _ _ hs ↦ hs.d

@[simp] theorem differential_apply (x a) :
    differential A x a = (A.stalk x).d a := rfl

theorem closed_differential (A : Box X) :
    (differential A).Closed 1 := raw.closed_ofHom ..

theorem d_formula (u : A.raw B) :
    (A.raw B).d u = (differential B).comp u -
      ((A.raw B).odd u).comp (differential A) := by
  apply raw.ext'
  intro x a
  simp

@[simp] theorem differential_sq (A : Box X) :
    (differential A).comp (differential A) = 0 :=
  raw.ext' fun x a ↦ (A.stalk x).d_d a

theorem differential_zero : differential A = 0 ↔ A.RawZeroD :=
  ⟨fun h x a ↦ show differential A x a = 0 by rw [h]; rfl, fun h ↦ raw.ext' h⟩

/-- Set differential via a square-zero degree 1 raw endomorphism. -/
@[instance_reducible]
def setD (A : Box X) (δ : A.raw A) (deg : (A.raw A).Deg 1 δ) (sq : δ.comp δ = 0) :
    Box X where
  stalk x := (A.stalk x).setD (AddMonoidHomClass.toAddMonoidHom (δ x))
    (raw.deg_iff'.mp deg x) (fun a ↦ show δ.comp δ x a = 0 by rw [sq]; rfl)
  Gl := A.Gl
  law := {
    bdd := A.bdd
    gl_zero := A.gl_zero
    gl_add := A.gl_add
    gl_neg := A.gl_neg
    gl_d _ _ _ hs := δ.gl hs
    gl_part := A.gl_part
    gl_res := A.gl_res
    descent := A.descent
    realize := A.realize
    sep := A.sep
  }

/-- Pass to zero differential. Also useful for setD: its asGraded is
definitionally the same as the original asGraded. -/
def toGraded (A : Box X) : A.raw A.asGraded :=
  raw.ofDeg (i := 0) (fun _ a ↦ a) (fun _ _ _ ↦ rfl)
    (fun _ ↦ DG.ofDeg_zero.mpr fun _ _ h ↦ h) fun _ _ _ h ↦ h

/-- From zero differential. -/
def ofGraded (A : Box X) : A.asGraded.raw A :=
  raw.ofDeg (i := 0) (fun _ a ↦ a) (fun _ _ _ ↦ rfl)
    (fun _ ↦ DG.ofDeg_zero.mpr fun _ _ h ↦ h) fun _ _ _ h ↦ h

section
variable (A)

theorem deg_toGraded : (A.raw A.asGraded).Deg 0 A.toGraded :=
  raw.deg_ofDeg ..

theorem deg_ofGraded : (A.asGraded.raw A).Deg 0 A.ofGraded :=
  raw.deg_ofDeg ..

theorem bij_toGraded : A.toGraded.Bij := fun _ ↦ Function.bijective_id
theorem bij_ofGraded : A.ofGraded.Bij := fun _ ↦ Function.bijective_id

theorem toGraded_apply (x a) : A.toGraded x a = a := rfl
theorem ofGraded_apply (x a) : A.ofGraded x a = a := rfl

@[simp] theorem to_ofGraded : A.toGraded.comp A.ofGraded = rid A.asGraded := rfl
@[simp] theorem of_toGraded : A.ofGraded.comp A.toGraded = rid A := rfl

end

/-- Projection to one degree as degree-zero raw map. -/
def singlepart (A : Box X) (i : ℤ) : A.raw A :=
  raw.ofDeg (i := 0) (fun x ↦ (A.stalk x).part i) (fun _ ↦ map_add _)
    (fun _ ↦ DG.ofDeg_zero.mpr fun _ _ h ↦ by
      rw [h.part]; split; exact h; exact DG.deg_zero ..)
    fun _ _ _ hs ↦ hs.part i

theorem deg_singlepart (A : Box X) (i) :
    (A.raw A).Deg 0 (A.singlepart i) :=
  raw.deg_ofDeg ..

@[simp] theorem singlepart_apply (x a) : A.singlepart i x a = (A.stalk x).part i a := rfl

theorem singlepart_comp (h : (A.raw B).Deg i u) (j) :
    (B.singlepart j).comp u = u.comp (A.singlepart (j-i)) :=
  raw.ext' fun x ↦ (raw.deg_iff'.mp h x).part j

theorem singlepart_comp₀ (h : (A.raw B).Deg 0 u) (j) :
    (B.singlepart j).comp u = u.comp (A.singlepart j) := by
  simpa only [sub_zero] using singlepart_comp h j

@[simp] theorem rp_singlepart (A : Box X) (f : Y ⟶ X) (i) :
    rp f (A.singlepart i) = (pull f A).singlepart i := rfl

def RawVanishes (A : Box X) (i : ℤ) : Prop := ∀ x, (A.stalk x).Vanishes i

theorem rawGE_iff : A.RawGE i ↔ ∀ ⦃j⦄, j < i → A.RawVanishes j :=
  ⟨fun h _ hj x ↦ h x hj, fun h x _ hj ↦ h hj x⟩

theorem rawLE_iff : A.RawLE i ↔ ∀ ⦃j⦄, i < j → A.RawVanishes j :=
  ⟨fun h _ hj x ↦ h x hj, fun h x _ hj ↦ h hj x⟩

theorem singlepart_zero : A.singlepart i = 0 ↔ A.RawVanishes i :=
  ⟨fun h x a ha ↦ ha.eq.symm.trans (show A.singlepart i x a = 0 by rw [h]; rfl),
    fun h ↦ raw.ext' fun x a ↦ h x ((A.stalk x).deg_part i a)⟩

theorem singlepart_rid : A.singlepart i = rid A ↔ A.RawSingle i :=
  ⟨fun h x a ↦ show A.singlepart i x a = a by rw [h]; rfl,
    fun h ↦ raw.ext' fun x a ↦ (h x a).eq⟩

section

variable (m : ℤ → (A.raw B)) (hm : ∀ i, (A.raw B).Deg j (m i))

include hm in
theorem exists_splice :
    ∃ v, (A.raw B).Deg j v ∧ ∀ i x a, (A.stalk x).Deg i a → v x a = m i x a := by
  let n (x) : A.stalk x →+ B.stalk x :=
    DG.liftSlice fun i ↦ (AddMonoidHomClass.toAddMonoidHom (m i x)).comp
      ((A.stalk x).slice i).subtype
  have eq (i x a) (h : (A.stalk x).Deg i a) : n x a = m i x a := h.liftSlice _
  refine ⟨raw.ofDeg (i := j) (fun x ↦ n x) (fun _ ↦ map_add _) ?_ ?_, raw.deg_ofDeg .., eq⟩
  · intro x i a h
    rw [eq i x a h]
    exact raw.deg_iff'.mp (hm i) x h
  · intro Y f s hs
    suffices ∀ r : (pull f A).sec, B.Gl f (fun y ↦ n (f y) (r y)) from this ⟨s, hs⟩
    refine fun r ↦ DG.induction r ?_ ?_
    · intro i t ht
      have g : A.Gl f t := t.gl
      exact ((m i).gl g).congr fun y ↦ (eq i _ _ (sec.deg_iff.mp ht y)).symm
    · intro t v ht hv
      exact (ht.add hv).congr fun _ ↦ (map_add ..).symm

/-- Use separate maps on each degree. -/
def splice : A.raw B :=
  (exists_splice m hm).choose

theorem deg_splice : (A.raw B).Deg j (splice m hm) :=
  (exists_splice m hm).choose_spec.1

theorem splice_apply (x a) (ha : (A.stalk x).Deg i a) :
    splice m hm x a = m i x a :=
  (exists_splice m hm).choose_spec.2 _ x a ha

theorem splice_singlepart (i) :
    (splice m hm).comp (A.singlepart i) = (m i).comp (A.singlepart i) :=
  raw.ext' fun x a ↦ splice_apply m hm x _ ((A.stalk x).deg_part i a)

end

theorem raw.part_source_ext {v : A.raw B}
    (h : ∀ i, u.comp (A.singlepart i) = v.comp (A.singlepart i)) : u = v := by
  apply raw.ext'
  intro x a
  induction a using DG.induction with
  | deg i a ha =>
    rw [← ha.eq]
    exact congrArg (fun w ↦ w x a) (h i)
  | add a b ha hb => rw [map_add, map_add, ha, hb]

theorem raw.part_target_ext {v : A.raw B}
    (h : ∀ i, (B.singlepart i).comp u = (B.singlepart i).comp v) : u = v := by
  apply raw.ext'
  intro x a
  exact DG.part_ext fun i ↦ congrArg (fun w ↦ w x a) (h i)

end Box
end BSD.Moon

/-! ## Binary direct sums -/

namespace BSD.Moon

open Plate

namespace Box

variable {X Y : Land} {A B C : Box X} {i : ℤ}

/-- Binary direct sum. -/
@[instance_reducible]
def prod (A B : Box X) : Box X where
  stalk x := (A.stalk x).prod (B.stalk x)
  Gl _ f s := A.Gl f (fun y ↦ (s y).1) ∧ B.Gl f (fun y ↦ (s y).2)
  law := {
    bdd := by
      obtain ⟨i, hi⟩ := A.bdd
      obtain ⟨j, hj⟩ := B.bdd
      exact ⟨min i j, fun x _ hk ↦
        (hi x (lt_min_iff.mp hk).1).prod (hj x (lt_min_iff.mp hk).2)⟩
    gl_zero _ f := ⟨A.gl_zero f, B.gl_zero f⟩
    gl_add _ _ _ _ h k := ⟨h.1.add k.1, h.2.add k.2⟩
    gl_neg _ _ _ h := ⟨h.1.neg, h.2.neg⟩
    gl_d _ _ _ h := ⟨h.1.d, h.2.d⟩
    gl_part _ _ _ h i := ⟨h.1.part i, h.2.part i⟩
    gl_res _ _ _ h _ g := ⟨h.1.res g, h.2.res g⟩
    descent _ f _ h := ⟨A.descent f (h.mono fun _ _ t ↦ t.1),
      B.descent f (h.mono fun _ _ t ↦ t.2)⟩
    realize _ f P k y a :=
      A.realize f (fun z s ↦ ∀ t, P z (s,t)) (fun _ g hg s hs ↦
        B.realize (g≫f) (fun z t ↦ P (g z) (s z,t)) fun _ b eb t ht ↦
          k _ (eb.comp hg) (fun z ↦ (s (b z),t z)) ⟨hs.res b, ht⟩)
        y a.1 a.2
    sep _ _ s hs P k y e :=
      hs.1.sep (fun z ↦ (s z).2 = 0 → P z) (fun _ g eg h ↦
        (hs.2.res g).sep (fun z ↦ P (g z)) fun _ b eb h' ↦
          k _ (eb.comp eg) (fun z ↦ Prod.ext (h (b z)) (h' z)))
        y (congrArg Prod.fst e) (congrArg Prod.snd e)
  }

theorem RawGE.prod (h : A.RawGE i) (k : B.RawGE i) :
    (A.prod B).RawGE i := fun x ↦ (h x).prod (k x)

theorem RawLE.prod (h : A.RawLE i) (k : B.RawLE i) :
    (A.prod B).RawLE i := fun x ↦ (h x).prod (k x)

theorem RawSingle.prod (h : A.RawSingle i) (k : B.RawSingle i) :
    (A.prod B).RawSingle i := fun x _ ↦ DG.prod_deg.mpr ⟨h x _, k x _⟩

namespace prod

variable (A B)

def fst : (A.prod B).raw A :=
  raw.ofHom (fun _ ↦ DG.fst _ _) fun _ _ _ h ↦ h.1

theorem closed_fst : (fst A B).Closed 0 := raw.closed_ofHom ..

@[simp] theorem fst_apply (x a) : fst A B x a = a.1 := rfl

def snd : (A.prod B).raw B :=
  raw.ofHom (fun _ ↦ DG.snd _ _) fun _ _ _ h ↦ h.2

theorem closed_snd : (snd A B).Closed 0 := raw.closed_ofHom ..

@[simp] theorem snd_apply (x a) : snd A B x a = a.2 := rfl

def inl : A.raw (A.prod B) :=
  raw.ofHom (fun _ ↦ DG.inl _ _) fun _ _ _ h ↦ ⟨h, B.gl_zero _⟩

theorem closed_inl : (inl A B).Closed 0 := raw.closed_ofHom ..

@[simp] theorem inl_apply (x a) : inl A B x a = (a,0) := rfl

def inr : B.raw (A.prod B) :=
  raw.ofHom (fun _ ↦ DG.inr _ _) fun _ _ _ h ↦ ⟨A.gl_zero _, h⟩

theorem closed_inr : (inr A B).Closed 0 := raw.closed_ofHom ..

@[simp] theorem inr_apply (x a) : inr A B x a = (0,a) := rfl

@[simp] theorem fst_inl : (fst A B).comp (inl A B) = rid A := rfl
@[simp] theorem fst_inr : (fst A B).comp (inr A B) = 0 := rfl
@[simp] theorem snd_inl : (snd A B).comp (inl A B) = 0 := rfl
@[simp] theorem snd_inr : (snd A B).comp (inr A B) = rid B := rfl

theorem total : (inl A B).comp (fst A B) + (inr A B).comp (snd A B) = rid (A.prod B) :=
  raw.ext' fun _ a ↦ Prod.ext (add_zero a.1) (zero_add a.2)

variable {A B}

theorem ext {u v : C.raw (A.prod B)}
    (h : (fst A B).comp u = (fst A B).comp v)
    (k : (snd A B).comp u = (snd A B).comp v) :
    u = v := by
  rw [← raw.rid_comp u, ← raw.rid_comp v, ← total]
  simp only [raw.add_comp, raw.comp_assoc, h, k]

theorem ext' {u v : (A.prod B).raw C}
    (h : u.comp (inl A B) = v.comp (inl A B))
    (k : u.comp (inr A B) = v.comp (inr A B)) :
    u = v := by
  rw [← raw.comp_rid u, ← raw.comp_rid v, ← total]
  simp only [raw.comp_add, ← raw.comp_assoc, h, k]

section
variable (u : C.raw A) (v : C.raw B)

def lift : C.raw (A.prod B) :=
  (inl A B).comp u + (inr A B).comp v

@[simp] theorem lift_apply (x c) : lift u v x c = (u x c, v x c) :=
  Prod.ext (add_zero _) (zero_add _)

@[simp] theorem fst_lift : (fst A B).comp (lift u v) = u :=
  raw.ext' fun _ _ ↦ add_zero _

@[simp] theorem snd_lift : (snd A B).comp (lift u v) = v :=
  raw.ext' fun _ _ ↦ zero_add _

variable {u v}

theorem deg_lift (h : (C.raw A).Deg i u) (k : (C.raw B).Deg i v) :
    (C.raw _).Deg i (lift u v) :=
  ((closed_inl A B).post.deg₀ h).add ((closed_inr A B).post.deg₀ k)

theorem closed_lift (h : u.Closed i) (k : v.Closed i) : (lift u v).Closed i :=
  ((closed_inl A B).comp_left h).add ((closed_inr A B).comp_left k)

end

section
variable (u : A.raw C) (v : B.raw C)

def desc : (A.prod B).raw C :=
  u.comp (fst A B) + v.comp (snd A B)

@[simp] theorem desc_apply (x p) : desc u v x p = u x p.1 + v x p.2 := rfl

@[simp] theorem desc_inl : (desc u v).comp (inl A B) = u := by simp [desc]

@[simp] theorem desc_inr : (desc u v).comp (inr A B) = v := by simp [desc]

variable {u v}

theorem deg_desc (h : (A.raw C).Deg i u) (k : (B.raw C).Deg i v) :
    ((A.prod B).raw C).Deg i (desc u v) :=
  ((closed_fst A B).pre.deg₀ h).add ((closed_snd A B).pre.deg₀ k)

theorem closed_desc (h : u.Closed i) (k : v.Closed i) : (desc u v).Closed i :=
  (h.comp_right (closed_fst A B)).add (k.comp_right (closed_snd A B))

end

variable (A B)

theorem ses : (inl A B).SES (snd A B) where
  left := closed_inl _ _
  right := closed_snd _ _
  monic := RawMap.monic_of_split _ (fst_inl ..)
  epic := RawMap.epic_of_split _ (snd_inr ..)
  exact _ p := ⟨fun h ↦ ⟨p.1, Prod.ext rfl h.symm⟩, by rintro ⟨_,rfl⟩; rfl⟩

theorem ses' : (inr A B).SES (fst A B) where
  left := closed_inr _ _
  right := closed_fst _ _
  monic := RawMap.monic_of_split _ (snd_inr ..)
  epic := RawMap.epic_of_split _ (fst_inl ..)
  exact _ p := ⟨fun h ↦ ⟨p.2, Prod.ext h.symm rfl⟩, by rintro ⟨_,rfl⟩; rfl⟩

end prod
end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
