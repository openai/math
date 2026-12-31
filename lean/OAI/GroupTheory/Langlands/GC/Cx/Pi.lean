module

public import Mathlib.Algebra.Group.Pi.Basic
public import OAI.GroupTheory.Langlands.GC.Cx.Exact
public import OAI.GroupTheory.Langlands.GC.Pair

/-!
# Products of complexes
-/

@[expose] public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC.Cx

variable {I : Type} {U : Cx} {i : ℕ}

/-- Product complex. -/
abbrev pi (C : I → Cx) : Cx where
  X i := ∀ v, (C v).X i
  d i := AddMonoidHom.mk' (fun x v ↦ (C v).d i (x v)) fun _ _ ↦ funext fun _ ↦ map_add _ _ _
  d_d _ _ := funext fun v ↦ (C v).d_d _ _

def proj (C : I → Cx) (v : I) : Hom (pi C) (C v) where
  f _ := AddMonoidHom.mk' (fun x ↦ x v) fun _ _ ↦ rfl
  comm _ _ := rfl

variable {A B C : I → Cx}

theorem proj_f (v) (x) : (proj C v).f i x = x v := rfl

theorem pi_d (x) (v) : (pi C).d i x v = (C v).d i (x v) := rfl

theorem pi_cycle (x) : (pi C).d i x = 0 ↔ ∀ v, (C v).d i (x v) = 0 :=
  funext_iff

theorem pi_boundary (x) :
    x ∈ (pi C).boundaries i ↔ ∀ v, x v ∈ (C v).boundaries i := by
  cases i with
  | zero =>
    simp only [mem_boundaries_zero]
    exact funext_iff
  | succ =>
    rw [mem_boundaries_succ]
    simp only [mem_boundaries_succ, funext_iff, Classical.skolem]
    rfl

/-- Cohomology of product. -/
def piH (C : I → Cx) (i : ℕ) : (pi C).H i ≃+ ∀ v, (C v).H i :=
  let f := AddMonoidHom.mk' (fun x v ↦ (proj C v).h i x)
    fun _ _ ↦ funext fun _ ↦ map_add _ _ _
  AddEquiv.ofBijective f ⟨(injective_iff_map_eq_zero _).2 (by
    intro x hx
    obtain ⟨x,hx',rfl⟩ := (pi C).exists_cls x
    rw [cls_eq_zero _ hx', pi_boundary]
    intro v
    rw [← (C v).cls_eq_zero ((pi_cycle x).1 hx' v)]
    exact ((proj C v).h_cls hx').symm.trans (congrFun hx v)), by
    intro x
    choose y hy hy' using fun v ↦ (C v).exists_cls (x v)
    exact ⟨(pi C).cls y, funext fun v ↦ ((proj C v).h_cls ((pi_cycle y).2 hy)).trans (hy' v)⟩⟩

theorem piH_apply (x) (v) : piH C i x v = (proj C v).h i x := rfl

theorem piH_cls {x} (hx : (pi C).d i x = 0) (v) :
    piH C i ((pi C).cls x) v = (C v).cls (x v) :=
  (proj C v).h_cls hx

def Hom.pi (f : ∀ v, Hom U (C v)) : Hom U (Cx.pi C) where
  f i := AddMonoidHom.mk' (fun x v ↦ (f v).f i x) fun _ _ ↦ funext fun _ ↦ map_add _ _ _
  comm _ _ := funext fun v ↦ (f v).comm _ _

theorem Hom.pi_f (f : ∀ v, Hom U (C v)) (x) (v) :
    (pi f).f i x v = (f v).f i x := rfl

theorem Hom.pi_h (f : ∀ v, Hom U (C v)) (x) (v) :
    piH C i ((pi f).h i x) v = (f v).h i x :=
  h_comp (pi f) (proj C v) (f v) (fun _ ↦ rfl) _

def Hom.piMap (f : ∀ v, Hom (A v) (B v)) : Hom (Cx.pi A) (Cx.pi B) :=
  Hom.pi fun v ↦ (f v).comp (proj A v)

theorem Hom.piMap_f (f : ∀ v, Hom (A v) (B v)) (x) (v) :
    (piMap f).f i x v = (f v).f i (x v) := rfl

theorem Hom.piMap_h (f : ∀ v, Hom (A v) (B v)) (x) (v) :
    piH B i ((piMap f).h i x) v = (f v).h i (piH A i x v) :=
  (pi_h _ _ _).trans (comp_h _ _ _)

theorem Exact.piMap {f : ∀ v, Hom (A v) (B v)} {g : ∀ v, Hom (B v) (C v)}
    (h : ∀ v, Exact (f v) (g v)) :
    Exact (Hom.piMap f) (Hom.piMap g) where
  inj _ _ _ hxy := funext fun v ↦ (h v).inj _ (congrFun hxy v)
  exact i x := by
    constructor
    · intro hx
      choose y hy using fun v ↦ ((h v).exact i (x v)).mp (congrFun hx v)
      exact ⟨y,funext hy⟩
    · rintro ⟨y,rfl⟩
      exact funext fun v ↦ (h v).comp _
  surj i x := by
    choose y hy using fun v ↦ (h v).surj i (x v)
    exact ⟨y, funext hy⟩

variable (p : ∀ v, Pair (A v) (B v) (C v))

def Pair.pi : Pair (pi A) (pi B) (pi C) where
  mul h := biadd (fun x y v ↦ (p v).mul h (x v) (y v))
    (fun _ _ _ ↦ funext fun v ↦ AddMonoidHom.map_mul₂ _ _ _ _)
    (fun _ _ _ ↦ funext fun _ ↦ map_add _ _ _)
  leibniz {i j k} h x y := by
    funext v
    rw [Pi.add_apply]
    have hs : ∀ z : (Cx.pi C).X (k+1), sign i z v = sign i (z v) :=
      map_sign ((proj C v).f (k+1)) i
    rw [hs]
    exact (p v).leibniz h _ _

variable {j k : ℕ}

theorem Pair.pi_mul (h : i+j=k) (x y v) :
    (pi p).mul h x y v = (p v).mul h (x v) (y v) := rfl

theorem Pair.pi_cup (h : i+j=k) (x y v) :
    piH C k ((pi p).cup h x y) v = (p v).cup h (piH A i x v) (piH B j y v) := by
  obtain ⟨x,hx,rfl⟩ := (Cx.pi A).exists_cls x
  obtain ⟨y,hy,rfl⟩ := (Cx.pi B).exists_cls y
  rw [cup_cls _ _ hx hy, piH_cls ((pi p).cycle h hx hy), pi_mul, piH_cls hx, piH_cls hy,
    cup_cls _ _ ((pi_cycle _).1 hx v) ((pi_cycle _).1 hy v)]

end OAI.GroupTheory.Langlands.GC.Cx
