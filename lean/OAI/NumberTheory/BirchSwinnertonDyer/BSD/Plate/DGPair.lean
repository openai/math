module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Hom

/-!
# Pairings of complexes

The closed pairings `DG.Pair A B C`, with graded flip.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

section
variable {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

def biHom (f : M → N → P) (l : ∀ x x' y, f (x+x') y = f x y + f x' y)
    (r : ∀ x y y', f x (y+y') = f x y + f x y') :
    M →+ N →+ P :=
  .mk' (fun x => .mk' (f x) (r x)) (fun x x' => DFunLike.ext _ _ (l x x'))

@[simp] theorem biHom_apply (f : M → N → P) (l r) (x y) : biHom f l r x y = f x y := rfl

end


namespace DG

/-- Closed pairing of complexes. -/
structure Pair (A B C : DG) extends A →+ B →+ C where
  map_deg ⦃i j : ℤ⦄ ⦃x : A⦄ ⦃y : B⦄ :
    A.Deg i x → B.Deg j y → C.Deg (i+j) (toAddMonoidHom x y)
  d_map (x y) : C.d (toAddMonoidHom x y) =
    toAddMonoidHom (A.d x) y + toAddMonoidHom (A.odd x) (B.d y)

variable {A B C D : DG} {i j : ℤ}

namespace Pair

instance : FunLike (A.Pair B C) A (B →+ C) where
  coe p := p.toAddMonoidHom
  coe_injective := by
    rintro ⟨p,_,_⟩ ⟨q,_,_⟩ h
    obtain rfl : p = q := DFunLike.coe_injective h
    rfl

instance : AddMonoidHomClass (A.Pair B C) A (B →+ C) where
  map_zero p := p.map_zero'
  map_add p := p.map_add'

@[ext] theorem ext {p q : A.Pair B C} (h : ∀ x y, p x y = q x y) : p = q :=
  DFunLike.ext _ _ fun x => DFunLike.ext _ _ (h x)

@[simp] theorem coe_mk (f : A →+ B →+ C) (h k) :
    ⇑(mk f h k) = ⇑f := rfl

/-- Less bundled constructor. -/
def mk' (f : A → B → C)
    (l : ∀ x x' y, f (x+x') y = f x y + f x' y)
    (r : ∀ x y y', f x (y+y') = f x y + f x y')
    (g : ∀ ⦃i j x y⦄, A.Deg i x → B.Deg j y → C.Deg (i+j) (f x y))
    (d : ∀ x y, C.d (f x y) = f (A.d x) y + f (A.odd x) (B.d y)) :
    A.Pair B C :=
  ⟨biHom f l r,g,d⟩

@[simp] theorem mk'_apply (f : A → B → C) (l r g d) (x y) :
    mk' f l r g d x y = f x y := rfl

variable (p : A.Pair B C) {x : A} {y : B}

@[simp] theorem coe_toAddMonoidHom : ⇑p.toAddMonoidHom = ⇑p := rfl
@[simp] theorem toFun_eq : p.toFun = ⇑p := rfl

theorem deg (hx : A.Deg i x) (hy : B.Deg j y) : C.Deg (i+j) (p x y) := p.map_deg hx hy

@[simp] theorem d_apply (x y) :
    C.d (p x y) = p (A.d x) y + p (A.odd x) (B.d y) := p.d_map x y

@[simp] theorem par_apply (k x y) :
    C.par k (p x y) = p (A.par k x) (B.par k y) := by
  induction x using DG.induction with
  | add x x' h h' => simp [h,h']
  | deg i x hx =>
    induction y using DG.induction with
    | add y y' h h' => simp [h,h']
    | deg j y hy =>
      rw [(p.deg hx hy).par, hx.par, hy.par, mul_add, tw_add_apply]
      rw [map_tw p, tw_hom_apply, map_tw]

@[simp] theorem odd_apply (x y) :
    C.odd (p x y) = p (A.odd x) (B.odd y) := p.par_apply 1 x y

theorem ofDeg_left (hx : A.Deg i x) : OfDeg B C i (p x) :=
  fun _ _ hy => (p.deg hx hy).cast (add_comm ..)

theorem ofDeg_right (hy : B.Deg j y) : OfDeg A C j (p.toAddMonoidHom.flip y) :=
  fun _ _ hx => p.deg hx hy

theorem part_left (hx : A.Deg i x) (k y) :
    C.part k (p x y) = p x (B.part (k-i) y) :=
  (p.ofDeg_left hx).part k y

theorem part_right (hy : B.Deg j y) (k x) :
    C.part k (p x y) = p (A.part (k-j) x) y :=
  (p.ofDeg_right hy).part k x

theorem cycle (hx : A.Cycle x) (hy : B.Cycle y) : C.Cycle (p x y) := by
  simp [Cycle,hx.eq,hy.eq]

theorem boundary_left (hx : A.Boundary x) (hy : B.Cycle y) :
    C.Boundary (p x y) := by
  rcases hx with ⟨x,rfl⟩
  exact ⟨p x y, by simp [hy.eq]⟩

theorem boundary_right (hx : A.Cycle x) (hy : B.Boundary y) :
    C.Boundary (p x y) := by
  rcases hy with ⟨y,rfl⟩
  exact ⟨p (A.odd x) y, by simp [hx.odd.eq]⟩

/-- Fixing a homogeneous cocycle on the left gives a chain map. -/
def left (x) (hx : A.Deg i x) (cx : A.Cycle x) : B.Hom C i :=
  ⟨p x,p.ofDeg_left hx,by simp [hx.odd,cx.eq]⟩

@[simp] theorem left_apply (x) (hx : A.Deg i x) (cx) (y) :
    p.left x hx cx y = p x y := rfl

section Flip

def flipAux : B →+ A →+ C :=
  liftSlice (fun j => biHom (fun y x => p (A.par j x) y)
    (by intros; simp) (by intros; simp))

theorem flipAux_eq (hy : B.Deg j y) (x) :
    p.flipAux y x = p (A.par j x) y := by rw [flipAux, hy.liftSlice]; rfl

/-- Flip with Koszul sign. -/
def flip : B.Pair A C where
  toAddMonoidHom := p.flipAux
  map_deg _ _ _ _ hy hx := by
    rw [flipAux_eq p hy]
    exact (p.deg (deg_par.mpr hx) hy).cast (add_comm ..)
  d_map y x := by
    induction y using DG.induction with
    | deg j y hy =>
      rw [p.flipAux_eq hy, p.flipAux_eq hy.d, p.flipAux_eq (deg_odd.mpr hy),
        d_apply, d_par, odd_par, par_add, par_one, hy.odd,
        map_tw p, tw_hom_apply, map_tw]
      rw [add_comm]
    | add y y' h h' =>
      simp [h,h']
      rw [add_add_add_comm]

theorem flip_left (hy : B.Deg j y) (x) :
    p.flip y x = p (A.par j x) y :=
  p.flipAux_eq hy x

theorem flip_deg (hy : B.Deg j y) (hx : A.Deg i x) :
    p.flip y x = tw (j*i) (p x y) := by
  rw [p.flip_left hy, hx.par, map_tw, tw_hom_apply]

theorem flip_right (hx : A.Deg i x) (y) :
    p.flip y x = p x (B.par i y) := by
  induction y using DG.induction with
  | deg j y hy => rw [p.flip_deg hy hx, mul_comm, hy.par, map_tw]
  | add y y' h h' => simp [h,h']

@[simp] theorem flip_flip : p.flip.flip = p := by
  ext x y
  induction x using DG.induction with
  | deg i x hx => rw [p.flip.flip_left hx, p.flip_right hx, par_par]
  | add x x' h h' => simp [h,h']

end Flip

/-- Fixing a homogeneous cocycle on the right gives a chain map,
incorporating a Koszul sign on the input on the left. -/
def right (y) (hy : B.Deg j y) (cy : B.Cycle y) : A.Hom C j :=
  p.flip.left y hy cy

@[simp] theorem right_apply (y) (hy : B.Deg j y) (cy) (x) :
    p.right y hy cy x = p (A.par j x) y :=
  p.flip_left hy x

section Composition

variable {A' B' C' : DG} {k : ℤ}

/-- Pre- and postcompose, adjusting degrees. -/
def compose (f : A'.Hom A i) (g : B'.Hom B j) (h : C.Hom C' k)
    (e : i+j+k = 0) :
    A'.Pair B' C' :=
  mk' (fun x y => h (p (f (A'.par j x)) (g y))) (by simp) (by simp)
    (fun _ _ _ _ hx hy => (h.deg (p.deg (f.deg (deg_par.mpr hx)) (g.deg hy))).cast (by omega))
    (by
      intro x y
      rw [h.d_apply, p.d_apply, f.d_apply, g.d_apply, d_par, f.odd_apply, odd_par]
      simp only [map_tw, tw_hom_apply, map_add, tw_add]
      rw [← tw_add_apply, ← tw_add_apply]
      have : k+i+j=0 := by omega
      rw [this, tw_zero_apply, ← tw_add_apply, ← tw_add_apply, (by omega : k+j+i=0), tw_zero_apply])

def comp (f : A'.Hom A) (g : B'.Hom B) : A'.Pair B' C :=
  p.compose f g C.id rfl

def post (h : C.Hom C') : A.Pair B C' :=
  p.compose A.id B.id h rfl

@[simp] theorem compose_apply (f : A'.Hom A i) (g : B'.Hom B j) (h : C.Hom C' k) (e) (x y) :
    p.compose f g h e x y = h (p (f (A'.par j x)) (g y)) := rfl

@[simp] theorem comp_apply (f : A'.Hom A) (g : B'.Hom B) (x y) :
    p.comp f g x y = p (f x) (g y) := rfl

@[simp] theorem post_apply (h : C.Hom C') (x y) :
    p.post h x y = h (p x y) := rfl

end Composition

variable {p}

section Add

instance : Zero (A.Pair B C) :=
  ⟨⟨0,fun _ _ _ _ _ _ => deg_zero ..,by simp⟩⟩

instance : Add (A.Pair B C) :=
  ⟨fun p q => ⟨p.toAddMonoidHom + q.toAddMonoidHom,
    fun _ _ _ _ hx hy => (p.deg hx hy).add (q.deg hx hy),
    fun _ _ => by simp; rw [add_add_add_comm]⟩⟩

instance : Neg (A.Pair B C) :=
  ⟨fun p => p.post (-C.id)⟩

instance : _root_.Sub (A.Pair B C) :=
  ⟨fun p q => ⟨p.toAddMonoidHom - q.toAddMonoidHom,
    fun _ _ _ _ hx hy => (p.deg hx hy).sub (q.deg hx hy),
    fun _ _ => by simp; rw [add_sub_add_comm]⟩⟩

instance : SMul ℕ (A.Pair B C) :=
  ⟨fun n p => p.post (n • C.id)⟩

variable {R : Type} [CommRing R]

instance [Module R C] [C.Linear R] : SMul R (A.Pair B C) :=
  ⟨fun r p => p.post (C.scale R r)⟩

instance : AddCommGroup (A.Pair B C) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance [Module R C] [C.Linear R] : Module R (A.Pair B C) :=
  Function.Injective.module R
    (AddMonoidHom.mk' (fun p x y => (p : A.Pair B C) x y) (fun _ _ => rfl))
    (fun _ _ h => ext fun x y => congrFun (congrFun h x) y)
    (fun _ _ => rfl)

@[simp] theorem zero_apply (x y) : (0 : A.Pair B C) x y = 0 := rfl
@[simp] theorem add_apply (p q : A.Pair B C) (x y) : (p+q) x y = p x y + q x y := rfl
@[simp] theorem neg_apply (p : A.Pair B C) (x y) : (-p) x y = -p x y := rfl
@[simp] theorem sub_apply (p q : A.Pair B C) (x y) : (p-q) x y = p x y - q x y := rfl
@[simp] theorem nsmul_apply (n : ℕ) (p : A.Pair B C) (x y) : (n • p) x y = n • p x y := rfl
@[simp] theorem smul_apply [Module R C] [C.Linear R] (r : R) (p : A.Pair B C) (x y) :
    (r • p) x y = r • p x y := rfl

def eval (x : A) (y : B) : A.Pair B C →+ C where
  toFun p := p x y
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem eval_apply (x y) (p : A.Pair B C) : eval x y p = p x y := rfl

@[simp] theorem sum_apply {I : Type*} (s : Finset I) (p : I → A.Pair B C) (x y) :
    (∑ i ∈ s, p i) x y = ∑ i ∈ s, p i x y :=
  map_sum (eval x y) ..

@[simp] theorem tw_apply (j) (p : A.Pair B C) (x y) : tw j p x y = tw j (p x y) :=
  map_tw (eval x y) ..

end Add

section Scalar

structure Bilinear (p : A.Pair B C) (R : Type) [CommRing R]
    [Module R A] [Module R B] [Module R C] : Prop where
  smul_left (r : R) (x : A) (y : B) : p (r • x) y = r • p x y
  smul_right (r : R) (x : A) (y : B) : p x (r • y) = r • p x y

def Balanced (p : A.Pair B C) (R : Type) [CommRing R]
    [Module R A] [Module R B] : Prop :=
  ∀ (r : R) x y, p (r • x) y = p x (r • y)

theorem bilinear_int (p : A.Pair B C) : p.Bilinear ℤ where
  smul_left _ _ y := map_zsmul (p.toAddMonoidHom.flip y) ..
  smul_right _ x _ := map_zsmul (p x) ..

variable {R : Type} [CommRing R] [Module R A] [Module R B] [Module R C]

namespace Bilinear

theorem balanced (hp : p.Bilinear R) : p.Balanced R := by
  intro r x y
  rw [hp.smul_left,hp.smul_right]

def map (hp : p.Bilinear R) : A →ₗ[R] B →ₗ[R] C where
  toFun x :=
    { p x with
      map_smul' := fun r => hp.smul_right r x }
  map_add' _ _ := LinearMap.ext fun y => by
    change p (_+_) _ = _; rw [map_add]; rfl
  map_smul' r x := LinearMap.ext fun y => hp.smul_left r x y

@[simp] theorem map_apply (hp : p.Bilinear R) (x y) : hp.map x y = p x y := rfl

theorem left (hp : p.Bilinear R) (x) (hx : A.Deg i x) (cx) :
    (p.left x hx cx).Linear R :=
  fun r y => hp.smul_right r x y

theorem right [A.Linear R] (hp : p.Bilinear R) (y) (hy : B.Deg j y) (cy) :
    (p.right y hy cy).Linear R := by
  intro r x
  simp [hp.smul_left]

theorem flip [A.Linear R] [B.Linear R] (hp : p.Bilinear R) :
    p.flip.Bilinear R where
  smul_left r y x := by
    induction y using DG.induction with
    | add y y' h h' => simp [smul_add, h, h']
    | deg j y hy =>
      rw [p.flip_left (hy.smul r), p.flip_left hy, hp.smul_right]
  smul_right r y x := by
    induction x using DG.induction with
    | add x x' h h' => simp [smul_add, h, h']
    | deg i x hx =>
      rw [p.flip_right (hx.smul r), p.flip_right hx, hp.smul_left]

variable {A' B' C' : DG} [Module R A'] [Module R B'] [Module R C']

theorem comp (hp : p.Bilinear R) {f : A'.Hom A} {g : B'.Hom B}
    (hf : f.Linear R) (hg : g.Linear R) : (p.comp f g).Bilinear R where
  smul_left _ _ _ := by simp [hf.map_smul, hp.smul_left]
  smul_right _ _ _ := by simp [hg.map_smul, hp.smul_right]

theorem post (hp : p.Bilinear R) {h : C.Hom C'} (hh : h.Linear R) :
    (p.post h).Bilinear R where
  smul_left _ _ _ := by simp [hp.smul_left, hh.map_smul]
  smul_right _ _ _ := by simp [hp.smul_right, hh.map_smul]

theorem compose [A'.Linear R] (hp : p.Bilinear R)
    {k} {f : A'.Hom A i} {g : B'.Hom B j} {h : C.Hom C' k}
    (hf : f.Linear R) (hg : g.Linear R) (hh : h.Linear R) (e) :
    (p.compose f g h e).Bilinear R where
  smul_left _ _ _ := by simp [hf.map_smul, hp.smul_left, hh.map_smul]
  smul_right _ _ _ := by simp [hg.map_smul, hp.smul_right, hh.map_smul]

theorem zero : (0 : A.Pair B C).Bilinear R := ⟨by simp, by simp⟩

theorem add {q : A.Pair B C} (hp : p.Bilinear R) (hq : q.Bilinear R) :
    (p+q).Bilinear R where
  smul_left _ _ _ := by simp [hp.smul_left, hq.smul_left, smul_add]
  smul_right _ _ _ := by simp [hp.smul_right, hq.smul_right, smul_add]

theorem smul [C.Linear R] (hp : p.Bilinear R) (s : R) :
    (s • p).Bilinear R :=
  hp.post (C.scale_linear R s)

end Bilinear
end Scalar

section Lift

variable (p : A.Pair B C) (f : D.Hom C) (inj : Function.Injective f)
  (h : ∀ x y, ∃ z, f z = p x y)

include inj in
theorem exists_lift (h : ∀ x y, ∃ z, f z = p x y) :
    ∃ q : A.Pair B D, ∀ x y, f (q x y) = p x y := by
  choose q hq using h
  refine ⟨mk' q ?_ ?_ ?_ ?_,hq⟩
  · intros; apply inj; simp [hq]
  · intros; apply inj; simp [hq]
  · intro i j x y hx hy
    apply f.deg_of₀ inj
    rw [hq]
    exact p.deg hx hy
  · intro x y
    apply inj
    rw [← f.d_apply₀]
    simp [hq]

def lift : A.Pair B D :=
  (p.exists_lift f inj h).choose

@[simp] theorem apply_lift (x y) :
    f (p.lift f inj h x y) = p x y :=
  (p.exists_lift f inj h).choose_spec x y

end Lift

section Desc

variable {A' B' : DG}
variable (p : A.Pair B C) (f : A.Hom A') (g : B.Hom B')
  (hf : Function.Surjective f) (hg : Function.Surjective g)
  (l : ∀ x y, f x = 0 → p x y = 0)
  (r : ∀ x y, g y = 0 → p x y = 0)

include hf hg l r in
theorem exists_desc : ∃ q : A'.Pair B' C, ∀ x y, q (f x) (g y) = p x y := by
  let q x y := p (hf x).choose (hg y).choose
  have h (x y) : q (f x) (g y) = p x y := by
    refine Eq.trans (b := p x (hg (g y)).choose) ?_ ?_
    · dsimp [q]
      rw [← sub_eq_zero, ← AddMonoidHom.sub_apply, ← map_sub]
      exact l _ _ (by rw [map_sub,(hf _).choose_spec,sub_self])
    · rw [← sub_eq_zero, ← map_sub]
      exact r _ _ (by rw [map_sub,(hg _).choose_spec,sub_self])
  refine ⟨mk' q ?_ ?_ ?_ ?_,h⟩
  · intro x x' y
    obtain ⟨x,rfl⟩ := hf x
    obtain ⟨x',rfl⟩ := hf x'
    obtain ⟨y,rfl⟩ := hg y
    rw [← map_add,h,h,h,map_add]; rfl
  · intro x y y'
    obtain ⟨x,rfl⟩ := hf x
    obtain ⟨y,rfl⟩ := hg y
    obtain ⟨y',rfl⟩ := hg y'
    rw [← map_add,h,h,h,map_add]
  · intro i j x y hx hy
    obtain ⟨x,dx,rfl⟩ := f.lift_deg₀ hx (hf x)
    obtain ⟨y,dy,rfl⟩ := g.lift_deg₀ hy (hg y)
    rw [h]
    exact p.deg dx dy
  · intro x y
    obtain ⟨x,rfl⟩ := hf x
    obtain ⟨y,rfl⟩ := hg y
    rw [h,f.d_apply₀,f.odd_apply₀,g.d_apply₀,h,h,d_apply]

def desc : A'.Pair B' C :=
  (p.exists_desc f g hf hg l r).choose

@[simp] theorem desc_apply (x y) :
    p.desc f g hf hg l r (f x) (g y) = p x y :=
  (p.exists_desc f g hf hg l r).choose_spec x y

end Desc

end Pair
end DG
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
