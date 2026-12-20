module
public import OAI.NumberTheory.BSD.AG.VB.More

/-!
# Twist operations on vector bundles

Given `h : L.Section s`, multiplication on any bundle is
`h.act E : E ⟶ᵥ E.twist L`. Alternatively `h.shift` for a difference
of twists.

Also isos for changing twists with identity fiber maps. E.g.
`VB.isoLineTwist L M`, and `VB.isoLineTwist' h` for `h : L+M=N` to set
a custom target.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.AG

variable {X Y : Space}
variable {E F G : VB X} {L M N : Line X} {s t : Val X}

namespace VB

namespace Hom

theorem twist_fiber (f : E ⟶ᵥ F) (L : Line X) (p) :
    (f.twist L).fiber p = f.fiber p := rfl

theorem twist_mat (f : E ⟶ᵥ F) (L : Line X) : (f.twist L).mat = f.mat := rfl

@[simp] theorem id_twist (E : VB X) (L : Line X) : E.id.twist L = (E.twist L).id := rfl

theorem comp_twist (g : F ⟶ᵥ G) (f : E ⟶ᵥ F) (L : Line X) :
    (g.comp f).twist L = (g.twist L).comp (f.twist L) := rfl

def untwist (f : E.twist L ⟶ᵥ F.twist L) : E ⟶ᵥ F :=
  ⟨f.fiber, (isMat_twist L _).mp f.regular⟩

@[simp] theorem untwist_twist (f : E ⟶ᵥ F) (L : Line X) : (f.twist L).untwist = f := rfl
@[simp] theorem twist_untwist (f : E.twist L ⟶ᵥ F.twist L) : f.untwist.twist L = f := rfl

end Hom

def Iso.twist (e : E ≃ᵥ F) (L : Line X) : E.twist L ≃ᵥ F.twist L where
  hom := e.hom.twist L
  inv := e.inv.twist L
  inv_hom := by rw [← Hom.comp_twist, e.inv_hom, Hom.id_twist]
  hom_inv := by rw [← Hom.comp_twist, e.hom_inv, Hom.id_twist]

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {a b : Point X → (Matrix ι ι (Val X))ˣ}

lemma eq_of_frame_eq {ca cb} (h : ∀ p, a p = b p) : mk ι a ca = mk ι b cb := by
  cases funext h
  rfl

/-- Equal frames for a fixed fiber index type give isomorphism with defeq identity fibers. -/
def isoOfFrameEq {ca cb} (h : ∀ p, a p = b p) : mk ι a ca ≃ᵥ mk ι b cb where
  hom := ⟨fun _ => .id, by cases funext h; exact (mk ι a ca).id.regular⟩
  inv := ⟨fun _ => .id, by cases funext h; exact (mk ι a ca).id.regular⟩
  inv_hom := rfl
  hom_inv := rfl

end

section

theorem twist_zero_frame (E : VB X) (p) :
    (E.twist 0).frame p = E.frame p :=
  Units.ext (one_smul _ _)

theorem twist_zero (E : VB X) : E.twist 0 = E :=
  eq_of_frame_eq (twist_zero_frame E)

def isoTwistZero (E : VB X) : E.twist 0 ≃ᵥ E :=
  isoOfFrameEq (twist_zero_frame E)

theorem isoTwistZero_hom_fiber (E : VB X) (p) :
    (isoTwistZero E).hom.fiber p = LinearMap.id := rfl

theorem isoTwistZero_inv_fiber (E : VB X) (p) :
    (isoTwistZero E).inv.fiber p = LinearMap.id := rfl

theorem twist_twist_frame (E : VB X) (h : L + M = N) (p) :
    ((E.twist L).twist M).frame p = (E.twist N).frame p := by
  subst N
  apply Units.ext
  change (M.frame p).val • (L.frame p).val • (E.frame p).val =
    ((L.frame p).val * (M.frame p).val) • _
  rw [smul_smul, mul_comm]

theorem twist_twist (E : VB X) (L M : Line X) :
    (E.twist L).twist M = E.twist (L + M) :=
  eq_of_frame_eq (twist_twist_frame E rfl)

def isoTwistTwist' (E : VB X) (h : L + M = N) :
    (E.twist L).twist M ≃ᵥ E.twist N :=
  isoOfFrameEq (twist_twist_frame E h)

def isoTwistTwist (E : VB X) (L M : Line X) :
    (E.twist L).twist M ≃ᵥ E.twist (L + M) :=
  isoTwistTwist' E rfl

theorem isoTwistTwist'_hom_fiber (E : VB X) (h : L + M = N) (p) :
    (isoTwistTwist' E h).hom.fiber p = LinearMap.id := rfl

theorem isoTwistTwist'_inv_fiber (E : VB X) (h : L + M = N) (p) :
    (isoTwistTwist' E h).inv.fiber p = LinearMap.id := rfl

theorem isoTwistTwist_hom_fiber (E : VB X) (L M : Line X) (p) :
    (isoTwistTwist E L M).hom.fiber p = LinearMap.id := rfl

theorem isoTwistTwist_inv_fiber (E : VB X) (L M : Line X) (p) :
    (isoTwistTwist E L M).inv.fiber p = LinearMap.id := rfl

theorem line_twist_frame (h : L + M = N) (p) :
    (L.vb.twist M).frame p = N.vb.frame p := by
  subst N
  apply Units.ext
  exact Matrix.ext fun _ _ => mul_comm (M.frame p).val (L.frame p).val

theorem line_twist (L M : Line X) : L.vb.twist M = (L + M).vb :=
  eq_of_frame_eq (line_twist_frame rfl)

def isoLineTwist' (h : L + M = N) : L.vb.twist M ≃ᵥ N.vb :=
  isoOfFrameEq (line_twist_frame h)

def isoLineTwist (L M : Line X) : L.vb.twist M ≃ᵥ (L + M).vb :=
  isoLineTwist' rfl

theorem isoLineTwist'_hom_fiber (h : L + M = N) (p) :
    (isoLineTwist' h).hom.fiber p = LinearMap.id := rfl

theorem isoLineTwist'_inv_fiber (h : L + M = N) (p) :
    (isoLineTwist' h).inv.fiber p = LinearMap.id := rfl

theorem isoLineTwist_hom_fiber (L M : Line X) (p) :
    (isoLineTwist L M).hom.fiber p = LinearMap.id := rfl

theorem isoLineTwist_inv_fiber (L M : Line X) (p) :
    (isoLineTwist L M).inv.fiber p = LinearMap.id := rfl

end
end VB

namespace Line.Section

private theorem matrix_act (E : VB X) (L : Line X) (s : Val X) :
    VB.matrix (E := E) (F := E.twist L) (fun p => s p.x • LinearMap.id) =
      s • (1 : Matrix E.ι E.ι (Val X)) := by
  rw [VB.Hom.matrix_smul]
  congr 1
  apply VB.mat_ext
  intro p
  rw [VB.matrix_eval]
  change LinearMap.toMatrix' (LinearMap.id : E.Fiber p →ₗ[p.R] E.Fiber p) =
    (1 : Matrix E.ι E.ι (Val X)).map _
  simp

/-- Multiplication by section. -/
def act (h : L.Section s) (E : VB X) : E ⟶ᵥ E.twist L where
  fiber p := s p.x • LinearMap.id
  regular := by
    rw [matrix_act]
    intro p
    change MatReg p ((((L.frame p)⁻¹).val • ((E.frame p)⁻¹).val) *
      (s • (1 : Matrix E.ι E.ι (Val X))) * (E.frame p).val)
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_one, Units.inv_mul, smul_smul]
    exact MatReg.one.smul (h p)

theorem act_fiber (h : L.Section s) (E : VB X) (p) :
    (h.act E).fiber p = s p.x • LinearMap.id := rfl

theorem act_apply (h : L.Section s) (E : VB X) (p) (x) :
    (h.act E).fiber p x = s p.x • x := rfl

theorem act_mat (h : L.Section s) (E : VB X) :
    (h.act E).mat = s • (1 : Matrix E.ι E.ι (Val X)) :=
  matrix_act ..

theorem act_naturality (h : L.Section s) (f : E ⟶ᵥ F) :
    (f.twist L).comp (h.act E) = (h.act F).comp f := by
  apply VB.Hom.ext
  intro p
  apply LinearMap.ext
  intro x
  exact map_smul (f.fiber p) _ _

theorem act_pull (h : L.Section s) (f : Hom Y X) (E : VB X) :
    (h.act E).pull f = (h.pull f).act (E.pull f) := rfl

theorem one_act (E : VB X) : one.act E = E.isoTwistZero.inv := by
  apply VB.Hom.ext
  intro p
  rw [act_fiber, Val.one_apply, one_smul, VB.isoTwistZero_inv_fiber]

theorem add_act (h : L.Section s) (h' : L.Section t) (E : VB X) :
    (h.add h').act E = h.act E + h'.act E := by
  apply VB.Hom.ext
  intro p
  rw [VB.Hom.add_fiber, act_fiber, act_fiber, act_fiber, Val.add_apply, add_smul]

theorem mul_act (h : L.Section s) (h' : M.Section t) (E : VB X) :
    (h.mul h').act E =
      (E.isoTwistTwist L M).hom.comp ((h'.act _).comp (h.act E)) := by
  apply VB.Hom.ext
  intro p
  apply LinearMap.ext
  intro x
  change (s p.x * t p.x) • x = t p.x • (s p.x • x)
  rw [mul_comm, mul_smul]

theorem osmul_act (h : L.Section s) (a : O X) (E : VB X) :
    (h.osmul a).act E = a • h.act E := by
  apply VB.Hom.ext
  intro p
  rw [act_fiber, VB.Hom.osmul_fiber, act_fiber, smul_smul]
  rfl

theorem smul_act {A : Type} [CommRing A] [Over A X] (h : L.Section s) (a : A) (E : VB X) :
    (h.smul a).act E = a • h.act E :=
  h.osmul_act (algebraMap A (O X) a) E

/-- Multiplication by section between two twists. -/
def shift (h : (M - L).Section s) (E : VB X) : E.twist L ⟶ᵥ E.twist M :=
  (E.isoTwistTwist' (add_sub_cancel L M)).hom.comp (h.act _)

theorem shift_fiber (h : (M - L).Section s) (E : VB X) (p) :
    (h.shift E).fiber p = s p.x • LinearMap.id := rfl

theorem shift_apply (h : (M - L).Section s) (E : VB X) (p) (x) :
    (h.shift E).fiber p x = s p.x • x := rfl

theorem shift_naturality (h : (M - L).Section s) (f : E ⟶ᵥ F) :
    (f.twist M).comp (h.shift E) = (h.shift F).comp (f.twist L) := by
  apply VB.Hom.ext
  intro p
  apply LinearMap.ext
  intro x
  exact map_smul (f.fiber p) _ _

theorem shift_comp_act (h : (M - L).Section s) (h' : L.Section t)
    (hst : M.Section (s*t)) (E : VB X) :
    (h.shift E).comp (h'.act E) = hst.act E := by
  apply VB.Hom.ext
  intro p
  apply LinearMap.ext
  intro x
  exact (mul_smul (s p.x) (t p.x) x).symm

theorem shift_comp_shift (h : (N - M).Section s) (h' : (M - L).Section t)
    (hst : (N - L).Section (s*t)) (E : VB X) :
    (h.shift E).comp (h'.shift E) = hst.shift E := by
  apply VB.Hom.ext
  intro p
  apply LinearMap.ext
  intro x
  exact (mul_smul (s p.x) (t p.x) x).symm

end Line.Section

namespace Line.Iso

def twist (e : L.Iso M) (E : VB X) : E.twist L ≃ᵥ E.twist M where
  hom := e.isSection.shift E
  inv := e.symm.isSection.shift E
  inv_hom := by
    apply VB.Hom.ext
    intro p
    apply LinearMap.ext
    intro x
    have h : e.symm.val p.x * e.val p.x = 1 := congrArg (Val.eval p.x) e.val_symm_mul
    change e.symm.val p.x • e.val p.x • x = x
    rw [smul_smul, h, one_smul]
  hom_inv := by
    apply VB.Hom.ext
    intro p
    apply LinearMap.ext
    intro x
    have h : e.val p.x * e.symm.val p.x = 1 := congrArg (Val.eval p.x) e.val_mul_symm
    change e.val p.x • e.symm.val p.x • x = x
    rw [smul_smul, h, one_smul]

theorem twist_hom (e : L.Iso M) (E : VB X) :
    (e.twist E).hom = e.isSection.shift E := rfl

theorem twist_inv (e : L.Iso M) (E : VB X) :
    (e.twist E).inv = e.symm.isSection.shift E := rfl

end Line.Iso

namespace VB.Hom

def twistEquiv (E F : VB X) (L : Line X) : (E ⟶ᵥ F) ≃ₗ[O X] (E.twist L ⟶ᵥ F.twist L) where
  toFun f := f.twist L
  invFun := untwist
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem add_twist (f g : E ⟶ᵥ F) (L : Line X) :
    (f + g).twist L = f.twist L + g.twist L := rfl

theorem osmul_twist (a : O X) (f : E ⟶ᵥ F) (L : Line X) :
    (a • f).twist L = a • f.twist L := rfl

theorem smul_twist {A : Type} [CommRing A] [Over A X] (a : A)
    (f : E ⟶ᵥ F) (L : Line X) : (a • f).twist L = a • f.twist L := rfl

theorem twist_pull (f : E ⟶ᵥ F) (L : Line X) (g : AG.Hom Y X) :
    (f.twist L).pull g = (f.pull g).twist (L.pull g) := rfl

end VB.Hom

namespace VB

/-! ## Twisting direct sums -/

theorem prod_twist_frame (E F : VB X) (L : Line X) (p) :
    ((E.prod F).twist L).frame p = ((E.twist L).prod (F.twist L)).frame p := by
  change twistFrame (prodFrameAt E F p) _ = prodFrameAt (E.twist L) (F.twist L) p
  rw [prodFrameAt_eq, prodFrameAt_eq]
  apply Units.ext
  change (L.frame p).val • Matrix.fromBlocks (E.frame p).val 0 0 (F.frame p).val = _
  rw [Matrix.fromBlocks_smul, smul_zero, smul_zero]
  rfl

theorem prod_twist (E F : VB X) (L : Line X) :
    (E.prod F).twist L = (E.twist L).prod (F.twist L) :=
  eq_of_frame_eq (prod_twist_frame E F L)

def isoProdTwist (E F : VB X) (L : Line X) :
    (E.prod F).twist L ≃ᵥ (E.twist L).prod (F.twist L) :=
  isoOfFrameEq (prod_twist_frame E F L)

theorem isoProdTwist_hom_fiber (E F : VB X) (L : Line X) (p) :
    (isoProdTwist E F L).hom.fiber p = LinearMap.id := rfl

theorem isoProdTwist_inv_fiber (E F : VB X) (L : Line X) (p) :
    (isoProdTwist E F L).inv.fiber p = LinearMap.id := rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem pi_twist_frame (B : ι → VB X) (L : Line X) (p) :
    ((pi B).twist L).frame p = (pi (fun i => (B i).twist L)).frame p := by
  change twistFrame (piFrameAt B p) _ = piFrameAt (fun i => (B i).twist L) p
  rw [piFrameAt_eq, piFrameAt_eq]
  apply Units.ext
  exact (Matrix.blockDiagonal'_smul (L.frame p).val (fun i => ((B i).frame p).val)).symm

theorem pi_twist (B : ι → VB X) (L : Line X) :
    (pi B).twist L = pi (fun i => (B i).twist L) :=
  eq_of_frame_eq (pi_twist_frame B L)

def isoPiTwist (B : ι → VB X) (L : Line X) :
    (pi B).twist L ≃ᵥ pi (fun i => (B i).twist L) :=
  isoOfFrameEq (pi_twist_frame B L)

theorem isoPiTwist_hom_fiber (B : ι → VB X) (L : Line X) (p) :
    (isoPiTwist B L).hom.fiber p = LinearMap.id := rfl

theorem isoPiTwist_inv_fiber (B : ι → VB X) (L : Line X) (p) :
    (isoPiTwist B L).inv.fiber p = LinearMap.id := rfl

end VB

end OAI.NumberTheory.BSD.AG
