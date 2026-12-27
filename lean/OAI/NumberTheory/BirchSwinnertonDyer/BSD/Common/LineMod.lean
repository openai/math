module
public import Mathlib.RingTheory.PicardGroup

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

/-! Algebraic lines over commutative rings as bundled invertible modules,
with the convention that a frame is a generator, not a trivialization. -/

structure LineMod (R : Type) [CommRing R] where
  carrier : Type
  [add : AddCommGroup carrier]
  [mod : Module R carrier]
  inv : Module.Invertible R carrier

attribute [instance] LineMod.add LineMod.mod LineMod.inv

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

instance : CoeSort (LineMod R) Type := ⟨LineMod.carrier⟩

namespace LineMod

abbrev of (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M]
    [Module.Invertible R M] : LineMod R := ⟨M, inferInstance⟩

open scoped TensorProduct

instance : One (LineMod R) := ⟨of R R⟩
instance : Mul (LineMod R) := ⟨fun M N => of R (M ⊗[R] N)⟩
instance : Inv (LineMod R) := ⟨fun M => of R (Module.Dual R M)⟩

variable {M M' M'' : LineMod R} {N N' : LineMod S} {O : LineMod T} {i : R →+* S}

/-- A frame, thought of as sending one to this vector. -/
@[ext] structure Frame (M : LineMod R) where
  val : M
  spans : ∀ x : M, ∃ r : R, r • val = x


namespace Frame

def ofEquiv (e : R ≃ₗ[R] M) : Frame M :=
  ⟨e 1, fun x => ⟨e.symm x, by simpa using (e.map_smul (e.symm x) 1).symm⟩⟩

instance [IsLocalRing R] : Nonempty (Frame M) :=
  let ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.mp (inferInstance : Module.Free R M)
  ⟨ofEquiv e.symm⟩

def o : Frame (1 : LineMod R) := ofEquiv (LinearEquiv.refl R R)

def coord (e : Frame M) : M ≃ₗ[R] R :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R M e.val)
    (Module.Invertible.bijective_of_surjective e.spans)).symm

@[simp] theorem coord_symm_apply (e : Frame M) (r : R) :
    e.coord.symm r = r • e.val := rfl

@[simp] theorem coord_val (e : Frame M) : e.coord e.val = 1 := by
  apply e.coord.symm.injective; simp

@[simp] theorem coord_smul_val (e : Frame M) (x : M) :
    e.coord x • e.val = x := e.coord.symm_apply_apply x

theorem eq_coord_iff (e : Frame M) (r : R) (x : M) :
    r = e.coord x ↔ r • e.val = x := (e.coord.symm.injective.eq_iff.symm).trans (by simp)

instance : SMul Rˣ (Frame M) :=
  ⟨fun r e => ⟨(r:R) • e.val, fun x =>
    let ⟨s,h⟩ := e.spans x; ⟨s * ↑(r⁻¹), by simpa [smul_smul] using h⟩⟩⟩


@[simp] theorem val_smul (r : Rˣ) (e : Frame M) : (r • e).val = (r:R) • e.val := rfl

instance : MulAction Rˣ (Frame M) where
  one_smul e := by ext; simp
  mul_smul r s e := by ext; simp [mul_smul]

theorem smul_injective (e : Frame M) : Function.Injective (fun r : Rˣ => r • e) :=
  fun _ _ h => Units.ext (by simpa using congrArg (fun x => e.coord (Frame.val x)) h)

/-- `u.ratio v • v = u`. -/
def ratio (u v : Frame M) : Rˣ :=
  let h (u v : Frame M) : v.coord u.val * u.coord v.val = 1 := by
    simpa only [map_smul,coord_val,smul_eq_mul] using congrArg (fun x => u.coord x) (v.coord_smul_val u.val)
  ⟨v.coord u.val, u.coord v.val, h u v, h v u⟩

@[simp] theorem ratio_smul (u v : Frame M) : u.ratio v • v = u :=
  Frame.ext (v.coord_smul_val u.val)

theorem eq_ratio_iff (u v : Frame M) (r : Rˣ) : r = u.ratio v ↔ r • v = u := by
  constructor
  · rintro rfl; simp
  · intro h; apply v.smul_injective; simp [h]

theorem coord_smul (r : Rˣ) (e : Frame M) (x : M) :
    (r • e).coord x = ↑(r⁻¹) * e.coord x := by
  symm
  rw [eq_coord_iff, mul_comm]; simp [smul_smul]

end Frame


/-- A transport of lines along a ring homomorphism. Spanning suffices to
guarantee an isomorphism after base change: a surjection of invertible
modules is bijective. -/
@[ext] structure Trans (i : R →+* S) (M : LineMod R) (N : LineMod S) where
  linear : M →ₛₗ[i] N
  spans : Submodule.span S (Set.range linear) = ⊤

namespace Trans

instance : FunLike (Trans i M N) M N where
  coe f := f.linear
  coe_injective _ _ h := Trans.ext (DFunLike.coe_injective h)

instance : SemilinearMapClass (Trans i M N) i M N where
  map_add f := f.linear.map_add
  map_smulₛₗ f := f.linear.map_smul'

theorem ind (f : Trans i M N) {P : N → Prop} (x : N)
    (map : ∀ x, P (f x)) (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (s : S) x, P x → P (s • x)) : P x :=
  Submodule.span_induction (p := fun x _ => P x)
    (by rintro _ ⟨y,rfl⟩; exact map y) zero
    (fun x y _ _ => add x y) (fun s x _ => smul s x)
    (show x ∈ Submodule.span S (Set.range f.linear) by rw [f.spans]; trivial)


@[simp] theorem map_smul (f : Trans i M N) (r : R) (x : M) :
    f (r • x) = i r • f x := f.linear.map_smul' _ _

def frame (f : Trans i M N) (e : Frame M) : Frame N :=
  ⟨f e.val, fun x => by
    rw [← Submodule.mem_span_singleton]
    refine f.ind x (fun y => ?_) (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
      (fun s _ => Submodule.smul_mem _ s)
    rw [Submodule.mem_span_singleton]
    exact ⟨_, by rw [← f.map_smul (e.coord y) e.val, e.coord_smul_val]⟩⟩

@[simp] theorem frame_smul (f : Trans i M N) (r : Rˣ) (e : Frame M) :
    f.frame (r • e) = Units.map i.toMonoidHom r • f.frame e := Frame.ext (f.map_smul ..)

theorem coord (f : Trans i M N) (e : Frame M) (x : M) :
    i (e.coord x) = (f.frame e).coord (f x) := by
  rw [Frame.eq_coord_iff]
  change _ • f e.val = _
  rw [← f.map_smul, Frame.coord_smul_val]

def ofEquiv (f : M ≃ₗ[R] M') : Trans (.id R) M M' where
  linear := f
  spans := by
    change Submodule.span _ (Set.range f) = _
    rw [Set.range_eq_univ.mpr f.surjective, Submodule.span_univ]

end Trans
end LineMod

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
