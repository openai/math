module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCellularCohomology.Lattice
public import OAI.NumberTheory.Transcendence.Deep.ATower.Pi
import OAI.NumberTheory.Transcendence.Shared.SpecCycle

/-!
# Rational traces of towers

Additivity in finite product and in a four-term exact sequence. We use
this for
* the two cellular towers (both lattices) linked to compact cohomology;
* comparison with boundary terms (lattices) and cohomology of the
  smooth projective completion.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle

open Function OAI.NumberTheory.Transcendence Deep

universe u v

/-- Tower with an operator. -/
structure TowerAct (ℓ : ℕ) [Fact ℓ.Prime] where
  T : ATower.{u} ℓ
  op : T.Hom T

namespace TowerAct

variable {ℓ : ℕ} [Fact ℓ.Prime]
variable {A B C D : TowerAct ℓ}

def tr (A : TowerAct ℓ) := LinearMap.trace ℚ_[ℓ] _ A.op.rat

structure Fine (A : TowerAct ℓ) : Prop where
  finite : ∀ n, Finite (A.T n)
  lim : Module.Finite ℤ_[ℓ] A.T.Lim

lemma Fine.rat (h : A.Fine) : Module.Finite ℚ_[ℓ] A.T.Rat := by
  have := h.lim
  infer_instance

lemma fine_of_lattice (h : A.T.IsLattice) : A.Fine :=
  ⟨fun n => by obtain ⟨_, _, _⟩ := h.zfree n; exact Module.finite_of_finite (ZMod (ℓ^n)), h.finite⟩

private lemma square (f : A.T.Hom B.T)
    (sq : ∀ n x, f.f n (A.op.f n x) = B.op.f n (f.f n x)) :
    f.rat ∘ₗ A.op.rat = B.op.rat ∘ₗ f.rat := by
  rw [← ATower.Hom.comp_rat, ← ATower.Hom.comp_rat]
  exact congrArg _ (ATower.Hom.ext sq)

lemma tr_of_bijective (f : A.T.Hom B.T)
    (bij : ∀ n, Bijective (f.f n))
    (sq : ∀ n x, f.f n (A.op.f n x) = B.op.f n (f.f n x)) :
    A.tr = B.tr := by
  rw [tr, ← LinearMap.trace_conj' _ (f.ratEquiv bij), tr]
  refine congrArg _ (LinearMap.ext fun x => ?_)
  obtain ⟨x, rfl⟩ := (f.ratEquiv bij).surjective x
  rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact DFunLike.congr_fun (square f sq) x

open LinearMap in
private lemma trace_four {K X Y Z W : Type*} [Field K]
    [AddCommGroup X] [Module K X] [Module.Finite K X]
    [AddCommGroup Y] [Module K Y] [Module.Finite K Y]
    [AddCommGroup Z] [Module K Z] [Module.Finite K Z]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    {x : Module.End K X} {y : Module.End K Y} {z : Module.End K Z} {w : Module.End K W}
    {f : X →ₗ[K] Y} {g : Y →ₗ[K] Z} {h : Z →ₗ[K] W}
    (inj : Injective f) (ef : Exact f g) (eg : Exact g h) (surj : Surjective h)
    (sf : f ∘ₗ x = y ∘ₗ f) (sg : g ∘ₗ y = z ∘ₗ g) (sh : h ∘ₗ z = w ∘ₗ h) :
    trace K _ x - trace K _ y + trace K _ z = trace K _ w := by
  let i := (LinearMap.range g).subtype
  let z' : Module.End K (LinearMap.range g) :=
    z.restrict (by rintro _ ⟨a,rfl⟩; exact ⟨y a, DFunLike.congr_fun sg a⟩)
  have ef' : Exact f g.rangeRestrict :=
    fun a => Subtype.ext_iff.trans (ef a)
  have eg' : Exact i h :=
    fun a => (eg a).trans ⟨fun ha => ⟨⟨a,ha⟩, rfl⟩, by rintro ⟨a,rfl⟩; exact a.property⟩
  rw [SpecCycle.trace_exact inj g.surjective_rangeRestrict ef' sf (h := z')
        (LinearMap.ext fun a => Subtype.ext (DFunLike.congr_fun sg a)),
      SpecCycle.trace_exact (Submodule.subtype_injective _) surj eg' (f := z') rfl sh]
  abel

lemma four (hb : B.Fine) (hc : C.Fine)
    (f : A.T.Hom B.T) (g : B.T.Hom C.T) (h : C.T.Hom D.T)
    (ex : ∀ n, Injective (f.f n) ∧ Exact (f.f n) (g.f n) ∧
      Exact (g.f n) (h.f n) ∧ Surjective (h.f n))
    (sf : ∀ n x, f.f n (A.op.f n x) = B.op.f n (f.f n x))
    (sg : ∀ n x, g.f n (B.op.f n x) = C.op.f n (g.f n x))
    (sh : ∀ n x, h.f n (C.op.f n x) = D.op.f n (h.f n x)) :
    A.Fine ∧ D.Fine ∧ A.tr - B.tr + C.tr = D.tr := by
  have := hb.finite
  have := hc.finite
  have := hb.lim
  have := hc.lim
  have inj n := (ex n).1
  have surj n := (ex n).2.2.2
  have ha : A.Fine :=
    ⟨fun n => Finite.of_injective _ (inj n), Module.Finite.of_injective _ (f.lim_injective inj)⟩
  have hd : D.Fine :=
    ⟨fun n => Finite.of_surjective _ (surj n), Module.Finite.of_surjective _ (h.lim_surjective surj)⟩
  have := ha.finite
  have := ha.lim
  have := hd.lim
  exact ⟨ha, hd, trace_four (f.rat_injective inj)
    (f.rat_exact g (fun n => (ex n).2.1)) (g.rat_exact h (fun n => (ex n).2.2.1))
    (h.rat_surjective surj) (square f sf) (square g sg) (square h sh)⟩

variable {ι : Type u} (X : ι → TowerAct.{v} ℓ)

abbrev pi : TowerAct.{max u v} ℓ where
  T := ATower.pi fun i : ι => (X i).T
  op := .pi (A := fun i => (X i).T) fun i => (X i).op.comp (ATower.eval (fun i => (X i).T) i)

lemma fine_pi [Finite ι] (h : ∀ i, (X i).Fine) : (pi X).Fine := by
  have hf (i) := (h i).finite
  have hf (i) := (h i).lim
  exact ⟨fun _ => inferInstance, Module.Finite.equiv (ATower.piLim _).symm⟩

private def single [DecidableEq ι] (i : ι) : (X i).T.Hom (pi X).T where
  f n := AddMonoidHom.single (fun i => (X i).T n) i
  comm {_ n} le x := by
    funext j
    simp only [pi, AddMonoidHom.single_apply]
    obtain rfl|h := eq_or_ne j i <;> simp [*]

lemma tr_pi [Fintype ι] (h : ∀ i, (X i).Fine) : (pi X).tr = ∑ i, (X i).tr := by
  classical
  have := (fine_pi X h).rat
  let g (i) : (pi X).T.Hom (X i).T := ((X i).op.comp (ATower.eval _ i))
  have e : (pi X).op = ∑ i, (single X i).comp (g i) := by
    refine ATower.Hom.ext fun n x => ?_
    let e : (pi X).T.Hom (pi X).T →+ (pi X).T n :=
      ⟨⟨fun f => f.f n x, rfl⟩, fun _ _ => rfl⟩
    change _ = e _
    rw [map_sum]
    exact (Finset.univ_sum_single ((pi X).op.f n x)).symm
  rw [tr, e, ← ATower.Hom.ratLinear_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := (h i).rat
  have s : (g i).comp (single X i) = (X i).op :=
    ATower.Hom.ext fun n x => congrArg ((X i).op.f n)
      (Pi.single_eq_same (M := fun i => (X i).T n) i x)
  rw [ATower.Hom.ratLinear_apply, ATower.Hom.comp_rat, LinearMap.trace_comp_comm',
    ← ATower.Hom.comp_rat, s, tr]

lemma cast_tr (h : A.T.IsLattice) (c : ℕ) (htr : ∀ n, ztr (ℓ^n) (A.op.f n) = c) :
    A.tr = c := by
  have : LinearMap.trace ℤ_[ℓ] _ A.op.lim = c :=
    PadicInt.ext_of_toZModPow.mp fun n => by rw [← h.ztr_eq, htr, map_natCast]
  rw [tr, h.trace_rat, this, PadicInt.coe_natCast]

lemma reduce (ha : A.T.IsLattice) (hb : B.T.IsLattice) (c : ℕ)
    (h : (c : ℚ_[ℓ]) = -A.tr + B.tr) (n : ℕ) :
    (c : ZMod (ℓ^n)) = -ztr (ℓ^n) (A.op.f n) + ztr (ℓ^n) (B.op.f n) := by
  have e : (c : ℤ_[ℓ]) =
      -LinearMap.trace ℤ_[ℓ] _ A.op.lim + LinearMap.trace ℤ_[ℓ] _ B.op.lim :=
    Subtype.ext (by simpa only [tr, ha.trace_rat, hb.trace_rat, PadicInt.coe_natCast] using! h)
  rw [ha.ztr_eq, hb.ztr_eq, ← map_neg, ← map_add, ← e, map_natCast]

end TowerAct
end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
