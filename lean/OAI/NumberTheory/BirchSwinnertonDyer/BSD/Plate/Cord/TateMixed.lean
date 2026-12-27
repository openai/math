module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Stable

/-! # Tate-mixed cords -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate



namespace Cord
open Function

variable {G H : Mesh}
variable {X Y Z : Cord G}

/-- The Serre closure of the Tate lines. On a connected mesh this
says there is a filtration with graded pieces Tate (a Tate line is simple);
we use the closure form throughout. -/
inductive TateMixed : Cord G → Prop
  | line (n : ℤ) : TateMixed (tate G n)
  | mid {X Y Z : Cord G} (hx : TateMixed X) (hz : TateMixed Z)
      {f g} (hf : X.Hom Y f) (hg : Y.Hom Z g)
      (ex : ∀ v, Exact (f v) (g v)) : TateMixed Y

namespace TateMixed

theorem mono (hy : Y.TateMixed) {f} (hf : X.Hom Y f)
    (inj : ∀ v, Injective (f v)) : X.TateMixed :=
  mid (line 0) hy (hom_zero ..) hf fun v => by
    rw [LinearMap.exact_iff, LinearMap.ker_eq_bot.mpr (inj v)]
    exact LinearMap.range_zero.symm

theorem epi (hx : X.TateMixed) {f} (hf : X.Hom Y f)
    (surj : ∀ v, Surjective (f v)) : Y.TateMixed :=
  mid hx (line 0) hf (hom_zero ..) fun v => by
    rw [LinearMap.exact_iff, LinearMap.range_eq_top.mpr (surj v)]
    exact LinearMap.ker_zero

theorem iso (hx : X.TateMixed) {e} (he : X.Over Y e) : Y.TateMixed :=
  hx.epi he fun v => (e v).surjective

theorem twist (hx : X.TateMixed) (n : ℤ) : (X.twist n).TateMixed := by
  induction hx with
  | line i => exact (line (i+n)).iso (over_twist_twist (unit G) i n (i+n) rfl).symm
  | mid _ _ hf hg ex h k => exact mid h k (hf.twist n) (hg.twist n) ex

theorem restrict (hx : X.TateMixed) (m : H.Map G) : (X.restrict m).TateMixed := by
  induction hx with
  | line i => exact (line i).iso (over_restrict_twist (unit G) m i).symm
  | mid _ _ hf hg ex h k => exact mid h k (hf.restrict m) (hg.restrict m) fun _ => ex _

theorem unit_mem : (unit G).TateMixed :=
  (line 0).iso (over_twist_zero _)

theorem zero (hz : ∀ v, Subsingleton (X v)) : X.TateMixed :=
  (line 0).mono (hom_zero ..) fun v _ _ _ => (hz v).elim ..

theorem prod (hx : X.TateMixed) (hy : Y.TateMixed) : (X.prod Y).TateMixed :=
  mid hx hy (hom_inl ..) (hom_snd ..) fun _ ⟨x,y⟩ =>
    ⟨fun (h : y = 0) => ⟨x,Prod.ext rfl h.symm⟩, fun ⟨_,h⟩ => (congrArg Prod.snd h).symm⟩

private theorem lcomp_exact {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module ℚ A] [Module ℚ B] [Module ℚ C]
    {i : A →ₗ[ℚ] B} {p : B →ₗ[ℚ] C} (e : Exact i p)
    (W : Type) [AddCommGroup W] [Module ℚ W] :
    Exact (p.lcomp ℚ W) (i.lcomp ℚ W) := by
  intro f
  constructor
  · intro h
    have k : p.ker ≤ f.ker := by
      intro x hx
      obtain ⟨y,rfl⟩ := (e x).mp hx
      exact DFunLike.congr_fun h y
    obtain ⟨g,hg⟩ := (p.ker.liftQ f k ∘ₗ p.quotKerEquivRange.symm.toLinearMap).exists_extend
    refine ⟨g,LinearMap.ext fun x => ?_⟩
    refine (DFunLike.congr_fun hg ⟨p x,x,rfl⟩).trans ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, p.quotKerEquivRange_symm_apply_image]
    rfl
  · rintro ⟨g,rfl⟩
    exact LinearMap.ext fun x => by
      rw [LinearMap.lcomp_apply, LinearMap.lcomp_apply, e.apply_apply_eq_zero, map_zero]
      rfl


theorem homObj (hx : X.TateMixed) (hy : Y.TateMixed) :
    (X.homObj Y).TateMixed := by
  induction hx with
  | line n =>
    have h := ((pair_lsmul Y).twist n (-n) 0 (by omega)).compr₂ (over_twist_zero Y)
    apply (hy.twist (-n)).epi h.flip.curry
    intro v (f : ℚ →ₗ[ℚ] Y v)
    refine ⟨f 1, LinearMap.ext fun (x : ℚ) => ?_⟩
    change x • f 1 = f x
    rw [← map_smul]
    exact congrArg f (mul_one x)
  | mid _ _ hf hg ex h k =>
    exact mid k h (hg.lcomp Y) (hf.lcomp Y) fun v => lcomp_exact (ex v) _

open scoped TensorProduct

private abbrev halve (X : Cord G) {v} (e : G.E v v) (x) :=
  (2 : ℂ)⁻¹ • (x - X.fly e x)

private lemma halve_semiconj {v} (e : G.E v v) {f} (hf : X.Hom Y f) :
    Semiconj ((f v).baseChange ℂ) (halve X e) (halve Y e) :=
  fun _ => by rw [halve, halve, map_smul, map_sub, hf.comm]

private theorem nil (hx : X.TateMixed) {v} (e : G.E v v) (he : G.wave e = 1) :
    ∃ n : ℕ, ∀ x, (halve X e)^[n] x = 0 := by
  induction hx with
  | line m =>
    refine ⟨1, fun x => ?_⟩
    rw [iterate_one, halve, twist_fly, he, Units.val_one, one_zpow, one_smul]
    exact show (2 : ℂ)⁻¹ • (x - x) = 0 from by simp
  | @mid A B C _ _ f g hf hg ex h k =>
    obtain ⟨m,hm⟩ := h
    obtain ⟨n,hn⟩ := k
    refine ⟨m+n,fun y => ?_⟩
    have hx : Exact ((f v).baseChange ℂ) ((g v).baseChange ℂ) := by
      rw [LinearMap.exact_iff, ← BC.bc_ker, ← BC.bc_range, (ex v).linearMap_ker_eq]
    obtain ⟨x,hx⟩ := (hx _).mp (((halve_semiconj e hg).iterate_right n y).trans (hn _))
    rw [iterate_add_apply, ← hx, ← (halve_semiconj e hf).iterate_right, hm, map_zero]


/-- No odd vectors for any loop acting trivially on Tate. -/
theorem noOdd (hx : X.TateMixed) {v} (e : G.E v v) (he : G.wave e = 1)
    {x} (odd : X.fly e x = -x) : x = 0 := by
  obtain ⟨n,h⟩ := hx.nil e he
  have u : halve X e x = x := by
    rw [halve, odd, sub_neg_eq_add, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero]
  exact ((iterate_fixed u n).symm.trans (h x))

end TateMixed
end Cord
end BSD.Plate


/-! ## Core: the universal mixed-Tate kernel -/

namespace BSD.Plate.Cord
open Function
open scoped TensorProduct

variable {G : Mesh} {P X Y Z : Cord G}
variable (P)
variable (m : ∀ v, P v →ₗ[ℚ] P v →ₗ[ℚ] P v)

/-- Two-sided ideal property; no algebra laws needed. -/
def Bi (p : ∀ v, Submodule ℚ (P v)) : Prop :=
  ∀ v x y, y ∈ p v → m v x y ∈ p v ∧ m v y x ∈ p v

structure TateTest where
  Y : Cord G
  mixed : Y.TateMixed
  f : ∀ v, P v →ₗ[ℚ] Y v
  hom : P.Hom Y f
  ideal : P.Bi m (fun v => (f v).ker)

/-- Intersection of the kernels of all Tate-mixed quotient tests. -/
def core (v) : Submodule ℚ (P v) :=
  ⨅ t : P.TateTest m, (t.f v).ker

theorem stable_core : P.Stable (P.core m) :=
  stable_iInf (fun t : P.TateTest m => t.hom.ker)

theorem bi_core : P.Bi m (P.core m) := by
  intro v x y hy
  simp only [core, Submodule.mem_iInf] at *
  exact ⟨fun t => (t.ideal _ _ _ (hy t)).1, fun t => (t.ideal _ _ _ (hy t)).2⟩

abbrev Core : Cord G := P.sub (P.core m) (P.stable_core m)

theorem hom_core : (P.Core m).Hom P (fun v => (P.core m v).subtype) :=
  (P.stable_core m).subtype

variable {P m}


theorem Hom.core_zero {f} (hf : P.Hom Y f) (h : Y.TateMixed)
    (hb : P.Bi m (fun v => (f v).ker)) (v) (x) (hx : x ∈ P.core m v) :
    f v x = 0 :=
  (iInf_le (fun t : P.TateTest m => (t.f v).ker) ⟨Y,h,f,hf,hb⟩) hx

lemma Hom.core {m' : ∀ v, Y v →ₗ[ℚ] Y v →ₗ[ℚ] Y v}
    {f} (hf : P.Hom Y f)
    (hm : ∀ v x y, f v (m v x y) = m' v (f v x) (f v y))
    (v x) (hx : x ∈ P.core m v) : f v x ∈ Y.core m' v := by
  rw [Cord.core, Submodule.mem_iInf]
  intro t
  apply (t.hom.comp hf).core_zero t.mixed _ v x hx
  intro v x y hy
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, hm]
  exact t.ideal _ _ _ hy

lemma core_aug {a : ∀ v, P v →ₗ[ℚ] ℚ} (ha : P.Hom (unit G) a)
    (h : ∀ v x y, a v (m v x y) = a v x * a v y)
    (v x) (hx : x ∈ P.core m v) : a v x = 0 :=
  ha.core_zero TateMixed.unit_mem (fun v x y (hy : a v y = 0) => by
    change a v (m v x y) = 0 ∧ a v (m v y x) = 0
    simp [h, hy]) v x hx


lemma odd_core (m : ∀ v, P v →ₗ[ℚ] P v →ₗ[ℚ] P v)
    {v} (e : G.E v v) (he : G.wave e = 1) {x} (hx : P.fly e x = -x) :
    x ∈ (P.core m v).baseChange ℂ := by
  rw [core, BC.bc_iInf, Submodule.mem_iInf]
  intro t
  rw [BC.bc_ker, LinearMap.mem_ker]
  apply t.mixed.noOdd e he
  rw [← t.hom.comm, hx, map_neg]

end BSD.Plate.Cord

end OAI.NumberTheory.BirchSwinnertonDyer
