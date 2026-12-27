module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ExtractMaps

/-! Tate lattices and the unit. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function

namespace BSD.Moon

open Common Plate
open scoped TensorProduct

open Modular.Auto

variable {p : Nat.Primes} {A B : Type} [AddCommGroup A] [AddCommGroup B]

namespace Tracelet

/-- Canonical generator, given by `1/p^n`. -/
def generator (p : Nat.Primes) : Tate p (PMod p) :=
  ⟨PMod.gen,PMod.gen_zero,PMod.gen_succ⟩

@[simp] theorem generator_apply (n) : generator p n = PMod.gen n := rfl

theorem generator_bijective (p : Nat.Primes) :
    Bijective (fun z : ℤ_[p] => z • generator p) := by
  have hn : generator p ≠ 0 := by
    intro h
    have e := PMod.addOrderOf_gen p 1
    rw [← generator_apply, h, Tate.zero_apply, addOrderOf_zero, pow_one] at e
    exact p.prop.ne_one e.symm
  refine ⟨?_, ?_⟩
  · intro z w h
    have : (z-w) • generator p = 0 := by rw [sub_smul, sub_eq_zero]; exact h
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hn)
  intro x
  let S := Submodule.span ℤ_[p] {generator p}
  have h : S = ⊤ := by
    refine Tate.top_of_apply_one S (Submodule.fg_span_singleton _) ?_
    intro y
    obtain ⟨n,e⟩ := PMod.nsmul_gen_of_killed (y.pow_smul 1)
    exact ⟨n • generator p, nsmul_mem (Submodule.mem_span_singleton_self _) _,e⟩
  exact Submodule.mem_span_singleton.mp (show x ∈ S from h.symm ▸ Submodule.mem_top)

def line (p : Nat.Primes) : ℤ_[p] ≃ₗ[ℤ_[p]] Tate p (PMod p) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (generator p)) (generator_bijective p)

theorem line_eq (z) : line p z = z • generator p := rfl

@[simp] theorem line_one : line p 1 = generator p := by rw [line_eq, one_smul]

theorem line_apply (z) (n) : line p z n = z • PMod.gen n := by
  rw [line_eq, Tate.smul_apply, generator_apply,
    ← PMod.ι_apply, ← PMod.ι_one, ← map_nsmul]
  simp

/-- All elements lift to Tate compatible sequences, at some stage. -/
theorem exists_eval (h : primary p A) (d : Divisible A) (a : A) :
    ∃ (x : Tate p A) (n : ℕ), x n = a := by
  obtain ⟨n,hn⟩ := h a
  obtain ⟨x,hx⟩ := Tate.proj_surjective (p:=p) (d _ p.prop.ne_zero) n ⟨a,hn⟩
  exact ⟨x,n, congrArg (ntors A (p.val ^ n)).subtype hx⟩

private theorem slide (x : Tate p A) {m n : ℕ} (le : m ≤ n) :
    (p.val ^ (n-m) • x) n = x m := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_sub_cancel_left, Tate.nsmul_apply, Tate.pow_step]

/-- Equality at one layer passes through maps. -/
theorem eval_congr (f : Tate p A →ₗ[ℤ_[p]] Tate p B) {m n} {x y}
    (h : (x : Tate p A) m = (y : Tate p A) n) : f x m = f y n := by
  suffices hs : ∀ (k) (u v : Tate p A), u k = v k → f u k = f v k by
    rw [← slide _ (le_max_left m n), ← slide (f y) (le_max_right m n),
      ← map_nsmul, ← map_nsmul]
    exact hs _ _ _ (by rw [slide _ (le_max_left ..), slide _ (le_max_right ..), h])
  intro k u v huv
  rw [← sub_eq_zero, ← Tate.sub_apply, ← map_sub, Tate.apply_eq_zero_iff]
  obtain ⟨w,hw⟩ := ((u-v).apply_eq_zero_iff k).mp (sub_eq_zero.mpr huv)
  exact ⟨f w,by rw [← map_nsmul,hw]⟩

theorem map_bijective (h : primary p A) (d : Divisible A) :
    Bijective (Tate.map : (A →+ B) → (Tate p A →ₗ[ℤ_[p]] Tate p B)) := by
  refine ⟨fun f g e => DFunLike.ext _ _ fun a => ?_, ?_⟩
  · obtain ⟨x,n,rfl⟩ := exists_eval h d a
    exact DFunLike.congr_fun (DFunLike.congr_fun e x) n
  intro f
  choose x n e using exists_eval h d
  let g (a) := f (x a) (n a)
  have t (u : Tate p A) (k) : g (u k) = f u k := eval_congr f (e _)
  refine ⟨.mk' g ?_, DFunLike.ext _ _ fun u => Tate.ext (t u)⟩
  intro a b
  rw [← e a, ← e b, ← slide _ (le_max_left (n a) (n b)),
    ← slide (x b) (le_max_right (n a) (n b)),
    ← Tate.add_apply,t,t,t,map_add,Tate.add_apply]

theorem map_generator_bijective (p : Nat.Primes) (B : Type) [AddCommGroup B] :
    Bijective (fun f : PMod p →+ B => Tate.map f (generator p)) := by
  have h := map_bijective (p:=p) (B:=B) primary_pmod divisible_pmod
  refine ⟨fun f g e => h.1 (DFunLike.ext _ _ fun x => ?_), ?_⟩
  · obtain ⟨a,rfl⟩ := (line p).surjective x
    change Tate.map f _ = Tate.map g _ at e
    rw [line_eq, map_smul, map_smul, e]
  intro x
  obtain ⟨f,hf⟩ := h.2 ((LinearMap.toSpanSingleton _ _ x) ∘ₗ (line p).symm.toLinearMap)
  refine ⟨f,?_⟩
  change Tate.map f _ = _
  rw [hf, ← line_one]
  simp [-line_one]

/-- Compatible sequences as homs. -/
def read (p : Nat.Primes) (B : Type) [AddCommGroup B] :
    (PMod p →+ B) ≃+ Tate p B :=
  AddEquiv.ofBijective (AddMonoidHom.mk' _ (fun _ _ => rfl)) (map_generator_bijective p B)

@[simp] theorem read_apply (f) (n) : read p B f n = f (PMod.gen n) := rfl

@[simp] theorem read_symm_gen (x) (n) : (read p B).symm x (PMod.gen n) = x n := by
  rw [← read_apply, AddEquiv.apply_symm_apply]

theorem map_of_smul [Module ℤ_[p] A] (z : ℤ_[p]) (f : A →+ A) (h : ∀ x, f x = z • x)
    (t : Tate p A) : Tate.map f t = z • t := by
  ext n
  rw [Tate.map_apply,h,Tate.smul_apply]
  let m := (PadicInt.toZModPow n z).val
  have : (p.val : ℤ_[p]) ^ n ∣ z - (m:ℤ_[p]) := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    simp [m]
  obtain ⟨y,hy⟩ := this
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← sub_eq_zero, ← sub_smul, hy, mul_comm, mul_smul,
    ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Tate.pow_smul, smul_zero]

end Tracelet

namespace Vrat

/-- Unit line. -/
def line (p : Nat.Primes) : ℚ_[p] ≃ₗ[ℚ_[p]] Vrat p (PMod p) :=
  (TensorProduct.AlgebraTensorModule.rid ℤ_[p] ℚ_[p] ℚ_[p]).symm.trans
    (LinearEquiv.baseChange _ _ _ _ (Tracelet.line p))

theorem line_apply (a) : line p a = a ⊗ₜ[ℤ_[p]] Tracelet.generator p := by
  simp [line]

theorem line_one : line p 1 = incl p _ (Tracelet.generator p) := line_apply _

theorem map_bijective (f : A →+ B) (hf : Bijective f) : Bijective (map p f) := by
  refine ⟨map_injective p f hf.1, ?_⟩
  let g := (AddEquiv.ofBijective f hf).symm
  intro y
  refine ⟨map p g.toAddMonoidHom y, ?_⟩
  rw [map_map, show f.comp g.toAddMonoidHom = AddMonoidHom.id B from
    DFunLike.ext _ _ (AddEquiv.ofBijective f hf).apply_symm_apply, map_id]
  rfl

theorem map_of_smul [Module ℤ_[p] A] (z : ℤ_[p]) (f : A →+ A) (h : ∀ x, f x = z • x)
    (x : Vrat p A) : map p f x = algebraMap ℤ_[p] ℚ_[p] z • x := by
  obtain ⟨a,t,_,rfl⟩ := exists_incl p x
  rw [map_smul, map_incl,Tracelet.map_of_smul z f h, map_smul, IsScalarTower.algebraMap_smul,
    smul_comm]

end Vrat

end BSD.Moon

namespace BSD.Moon.Vdg

open Plate Modular.Auto

variable (p : Nat.Primes) {D E : DG} {i j : ℤ}
/-- Constant-object calculation. -/
def pure (h : D.Single i) : Vrat p D ≃ₗ[ℚ_[p]] Vdg p D.H :=
  (LinearEquiv.ofBijective _ (val_bijective p D ⟨_,h.ge⟩ ⟨_,h.le⟩)).symm.trans
    (LinearEquiv.ofBijective _ (mh_bijective p _ (D.bijective_classIso h.d)))

theorem val_pure (h : D.Single i) (x) :
    val p _ (pure p h x) = Vrat.map p (D.classIso h.d).toAddMonoidHom x := by
  simp [pure]

theorem map_pure (h : D.Single i) (h' : E.Single j) {k} (f : D.Hom E k) (x) :
    map p (DG.iHom.ofHom f.H) (pure p h x) =
      pure p h' (Vrat.map p f.toAddMonoidHom x) := by
  apply val_injective p
  rw [val_map, val_pure, val_pure, Vrat.map_map, Vrat.map_map]
  congr 2
  apply DFunLike.ext
  intro y
  exact f.H_cl y (h.d y)

theorem mh_pure (h : D.Single i) (h' : E.Single j) (f : D.Hom E) (x) :
    mh p f.H (pure p h x) = pure p h' (Vrat.map p f.toAddMonoidHom x) :=
  map_pure p h h' f x

theorem single_H (h : D.Single i) : (Vdg p D.H).Single i := by
  apply single
  intro x
  obtain ⟨x,rfl⟩ := (D.bijective_classIso h.d).2 x
  exact (D.classIso h.d).deg₀ (h x)

def line : ℚ_[p] ≃ₗ[ℚ_[p]] Vdg p (DG.single (PMod p)).H :=
  (Vrat.line p).trans (pure p (DG.single_single _ _))

theorem line_eq (x) : line p x = pure p (DG.single_single (PMod p) 0) (Vrat.line p x) := rfl

theorem mh_line_smul (z : ℤ_[p]) (f : (DG.single (PMod p)).Hom (DG.single (PMod p)))
    (h : ∀ x, f x = z • x) (a) :
    mh p f.H (line p a) = algebraMap ℤ_[p] ℚ_[p] z • line p a := by
  rw [line_eq, mh_pure p _ (DG.single_single _ _),
    Vrat.map_of_smul z f.toAddMonoidHom h, map_smul]

end BSD.Moon.Vdg

end OAI.NumberTheory.BirchSwinnertonDyer
