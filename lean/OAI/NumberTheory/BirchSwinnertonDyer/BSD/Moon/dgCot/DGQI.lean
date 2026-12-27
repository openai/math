module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.DGAcyclic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.dgCot.DGMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Cohomology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Triangle

/-!
# Quasi-isomorphisms and dgCot
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.dgCot

open Function Plate Modular.Auto

variable {p : Nat.Primes} {A A' B B' : DG}

private theorem odd_odd' (χ : A →+ PMod p) : (χ.comp A.odd).comp A.odd = χ := by ext; simp

private theorem od (χ : A →+ PMod p) :
    (χ.comp A.odd).comp A.d = -(χ.comp A.d).comp A.odd := by ext; simp

/- Instead of a cone comparison, use fiber in right factor.
The second projection gets a sign from odd degree. -/

private theorem wl (f : B.Hom B') (z) :
    whiskerLeftHom p A f z = Cot.map p (.id _) f.toAddMonoidHom z :=
  (whiskerLeftHom_apply _ _).trans (whiskerLeft_apply (DG.iHom.deg_ofHom _) _)

private theorem via_fiber (f : B.Hom B') (h : (dgCot p A f.Fiber).Acyclic) :
    (whiskerLeftHom p A f).QI := by
  let s := Cot.map p (.id (A : Type)) f.fiberFst.toAddMonoidHom
  let t : Cot p A f.Fiber →+ Cot p A B' := Cot.map p A.odd (.snd _ _)
  let π : Cot p A f.Fiber →+ (whiskerLeftHom p A f).Fiber := s.prod t
  have te (z) (χ) : t z χ = (z (χ.comp A.odd)).2 := Cot.map_apply ..
  have inj : Injective π := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hs : s z = 0 := congrArg Prod.fst hz
    have ht : t z = 0 := congrArg Prod.snd hz
    exact Cot.ext fun χ => Prod.ext
      (by simpa [s] using DFunLike.congr_fun hs χ)
      (by simpa [te, odd_odd'] using DFunLike.congr_fun ht (χ.comp A.odd))
  have surj : Surjective π := by
    rintro ⟨x,y⟩
    let z : Cot p A f.Fiber :=
      Cot.map p (.id _) (.inl _ _) x + Cot.map p A.odd (.inr _ _) y
    have hs : s z = x := Cot.ext fun χ => by simp [s, z]; exact add_zero _
    have ht : t z = y := Cot.ext fun χ => by simp [te, z, odd_odd']; exact zero_add _
    exact ⟨z, Prod.ext hs ht⟩
  have mapd (z) : π (Cot.d p A f.Fiber z) = (whiskerLeftHom p A f).Fiber.d (π z) := by
    apply Prod.ext
    · change s _ = Cot.d p A B (s z)
      exact Cot.ext fun χ => by simp [s, d_apply]
    · change t _ = whiskerLeftHom p A f (s z) - Cot.d p A B' (t z)
      rw [wl]
      refine Cot.ext fun χ => ?_
      rw [Cot.sub_apply]
      simp [s, te, d_apply, od, odd_odd']
      abel
  rw [DG.Hom.qi_iff_fiber_acyclic]
  intro x cx
  obtain ⟨z,rfl⟩ := surj x
  obtain ⟨u,rfl⟩ := h (x := z) (inj ((mapd z).trans (cx.eq.trans (map_zero π).symm)))
  exact ⟨_, (mapd u).symm⟩

theorem qi_flip : (flip p A B).QI :=
  (flip p A B).qi_of_bijective (bijective_iff_has_inverse.mpr ⟨_, flip_flip, flip_flip⟩)

theorem qi_whiskerRight_iff {f : A.Hom A'} :
    (whiskerRightHom p B f).QI ↔ (whiskerLeftHom p B f).QI := by
  rw [← (qi_flip (A := A') (B := B)).comp_left_iff]
  have : (flip p A' B).comp (whiskerRightHom p B f) =
      (whiskerLeftHom p B f).comp (flip p A B) :=
    DFunLike.ext _ _ fun z => by
      rw [DG.Hom.comp_apply, DG.Hom.comp_apply, whiskerRightHom_apply, whiskerLeftHom_apply,
        flip_whiskerRight]
  rw [this, qi_flip.comp_right_iff]

private theorem fiber_bdd (b : B.BddBelow) (b' : B'.BddBelow) (f : B.Hom B') :
    f.Fiber.BddBelow := by
  obtain ⟨i,hi⟩ := b
  obtain ⟨j,hj⟩ := b'
  exact ⟨min i j, DG.Hom.Fiber.ge _ (hi.mono (by omega)) (hj.mono (by omega))⟩

theorem qi_whiskerLeft {f : B.Hom B'}
    (b : B.BddBelow) (b' : B'.BddBelow)
    (hb : Divisible B) (hb' : Divisible B')
    (hf : f.QI) :
    (whiskerLeftHom p A f).QI :=
  via_fiber f (acyclic_divisible (fiber_bdd b b' f)
    (f.qi_iff_fiber_acyclic.mp hf) (hb.prod hb'))

theorem qi_whiskerLeft' {f : B.Hom B'}
    (b : B.BddBelow) (b' : B'.BddBelow)
    (hb : DivMod p B) (hb' : DivMod p B') (ha : Divisible A)
    (hf : f.QI) :
    (whiskerLeftHom p A f).QI :=
  via_fiber f (acyclic_divMod (fiber_bdd b b' f)
    (f.qi_iff_fiber_acyclic.mp hf) (hb.prod hb') ha)

theorem qi_whiskerRight {f : A.Hom A'}
    (a : A.BddBelow) (a' : A'.BddBelow)
    (ha : Divisible A) (ha' : Divisible A')
    (hf : f.QI) :
    (whiskerRightHom p B f).QI :=
  qi_whiskerRight_iff.mpr (qi_whiskerLeft a a' ha ha' hf)

theorem qi_whiskerRight' {f : A.Hom A'}
    (a : A.BddBelow) (a' : A'.BddBelow)
    (ha : DivMod p A) (ha' : DivMod p A') (hb : Divisible B)
    (hf : f.QI) :
    (whiskerRightHom p B f).QI :=
  qi_whiskerRight_iff.mpr (qi_whiskerLeft' a a' ha ha' hb hf)

theorem qi_map
    (a : A.BddBelow) (a' : A'.BddBelow) (b : B.BddBelow) (b' : B'.BddBelow)
    (ha : Divisible A) (ha' : Divisible A') (hb : Divisible B) (hb' : Divisible B')
    {f : A.Hom A'} {g : B.Hom B'} (hf : f.QI) (hg : g.QI) :
    (map p f g).QI := by
  have : map p f g = (whiskerRightHom p B' f).comp (whiskerLeftHom p A g) :=
    DFunLike.ext _ _ fun z => by
      rw [DG.Hom.comp_apply, whiskerRightHom_apply, whiskerLeftHom_apply, map_whisker]
  rw [this]
  exact (qi_whiskerRight a a' ha ha' hf).comp (qi_whiskerLeft b b' hb hb' hg)

/-- If H is primary and terms p-divisible modulo primary parts,
an element whose differential is primary is itself primary modulo boundaries. -/
theorem adjust (hd : DivMod p A) (h : primary p A.H) (x : A) (hx : Tors p (A.d x)) :
    ∃ y, Tors p (x - A.d y) := by
  obtain ⟨n,hn⟩ := hx
  let z : A.cycles.dg :=
    ⟨p.val ^ n • x, DG.mem_cycles.mpr (by rw [DG.cycle_iff, map_nsmul, hn.eq])⟩
  obtain ⟨m,hm⟩ := h (A.classMap z)
  rw [killed_iff, ← map_nsmul, DG.classMap_eq_zero] at hm
  change A.Boundary (p.val ^ m • p.val ^ n • x) at hm
  rw [← mul_smul, ← pow_add] at hm
  obtain ⟨a, ha⟩ := hm
  obtain ⟨y, hy⟩ := hd (m+n) a
  exact ⟨y, (tors_shift (m := m+n)).mp (by
    rw [smul_sub, ← ha, ← map_nsmul, ← map_sub]
    exact hy.map _)⟩

theorem qi_unit (hd : DivMod p A) (h : primary p A.H) : (unit p A).QI := by
  rw [DG.Hom.qi_iff, DG.Hom.H_injective_iff, DG.Hom.H_surjective_iff]
  constructor
  · rintro z _ ⟨x,hx⟩
    obtain ⟨y,hy⟩ := adjust hd h x (hx.symm ▸ mem_range_unit.mp ⟨z,rfl⟩)
    obtain ⟨t,ht⟩ := mem_range_unit.mpr hy
    exact ⟨t, unit_injective (p := p) (by rw [← DG.Hom.d_apply₀, ht]; simp [hx])⟩
  · intro x cx
    obtain ⟨y,hy⟩ := adjust hd h x (cx.eq.symm ▸ tors_zero)
    obtain ⟨t,ht⟩ := mem_range_unit.mpr hy
    exact ⟨t,
      (unit p A).cycle_of unit_injective (ht.symm ▸ cx.sub (DG.cycle_d ..)),
      by simp [ht]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.dgCot
