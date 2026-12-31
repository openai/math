module

public import OAI.Analysis.AsymptoticField.StandardScale.ScaleSensitiveJetAlgebras

/-!
# Standard-scale calculus

The class of functions regular with all derivatives (including values)
limited on a standard neighborhood has the usual closure properties.
We also have a variant `AvMapAt` for “affine” behavior over unlimited
points: local regularity with bounds just on positive orders.
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace StandardScale
open Set Filter

variable [Scale]
variable {X X₀ : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model X (fun _ => X₀)] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [ModelNorm X (fun _ => X₀)] [FiniteDimensional ℝ X₀]
variable {Y Y₀ : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [Model Y (fun _ => Y₀)] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
  [ModelNorm Y (fun _ => Y₀)] [FiniteDimensional ℝ Y₀]
variable {Z Z₀ : Type} [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
  [Model Z (fun _ => Z₀)] [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
  [ModelNorm Z (fun _ => Z₀)] [FiniteDimensional ℝ Z₀]

-- Uniform finite-dimensional hypotheses.

open scoped Topology FastNormed FastCol FastAv

variable {x : X} {f g : X → Y}

/-! ## Jet reformulation -/

/-- Local regularity on a standard neighborhood. -/
def RegAround (f : X → Y) (x : X) : Prop := ∃ U ∈ aNhd x, RegularOn f U

section

omit [FiniteDimensional ℝ X₀] [FiniteDimensional ℝ Y₀] [FiniteDimensional ℝ Z₀]

omit [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀] [NormedSpace ℝ Y₀] [ModelNorm Y fun _ => Y₀] in
theorem AvRegAt.around (hf : AvRegAt f x) : RegAround f x :=
  let ⟨_, hu, h, _⟩ := hf; ⟨_, hu, h⟩

omit [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀] [NormedSpace ℝ Y₀] [ModelNorm Y fun _ => Y₀] in
theorem AvRegAt.intro (hf : RegAround f x)
    (hj : ∀ᶠ y in aNhd x, VJet .arch {z | Limited z} f y 1) : AvRegAt f x :=
  let ⟨_, hu, h⟩ := hf; av_of_jets hu h hj

omit [NormedSpace ℝ Y₀] [ModelNorm Y fun _ => Y₀] in
theorem AvRegAt.vjets (hf : AvRegAt f x) :
    ∀ᶠ y in aNhd x, VJet .arch {z | Limited z} f y 1 :=
  hf.eventually.mono fun _ hy => hy.vjet

section
variable {W W₀ : Type} [NormedAddCommGroup W] [NormedSpace 𝓡 W]
  [Model W (fun _ => W₀)] [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  [ModelNorm W (fun _ => W₀)] [FiniteDimensional ℝ W₀]

@[elab_without_expected_type] theorem of_aNhd {P : X → Prop} (h : ∀ᶠ y in aNhd x, P y) : P x :=
  mem_of_aNhd (U := {y | P y}) h

omit [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀] [NormedSpace ℝ Y₀] [ModelNorm Y fun _ => Y₀]
    [ModelNorm Z fun _ => Z₀] [ModelNorm W fun _ => W₀] [FiniteDimensional ℝ W₀]

omit [NormedAddCommGroup Y₀] [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] in
theorem RegAround.one {h : X → W} (hf : RegAround f x)
    (k : ∀ U, RegularOn f U → RegularOn h U) : RegAround h x :=
  let ⟨_, hu, hf⟩ := hf; ⟨_, hu, k _ hf⟩

omit [NormedAddCommGroup Y₀] [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀] [NormedAddCommGroup W₀]
    [NormedSpace ℝ W₀] in
theorem RegAround.two {g : X → Z} {h : X → W} (hf : RegAround f x) (hg : RegAround g x)
    (k : ∀ U, RegularOn f U → RegularOn g U → RegularOn h U) : RegAround h x :=
  let ⟨_, hu, hf⟩ := hf; let ⟨_, hv, hg⟩ := hg
  ⟨_, inter_mem hu hv, k _ (hf.mono inter_subset_left) (hg.mono inter_subset_right)⟩

omit [NormedAddCommGroup Y₀] in
theorem RegAround.congr (hf : RegAround f x) (h : g =ᶠ[aNhd x] f) : RegAround g x :=
  let ⟨_, hu, hf⟩ := hf
  ⟨_, inter_mem hu h, (hf.mono inter_subset_left).congr (fun _ hy => hy.2)⟩

omit [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀] in
theorem RegAround.comp {g : Y → Z} (hg : RegAround g (f x)) (hf : RegAround f x)
    (h : Tendsto f (aNhd x) (aNhd (f x))) :
    RegAround (fun y => g (f y)) x :=
  let ⟨_, hu, hf⟩ := hf; let ⟨_, hv, hg⟩ := hg
  ⟨_, inter_mem hu (h hv), hg.comp (hf.mono inter_subset_left) (fun _ hy => hy.2)⟩

end

end

/-! ## The affine variant -/

/-- Like `AvRegAt`, without requiring values to be limited. -/
@[fun_prop]
structure AvMapAt (f : X → Y) (x : X) : Prop where
  around : RegAround f x
  jets : ∀ᶠ y in aNhd x, PositiveOrderJetBound {z | Limited z} f y {z | Limited z}

attribute [fun_prop] AvRegAt

section

omit [FiniteDimensional ℝ X₀]

omit [NormedSpace ℝ Y₀] [ModelNorm Y fun _ => Y₀] [FiniteDimensional ℝ Y₀] in
@[fun_prop] theorem AvRegAt.map (hf : AvRegAt f x) : AvMapAt f x :=
  ⟨hf.around, hf.vjets.mono fun _ h => h.map⟩

namespace AvMapAt

section

omit [NormedSpace ℝ Y₀] [ModelNorm Y fun _ => Y₀] [FiniteDimensional ℝ Y₀]

theorem jetNorm (hf : AvMapAt f x) : PositiveOrderJetBound {z | Limited z} f x {z | Limited z} :=
  of_aNhd hf.jets

theorem reg (hf : AvMapAt f x) : RegularAt f x := hf.jetNorm.reg

theorem eventually (hf : AvMapAt f x) : ∀ᶠ y in aNhd x, AvMapAt f y :=
  let ⟨_, hu, h⟩ := hf.around
  ((aNhd_eventually hu).and (aNhd_eventually hf.jets)).mono fun _ hy =>
    ⟨⟨_, hy.1, h⟩, hy.2⟩

theorem fderiv (hf : AvMapAt f x) {d} (hd : Limited d) : Limited (fderiv 𝓡 f x d) := by
  rw [← fderivWithin_univ]
  exact hf.jetNorm.maps [d] (by simpa) (by simp)

end

theorem tendsto (hf : AvMapAt f x) : Tendsto f (aNhd x) (aNhd (f x)) :=
  let ⟨_, hu, h⟩ := hf.around
  tendsto_aNhd_of_deriv hu h (hf.eventually.mono fun _ hy _ => hy.fderiv)

theorem av (hf : AvMapAt f x) (hx : Limited (f x)) : AvRegAt f x :=
  .intro hf.around
    ((hf.jets.and (hf.tendsto.eventually hx.eventually)).mono fun _ h => CJetMap.vjet h.1 h.2)

omit [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀] [FiniteDimensional ℝ Y₀] in
@[fun_prop] theorem const (c : Y) : AvMapAt (fun _ => c) x :=
  ⟨⟨_, univ_mem, RegularOn.const c⟩, Eventually.of_forall fun _ => .const _ limited_zero⟩

@[fun_prop] theorem id : AvMapAt (fun y => y) x :=
  ⟨⟨_, univ_mem, RegularOn.id⟩, Eventually.of_forall fun _ => .id limited_zero Subset.rfl⟩

omit [FiniteDimensional ℝ Z₀] in
@[fun_prop] theorem comp {g : Y → Z} (hg : AvMapAt g (f x)) (hf : AvMapAt f x) :
    AvMapAt (fun y => g (f y)) x :=
  ⟨hg.around.comp hf.around hf.tendsto,
    ((hf.tendsto.eventually hg.jets).and hf.jets).mono fun _ h =>
      h.1.comp h.2 fun _ ha _ hb => Limited.add ha hb⟩

omit [NormedSpace ℝ Y₀] [ModelNorm Y fun _ => Y₀] [FiniteDimensional ℝ Y₀] in
theorem congr (hf : AvMapAt f x) (h : g =ᶠ[aNhd x] f) : AvMapAt g x :=
  ⟨hf.around.congr h, (hf.jets.and (aNhd_eventually h)).mono fun _ hy =>
    hy.1.congr (nhds_le_aNhd _ hy.2)⟩

section

omit [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀]

omit [FiniteDimensional ℝ Y₀] [FiniteDimensional ℝ Z₀] in
@[fun_prop] theorem prod {g : X → Z} (hf : AvMapAt f x) (hg : AvMapAt g x) :
    AvMapAt (fun y => (f y, g y)) x :=
  ⟨hf.around.two hg.around (fun _ h k => h.prod k),
    (hf.jets.and hg.jets).mono fun _ h => (h.1.prod h.2).mono fun _ => limited_prod.mpr⟩

omit [FiniteDimensional ℝ Z₀] in
theorem clm (hf : AvMapAt f x) (L : Y →L[𝓡] Z) (h : ∀ y, Limited y → Limited (L y)) :
    AvMapAt (fun y => L (f y)) x := by
  have := av_finite Y
  exact ⟨hf.around.one (fun _ g => g.clm L), hf.jets.mono fun _ g => g.clm L (fun y => h y)⟩

@[fun_prop] theorem fst {f : X → Y × Z} (hf : AvMapAt f x) :
    AvMapAt (fun y => (f y).1) x :=
  hf.clm (.fst ..) fun _ => Limited.fst

@[fun_prop] theorem snd {f : X → Y × Z} (hf : AvMapAt f x) :
    AvMapAt (fun y => (f y).2) x :=
  hf.clm (.snd ..) fun _ => Limited.snd

@[fun_prop] theorem add (hf : AvMapAt f x) (hg : AvMapAt g x) :
    AvMapAt (fun y => f y + g y) x :=
  (hf.prod hg).clm (ContinuousLinearMap.fst 𝓡 Y Y + ContinuousLinearMap.snd 𝓡 Y Y)
    (fun _ h => h.fst.add h.snd)

@[fun_prop] theorem neg (hf : AvMapAt f x) : AvMapAt (fun y => -f y) x :=
  hf.clm (-ContinuousLinearMap.id 𝓡 Y) fun _ h => h.neg

@[fun_prop] theorem sub (hf : AvMapAt f x) (hg : AvMapAt g x) :
    AvMapAt (fun y => f y - g y) x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem smul_const (hf : AvMapAt f x) {c : 𝓡} (hc : Limited c) :
    AvMapAt (fun y => c • f y) x :=
  hf.clm (c • ContinuousLinearMap.id 𝓡 Y) fun _ h => hc.smul h

end

theorem offset (hf : AvMapAt f x) : AvRegAt (fun y => f y - f x) x :=
  (hf.sub (const _)).av (by simp)

end AvMapAt

theorem AvRegAt.comp_map {g : Y → Z} (hg : AvRegAt g (f x)) (hf : AvMapAt f x) :
    AvRegAt (fun y => g (f y)) x :=
  (hg.map.comp hf).av hg.limited

end

/-! ## The algebra -/

namespace AvRegAt

omit [FiniteDimensional ℝ X₀] in
theorem congr (hf : AvRegAt f x) (h : g =ᶠ[aNhd x] f) : AvRegAt g x :=
  (hf.map.congr h).av (by rw [of_aNhd h]; exact hf.limited)

omit [FiniteDimensional ℝ X₀] in
@[fun_prop] theorem const {c : Y} (h : Limited c) : AvRegAt (fun _ => c) x :=
  (AvMapAt.const c).av h

@[fun_prop] theorem id (hx : Limited x) : AvRegAt (fun y => y) x :=
  AvMapAt.id.av hx

omit [FiniteDimensional ℝ X₀]

@[fun_prop] theorem comp {g : Y → Z} (hg : AvRegAt g (f x)) (hf : AvRegAt f x) :
    AvRegAt (fun y => g (f y)) x :=
  hg.comp_map hf.map

@[fun_prop] theorem after {g : Y → Z} (hg : AvReg g) (hf : AvRegAt f x) :
    AvRegAt (fun y => g (f y)) x :=
  (hg hf.limited).comp hf

@[fun_prop] theorem add (hf : AvRegAt f x) (hg : AvRegAt g x) :
    AvRegAt (fun x => f x + g x) x :=
  (hf.map.add hg.map).av (hf.limited.add hg.limited)

@[fun_prop] theorem neg (hf : AvRegAt f x) :
    AvRegAt (fun x => -f x) x :=
  hf.map.neg.av hf.limited.neg

@[fun_prop] theorem sub (hf : AvRegAt f x) (hg : AvRegAt g x) :
    AvRegAt (fun x => f x - g x) x :=
  (hf.map.sub hg.map).av (hf.limited.sub hg.limited)

@[fun_prop] theorem prod {g : X → Z} (hf : AvRegAt f x) (hg : AvRegAt g x) :
    AvRegAt (fun x => (f x, g x)) x :=
  (hf.map.prod hg.map).av (hf.limited.prod hg.limited)

@[fun_prop] theorem fst {f : X → Y × Z} (hf : AvRegAt f x) :
    AvRegAt (fun x => (f x).1) x :=
  hf.map.fst.av hf.limited.fst

@[fun_prop] theorem snd {f : X → Y × Z} (hf : AvRegAt f x) :
    AvRegAt (fun x => (f x).2) x :=
  hf.map.snd.av hf.limited.snd

omit [FiniteDimensional ℝ Y₀] in
@[fun_prop] theorem smul {f : X → 𝓡} (hf : AvRegAt f x) (hg : AvRegAt g x) :
    AvRegAt (fun x => f x • g x) x :=
  .intro (hf.around.two hg.around fun _ h k => h.smul k)
    ((hf.vjets.and hg.vjets).mono fun _ h => by simpa only [mul_one] using h.1.smul h.2)

@[fun_prop] theorem mul {f : X → 𝓡} {g : X → 𝓡}
    (hf : AvRegAt f x) (hg : AvRegAt g x) :
    AvRegAt (fun x => f x * g x) x :=
  hf.smul hg

@[fun_prop] theorem pow {f : X → 𝓡} (hf : AvRegAt f x) (n : ℕ) :
    AvRegAt (fun y => f y ^ n) x :=
  .intro (hf.around.one fun _ h => h.pow n)
    (hf.vjets.mono fun _ h => by simpa only [one_pow] using h.pow n)

@[fun_prop] theorem inv {f : X → 𝓡} (hf : AvRegAt f x) (h : 1 ≼ₐ f x) :
    AvRegAt (fun y => (f y)⁻¹) x := by
  obtain ⟨_, hu, hr⟩ := hf.around
  have he := hf.tendsto.eventually (unit_eventually h)
  exact .intro ⟨_, inter_mem hu he, (hr.mono inter_subset_left).inv
      (fun _ hy => ne_zero_arch_unit hy.2)⟩
    ((hf.vjets.and he).mono fun _ hy => by
      simpa only [inv_one] using hy.1.inv (ne_zero_arch_unit hy.2) hy.2)

@[fun_prop] theorem div {f g : X → 𝓡} (hf : AvRegAt f x) (hg : AvRegAt g x)
    (h : 1 ≼ₐ g x) : AvRegAt (fun y => f y / g y) x := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv h)

@[fun_prop] theorem sum {ι : Type} {s : Finset ι} {F : ι → X → Y}
    (h : ∀ i ∈ s, AvRegAt (F i) x) : AvRegAt (fun y => ∑ i ∈ s, F i y) x := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction F (AvRegAt · x) (fun _ _ => add) (.const limited_zero) h

omit [NormedSpace ℝ Y₀] [ModelNorm Y fun _ => Y₀] [FiniteDimensional ℝ Y₀] in
theorem cds (hf : AvRegAt f x) (ds : List X) (hs : ∀ d ∈ ds, Limited d) :
    AvRegAt (cds univ ds f) x :=
  let ⟨_, hu, ho, hr, _⟩ := hf.open
  .intro ⟨_, hu, hr.cds_univ ho.isOpen ds⟩ (hf.vjets.mono fun _ h => h.cds ds hs)

omit [NormedSpace ℝ Y₀] [ModelNorm Y fun _ => Y₀] [FiniteDimensional ℝ Y₀] in
theorem cd (hf : AvRegAt f x) {d : X} (hd : Limited d) :
    AvRegAt (dirDerivWithin univ d f) x :=
  hf.cds [d] (by simpa)

theorem clm (hf : AvRegAt f x) (L : Y →L[𝓡] Z) (h : ∀ y, Limited y → Limited (L y)) :
    AvRegAt (fun y => L (f y)) x :=
  (hf.map.clm L h).av (h _ hf.limited)

end AvRegAt

omit [FiniteDimensional ℝ X₀] in
theorem AvMapAt.cd (hf : AvMapAt f x) {d : X} (hd : Limited d) :
    AvRegAt (dirDerivWithin univ d f) x :=
  (hf.offset.cd hd).congr <| hf.eventually.mono fun _ h => by
    rw [h.reg.cdr.dirDerivWithin_sub (RegularAt.const _).cdr, dirDerivWithin_const, sub_zero]

omit [FiniteDimensional ℝ X₀] [FiniteDimensional ℝ Y₀] in
theorem AvRegAt.jetNorm_ball
    (hf : AvRegAt f x) (v : VScale) : VJet v (v.ball 1) f x 1 :=
  hf.vjet.ball_promote v

omit [FiniteDimensional ℝ X₀] in
theorem AvMapAt.jetNorm_ball
    (hf : AvMapAt f x) (v : VScale) : VJetOffset v (v.ball 1) f x 1 :=
  hf.offset.jetNorm_ball v

/-! ## All limited inputs -/

attribute [fun_prop] AvReg

namespace AvReg

section

omit [FiniteDimensional ℝ X₀] [NormedSpace ℝ Y₀] [ModelNorm Y fun _ => Y₀] [FiniteDimensional ℝ Y₀]

omit [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀] in
@[fun_prop] theorem at_limited (hf : AvReg f) (hx : Limited x) : AvRegAt f x := hf hx

theorem limited (hf : AvReg f) (hx : Limited x) : Limited (f x) := (hf hx).limited

theorem reg (hf : AvReg f) (hx : Limited x) : RegularAt f x := (hf hx).reg

end

omit [FiniteDimensional ℝ X₀] in
@[fun_prop] theorem comp {g : Y → Z} (hg : AvReg g) (hf : AvReg f) :
    AvReg (fun x => g (f x)) :=
  fun _ hx => AvRegAt.after hg (hf hx)

omit [FiniteDimensional ℝ X₀] in
@[fun_prop] theorem const {c : Y} (h : Limited c) : AvReg (fun _ : X => c) :=
  fun _ _ => .const h

@[fun_prop] theorem id : AvReg (fun x : X => x) := fun _ hx => .id hx

omit [FiniteDimensional ℝ X₀]

@[fun_prop] theorem add (hf : AvReg f) (hg : AvReg g) :
    AvReg (fun x => f x + g x) := fun _ hx => (hf hx).add (hg hx)

@[fun_prop] theorem neg (hf : AvReg f) :
    AvReg (fun x => -f x) := fun _ hx => (hf hx).neg

@[fun_prop] theorem sub (hf : AvReg f) (hg : AvReg g) :
    AvReg (fun x => f x - g x) := fun _ hx => (hf hx).sub (hg hx)

@[fun_prop] theorem prod {g : X → Z} (hf : AvReg f) (hg : AvReg g) :
    AvReg (fun x => (f x, g x)) := fun _ hx => (hf hx).prod (hg hx)

@[fun_prop] theorem fst {f : X → Y × Z} (hf : AvReg f) :
    AvReg (fun x => (f x).1) := fun _ hx => (hf hx).fst

@[fun_prop] theorem snd {f : X → Y × Z} (hf : AvReg f) :
    AvReg (fun x => (f x).2) := fun _ hx => (hf hx).snd

omit [FiniteDimensional ℝ Y₀] in
@[fun_prop] theorem smul {f : X → 𝓡} (hf : AvReg f) (hg : AvReg g) :
    AvReg (fun x => f x • g x) := fun _ hx => (hf hx).smul (hg hx)

@[fun_prop] theorem mul {f : X → 𝓡} {g : X → 𝓡} (hf : AvReg f) (hg : AvReg g) :
    AvReg (fun x => f x * g x) := fun _ hx => (hf hx).mul (hg hx)

@[fun_prop] theorem pow {f : X → 𝓡} (hf : AvReg f) (n : ℕ) :
    AvReg (fun x => f x ^ n) := fun _ hx => (hf hx).pow n

@[fun_prop] theorem inv {f : X → 𝓡} (hf : AvReg f) (h : ∀ x, Limited x → 1 ≼ₐ f x) :
    AvReg (fun x => (f x)⁻¹) := fun _ hx => (hf hx).inv (h _ hx)

@[fun_prop] theorem div {f g : X → 𝓡} (hf : AvReg f) (hg : AvReg g)
    (h : ∀ x, Limited x → 1 ≼ₐ g x) : AvReg (fun x => f x / g x) :=
  fun _ hx => (hf hx).div (hg hx) (h _ hx)

@[fun_prop] theorem sum {ι : Type} {s : Finset ι} {F : ι → X → Y}
    (h : ∀ i ∈ s, AvReg (F i)) : AvReg (fun x => ∑ i ∈ s, F i x) :=
  fun _ hx => .sum (fun i hi => h i hi hx)

omit [NormedSpace ℝ Y₀] [ModelNorm Y fun _ => Y₀] [FiniteDimensional ℝ Y₀] in
theorem cd (hf : AvReg f) {d : X} (hd : Limited d) :
    AvReg (dirDerivWithin univ d f) := fun _ hx => (hf hx).cd hd

end AvReg

/-! ## Descent to standard part -/

/-- Standard part map (use on the locus of `AvRegAt`). -/
def avResidue (f : X → Y) (z : X₀) : Y₀ := residue (f (sfixed X z))

omit [FiniteDimensional ℝ X₀] [NormedSpace ℝ Y₀] [ModelNorm Y fun _ => Y₀]
    [FiniteDimensional ℝ Y₀] in
theorem AvRegAt.of_anear (hf : AvRegAt f x) {y} (h : y ≈ₛ x) : AvRegAt f y :=
  h.mem hf.eventually

theorem AvRegAt.residue_eq (hf : AvRegAt f x) (hx : Limited x) :
    residue (f x) = avResidue f (residue x) :=
  (anear_iff_residue hf.limited (hf.of_anear hx.residue.symm).limited).mp
    (hf.anear hx.residue.symm).symm

theorem AvReg.residue_eq (hf : AvReg f) (hx : Limited x) :
    residue (f x) = avResidue f (residue x) :=
  (hf hx).residue_eq hx

theorem AvReg.continuous_avResidue (hf : AvReg f) : Continuous (avResidue f) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have h := hf (limited_sfixed z)
  exact (tendsto_residue h.limited).comp (h.tendsto.comp (tendsto_sfixed X z))

/-! ## Finite functions -/

variable {ι : Type} [Fintype ι] {E E₀ : ι → Type}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝓡 (E i)]
  [∀ i, Model (E i) (fun _ => E₀ i)]
  [∀ i, NormedAddCommGroup (E₀ i)] [∀ i, NormedSpace ℝ (E₀ i)]
  [∀ i, ModelNorm (E i) (fun _ => E₀ i)]
  [∀ i, FiniteDimensional ℝ (E₀ i)]

omit [FiniteDimensional ℝ X₀]

namespace AvRegAt

theorem apply {f : X → ∀ i, E i} (hf : AvRegAt f x) (i : ι) :
    AvRegAt (fun y => f y i) x :=
  hf.clm (.proj i) fun _ h => h.apply i

@[fun_prop] theorem eval {p : ∀ i, E i} (i : ι) (hp : Limited p) :
    AvRegAt (fun q => q i) p :=
  (id hp).apply i

omit [∀ (i : ι), FiniteDimensional ℝ (E₀ i)] in
@[fun_prop] theorem pi {f : X → ∀ i, E i} (hf : ∀ i, AvRegAt (fun y => f y i) x) :
    AvRegAt (fun y i => f y i) x := by
  choose U hu hr using fun i => (hf i).around
  exact .intro ⟨_, iInter_mem.mpr hu, RegularOn.pi fun i => (hr i).mono (iInter_subset _ i)⟩
    ((eventually_all.mpr fun i => (hf i).vjets).mono fun _ h => VJet.pi h)

end AvRegAt

namespace AvReg

omit [∀ (i : ι), FiniteDimensional ℝ (E₀ i)] in
@[fun_prop] theorem pi {f : X → ∀ i, E i} (h : ∀ i, AvReg (fun x => f x i)) :
    AvReg (fun x i => f x i) := fun _ hx => .pi (fun i => h i hx)

@[fun_prop] theorem eval (i : ι) : AvReg (fun p : ∀ i, E i => p i) :=
  fun _ hp => .eval i hp

end AvReg

end StandardScale

end

end OAI.Analysis.AsymptoticField
