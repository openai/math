module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tests
public import Mathlib.Basic.Real.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.Len



namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat

namespace BSD.P4.Motion

open scoped ZeroObject

variable {M C : Type*} [Category* M] [Category* C] [Preadditive M] [Preadditive C]
  [HasFiniteBiproducts M] [HasBinaryBiproducts M]
  [HasZeroObject C] [HasBinaryBiproducts C]

/-- Closure for real additive-function tests. -/
def span (P : ObjectProperty C) : ObjectProperty C := fun X =>
  ∀ (r : C → ℝ), (∀ {Y Z}, (Y ≅ Z) → r Y = r Z) →
    (∀ Y Z, r (Y ⊞ Z) = r Y + r Z) →
    (∀ Y, P Y → r Y = 0) → r X = 0

noncomputable def rightUnit (X : C) : X ⊞ 0 ≅ X where
  hom := biprod.fst
  inv := biprod.inl
  hom_inv_id := by
    apply biprod.hom_ext
    · simp
    · exact (isZero_zero C).eq_of_tgt ..
  inv_hom_id := by simp

noncomputable def powerSum (X : M) (I J : Type) [Fintype I] [Fintype J] :
    (⨁ fun _ : I ⊕ J => X) ≅ (⨁ fun _ : I => X) ⊞ (⨁ fun _ : J => X) where
  hom := biprod.lift
    (biproduct.lift fun i => biproduct.π _ (Sum.inl i))
    (biproduct.lift fun j => biproduct.π _ (Sum.inr j))
  inv := biproduct.lift (Sum.elim
    (fun i => biprod.fst ≫ biproduct.π _ i)
    (fun j => biprod.snd ≫ biproduct.π _ j))
  hom_inv_id := by
    apply biproduct.hom_ext
    rintro (i | j) <;> simp
  inv_hom_id := by
    apply biprod.hom_ext <;> apply biproduct.hom_ext <;> intro <;> simp

namespace span

variable {P : ObjectProperty C} {X Y : C}

omit [HasZeroObject C] in
lemma of (hX : P X) : span P X :=
  fun _ _ _ h => h _ hX

lemma sumClosed (P : ObjectProperty C) : SumClosed (span P) where
  zero := by
    intro r e a _
    have h := e (rightUnit 0)
    rw [a] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  biprod h k := by
    intro r e a z
    rw [a, h r e a z, k r e a z, add_zero]
  iso i h := by
    intro r e a z
    rw [← e i, h r e a z]

omit [HasZeroObject C] in
lemma left (h : span P (X ⊞ Y)) (k : span P Y) : span P X := by
  intro r e a z
  have t := h r e a z
  rwa [a, k r e a z, add_zero] at t

omit [HasZeroObject C] in
lemma right (h : span P (X ⊞ Y)) (k : span P X) : span P Y := by
  intro r e a z
  have t := h r e a z
  rwa [a, k r e a z, zero_add] at t

end span

/-- Inputs: a scene, a mobile object `w`, and palette in the ground category. -/
structure Kit (F : M ⥤ C) extends Scene F where
  w : M
  palette : ObjectProperty C
  hw : span palette (F.obj w)

namespace Kit

variable {F : M ⥤ C} (k : Kit F)

def color : ObjectProperty M := fun X => span k.palette (F.obj X)

def letter : ObjectProperty M := fun X =>
  k.color X ∧ ∃ (I : Type) (_ : Fintype I) (i : X ⟶ ⨁ fun _ : I => k.w), Infl F i

-- Keep uniform structure assumptions throughout this part of the API.
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

def balanced : ObjectProperty M := fun X =>
  k.color X ∧ ∃ D, k.letter D ∧ ∃ p : D ⟶ X, Defl F p

def E : ObjectProperty M := fun X => ∃ Y, k.balanced (X ⊞ Y)

lemma colors : SumClosed k.color := by
  have := k.add
  let s := span.sumClosed k.palette
  exact ⟨s.iso (F.mapZeroObject).symm s.zero,
    fun {X Y} h g => s.iso (F.mapBiprod X Y).symm (s.biprod h g),
    fun i h => s.iso (F.mapIso i) h⟩

variable {X Y Z I : M}

omit [HasFiniteBiproducts M] [HasBinaryBiproducts M] [HasZeroObject C] [HasBinaryBiproducts C] in
lemma color_w [HasFiniteBiproducts M] [HasBinaryBiproducts M] [HasZeroObject C]
    [HasBinaryBiproducts C] {F : M ⥤ C} (k : Kit F) : k.color k.w := k.hw

lemma letter_w : k.letter k.w :=
  ⟨k.color_w, Unit, inferInstance, (biproductUniqueIso (fun _ : Unit => k.w)).inv, infl _ _⟩

omit [HasBinaryBiproducts M] [HasZeroObject C] [HasBinaryBiproducts C] in
lemma letter_cut [HasBinaryBiproducts M] [HasZeroObject C]
    [HasBinaryBiproducts C] {F : M ⥤ C} (k : Kit F) {X Y : M}
    {i : X ⟶ Y} (hi : Infl F i) (hy : k.letter Y) (hx : k.color X) :
    k.letter X := by
  obtain ⟨_, I, _, j, hj⟩ := hy
  exact ⟨hx, I, inferInstance, i ≫ j, hi.comp hj⟩

lemma letters : SumClosed k.letter where
  zero := by
    have : IsSplitMono (0 : 0 ⟶ k.w) := ⟨⟨⟨0, (isZero_zero _).eq_of_src ..⟩⟩⟩
    exact k.letter_cut (infl F 0) k.letter_w k.colors.zero
  iso e h := k.letter_cut (infl _ e.inv) h (k.colors.iso e h.1)
  biprod := by
    have := k.add
    rintro X Y ⟨h, I, _, i, hi⟩ ⟨g, J, _, j, hj⟩
    exact ⟨k.colors.biprod h g, I ⊕ J, inferInstance, _,
      (hi.map hj).comp (infl _ (powerSum _ I J).inv)⟩

omit [HasBinaryBiproducts M] [HasZeroObject C] [HasBinaryBiproducts C] in
lemma letter_balanced [HasBinaryBiproducts M] [HasZeroObject C]
    [HasBinaryBiproducts C] {F : M ⥤ C} (k : Kit F) {X : M}
    (h : k.letter X) : k.balanced X :=
  ⟨h.1, X, h, 𝟙 _, defl _ _⟩

omit [HasBinaryBiproducts M] [HasZeroObject C] [HasBinaryBiproducts C] in
lemma balanced_quot [HasBinaryBiproducts M] [HasZeroObject C]
    [HasBinaryBiproducts C] {F : M ⥤ C} (k : Kit F) {X Y : M}
    {p : X ⟶ Y} (hp : Defl F p) (hX : k.balanced X)
    (hY : k.color Y) : k.balanced Y := by
  obtain ⟨_, D, hd, q, hq⟩ := hX
  exact ⟨hY, D, hd, q ≫ p, hq.comp hp⟩

lemma balanceds : SumClosed k.balanced where
  zero := k.letter_balanced k.letters.zero
  iso e h := k.balanced_quot (defl _ e.hom) h (k.colors.iso e h.1)
  biprod := by
    have := k.add
    rintro X Y ⟨h, D, hd, p, hp⟩ ⟨g, E, he, q, hq⟩
    exact ⟨k.colors.biprod h g, D ⊞ E, k.letters.biprod hd he, _, hp.map hq⟩

omit [HasFiniteBiproducts M] [HasBinaryBiproducts M] [HasZeroObject C] [HasBinaryBiproducts C] in
lemma color_confl [HasFiniteBiproducts M] [HasBinaryBiproducts M] [HasZeroObject C]
    [HasBinaryBiproducts C] {F : M ⥤ C} (k : Kit F) {X Y Z : M}
    {f : X ⟶ Y} {g : Y ⟶ Z} (h : Confl F f g) (hy : k.color Y) :
    span k.palette (F.obj X ⊞ F.obj Z) := by
  have := k.add
  obtain ⟨s⟩ := h.splits'
  exact (span.sumClosed k.palette).iso s.isoBinaryBiproduct hy

lemma color_confl_left {f : X ⟶ Y} {g : Y ⟶ Z} (h : Confl F f g)
    (hy : k.color Y) (hz : k.color Z) : k.color X :=
  span.left (k.color_confl h hy) hz

lemma balanced_cut {i : X ⟶ Y} (hi : Infl F i) (hy : k.balanced Y)
    (hx : k.color X) : k.balanced X := by
  obtain ⟨Q, q, h⟩ := k.coker hi
  obtain ⟨hy, D, hd, p, hp⟩ := hy
  have hc := span.right (k.color_confl h hy) hx
  obtain ⟨K, j, g, r, hr, _⟩ := k.toScene.preimage h hp
  exact ⟨hx, K, k.letter_cut g.infl hd (k.color_confl_left g hd.1 hc), r, hr⟩

lemma balanced_E (h : k.balanced X) : k.E X :=
  ⟨0, k.balanceds.iso (rightUnit _).symm h⟩

lemma letter_E (h : k.letter X) : k.E X :=
  k.balanced_E (k.letter_balanced h)

lemma E_w : k.E k.w := k.letter_E k.letter_w

lemma E_balanced (h : k.E X) (hc : k.color X) : k.balanced X := by
  obtain ⟨Y, hy⟩ := h
  exact k.balanced_cut (infl _ biprod.inl) hy hc

lemma E_cut {i : X ⟶ Y} (hi : Infl F i) (hy : k.E Y) (hx : k.color X) : k.E X := by
  obtain ⟨Z, hz⟩ := hy
  exact k.balanced_E (k.balanced_cut (hi.comp (infl _ biprod.inl)) hz hx)

lemma E_quot {p : X ⟶ Y} (hp : Defl F p) (hx : k.E X) (hy : k.color Y) : k.E Y := by
  obtain ⟨Z, hz⟩ := hx
  exact k.balanced_E (k.balanced_quot ((defl _ biprod.fst).comp hp) hz hy)

lemma Es : SumClosed k.E where
  zero := k.balanced_E k.balanceds.zero
  iso e := fun ⟨_, h⟩ => ⟨_, k.balanceds.iso (biprod.mapIso e (Iso.refl _)) h⟩
  biprod := by
    rintro X Y ⟨X', hx⟩ ⟨Y', hy⟩
    refine ⟨X' ⊞ Y', k.balanceds.iso ?_ (k.balanceds.biprod hx hy)⟩
    exact biprod.associator .. ≪≫ biprod.mapIso (Iso.refl _)
      ((biprod.associator ..).symm ≪≫ biprod.mapIso (biprod.braiding ..) (Iso.refl _) ≪≫
        biprod.associator ..) ≪≫ (biprod.associator ..).symm

lemma E_left (h : k.E (X ⊞ Y)) : k.E X := by
  obtain ⟨Z, hz⟩ := h
  exact ⟨Y ⊞ Z, k.balanceds.iso (biprod.associator ..) hz⟩

lemma E_right (h : k.E (X ⊞ Y)) : k.E Y :=
  k.E_left (k.Es.iso (biprod.braiding ..) h)

/-- Forget a ground-isomorphic complement in an object that embeds. -/
lemma E_pad {i : X ⟶ Y} (hi : Infl F i) (hy : k.E Y)
    (hz : k.E Z) (e : F.obj Z ≅ F.obj X) : k.E X := by
  have := k.add
  obtain ⟨W, hw⟩ := hz
  have hW := k.E_right (k.balanced_E hw)
  exact k.E_left (k.E_cut (hi.map (infl F (𝟙 W))) (k.Es.biprod hy hW)
    ((span.sumClosed _).iso (F.mapBiprod .. ≪≫ biprod.mapIso e (Iso.refl _) ≪≫
      (F.mapBiprod ..).symm) hw.1))

lemma E_pad' {p : Y ⟶ X} (hp : Defl F p) (hy : k.E Y)
    (hz : k.E Z) (e : F.obj Z ≅ F.obj X) : k.E X := by
  have := k.add
  obtain ⟨W, hw⟩ := hz
  have hW := k.E_right (k.balanced_E hw)
  exact k.E_left (k.E_quot (hp.map (defl F (𝟙 W))) (k.Es.biprod hy hW)
    ((span.sumClosed _).iso (F.mapBiprod .. ≪≫ biprod.mapIso e (Iso.refl _) ≪≫
      (F.mapBiprod ..).symm) hw.1))

lemma thick : Thick F k.E := by
  have := k.add
  constructor
  · intro X Y Z i p h hy hz
    obtain ⟨s⟩ := h.splits'
    exact k.E_left (k.E_pad (h.infl.map (infl F (𝟙 Z))) (k.Es.biprod hy hz) hy
      (s.isoBinaryBiproduct ≪≫ (F.mapBiprod X Z).symm))
  · intro X Y Z i p h hx hy
    obtain ⟨s⟩ := h.splits'
    exact k.E_right (k.E_pad' ((defl F (𝟙 X)).map h.defl) (k.Es.biprod hx hy) hy
      (s.isoBinaryBiproduct ≪≫ (F.mapBiprod X Z).symm))
  · intro X Y I p i hp hi hx hy
    obtain ⟨K, j, h⟩ := k.ker hp
    obtain ⟨s⟩ := h.splits'
    exact k.E_right (k.E_pad (h.infl.map hi) (k.Es.biprod hx hy) hx
      (s.isoBinaryBiproduct ≪≫ (F.mapBiprod K I).symm))

lemma E_retract (h : Retract X Y) (hy : k.E Y) : k.E X :=
  k.thick.image (defl F h.r) (infl F h.i) hy hy

abbrev Sub := k.E.FullSubcategory

abbrev ground : k.Sub ⥤ C := subscene F k.E

theorem scene : Scene k.ground :=
  k.toScene.thick k.thick

instance : HasFiniteProducts k.Sub := by
  have := k.Es.closedFinite
  infer_instance

instance : HasFiniteBiproducts k.Sub := .of_hasFiniteProducts

instance : HasBinaryBiproducts k.Sub := .of_hasBinaryProducts

lemma reaches_balanced (X : k.Sub) :
    ∃ (Y : k.Sub) (i : X ⟶ Y), k.balanced Y.1 ∧ Infl k.ground i := by
  obtain ⟨_, h⟩ := X.2
  exact ⟨⟨_, k.balanced_E h⟩, ⟨biprod.inl⟩, h, infl F biprod.inl⟩

end Kit

end BSD.P4.Motion

end


@[expose] public section

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat

namespace BSD.P4.Motion

namespace Measure

variable {A : Type*} [Category* A] [Abelian A] {X Y Z : A}
  {R : Type*} [AddCommMonoid R] [PartialOrder R] (L : Len A R)

lemma epi_mono {f : X ⟶ Z} (p : X ⟶ Y) (i : Y ⟶ Z) [Epi p] [Mono i] (h : p ≫ i = f) :
    L.rk f = L Y := by
  rw [L.rk_eq_len_image]
  have := strongEpi_of_epi p
  exact L.len_iso (image.isoStrongEpiMono p i h).symm

lemma post (f : X ⟶ Y) (i : Y ⟶ Z) [Mono i] :
    L.rk (f ≫ i) = L.rk f := by
  rw [L.rk_eq_len_image f]
  exact epi_mono L (factorThruImage f) (image.ι f ≫ i) (image.fac_assoc ..)

lemma pre (p : X ⟶ Y) (f : Y ⟶ Z) [Epi p] :
    L.rk (p ≫ f) = L.rk f := by
  rw [L.rk_eq_len_image f]
  exact epi_mono L (p ≫ factorThruImage f) (image.ι f) (by simp)

lemma map_pair {W} (f : X ⟶ Y) (g : Z ⟶ W) :
    L.rk (biprod.map f g) = L.rk f + L.rk g := by
  rw [L.rk_eq_len_image f, L.rk_eq_len_image g, ← L.len_biprod]
  exact epi_mono L (biprod.map (factorThruImage f) (factorThruImage g))
    (biprod.map (image.ι f) (image.ι g)) (by ext <;> simp)

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

lemma map_map {B : Type*} [Category* B] [Preadditive B] [HasBinaryBiproducts B]
    (F : B ⥤ A) [F.Additive] {W X Y Z} (f : W ⟶ X) (g : Y ⟶ Z) :
    L.rk (F.map (biprod.map f g)) = L.rk (F.map f) + L.rk (F.map g) := by
  rw [← post L _ (F.mapBiprod X Z).hom, ← map_pair,
    ← pre L (F.mapBiprod W Y).hom (biprod.map (F.map f) _)]
  congr 1
  ext <;> simp only [F.mapBiprod_hom, Category.assoc, biprod.lift_fst, biprod.lift_snd,
    ← F.map_comp, biprod.map_fst, biprod.map_snd, biprod.lift_fst_assoc, biprod.lift_snd_assoc]

lemma submod {S : ShortComplex A} (s : S.Splitting) (j : X ⟶ S.X₂)
    (k : S.X₁ ⟶ X) (hk : k ≫ j = S.f) :
    L.rk j = L S.X₁ + L.rk (j ≫ S.g) := by
  let t := k ≫ factorThruImage j
  have ht : t ≫ image.ι j = S.f := by dsimp [t]; rw [Category.assoc, image.fac, hk]
  let T := ShortComplex.mk t (image.ι j ≫ S.g) (by rw [← Category.assoc, ht, S.zero])

  have := s.shortExact.mono_f
  have : Mono t := mono_of_mono_fac ht
  have he : T.Exact := by
    rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero]
    let i := kernel.ι (image.ι j ≫ S.g)
    obtain ⟨a, ha⟩ := (show ContractsMiddle S from ⟨_, _, s.id⟩).lift (i ≫ image.ι j)
      (by rw [Category.assoc]; exact kernel.condition _)
    have hi : i = a ≫ t := (cancel_mono (image.ι j)).mp (by rw [Category.assoc, ht, ha])
    change i ≫ cokernel.π t = 0
    rw [hi, Category.assoc, cokernel.condition, comp_zero]
  have e : L.rk t + L.rk (image.ι j ≫ S.g) = _ := L.rk_add_rk he
  rw [L.rk_of_mono t, ← pre L (factorThruImage j), image.fac_assoc] at e
  exact (L.rk_eq_len_image j).trans e.symm

lemma homology (S : ShortComplex A) :
    L.rk S.f + L.rk S.g + L S.homology = L S.X₂ := by
  have h : L.rk S.iCycles + L.rk S.g = L S.X₂ := L.rk_add_rk
    ((ShortComplex.mk _ _ S.iCycles_g).exact_of_f_is_kernel S.cyclesIsKernel)
  have h' : L.rk S.toCycles + L.rk S.homologyπ = L S.cycles := L.rk_add_rk
    ((ShortComplex.mk _ _ S.toCycles_comp_homologyπ).exact_of_g_is_cokernel S.homologyIsCokernel)
  rw [L.rk_of_mono S.iCycles, ← h', L.rk_of_epi S.homologyπ,
    ← post L S.toCycles S.iCycles, S.toCycles_i, add_right_comm] at h
  exact h

end Measure

variable {M C : Type*} [Category* M] [Preadditive M] [Category* C] [Preadditive C]
  {F : M ⥤ C} [HasBinaryBiproducts M]

lemma Scene.draw (sc : Scene F) {K D X Y : M}
    {i : K ⟶ D} {p : D ⟶ Y} (h : Confl F i p) (f : X ⟶ Y) :
    ∃ (G : M) (g : G ⟶ D) (e : G ⟶ X), g ≫ p = e ≫ f ∧ Defl F e ∧ ∃ k, k ≫ g = i := by
  have := sc.add
  let l := biprod.lift (𝟙 X) f
  have hl : Infl F l := Infl.of_comp (g := biprod.fst) (by
    rw [biprod.lift_fst]; exact infl F _)
  obtain ⟨_, q, hq⟩ := sc.coker hl
  obtain ⟨G, u, hu, e, he, hue⟩ := sc.preimage hq ((defl F (𝟙 X)).map h.defl)
  refine ⟨G, u ≫ biprod.snd, e, ?_, he, ?_⟩
  · simpa [l] using hue =≫ biprod.snd
  · obtain ⟨k, hk⟩ := sc.lift_ker hu (i ≫ biprod.inr) (by simp [h.zero_assoc])
    exact ⟨k, by rw [← Category.assoc, hk]; simp⟩

variable [HasFiniteBiproducts M] [HasBinaryBiproducts C] {k : Kit F}

/-- Mobile test code for the packet piece `S`. -/
structure Code (k : Kit F) (S : ShortComplex M) where
  I : Type
  [fin : Fintype I]
  G : M
  /-- Marked measurement map. -/
  j : G ⟶ ⨁ fun _ : I => k.w
  /-- Balanced reference object. -/
  P : M
  color : k.color P
  lifted :
    ∃ (D K : M) (i : K ⟶ D) (p : D ⟶ S.X₂ ⊞ S.X₃)
      (g : G ⟶ D) (e : G ⟶ S.X₁ ⊞ S.X₂)
      (t : D ⟶ ⨁ fun _ : I => k.w),
      Confl F i p ∧ Infl F t ∧ Defl F e ∧ g ≫ p = e ≫ biprod.map S.f S.g ∧
      j = g ≫ t ∧ P = (K ⊞ S.X₂) ∧ ∃ a, a ≫ g = i

attribute [instance] Code.fin

variable {S : ShortComplex M}

theorem code_exists [HasZeroObject C] (h₂ : k.balanced S.X₂) (h₃ : k.balanced S.X₃) :
    Nonempty (Code k S) := by
  obtain ⟨h, D, ⟨hd, I, _, t, ht⟩, p, hp⟩ := k.balanceds.biprod h₂ h₃
  obtain ⟨K, i, hi⟩ := k.ker hp
  obtain ⟨G, g, e, hg, he, ha⟩ := k.toScene.draw hi (biprod.map S.f S.g)

  exact ⟨{
    I := I
    G := G
    j := g ≫ t
    P := K ⊞ S.X₂
    color := k.colors.biprod (k.color_confl_left hi hd h) h₂.1
    lifted := ⟨D, K, i, p, g, e, t, hi, ht, he, hg, rfl, rfl, ha⟩ }⟩

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

theorem Code.rank [F.Additive] {A : Type*} [Category* A] [Abelian A]
    {R : Type*} [AddCommMonoid R] [PartialOrder R]
    (c : Code k S) (L : Len A R) (H : C ⥤ A) [H.Additive] :
    L.rk ((F ⋙ H).map c.j) + L (S.map (F ⋙ H)).homology = L ((F ⋙ H).obj c.P) := by
  obtain ⟨D, K, i, p, g, e, t, hi, ht, he, hg, hj, hP, a, ha⟩ := c.lifted
  let F' := F ⋙ H
  have : Mono (F'.map t) := by
    have := ht.split; exact inferInstanceAs (Mono (H.map (F.map t)))
  have : Epi (F'.map e) := by
    have := he.split; exact inferInstanceAs (Epi (H.map (F.map e)))
  have h : L.rk (F'.map g) = L (F'.obj K) + L.rk (F'.map g ≫ F'.map p) := by
    obtain ⟨s⟩ := hi.splits'
    exact Measure.submod L (s.map H) (F'.map g) (F'.map a)
      ((F'.map_comp a g).symm.trans (congrArg F'.map ha))

  rw [hj, F'.map_comp, Measure.post, h, ← F'.map_comp, hg, F'.map_comp,
    Measure.pre, Measure.map_map, hP, L.len_iso (F'.mapBiprod _ _), L.len_biprod, add_assoc]
  exact congrArg _ (Measure.homology L (S.map F'))

end BSD.P4.Motion

/-!
### Rank invariants on the palette

An additive invariant of a ground object vanishing on all atoms of
the palette vanishes on the balanced span. We will use this both to
compare ranks at two cells, and separately in each variable of an
external product.
-/

namespace BSD.P4.Motion.span

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]

structure Additive (r : C → ℝ) : Prop where
  iso {X Y} : (X ≅ Y) → r X = r Y
  add : ∀ X Y, r (X ⊞ Y) = r X + r Y

variable {r t : C → ℝ}

lemma Additive.mul (hr : Additive r) (k : ℝ) : Additive (fun X => k * r X) where
  iso e := by rw [hr.iso e]
  add _ _ := by rw [hr.add, mul_add]

lemma Additive.mul' (hr : Additive r) (k : ℝ) : Additive (fun X => r X * k) where
  iso e := by rw [hr.iso e]
  add _ _ := by rw [hr.add, add_mul]

lemma Additive.sub (hr : Additive r) (ht : Additive t) :
    Additive (fun X => r X - t X) where
  iso e := by rw [hr.iso e, ht.iso e]
  add _ _ := by rw [hr.add, ht.add, add_sub_add_comm]

variable {P : ObjectProperty C}

lemma extend (hr : Additive r) (ht : Additive t) (h : ∀ X, P X → r X = t X)
    {X} (hx : span P X) : r X = t X :=
  sub_eq_zero.mp (hx _ (hr.sub ht).iso (hr.sub ht).add (fun _ hy => sub_eq_zero.mpr (h _ hy)))

variable {D : Type*} [Category* D]

lemma extend₂ [Preadditive D] [HasBinaryBiproducts D]
    {Q : ObjectProperty D} {r t : C → D → ℝ}
    (hr : ∀ Y, Additive (r · Y)) (hr' : ∀ X, Additive (r X))
    (ht : ∀ Y, Additive (t · Y)) (ht' : ∀ X, Additive (t X))
    (h : ∀ X Y, P X → Q Y → r X Y = t X Y)
    {X Y} (hx : span P X) (hy : span Q Y) : r X Y = t X Y :=
  extend (hr Y) (ht Y) (fun x hx' => extend (hr' x) (ht' x) (fun y => h x y hx') hy) hx

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

lemma additive_len [Abelian D] (L : Len D ℝ) (F : C ⥤ D) [F.Additive] :
    Additive (fun X => L (F.obj X)) where
  iso e := L.len_iso (F.mapIso e)
  add _ _ := by rw [L.len_iso (F.mapBiprod ..), L.len_biprod]

lemma Additive.congr (hr : Additive r) (h : ∀ X, r X = t X) : Additive t :=
  (funext h) ▸ hr

end BSD.P4.Motion.span

end
end OAI.NumberTheory.BirchSwinnertonDyer
