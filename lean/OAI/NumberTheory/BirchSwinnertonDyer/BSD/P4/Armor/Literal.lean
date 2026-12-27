module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Overflow
public import OAI.NumberTheory.BirchSwinnertonDyer.Tape
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Directed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor.Cost

/-!
# Lifting cells to entire rolls

Simultaneous realization of a grain matrix on the complex-analytic and
finite-precision reduction sides. For reduction, a finite-window
action on each bounded tail suffices, using AB5 to pass to the whole tape.
The analytic realization uses one specific family cost estimate on real
cells (~weight zero), transferring through complexification via
`weight_complex`. Depth lag absorbs the cone charge. Thus the matrix
satisfies the growth criterion for being an actual dock arrow.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSDSpec Laurent Ports

variable {P : Plaza} {L : Alphabet P} {C : Chamber L} {D : Dock C.Z}

namespace Literal

variable {X Y : Reel C D} {K : ℤ} {r : ℝ} {N : ℕ}
variable (g : ∀ i j, (X.slot i).Map (Y.slot j))

section Arch
open scoped Weights
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol

theorem cast_cost {X Y X' Y' : C.Z.C} (hx : X = X') (hy : Y = Y') (f : X ⟶ Y) :
    ocost (eqToHom hx.symm ≫ f ≫ eqToHom hy) = ocost f := by
  cases hx; cases hy; simp

/-- Complexification of a matrix of controlled cost sending depths ≥ k
into depths ≥ k − K yields an archimedean constant-series arrow. -/
theorem arch
    (hc : ∀ i j, Overflow.Cost N r (X.d i) (Y.d j) (g i j))
    (hv : ∀ i j, Y.d j < X.d i - K → (g i j).arch = 0) :
    ∃ f : X.room ⟶ Y.room,
      (∀ j i, eqToHom (X.fits i) ≫ D.entry f j i 0 =
        C.cplx.map (g i j).arch ≫ eqToHom (Y.fits j)) ∧
      (∀ j i n, D.entry f j i (n+1) = 0) := by
  let M := fun j i (n : ℕ) =>
    if n = 0 then eqToHom (X.fits i).symm ≫ C.cplx.map (g i j).arch ≫ eqToHom (Y.fits j)
    else 0
  suffices h : Grows (D.record X.room) (D.record Y.room) M 0 0 1 by
    obtain ⟨f,hf⟩ := D.full X.room Y.room M _ _ _ h
    refine ⟨f, fun j i => ?_, fun j i n => by simp [hf, M]⟩
    simp [hf, M]
  refine ⟨le_rfl, zero_lt_one, fun t => ?_⟩
  have h := (cost_iff (ι := X.ι × Y.ι) (r := fun _ => r)
    (x := fun i => X.d i.1) (y := fun i => Y.d i.2) (F := fun i => g i.1 i.2)).mp
    ⟨N, fun i => hc i.1 i.2⟩
  obtain ⟨G,hG⟩ := weight_iff.mp (weight_complex C h)
  rw [weigh_iff, weight_iff]
  refine ⟨Growth.const K + G.comp (Growth.const r + Growth.id), ?_⟩
  rintro ⟨i,j,_|n⟩ t' ht
  swap
  · simp [M]
  simp only [M, _root_.ite_true]
  rw [cast_cost (X.fits i) (Y.fits j)]
  by_cases he : Y.d j < X.d i - K
  · rw [hv i j he, Functor.map_zero, ocost_zero]; exact bot_le
  apply le_trans _ (hG (i,j) t' ht)
  apply ocost_mono
  simp only [Nat.cast_zero, lg_eq_ell, ell_zero, add_zero, mul_zero, sub_zero,
    zero_add, Growth.add_apply, Growth.comp_apply, Growth.const_apply, Growth.id_apply]
  rw [← add_assoc (charge ..)]
  apply le_add_of_nonneg_of_le
  · simp only [charge, neg_zero, Real.exp_zero, one_mul, max_self, div_one]
    rw [neg_add_eq_sub, sub_nonneg]
    refine max_le (?_ : (X.d i : ℝ) - Y.d j ≤ |(K : ℝ)|) (abs_nonneg _)
    apply le_trans _ (le_abs_self _)
    exact_mod_cast show X.d i - Y.d j ≤ K by omega
  · apply G.mono
    rw [add_assoc |r| (ell _)]
    calc
      _ ≤ |r| + |ell (X.d i) + ell (Y.d j)| + t' :=
        add_le_add_left (by simpa using abs_add_le |r| _) _
      _ ≤ _ := by rw [add_assoc]; exact add_le_add_right (le_max_right _ _) _

end Arch

/-! Reduction matrix: define on each bounded tail by rows finite there;
then glue, using AB5 and exhaustion of the reel. -/

section Reduction

variable (p : Nat.Primes) (n : ℕ)

abbrev depth (X : Reel C D) (k : ℤᵒᵈ) : Subobject (X.tape p n) :=
  X.depth p n k.ofDual

theorem mono_depth : Monotone (depth p n X) :=
  fun _ _ h => deep_iff.mp (deep_above.mono h)

theorem sup_depth : ⨆ k, depth p n X k = ⊤ := by
  let S := ⨆ k, depth p n X k
  have hh : S.proj = 0 := by
    apply X.exhaust
    intro k
    rw [comp_zero, ← Subobject.image_le_kernel_iff, ← Subobject.pull_bot,
      Subobject.pull_proj_bot]
    exact le_iSup (depth p n X) (OrderDual.toDual k)
  change S = ⊤
  rw [← Subobject.pull_proj_bot S, hh, Subobject.pull_zero]

theorem deep_depth (k) : Deep k.ofDual (depth p n X k).arrow := by
  rw [deep_iff, imageSubobject_mono, Subobject.mk_arrow]

variable {p n} {U V : P.Δ}

def Related (x : U ⟶ X.tape p n) (y : U ⟶ Y.tape p n) : Prop :=
  ∀ j, ∃ s : Finset X.ι,
    (∀ i ∉ s, x ≫ X.read p n i ≫ (g i j).red p n = 0) ∧
    y ≫ Y.read p n j = ∑ i ∈ s, x ≫ X.read p n i ≫ (g i j).red p n

theorem related {k} {x : U ⟶ X.tape p n} (hx : Deep k x)
    (hv : ∀ i j, Y.d j < X.d i - K → g i j = 0) :
    ∃ y, Related g x y := by
  let s j := window X k (Y.d j + K + 1)
  obtain ⟨y, hy⟩ := Y.writes p n (k-K)
    (fun j => ∑ i ∈ s j, x ≫ X.read p n i ≫ (g i j).red p n)
    (fun j hj => Finset.sum_eq_zero fun i hi => by
      obtain ⟨_,_⟩ := mem_window.mp hi
      change Y.d j < k - K at hj
      omega)
  refine ⟨y, fun j => ⟨s j, fun i hi => ?_, hy j⟩⟩
  by_cases h : X.d i < k
  · rw [← Category.assoc, hx i h, zero_comp]
  · rw [hv i j, Grain.Map.red_zero, comp_zero, comp_zero]
    by_contra! hh
    exact hi (mem_window.mpr ⟨by omega, by omega⟩)

section
variable {g} {x : U ⟶ X.tape p n} {y z : U ⟶ Y.tape p n}

theorem Related.finsum (h : Related g x y) (j) :
    y ≫ Y.read p n j = ∑ᶠ i, x ≫ X.read p n i ≫ (g i j).red p n := by
  obtain ⟨s,ho,hs⟩ := h j
  rw [hs]
  symm
  apply finsum_eq_sum_of_support_subset
  intro i hi
  by_contra hn
  exact hi (ho i hn)

theorem Related.uniq (h : Related g x y) (h' : Related g x z) : y = z :=
  Y.separates p n y z fun j => (h.finsum j).trans (h'.finsum j).symm

theorem Related.pre (h : Related g x y) (a : V ⟶ U) :
    Related g (a ≫ x) (a ≫ y) := by
  intro j
  obtain ⟨s,ho,hs⟩ := h j
  refine ⟨s, fun i hi => by rw [Category.assoc, ho i hi, comp_zero], ?_⟩
  rw [Category.assoc, hs, Preadditive.comp_sum]
  simp only [Category.assoc]

end

variable (p n)

theorem reduction (hv : ∀ i j, Y.d j < X.d i - K → g i j = 0) :
    ∃ f : X.tape p n ⟶ Y.tape p n,
      ∀ k (U) (x : U ⟶ X.tape p n), Deep k x → Related g x (x ≫ f) := by
  choose y hy using fun k => related g (deep_depth p n k) hv
  obtain ⟨f,hf⟩ := Subobject.glue_exists (mono_depth p n) (sup_depth p n) y
    (fun {k l} h => by
      have e := (hy l).pre (Subobject.ofLE _ _ (mono_depth p n h))
      rw [Subobject.ofLE_arrow] at e
      exact e.uniq (hy k))
  refine ⟨f, fun k U x hx => ?_⟩
  let k' := OrderDual.toDual k
  have h : (depth p n X k').Factors x :=
    Subobject.image_le_iff.mp (deep_iff.mp hx)
  rw [← Subobject.factorThru_arrow _ x h, Category.assoc, hf]
  exact (hy _).pre _

end Reduction

end Literal

public section

variable {X Y : Reel C D} {K : ℤ} {r : ℝ} {N : ℕ}

/-- Turn a grain matrix of controlled cost with bounded depth lag into a Roll. -/
theorem roll_exists (g : ∀ i j, (X.slot i).Map (Y.slot j))
    (hc : ∀ i j, Overflow.Cost N r (X.d i) (Y.d j) (g i j))
    (hv : ∀ i j, Y.d j < X.d i - K → g i j = 0) :
    ∃ F : Roll X Y, ∀ i j, F.entry j i = g i j := by
  have h i j (hj : Y.d j < X.d i - K) : (g i j).arch = 0 := by
    rw [hv i j hj]; rfl
  obtain ⟨f, he, hf⟩ := Literal.arch g hc h
  choose t ht using fun p n => Literal.reduction g p n hv
  exact ⟨{
    entry j i := g i j
    lower k := ⟨k-K, fun j i hi hj => h i j (by omega)⟩
    higher l := ⟨l+K, fun j i hi hj => h i j (by omega)⟩
    map := t
    literal p n k _ x j hx := by
      rw [← Category.assoc]; exact ht p n k _ x hx j
    arch := f
    arch_entry := he
    arch_const := hf
  }, fun _ _ => rfl⟩

/-- If tidy tape maps for `p ∈ S` have cells lifting to common grain maps
of controlled cost, and the tape maps respect depths (up to lag) at even
one `p₀ ∈ S` to all precisions, then they are actual reductions of a single
Roll, also respecting that lag. -/
theorem literal {S : Finset Nat.Primes} {p₀} (hp : p₀ ∈ S)
    (f : ∀ p n, X.tape p n ⟶ Y.tape p n)
    (ht : ∀ p n, p ∈ S → Tidy (f p n))
    (hl : ∀ k n, Sends (f p₀ n) k (k-K))
    (hc : ∀ i j, ∃ g : (X.slot i).Map (Y.slot j),
      Overflow.Cost N r (X.d i) (Y.d j) g ∧
      ∀ p n, p ∈ S → cell (f p n) i j = g.red p n) :
    ∃ F : Roll X Y, (∀ p n, p ∈ S → F.map p n = f p n) ∧
      (∀ i j, Y.d j < X.d i - K → (F.entry j i).arch = 0) ∧
      (∀ i j, Overflow.Cost N r (X.d i) (Y.d j) (F.entry j i)) := by
  choose g hg he using hc
  have hv i j (hj : Y.d j < X.d i - K) : g i j = 0 :=
    Grain.Map.red_ext p₀ fun n => by
      rw [← he _ _ _ _ hp]
      exact (hl _ n).cell_eq_zero le_rfl hj
  obtain ⟨F,hF⟩ := roll_exists g hg hv
  refine ⟨F, fun p n h => (F.tidy p n).ext (ht p n h) (fun i j => ?_), ?_, ?_⟩
  · rw [Roll.cell, hF, he i j p n h]
  · intro i j hj
    rw [hF, hv i j hj]
    rfl
  · intro i j
    rw [hF]
    exact hg i j

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor
