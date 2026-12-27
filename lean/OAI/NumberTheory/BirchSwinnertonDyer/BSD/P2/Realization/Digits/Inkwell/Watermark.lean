module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Inkwell.Canvas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.AdicDenom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.NeatSnapshot


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Inkwell

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits
open Probe Probe.RAb
open scoped ENNReal

open P3 P3.Vol P3.Support SharedCat

variable {R : Realization} (f : Word R)

def plus : R.Wmod 0 ⟶ f.asHom.enlarged.disc := Form.srcMap f.asHom.enlargeL
def minus : R.Wmod 0 ⟶ f.asHom.enlarged.disc := Form.srcMap f.asHom.enlargeR

/-- Evaluate `f(x)-y` on the pair lattice. -/
def residue : Tile R 0 ⟶ f.asHom.enlarged.disc :=
  (biproduct.π _ false ≫ plus f) - (biproduct.π _ true ≫ minus f)

theorem residue_kernel : disc f = kernelSubobject (residue f) := by
  refine eq_of_forall_le_iff fun S => ?_
  rw [disc, ← Subobject.push_arrow_top S, Subobject.push_top,
    Subobject.image_le_kernel_iff, ← Subobject.push_le_iff_le_pull,
    ← Subobject.image_comp, image_le_graphRel]
  conv_rhs => rw [← cancel_mono f.asHom.enlarged.incl, residue, Category.assoc,
    Preadditive.sub_comp, Preadditive.comp_sub, zero_comp, sub_eq_zero]
  simp only [Category.assoc, powerMap_π_assoc, powerMap_π]
  have l : plus f ≫ f.asHom.enlarged.incl = R.wincl ≫ (arch R f).asHom.hom :=
    f.asHom.enlargeL_embedded
  have r : minus f ≫ f.asHom.enlarged.incl = R.wincl := f.asHom.enlargeR_embedded
  rw [l,r]

theorem residue_sat {n : ℕ} (hn : 0 < n) :
    (disc f).pull (n • 𝟙 (Tile R 0)) = disc f := by
  have := (f.asHom.enlarged.tf_disc n hn).mono
  rw [residue_kernel, ← Subobject.kernel_comp]
  have comm :
      (n • 𝟙 (Tile R 0)) ≫ residue f = residue f ≫ (n • 𝟙 _) := by
    rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]
  rw [comm]
  refine eq_of_forall_le_iff fun S => ?_
  rw [Subobject.le_kernel_iff, Subobject.le_kernel_iff]
  conv_rhs => rw [← cancel_mono (n • 𝟙 _), Category.assoc, zero_comp]

/-- Projection to finite coefficients, on pairs. -/
abbrev castTile (R : Realization) (m : ℕ) : Tile R 0 ⟶ Tile R m :=
  powerMap Bool (R.trans (dvd_zero m))

theorem castTile_exact (R : Realization) (m : ℕ) :
    kernelSubobject (castTile R m) =
      imageSubobject (m • 𝟙 (Tile R 0)) := by
  have h : m • 𝟙 (Tile R 0) = powerMap Bool (m • 𝟙 (R.Wmod 0)) := by
    refine biproduct.hom_ext _ _ fun j => ?_
    rw [powerMap_π, Preadditive.nsmul_comp, Category.id_comp,
      Preadditive.comp_nsmul, Category.comp_id]
  rw [h]
  exact (powerMap_exact _ _
    ((ShortComplex.exact_iff_image_eq_kernel _).mp (R.trans_exact (dvd_zero m)))).symm

theorem pull_snap (m : ℕ) :
    (snap m f).pull (castTile R m) =
      imageSubobject (m • 𝟙 (Tile R 0)) ⊔ disc f := by
  rw [snap, ← castTile_exact, Subobject.pull_push]

private theorem residue_snap (m : ℕ) :
    (snap m f).pull (castTile R m) ≤ kernelSubobject (residue f ≫ Adic.mk m _) := by
  rw [pull_snap]
  refine sup_le (Subobject.image_le_kernel_iff.mpr ?_) ?_
  · rw [Preadditive.nsmul_comp, Category.id_comp, ← Preadditive.comp_nsmul,
      Adic.nsmul_mk, comp_zero]
  · rw [Subobject.le_kernel_iff, ← Category.assoc,
      Subobject.le_kernel_iff.mp (residue_kernel f).le, zero_comp]

theorem all_snap (p : Nat.Primes) :
    disc f = ⨅ n : ℕ, (snap (p.val^(n+1)) f).pull (castTile R _) := by
  refine le_antisymm (le_iInf fun _ => by rw [pull_snap]; exact le_sup_right) ?_
  rw [residue_kernel, Subobject.le_kernel_iff]
  refine (f.asHom.enlarged.separated p).hom_ext ?_
  rintro (_|n)
  · have h : Adic.mk 1 f.asHom.enlarged.disc = 0 := by
      simpa only [one_smul] using Adic.nsmul_mk 1 f.asHom.enlarged.disc
    rw [pow_zero, h, zero_comp, comp_zero]
  · rw [zero_comp, Category.assoc, ← Subobject.le_kernel_iff]
    exact iInf_le_of_le n (residue_snap ..)

theorem toDisc (p : Nat.Primes)
    (hp : ∀ n : ℕ, (Paint R _).Good (snap (p.val^(n+1)) f)) :
    R.paint.disc.Good (disc f) := by
  rw [all_snap f p]
  exact PPSystem.good_iInf fun n => (R.paint.descends _ _).mp (hp n)

/-! ## Using the digit estimates -/

open Filter
open scoped ERankMetric

def slab : Slab (Tile R 0) where
  B := cell R
  mono := mono_cell R
  add := add_cell R
  tiny := tiny_cell R
  scale := scale_cell R
  H := (disc f).part
  group := (disc f).isGroup_part
  sat hn := by rw [← Subobject.part_pull, residue_sat f hn]
  bill := fee f
  fin := ENNReal.ofReal_ne_top
  grow := graph_growth

theorem slab_snap (q : ℕ) :
    (snap q f).part = (slab f).H.image (castTile R q) :=
  Subobject.part_push ..

def window {q : ℕ} (hq : 0 < q) : Window (slab f) (Tile R q) q where
  pos := hq
  π := castTile R q
  exact := by
    have e := congrArg Subobject.part (castTile_exact R q)
    rw [Subobject.part_kernel, Subobject.part_image] at e
    exact e
  size := by
    rw [← slab_snap f, ← esize_eq]
    have : NeZero q := ⟨hq.ne'⟩
    exact size_snap q f

variable {m q : ℕ}

def tryAt (hm : 0 < m) (J : Bin R m) : Attempt (slab f) (Tile R m) m where
  toWindow := window f hm
  J := J.part
  group := J.isGroup_part

theorem gap (hm : 0 < m) (J : Bin R m) :
    edist (snap m f) J = (tryAt f hm J).a + (tryAt f hm J).b := by
  rw [edist_eq_edefect_add]
  change erk ((snap m f).arrow ≫ J.proj) + erk (J.arrow ≫ (snap m f).proj) = _
  rw [erk_proj_eq, erk_proj_eq, slab_snap f]
  rfl

theorem fixed (hq : 1 < q)
    (μ : ℕ → ℕ) (J : ∀ i, Bin R (μ i))
    (hg : ∀ i, (Paint R _).Good (J i))
    (hm : Tendsto μ atTop atTop) (hj : CloseTo μ (fun _ => snap _ f) J)
    (cop : ∃ᶠ i in atTop, (μ i).Coprime q) :
    (Paint R q).Good (snap q f) := by
  have hp : 0 < q := Nat.zero_lt_of_lt hq
  have : NeZero q := ⟨hp.ne'⟩
  refine paint_of_cuts _ fun ε he => ?_
  obtain ⟨i,hi,k,hk,len,bd⟩ := (cop.and_eventually
    (eventually_long (g := fun i => edist (snap (μ i) f) (J i)) hq hm hj (slab f).extra_fin he)).exists
  have hm' : 0 < μ i := lt_of_lt_of_le (by positivity) len
  let A := tryAt f hm' (J i)
  let r := (q:ℝ)^k/3
  refine ⟨(J i).pull (castTile R _), r, (R.paint.descends _ _).mp (hg i), by unfold r; positivity, ?_⟩
  rw [Subobject.part_pull, slab_snap f]
  rw [gap f hm'] at bd
  have nz : (k:ℝ≥0∞) ≠ 0 := by positivity
  constructor <;> apply (ENNReal.mul_le_mul_iff_right nz (by simp)).mp
  · exact (A.outer (window f hp) hq k len).trans ((add_le_add_left le_add_self _).trans bd)
  · exact (A.inner (window f hp) hi k).trans ((add_le_add_left le_self_add _).trans bd)

theorem descent (h : Shadows (fun _ _ A => (Paint R _).Good A) f) : Standard f := by
  obtain ⟨r,k,J,hg,hm,hj⟩ := h
  obtain ⟨p,hp⟩ : ∃ p : Nat.Primes, ∃ᶠ i in atTop, (r i).val ≠ p.val := by
    have alt : ∃ᶠ i in atTop, (r i).val ≠ 2 ∨ (r i).val ≠ 3 :=
      (Eventually.of_forall (fun _ => by omega)).frequently
    rcases frequently_or_distrib.mp alt with h|h
    · exact ⟨⟨2,Nat.prime_two⟩,h⟩
    · exact ⟨⟨3,Nat.prime_three⟩,h⟩
  refine toArch (toDisc f p (fun n => ?_))
  have hq : 1 < p.val^(n+1) := one_lt_pow₀ p.prop.one_lt (by omega)
  refine fixed f hq _ J hg hm hj (hp.mono fun i e => ?_)
  exact ((Nat.coprime_primes (r i).prop p.prop).mpr e).pow _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Inkwell
