module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor

/-!
# Symmetric tensor functor descent
-/

public section
noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP.PreFun

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}

variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
variable {D : Sheet} [D.Tensor] (p : PreFun U C D) [p.Sym]

open Arr

/-- Naturality of splitting implies congruence under eventual equality. -/
theorem split_congr {X' Y'} (hx : Fits U X) (hy : Fits U Y)
    (h : ∀ᶠ i in (U : Filter ι), X i = X' i)
    (k : ∀ᶠ i in (U : Filter ι), Y i = Y' i) :
    p.split X Y = p.split X' Y' := by
  let f i := (X' i).id ⊚ (X i).id
  let g i := (Y' i).id ⊚ (Y i).id
  have hx' := hx.congr h
  have hy' := hy.congr k
  have hf : FitsArr U f := hx'.id.comp hx.id
  have hg : FitsArr U g := hy'.id.comp hy.id
  have e : p.arr f * p.arr g ⊚ p.split X Y =
      p.split X' Y' ⊚ p.arr (fun i => f i * g i) :=
    Sym.natural hf hg
  have ef : p.arr f = (p.ob X).id := by
    rw [← p.arr_id hx]
    exact p.arr_congr hf (h.mono fun i hi => by simp [f, hi])
  have eg : p.arr g = (p.ob Y).id := by
    rw [← p.arr_id hy]
    exact p.arr_congr hg (k.mono fun i hi => by simp [g, hi])
  have em : p.arr (fun i => f i * g i) = (p.ob (fun i => X' i * Y' i)).id := by
    rw [← p.arr_id (hx'.mul hy')]
    apply p.arr_congr (hf.mul hg)
    filter_upwards [h, k] with i h k
    simp [f, g, h, k, Ob.id_mul]
  have hs : (p.split X Y).tgt = p.ob X * p.ob Y := (Sym.split_on hx hy).tgt
  have hs' : (p.split X' Y').src = p.ob (fun i => X' i * Y' i) := (Sym.split_on hx' hy').src
  rwa [ef, eg, ← Ob.id_mul, em, id_comp hs, comp_id hs'] at e

variable [Small.{1} ι] [UPTheory]

private def sp (x y : (UP U C).Ob) : D.Arr := p.split (rep x) (rep y)

private theorem sp_ob (hx : Fits U X) (hy : Fits U Y) :
    p.sp (UP.ob U X) (UP.ob U Y) = p.split X Y :=
  p.split_congr (fits_rep _) (fits_rep _) (rep_ob hx) (rep_ob hy)

variable [∀ i, (C i).Reg] [p.Inverts]

private theorem sp_on (x y : (UP U C).Ob) :
    p.sp x y :ₒ p.desc.ob (x * y) ⟶ p.desc.ob x * p.desc.ob y := by
  obtain ⟨X, hx, rfl⟩ := ob_lift x
  obtain ⟨Y, hy, rfl⟩ := ob_lift y
  rw [p.sp_ob hx hy, ← ob_mul hx hy, p.desc_ob (hx.mul hy), p.desc_ob hx, p.desc_ob hy]
  exact Sym.split_on hx hy

private theorem natural (a b : (UP U C).Arr) :
    p.desc.arr a * p.desc.arr b ⊚ p.sp a.src b.src =
      p.sp a.tgt b.tgt ⊚ p.desc.arr (a*b) := by
  let P (a b : (UP U C).Arr) := p.desc.arr a * p.desc.arr b ⊚ p.sp a.src b.src =
    p.sp a.tgt b.tgt ⊚ p.desc.arr (a*b)
  have base {f g} (hf : FitsArr U f) (hg : FitsArr U g) : P (UP.arr U f) (UP.arr U g) := by
    unfold P
    rw [p.desc_arr hf, p.desc_arr hg, ← arr_mul hf hg, p.desc_arr (hf.mul hg),
      src_arr, src_arr, tgt_arr, tgt_arr, p.sp_ob hf.src hg.src, p.sp_ob hf.tgt hg.tgt]
    exact Sym.natural hf hg
  obtain ⟨s, f, hs, hf, ms, es⟩ := exists_fraction a
  obtain ⟨t, g, ht, hg, mt, et⟩ := exists_fraction b
  have h := base hs.fits ht.fits
  unfold P at h
  rw [ms, mt] at h
  apply (p.desc.iso_arr (hs.iso.mul ht.iso) (by wt)).epi.cancel
  · rw [src_comp, (p.sp_on ..).src]
    wt
  · wt
  rwₒ [comp_assoc, ← h, ← comp_assoc, ← comp_mul_comp, ← Map.arr_comp, ← Map.arr_comp,
    comp_assoc (p.sp _ _), ← Map.arr_comp, ← comp_mul_comp]
  change P (a ⊚ UP.arr U s) (b ⊚ UP.arr U t)
  rw [es, et]
  exact base hf hg

@[instance_reducible, instance]
def descSym : p.desc.Sym where
  dom_one := Map.dom_all ..
  dom_mul _ _ := Map.dom_all ..
  unit := p.unit
  split := p.sp
  unit_on := by
    rw [← ob_one U C, p.desc_ob fits_one]
    exact Sym.unit_on
  split_on := p.sp_on
  unit_iso := Sym.unit_iso
  split_iso x y _ _ := Sym.split_iso (fits_rep x) (fits_rep y)
  split_one_mul x _ := by
    obtain ⟨X, hx, rfl⟩ := ob_lift x
    rw [← ob_one U C, p.sp_ob fits_one hx, p.desc_ob hx]
    exact Sym.split_one_mul hx
  split_mul_one x _ := by
    obtain ⟨X, hx, rfl⟩ := ob_lift x
    rw [← ob_one U C, p.sp_ob hx fits_one, p.desc_ob hx]
    exact Sym.split_mul_one hx
  split_assoc x y z _ _ _ := by
    obtain ⟨X, hx, rfl⟩ := ob_lift x
    obtain ⟨Y, hy, rfl⟩ := ob_lift y
    obtain ⟨Z, hz, rfl⟩ := ob_lift z
    rw [p.desc_ob hx, p.desc_ob hz, ← ob_mul hx hy, ← ob_mul hy hz, p.sp_ob hx hy,
      p.sp_ob hy hz, p.sp_ob (hx.mul hy) hz, p.sp_ob hx (hy.mul hz)]
    exact Sym.split_assoc hx hy hz
  natural a b _ _ _ _ := p.natural a b
  swap x y _ _ := by
    obtain ⟨X, hx, rfl⟩ := ob_lift x
    obtain ⟨Y, hy, rfl⟩ := ob_lift y
    rw [p.desc_ob hx, p.desc_ob hy, p.sp_ob hx hy, p.sp_ob hy hx,
      ← arr_swap hx hy, p.desc_arr (hx.swap hy)]
    exact Sym.swap hx hy

theorem desc_unit : p.desc.unit = p.unit := by rfl

theorem desc_split (hx : Fits U X) (hy : Fits U Y) :
    p.desc.split (UP.ob U X) (UP.ob U Y) = p.split X Y :=
  p.sp_ob hx hy

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP.PreFun
