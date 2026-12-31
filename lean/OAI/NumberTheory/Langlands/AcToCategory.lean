module

public import Mathlib.CategoryTheory.Abelian.Basic
public import OAI.NumberTheory.Langlands.IsAbelian

/-! Bridge: view `C : Ac` as a Mathlib category. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory Limits
open scoped Ac

variable {C : Ac} {X Y Z : C}

instance : SmallCategory C where
  Hom := Mor
  id := aid
  comp := Mor.seq
  id_comp := Mor.aid_seq
  comp_id := Mor.seq_aid
  assoc := Mor.seq_assoc

instance : Preadditive C where
  homGroup X Y := show AddCommGroup (Mor X Y) from inferInstance
  add_comp _ _ _ := Mor.add_seq
  comp_add _ _ _ := Mor.seq_add

instance : HasZeroObject C :=
  ⟨0, (IsZero.iff_id_eq_zero _).mpr (Mor.aid_zero C)⟩

instance : HasBinaryBiproducts C :=
  ⟨fun X Y => hasBinaryBiproduct_of_total
    ⟨bip X Y, bip.fst, bip.snd, bip.inl, bip.inr,
      bip.inl_fst X Y, bip.inl_snd X Y, bip.inr_fst X Y, bip.inr_snd X Y⟩ (bip.total X Y)⟩

instance : HasFiniteProducts C := hasFiniteProducts_of_has_binary_and_terminal

variable {f : Mor X Y} {g : Mor Y Z}

abbrev Mor.cat (f : Mor X Y) : X ⟶ Y := f
abbrev Mor.ofCat (f : X ⟶ Y) : Mor X Y := f

theorem Mor.mono_cat : Mono f.cat ↔ f.CancelRight :=
  ⟨fun h _ _ _ => h.right_cancellation _ _, fun h => ⟨fun _ _ he => h he⟩⟩

theorem Mor.epi_cat : Epi f.cat ↔ f.CancelLeft :=
  ⟨fun h _ _ _ => h.left_cancellation _ _, fun h => ⟨fun _ _ he => h he⟩⟩

noncomputable def KernelA.isLimit (h : KernelA f g) :
    IsLimit (KernelFork.ofι (f := g.cat) f.cat h.zero) :=
  have := Mor.mono_cat.mpr h.cancel
  KernelFork.IsLimit.ofι' _ _ fun k hk =>
    let hh := (h.kernel k hk).exists
    ⟨_, hh.choose_spec⟩

theorem KernelA.of_isLimit {z : f ≫ₐ g = 0}
    (h : IsLimit (KernelFork.ofι (f := g.cat) f.cat z)) : KernelA f g :=
  .of_cancel (Mor.mono_cat.mp (mono_of_isLimit_fork h)) z fun _ k hk =>
    let w := KernelFork.IsLimit.lift' h k hk
    ⟨w.1, w.2⟩

noncomputable def CokernelA.isColimit (h : CokernelA f g) :
    IsColimit (CokernelCofork.ofπ (f := f.cat) g.cat h.zero) :=
  have := Mor.epi_cat.mpr h.cancel
  CokernelCofork.IsColimit.ofπ' _ _ fun k hk =>
    let hh := (h.cokernel k hk).exists
    ⟨_, hh.choose_spec⟩

theorem CokernelA.of_isColimit {z : f ≫ₐ g = 0}
    (h : IsColimit (CokernelCofork.ofπ (f := f.cat) g.cat z)) : CokernelA f g :=
  .of_cancel (Mor.epi_cat.mp (epi_of_isColimit_cofork h)) z fun _ k hk =>
    let w := CokernelCofork.IsColimit.desc' h k hk
    ⟨w.1, w.2⟩

@[instance_reducible] def Ac.IsAbelian.abelian (h : C.IsAbelian) : Abelian C where
  toPreadditive := inferInstance
  normalMonoOfMono f hf :=
    let ⟨Q, q, hq⟩ := h.normalMono (f := f) (Mor.mono_cat.mp hf)
    ⟨Q, q, hq.zero, hq.ker.isLimit⟩
  normalEpiOfEpi f hf :=
    let ⟨K, k, hk⟩ := h.normalEpi (f := f) (Mor.epi_cat.mp hf)
    ⟨K, k, hk.zero, hk.coker.isColimit⟩
  has_finite_products := inferInstance
  has_kernels := ⟨fun f =>
    let ⟨_, _, hk⟩ := h.kernel f
    HasLimit.mk ⟨_, hk.isLimit⟩⟩
  has_cokernels := ⟨fun f =>
    let ⟨_, _, hq⟩ := h.cokernel f
    HasColimit.mk ⟨_, hq.isColimit⟩⟩

instance [Abel C] : Abelian C := C.isAbelian.abelian

end OAI.NumberTheory.Langlands
