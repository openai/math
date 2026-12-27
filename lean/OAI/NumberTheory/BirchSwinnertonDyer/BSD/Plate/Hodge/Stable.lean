module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Project
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Mixed Hodge subobjects

A subspace is stable for both sets of Deligne operators iff the induced
filtrations give a mixed Hodge structure on the subspace, iff they do on
the quotient. The key is a pair of projections giving the opposed
decomposition modulo lower weight.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function
open scoped TensorProduct

namespace BSD.Plate.Hodge

variable {V X Y Z : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]
variable {H : Hodge V} {K : Hodge X} {L : Hodge Y} {M : Hodge Z}

variable {s t : Submodule ℂ V}

theorem Stable.swap (hs : H.Stable s) : H.swap.Stable s :=
  ⟨hs.swap_op, hs.op⟩

theorem Stable.proj (hs : H.Stable s) (P) : ∀ ⦃x⦄, x ∈ s → H.proj P x ∈ s :=
  hs.op _

theorem stable_top (H : Hodge V) : H.Stable ⊤ :=
  ⟨fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩

theorem stable_bot (H : Hodge V) : H.Stable ⊥ := by
  constructor <;> simp

theorem Stable.inf (hs : H.Stable s) (ht : H.Stable t) : H.Stable (s ⊓ t) where
  op _ _ hx := ⟨hs.op _ hx.1, ht.op _ hx.2⟩
  swap_op _ _ hx := ⟨hs.swap_op _ hx.1, ht.swap_op _ hx.2⟩

theorem Stable.sup (hs : H.Stable s) (ht : H.Stable t) : H.Stable (s ⊔ t) where
  op _ _ hx := by
    obtain ⟨_,hu,_,hv,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,hs.op _ hu,_,ht.op _ hv,rfl⟩
  swap_op _ _ hx := by
    obtain ⟨_,hu,_,hv,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,hs.swap_op _ hu,_,ht.swap_op _ hv,rfl⟩

theorem stable_iInf {α : Sort*} (s : α → Submodule ℂ V) (hs : ∀ i, H.Stable (s i)) :
    H.Stable (⨅ i, s i) where
  op _ _ hx := (Submodule.mem_iInf s).mpr fun i ↦ (hs i).op _ ((Submodule.mem_iInf s).mp hx i)
  swap_op _ _ hx := (Submodule.mem_iInf s).mpr fun i ↦ (hs i).swap_op _ ((Submodule.mem_iInf s).mp hx i)

theorem stable_iSup {α : Sort*} (s : α → Submodule ℂ V) (hs : ∀ i, H.Stable (s i)) :
    H.Stable (⨆ i, s i) where
  op a := show (⨆ i, s i) ≤ (⨆ i, s i).comap (H.op a) from
    iSup_le fun i _ hx ↦ (le_iSup s i) ((hs i).op a hx)
  swap_op a := show (⨆ i, s i) ≤ (⨆ i, s i).comap (H.swap.op a) from
    iSup_le fun i _ hx ↦ (le_iSup s i) ((hs i).swap_op a hx)

theorem Good.stable_w (h : H.Good) (n : ℤ) : H.Stable (H.W n) where
  op _ _ := h.op_w _ n _
  swap_op _ _ := h.swap.op_w _ n _
namespace Filtered

variable {f : V →ₗ[ℂ] X}

theorem stable_map (h : H.Filtered K f) (hH : H.Good) (hK : K.Good)
    (hs : H.Stable s) : K.Stable (s.map f) where
  op a := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_, hs.op a hx, (h.op hH hK a x).symm⟩
  swap_op a := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_, hs.swap_op a hx, (h.swap.op hH.swap hK.swap a x).symm⟩

theorem stable_comap (h : H.Filtered K f) (hH : H.Good) (hK : K.Good)
    {s : Submodule ℂ X} (hs : K.Stable s) : H.Stable (s.comap f) where
  op a x hx := by
    rw [Submodule.mem_comap, ← h.op hH hK]
    exact hs.op a hx
  swap_op a x hx := by
    rw [Submodule.mem_comap, ← h.swap.op hH.swap hK.swap]
    exact hs.swap_op a hx

theorem stable_range (h : H.Filtered K f) (hH : H.Good) (hK : K.Good) :
    K.Stable (LinearMap.range f) := by
  rw [LinearMap.range_eq_map]
  exact h.stable_map hH hK H.stable_top

theorem stable_ker (h : H.Filtered K f) (hH : H.Good) (hK : K.Good) :
    H.Stable (LinearMap.ker f) :=
  h.stable_comap hH hK K.stable_bot

end Filtered

theorem Stable.dualAnnihilator (hs : H.Stable s) (h : H.Good) :
    H.dual.Stable s.dualAnnihilator where
  op a y hy := (Submodule.mem_dualAnnihilator _).mpr fun x hx ↦
    (h.op_dual a y x).trans ((Submodule.mem_dualAnnihilator _).mp hy _ (hs.op _ hx))
  swap_op a y hy := (Submodule.mem_dualAnnihilator _).mpr fun x hx ↦
    (h.swap.op_dual a y x).trans ((Submodule.mem_dualAnnihilator _).mp hy _ (hs.swap_op _ hx))

theorem Stable.dualCoannihilator {s : Submodule ℂ (Module.Dual ℂ V)}
    (hs : H.dual.Stable s) (h : H.Good) : H.Stable s.dualCoannihilator where
  op a x hx := (Submodule.mem_dualCoannihilator _).mpr fun y hy ↦
    (h.pairs_dual.op h.dual a x y).trans
      ((Submodule.mem_dualCoannihilator _).mp hx _ (hs.op _ hy))
  swap_op a x hx := (Submodule.mem_dualCoannihilator _).mpr fun y hy ↦
    (h.swap.pairs_dual.op h.swap.dual a x y).trans
      ((Submodule.mem_dualCoannihilator _).mp hx _ (hs.swap_op _ hy))

theorem Good.stable_dualAnnihilator_iff (h : H.Good) :
    H.dual.Stable s.dualAnnihilator ↔ H.Stable s := by
  refine ⟨fun hs ↦ ?_, fun hs ↦ hs.dualAnnihilator h⟩
  simpa only [Subspace.dualAnnihilator_dualCoannihilator_eq] using hs.dualCoannihilator h

/-! ## Projections modulo lower weight -/

def cut (H : Hodge V) (p : ℤ) : Module.End ℂ V :=
  H.proj fun _ q ↦ p ≤ q

theorem Stable.cut (hs : H.Stable s) (p) : ∀ ⦃x⦄, x ∈ s → H.cut p x ∈ s := hs.proj _

theorem Good.cut_mem (h : H.Good) (p x) : H.cut p x ∈ H.F p := h.proj_f p x

theorem Good.cut_w (h : H.Good) (p) {n x} (hx : x ∈ H.W n) :
    H.cut p x ∈ H.W n :=
  h.proj_preserves_w _ n _ hx

theorem Good.sub_cut (h : H.Good) (n p) :
    ∀ x ∈ H.W n, x - H.cut p x ∈ H.W (n-1) ⊔ H.G (n+1-p) := by
  refine h.induction_w ?_ ?_
  · intro m q mn x hx
    by_cases e : p ≤ q
    · rw [cut, h.proj_pos hx e, sub_self]
      exact Submodule.zero_mem _
    rw [cut, h.proj_neg hx e, sub_zero]
    rcases mn.lt_or_eq with lt|rfl
    · exact Submodule.mem_sup_left (h.w_mono (by omega : m ≤ n-1) hx.1)
    · have hg := h.g_anti (by omega : m+1-p ≤ m-q)
      exact ((h.side_mod m q).trans (sup_le_sup le_rfl (inf_le_right.trans hg))) hx.2.2
  · intro _ _ hu hv
    rw [map_add, add_sub_add_comm]
    exact Submodule.add_mem _ hu hv

theorem Good.cut_residue (h : H.Good) (p) {n x} (hx : x ∈ H.W n) :
    x - (H.cut p x + H.swap.cut (n+1-p) x) ∈ H.W (n-1) := by
  refine h.sep n p ⟨⟨?_,?_⟩, (H.W n).sub_mem hx ((H.W n).add_mem
    (h.cut_w _ hx) (h.swap.cut_w _ hx))⟩
  · rw [add_comm, ← sub_sub]
    refine Submodule.sub_mem _ ?_ (Submodule.mem_sup_right (h.cut_mem p x))
    simpa using h.swap.sub_cut n (n+1-p) x hx
  · rw [← sub_sub]
    exact Submodule.sub_mem _ (h.sub_cut n p x hx)
      (Submodule.mem_sup_right (h.swap.cut_mem _ x))

/-! ## Transfer to subspaces -/

variable {u : V → X}

theorem Reflects.regular (h : H.Reflects K u) (hK : K.Regular) : H.Regular where
  w_mono _ _ e _ hx := (h.w _ _).mp (hK.w_mono e (h.into.w _ hx))
  f_anti _ _ e _ hx := (h.f _ _).mp (hK.f_anti e (h.into.f _ hx))
  g_anti _ _ e _ hx := (h.g _ _).mp (hK.g_anti e (h.into.g _ hx))

theorem Reflects.bounded (h : H.Reflects K u) (hK : K.Bounded)
    (inj : Injective u) : H.Bounded := by
  have bot {s : ℤ → Submodule ℂ V} {t : ℤ → Submodule ℂ X}
      (e : ∀ i x, u x ∈ t i ↔ x ∈ s i) (ht : ∃ i, t i = ⊥) : ∃ i, s i = ⊥ := by
    obtain ⟨i,hi⟩ := ht
    have hz x : x ∈ s i → u x = 0 := by rw [← e, hi, Submodule.mem_bot]; exact id
    exact ⟨i, le_bot_iff.mp (fun x hx ↦ (Submodule.mem_bot ℂ).mpr
      (inj ((hz x hx).trans (hz 0 (by simp)).symm)))⟩
  have top {s : ℤ → Submodule ℂ V} {t : ℤ → Submodule ℂ X}
      (e : ∀ i x, u x ∈ t i ↔ x ∈ s i) (ht : ∃ i, t i = ⊤) : ∃ i, s i = ⊤ := by
    obtain ⟨i,hi⟩ := ht
    exact ⟨i, Submodule.ext fun x ↦ by simp [← e, hi]⟩
  exact ⟨h.regular hK.toRegular, bot h.w hK.w_bot, top h.w hK.w_top, bot h.f hK.f_bot,
    top h.f hK.f_top, bot h.g hK.g_bot, top h.g hK.g_top⟩

theorem Reflects.sep (h : H.Reflects K u) (hK : K.Sep)
    (add : ∀ x y, u (x+y) = u x + u y) : H.Sep := by
  rintro n p x ⟨⟨xf,xg⟩,xw⟩
  apply (h.w _ _).mp
  refine hK n p ⟨⟨?_,?_⟩,h.into.w n xw⟩
  · obtain ⟨_,hw,_,hf,rfl⟩ := Submodule.mem_sup.mp xf
    exact Submodule.mem_sup.mpr ⟨_,h.into.w _ hw,_,h.into.f _ hf,(add _ _).symm⟩
  · obtain ⟨_,hw,_,hg,rfl⟩ := Submodule.mem_sup.mp xg
    exact Submodule.mem_sup.mpr ⟨_,h.into.w _ hw,_,h.into.g _ hg,(add _ _).symm⟩

theorem Reflects.good_of_cut (h : H.Reflects K u) (hK : K.Good)
    (add : ∀ x y, u (x+y) = u x + u y) (inj : Injective u)
    (cf : ∀ p x, K.cut p (u x) ∈ Set.range u)
    (cg : ∀ q x, K.swap.cut q (u x) ∈ Set.range u) : H.Good := by
  refine ⟨⟨h.bounded hK.toBounded inj, ?_⟩, h.sep hK.sep add⟩
  intro n p x xw
  have ux := h.into.w n xw
  obtain ⟨y,ey⟩ := cf p x
  obtain ⟨z,ez⟩ := cg (n+1-p) x
  refine Submodule.mem_sup.mpr ⟨y+z, Submodule.mem_sup.mpr ⟨y,⟨?_,?_⟩,z,⟨?_,?_⟩,rfl⟩,
    x-(y+z), ?_, add_sub_cancel _ _⟩
  · apply (h.w _ _).mp
    rw [ey]
    exact hK.cut_w _ ux
  · apply (h.f _ _).mp
    rw [ey]
    exact hK.cut_mem _ _
  · apply (h.w _ _).mp
    rw [ez]
    exact hK.swap.cut_w _ ux
  · apply (h.g _ _).mp
    rw [ez]
    exact hK.swap.cut_mem _ _
  · have sub (x y) : u (x-y) = u x - u y := by
      rw [eq_sub_iff_add_eq, ← add, sub_add_cancel]
    rw [← h.w, sub, add, ey, ez]
    exact hK.cut_residue p ux

theorem Reflects.good (h : H.Reflects K u) (hK : K.Good)
    (add : ∀ x y, u (x+y) = u x + u y) (bij : Bijective u) : H.Good :=
  h.good_of_cut hK add bij.1 (fun _ _ ↦ bij.2 _) (fun _ _ ↦ bij.2 _)

theorem Reflects.good_iff (h : H.Reflects K u)
    (add : ∀ x y, u (x+y) = u x + u y) (bij : Bijective u) :
    H.Good ↔ K.Good := by
  refine ⟨fun hH ↦ ?_, fun hK ↦ h.good hK add bij⟩
  let e := Equiv.ofBijective u bij
  change H.Reflects K e at h
  change ∀ x y, e (x+y) = e x + e y at add
  refine (h.symm e.apply_symm_apply).good hH ?_ e.symm.bijective
  intro x y
  exact e.injective (by simp [add])
variable {σ : ℂ →+* ℂ}

theorem Good.comap (h : K.Good) (f : V →ₛₗ[σ] X) (hf : Bijective f) :
    (K.comap f).Good :=
  (K.reflects_comap f).good h (map_add f) hf

theorem Good.map (h : H.Good) [RingHomSurjective σ] (f : V →ₛₗ[σ] X) (hf : Bijective f) :
    (H.map f).Good :=
  (((H.strict_map f).reflects hf.1).good_iff (map_add f) hf).mp h

theorem Reflects.good_of_stable [RingHomSurjective σ] {f : V →ₛₗ[σ] X}
    (h : H.Reflects K f) (hK : K.Good) (hf : Injective f)
    (hs : K.Stable (LinearMap.range f)) : H.Good :=
  h.good_of_cut hK (map_add f) hf (fun p x ↦ hs.cut p ⟨x,rfl⟩)
    (fun q x ↦ hs.swap.cut q ⟨x,rfl⟩)

theorem Good.comap_of_stable (h : K.Good) [RingHomSurjective σ] (f : V →ₛₗ[σ] X)
    (hf : Injective f) (hs : K.Stable (LinearMap.range f)) : (K.comap f).Good :=
  (K.reflects_comap f).good_of_stable h hf hs

theorem Stable.good_sub (hs : H.Stable s) (h : H.Good) : (H.sub s).Good :=
  h.comap_of_stable s.subtype Subtype.val_injective (by rwa [Submodule.range_subtype])

theorem Good.stable_iff_sub (h : H.Good) :
    H.Stable s ↔ (H.sub s).Good := by
  refine ⟨fun hs ↦ hs.good_sub h, fun hs ↦ ?_⟩
  simpa only [Submodule.range_subtype] using (H.filtered_sub s).stable_range hs h

theorem Good.stable_iff_cut (h : H.Good) :
    H.Stable s ↔ (∀ p x, x ∈ s → H.cut p x ∈ s) ∧
      (∀ q x, x ∈ s → H.swap.cut q x ∈ s) := by
  refine ⟨fun hs ↦ ⟨fun p x hx ↦ hs.cut p hx, fun q x hx ↦ hs.swap.cut q hx⟩, ?_⟩
  rintro ⟨cf,cg⟩
  exact h.stable_iff_sub.mpr <| (H.reflects_sub s).good_of_cut h (map_add _)
    Subtype.val_injective (fun p x ↦ ⟨⟨_, cf p _ x.property⟩,rfl⟩)
    (fun q x ↦ ⟨⟨_, cg q _ x.property⟩,rfl⟩)

/-! ## Transfer to quotients via duality -/

section
variable [RingHomSurjective σ]

theorem Regular.map (h : H.Regular) (f : V →ₛₗ[σ] X) :
    (H.map f).Regular where
  w_mono _ _ e := Submodule.map_mono (h.w_mono e)
  f_anti _ _ e := Submodule.map_mono (h.f_anti e)
  g_anti _ _ e := Submodule.map_mono (h.g_anti e)

theorem Bounded.map (h : H.Bounded) (f : V →ₛₗ[σ] X) (hf : Surjective f) :
    (H.map f).Bounded := by
  have t := (Submodule.map_top f).trans (LinearMap.range_eq_top.mpr hf)
  refine { h.toRegular.map f with
    w_bot := h.w_bot.elim fun i hi ↦ ⟨i, by simp [Hodge.map, hi]⟩
    w_top := h.w_top.elim fun i hi ↦ ⟨i, by simpa only [Hodge.map, hi] using t⟩
    f_bot := h.f_bot.elim fun i hi ↦ ⟨i, by simp [Hodge.map, hi]⟩
    f_top := h.f_top.elim fun i hi ↦ ⟨i, by simpa only [Hodge.map, hi] using t⟩
    g_bot := h.g_bot.elim fun i hi ↦ ⟨i, by simp [Hodge.map, hi]⟩
    g_top := h.g_top.elim fun i hi ↦ ⟨i, by simpa only [Hodge.map, hi] using t⟩ }

theorem Opp.map (h : H.Opp) (f : V →ₛₗ[σ] X) : (H.map f).Opp := by
  rintro n p _ ⟨x,hx,rfl⟩
  obtain ⟨_,hu,_,hv,rfl⟩ := Submodule.mem_sup.mp (h n p hx)
  obtain ⟨_,⟨yw,yf⟩,_,⟨zw,zg⟩,rfl⟩ := Submodule.mem_sup.mp hu
  rw [map_add, map_add]
  exact Submodule.mem_sup.mpr ⟨_, Submodule.mem_sup.mpr
    ⟨_, ⟨⟨_,yw,rfl⟩, ⟨_,yf,rfl⟩⟩, _, ⟨⟨_,zw,rfl⟩, ⟨_,zg,rfl⟩⟩, rfl⟩, _, ⟨_,hv,rfl⟩, rfl⟩

theorem Half.map (h : H.Half) (f : V →ₛₗ[σ] X) (hf : Surjective f) :
    (H.map f).Half :=
  ⟨h.toBounded.map f hf, h.opp.map f⟩

end

theorem dual_map (H : Hodge V) (f : V →ₗ[ℂ] X) :
    (H.map f).dual = H.dual.comap f.dualMap := by
  have t (s : Submodule ℂ V) :
      (s.map f).dualAnnihilator = s.dualAnnihilator.comap f.dualMap := by
    ext y
    rw [Submodule.mem_dualAnnihilator, Submodule.mem_comap, Submodule.mem_dualAnnihilator]
    refine ⟨fun h x hx ↦ h _ ⟨_,hx,rfl⟩, ?_⟩
    rintro h _ ⟨x,hx,rfl⟩
    exact h x hx
  exact Hodge.ext (funext fun _ ↦ t _) (funext fun _ ↦ t _) (funext fun _ ↦ t _)

theorem Good.map_of_stable (h : H.Good) (f : V →ₗ[ℂ] X) (hf : Surjective f)
    (hs : H.Stable (LinearMap.ker f)) : (H.map f).Good := by
  refine good_iff.mpr ⟨h.toHalf.map f hf, ?_⟩
  rw [dual_map]
  exact (h.dual.comap_of_stable _ (LinearMap.dualMap_injective_of_surjective hf)
    (by rw [f.range_dualMap_eq_dualAnnihilator_ker]; exact hs.dualAnnihilator h)).opp

theorem Stable.good_quot (hs : H.Stable s) (h : H.Good) : (H.quot s).Good :=
  h.map_of_stable _ s.mkQ_surjective (by rwa [s.ker_mkQ])

theorem Good.stable_iff_quot (h : H.Good) :
    H.Stable s ↔ (H.quot s).Good := by
  refine ⟨fun hs ↦ hs.good_quot h, fun hs ↦ ?_⟩
  simpa only [s.ker_mkQ] using (H.filtered_quot s).stable_ker h hs

theorem Good.sub (h : H.Good) (hs : H.Stable s) : (H.sub s).Good := hs.good_sub h

theorem Good.quot (h : H.Good) (hs : H.Stable s) : (H.quot s).Good := hs.good_quot h

theorem Filtered.dual {f} (h : H.Filtered K f) : K.dual.Filtered H.dual f.dualMap where
  w _ _ hy := (Submodule.mem_dualAnnihilator _).mpr fun _ hx ↦
    (Submodule.mem_dualAnnihilator _).mp hy _ (h.w _ hx)
  f _ _ hy := (Submodule.mem_dualAnnihilator _).mpr fun _ hx ↦
    (Submodule.mem_dualAnnihilator _).mp hy _ (h.f _ hx)
  g _ _ hy := (Submodule.mem_dualAnnihilator _).mpr fun _ hx ↦
    (Submodule.mem_dualAnnihilator _).mp hy _ (h.g _ hx)

end BSD.Plate.Hodge

end OAI.NumberTheory.BirchSwinnertonDyer
