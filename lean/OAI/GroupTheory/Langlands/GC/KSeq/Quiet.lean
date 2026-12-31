module

public import OAI.GroupTheory.Langlands.GC.Microphone
public import OAI.GroupTheory.Langlands.GC.Pin
public import OAI.GroupTheory.Langlands.GC.LocalKum
import OAI.NumberTheory.Langlands.InertiaIndex
import OAI.NumberTheory.Langlands.CFT.Unram

/-!
# Local cup with an unramified character
-/

public section
noncomputable section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands.CFT

namespace KSeq

open NumberTheory.Langlands

variable [LocalFormation] {n : ℕ} [NeZero n]

private theorem silent
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {M : GMod (AbsGal K)}
    (c : KSeq n M) (e : GMod.Pair M (cyclic _ n) M) (he : ∀ x, e.mul x 1 = x)
    (y) (hy : ∀ g ∈ AbsGal.inertia K, hear g y = 0)
    (z : Additive Kˣ) (hz : ordInt z.toMul.val = 0) :
    e.cup (show 1+1=2 from rfl) (c.κ z) y = 0 := by
  let l := cyclicLine (AbsGal K) n
  obtain ⟨L,_,_,f,χ,hf,h,j⟩ := l.realize y
  have := (f.base.ultra_iff hf).mp inferInstance
  have hr : ramIndex K L = 1 := by
    apply (f.r.inertia_le_range hf).mp
    intro g hg
    apply f.mem.mpr
    apply j
    rw [h,map_one,l.char_one]
    exact hy g hg
  obtain ⟨s,hs⟩ := Local.exists_frob hf f.gal
  have inv := Local.ur_inv hf f.gal (Local.ur_of_one hf f.gal hr hs χ) z.toMul
  rw [hz,zpow_zero] at inv
  have sym : brSymbol f.base χ z.toMul = 1 :=
    (LocalFormation.laws.isInvariant f.gal hf).injective (by rw [inv,map_one])
  have t := c.cup_symbol l e he z y f χ h
  rw [sym,f.inflate_one,add_zero] at t
  exact c.br_inj (by rw [t,map_zero])

@[expose] def Soft (n : ℕ) : (v : Place ℚ) → (cyclic (AbsGal v.Comp) n).H 1 → Prop
  | .finite w, y => ∀ g ∈ AbsGal.inertia w.Comp, hear g y = 0
  | .infinite _, _ => True

variable {v : Place ℚ} {M : GMod (AbsGal v.Comp)}
    (c : KSeq n M) (e : GMod.Pair M (cyclic _ n) M)
    (he : ∀ x, e.mul x 1 = x)
    (y : (cyclic (AbsGal v.Comp) n).H 1) (hy : Soft n v y)
include he hy

theorem quiet (x) (hx : Pin.Quiet v x) :
    e.cup (show 1+1=2 from rfl) (c.κ x) y = 0 := by
  cases v with
  | finite w => exact c.silent e he y hy x ((Pin.quiet_finite w _).mp hx)
  | infinite w =>
    rw [(c.κ_zero x).mpr (Pin.quiet_power w _ hx n),map_zero]; rfl

theorem audible (ne : y ≠ 0) :
    e.cup (show 1+1=2 from rfl) (c.κ (Pin.up v (Pin.point v))) y ≠ 0 := by
  intro h
  refine ne (c.separator (cyclicLine _ _) e he y ?_)
  intro x
  obtain ⟨a,rfl⟩ := c.κ_surj x
  obtain ⟨i,k⟩ := Pin.spans v a
  have t := c.quiet e he y hy _ k
  rwa [map_sub,map_zsmul,map_sub,map_zsmul,AddMonoidHom.sub_apply,
    AddMonoidHom.smul_apply,h,smul_zero,sub_zero] at t

end KSeq
end OAI.GroupTheory.Langlands.GC
