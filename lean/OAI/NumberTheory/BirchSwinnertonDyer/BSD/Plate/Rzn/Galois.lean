module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Hom
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Galois action lemmas; conjugation for global realizations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Filter Function ExtQ
open scoped Topology

namespace Rzn

variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {W : Type} [AddCommGroup W] [Module ℚ W]


theorem exists_small {p : GalAbs ℚ → Prop} (h : ∀ᶠ g in 𝓝 1, p g) :
    ∃ H : Subgroup (GalAbs ℚ), IsOpen (H : Set (GalAbs ℚ)) ∧ H.Normal ∧ ∀ g ∈ H, p g := by
  obtain ⟨u,hu,o,m⟩ := mem_nhds_iff.mp h
  obtain ⟨H,hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
  exact ⟨H.toSubgroup,H.isOpen',H.isNormal',fun g hg => hu (hH hg)⟩

theorem exists_small₂ {p : GalAbs ℚ × GalAbs ℚ → Prop} (h : ∀ᶠ z in 𝓝 (1,1), p z) :
    ∃ H : Subgroup (GalAbs ℚ), IsOpen (H : Set (GalAbs ℚ)) ∧ H.Normal ∧ ∀ g ∈ H, ∀ k ∈ H, p (g,k) := by
  obtain ⟨u,hu,v,hv,hs⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨H,o,n,hH⟩ := exists_small (p := fun g => g ∈ u ∧ g ∈ v) (inter_mem hu hv)
  exact ⟨H,o,n,fun g hg k hk => hs ⟨(hH g hg).1,(hH k hk).2⟩⟩

variable {X : Rzn V} {Y : Rzn W} {f : V →ₗ[ℚ] W}
  {G : Subgroup (GalAbs ℚ)}

theorem exists_acts (X : Rzn V) :
    ∃ G : Subgroup (GalAbs ℚ), IsOpen (G : Set (GalAbs ℚ)) ∧ G.Normal ∧ X.Acts G := by
  obtain ⟨G,o,n,h⟩ := exists_small₂ X.mul
  exact ⟨G,o,n,fun g k hg hk => h g hg k hk⟩

namespace Acts

theorem mono (h : X.Acts G) {K : Subgroup (GalAbs ℚ)} (le : K ≤ G) : X.Acts K :=
  fun _ _ hg hk => h (le hg) (le hk)

theorem of_surj (h : X.Acts G) (hf : X.Hom Y f (𝓟 G)) (surj : Surjective f) :
    Y.Acts G := by
  have e := eventually_principal.mp hf.gal
  intro g k hg hk
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := (BC.surjective_bc ℚ_[2]).mpr surj y
  rw [←e _ (G.mul_mem hg hk), h hg hk, Module.End.mul_apply, Module.End.mul_apply,
    e _ hg,e _ hk]

theorem of_inj (h : Y.Acts G) (hf : X.Hom Y f (𝓟 G)) (inj : Injective f) :
    X.Acts G := by
  have e := eventually_principal.mp hf.gal
  intro g k hg hk
  apply LinearMap.ext
  intro x
  apply (BC.injective_bc ℚ_[2]).mpr inj
  rw [e _ (G.mul_mem hg hk), h hg hk, Module.End.mul_apply, Module.End.mul_apply,
    e _ hg,e _ hk]

def rep (h : X.Acts G) : G →* Module.End ℚ_[2] (ℚ_[2] ⊗[ℚ] V) where
  toFun g := X.ρ g
  map_one' := X.one
  map_mul' g k := h g.2 k.2

theorem pow (h : X.Acts G) {g} (hg : g ∈ G) (n : ℕ) :
    X.ρ (g^n) = (X.ρ g)^n :=
  map_pow h.rep ⟨g,hg⟩ n

end Acts

/-! ## Abstract complex action -/

@[simp] theorem rhoC_one (X : Rzn V) : X.rhoC 1 = 1 := by simp [rhoC,X.one]

theorem Acts.rhoC_mul (h : X.Acts G) {g k} (hg : g ∈ G) (hk : k ∈ G) :
    X.rhoC (g*k) = X.rhoC g * X.rhoC k := by simp [rhoC,h hg hk]

theorem rhoC_mul (X : Rzn V) :
    ∀ᶠ z : GalAbs ℚ × GalAbs ℚ in 𝓝 (1,1), X.rhoC (z.1*z.2) = X.rhoC z.1 * X.rhoC z.2 := by
  filter_upwards [X.mul] with _ h; simp [rhoC,h]

@[simp] theorem rhoC_changeV (X : Rzn V) (g) (x) :
    X.rhoC g (changeV dy x) = changeV dy (X.ρ g x) := changeL_changeV ..

theorem Hom.galC {l} (hf : X.Hom Y f l) :
    ∀ᶠ g in l, ∀ x, f.baseChange ℂ (X.rhoC g x) = Y.rhoC g (f.baseChange ℂ x) := by
  filter_upwards [hf.gal] with g h x
  induction x using induction_changeV dy <;> simp [*,←changeV_baseChange]

/-! ## Real structure -/

variable {c : V →ₗ[ℚ] V} {d : W →ₗ[ℚ] W}

/-- Commutativity can be checked dyadically. -/
private theorem dy_comm (h : ∀ x, f.baseChange ℚ_[2] (c.baseChange ℚ_[2] x) =
    d.baseChange ℚ_[2] (f.baseChange ℚ_[2] x)) :
    f ∘ₗ c = d ∘ₗ f := by
  ext x
  apply emb_injective ℚ_[2]
  simpa using h (emb ℚ_[2] x)

theorem Hom.real_comm (hf : X.Hom Y f ⊤)
    (hc : X.IsRealOp c) (hd : Y.IsRealOp d) :
    f ∘ₗ c = d ∘ₗ f := by
  apply dy_comm
  rw [hc.gal,hd.gal]
  exact hf.gal_all _

theorem IsRealOp.unique (hc : X.IsRealOp c) {d} (hd : X.IsRealOp d) : c = d := by
  simpa using Hom.id.real_comm hc hd

theorem IsRealOp.involutive (hc : X.IsRealOp c) (h : X.Acts ⊤) :
    Involutive c := by
  intro x
  apply emb_injective ℚ_[2]
  rw [← baseChange_emb, ← baseChange_emb,hc.gal, ← Module.End.mul_apply, ←h trivial trivial,
    qbarConj_mul_qbarConj, X.one]; rfl

theorem IsRealOp.rhoC (hc : X.IsRealOp c) : X.rhoC qbarConj = c.baseChange ℂ := by
  rw [Rzn.rhoC,←hc.gal,changeL_baseChange]

private theorem real_square (hf : X.Hom Y f ⊤)
    (hc : c.baseChange ℚ_[2] = X.ρ qbarConj)
    (hd : d.baseChange ℚ_[2] = Y.ρ qbarConj) (x) :
    f.baseChange ℂ (c.baseChange ℂ x) = d.baseChange ℂ (f.baseChange ℂ x) := by
  rw [←LinearMap.comp_apply, ←LinearMap.baseChange_comp,
    ←LinearMap.comp_apply (d.baseChange ℂ), ←LinearMap.baseChange_comp]
  rw [dy_comm (by rw [hc,hd]; exact hf.gal_all _)]

theorem RealGood.of_surj (h : X.RealGood) (hf : X.Hom Y f ⊤) (surj : Surjective f) :
    Y.RealGood := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨s,hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  let d := f ∘ₗ c ∘ₗ s
  have hd : d.baseChange ℚ_[2] = Y.ρ qbarConj := by
    apply LinearMap.ext
    intro y
    unfold d
    rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp,LinearMap.comp_apply,
      LinearMap.comp_apply,hc.gal,hf.gal_all,←LinearMap.comp_apply (f.baseChange ℚ_[2]),
      ←LinearMap.baseChange_comp,hs]
    simp
  refine ⟨d,hd,?_⟩
  intro i y hy
  obtain ⟨x,hx,rfl⟩ := hf.surj_F surj hy
  rw [changeV_baseChange,←real_square hf hc.gal hd]
  exact hf.mh.f i (hc.filtration i hx)

theorem RealGood.of_inj (h : Y.RealGood) (hf : X.Hom Y f ⊤) (inj : Injective f) :
    X.RealGood := by
  obtain ⟨d,hd⟩ := h
  let c := f.leftInverse ∘ₗ d ∘ₗ f
  have hc : c.baseChange ℚ_[2] = X.ρ qbarConj := by
    have e : f.leftInverse ∘ₗ f = LinearMap.id :=
      LinearMap.ext (LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inj))
    apply LinearMap.ext
    intro x
    unfold c
    rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp,LinearMap.comp_apply,
      LinearMap.comp_apply,hd.gal,←hf.gal_all,←LinearMap.comp_apply,
      ←LinearMap.baseChange_comp,e]
    simp
  refine ⟨c,hc,?_⟩
  intro i x hx
  rw [←hf.mem_F inj,real_square hf hc hd.gal,←changeV_baseChange]
  exact hd.filtration i (hf.mh.f i hx)

end Rzn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
