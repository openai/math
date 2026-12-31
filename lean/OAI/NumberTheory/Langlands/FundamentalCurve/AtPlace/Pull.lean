module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Moves
public import OAI.NumberTheory.Langlands.Ram.ExtensionLaws

/-!
# Pullback along a local arc
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open Langlands

open Langlands.WeilDegree _root_.MeasureTheory Set _root_.Topology Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [StabProjection K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : FinPlace F} {P : Prolong K ι v}
  {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
  {w : FinPlace E} {Q : Prolong K ι' w}

  (b : LocalArc P Q)

private lemma pull_presentation (S : Presentation P) :
    ∃ T : Presentation Q,
      (∀ x, b.map x ∈ S.W ↔ x ∈ T.W) ∧ ∀ u, b.map (T.s u) = S.s u := by
  let W : ClosedSubgroup Q.D := ⟨S.W.toSubgroup.comap b.map.toMonoidHom,
    S.W.isClosed'.preimage (map_continuous b.map)⟩
  have hr : range S.s ⊆ range b.map := by
    rintro _ ⟨u,rfl⟩
    rw [b.mem_range_map_iff_toWeil,S.toWeil_s]
    exact ⟨_,map_one _⟩
  let s := ContinuousMonoidHom.liftAlong b.map S.s b.map_isOpenEmbedding.isEmbedding hr
  have hs (u) : b.map (s u) = S.s u := ContinuousMonoidHom.liftAlong_apply ..
  refine ⟨⟨W,s,?_,?_⟩,fun _ => Iff.rfl,hs⟩
  · intro y u
    apply b.map_injective
    rw [map_mul,map_mul,hs]
    exact S.comm ⟨_,y.2⟩ u
  intro x
  obtain ⟨y,u,h⟩ := S.onto (b.map x)
  have hx : x * (s u)⁻¹ ∈ W := by
    change b.map (x * (s u)⁻¹) ∈ S.W
    rw [map_mul,map_inv,hs,← h,mul_inv_cancel_right]
    exact y.2
  exact ⟨⟨_,hx⟩,u,inv_mul_cancel_right x (s u)⟩

open Langlands.UpperRam

theorem pull [Ram.ExtensionLaws] (X : Data P) : ∃ Y : Data Q, Moves b X Y := by
  obtain ⟨T,hw,hs⟩ := pull_presentation b X.S
  let f : T.W →ₜ* X.S.W := (b.map.comp T.W.subtypeₜ).codRestrict X.S.W
    (fun x => (hw _).mpr x.2)
  let ψ := Ram.psi v.Comp w.Comp
  let g := LocalWeil.map b.g b.continuous
  have hf (x) : X.S.π (f x) = g (T.π x) := b.toWeil_map x
  have hram (r) (y) : g y ∈ ram r ↔ y ∈ ram (ψ r) := by
    unfold g ψ
    rw [LocalWeil.mem_ram,LocalWeil.mem_ram,LocalWeil.toGalois_map,
        ← (Ram.ExtensionLaws.law b.g b.continuous).comap]
    rfl

  let U (r) := (X.upper.ram (ψ.symm r)).comap f.toMonoidHom
  have e (r) (x : T.W) : x ∈ U (ψ r) ↔ f x ∈ X.upper.ram r := by
    simp [U]
  have ha : Antitone U :=
    fun _ _ h _ hx => X.upper.antitone (ψ.symm.monotone h) hx
  have Hz (r) (hr : r ≤ 0) : U r = inertia T.W := by
    ext x
    have h := hram r (T.π x)
    have eq : ψ r = r := Ram.psi_of_nonpos _ _ hr
    rw [← hf,eq,ram_of_nonpos _ hr,ram_of_nonpos _ hr] at h
    rw [← eq,e,X.upper.ram_of_nonpos _ hr]
    exact h
  have Hi : (⨅ r, U r) = ⊥ := by
    apply bot_unique
    intro x hx
    have : f x = 1 := by
      rw [← Subgroup.mem_bot,← X.upper.iInf_eq_bot,Subgroup.mem_iInf]
      exact fun r => (e _ _).mp (Subgroup.mem_iInf.mp hx (ψ r))
    rw [Subgroup.mem_bot]
    exact Subtype.ext (b.map_injective
      ((congrArg Subtype.val this).trans (map_one b.map).symm))

  have left (r) : U r = ⨅ t < r, U t := by
    refine le_antisymm (le_iInf₂ fun t ht => ha ht.le) ?_
    obtain ⟨r,rfl⟩ := ψ.surjective r
    intro x hx
    rw [e,X.left r]
    simp only [Subgroup.mem_iInf] at hx ⊢
    exact fun t ht => (e _ _).mp (hx _ (ψ.strictMono ht))
  have image (r) : (U r).map T.π.toMonoidHom = ram r := by
    obtain ⟨r,rfl⟩ := ψ.surjective r
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      apply (hram _ (T.π x)).mp
      rw [← hf,← X.image]
      exact ⟨_,(e _ _).mp hx,rfl⟩
    intro y hy
    replace hy := (hram _ _).mpr hy
    rw [← X.image] at hy
    obtain ⟨x,hx,h⟩ := hy
    obtain ⟨z,hz⟩ := (b.mem_range_map_iff_toWeil x).mpr ⟨y,h.symm⟩
    let t : T.W := ⟨z,(hw z).mp (hz.symm ▸ x.2)⟩
    have ht : f t = x := Subtype.ext hz
    refine ⟨t,(e _ _).mpr (ht.symm ▸ hx),LocalWeil.injective_map b.g b.continuous ?_⟩
    exact (hf t).symm.trans (by rw [ht]; exact h)

  let upper : UpperRam T.W :=
    ⟨U,fun r => (X.upper.normal _).comap _,fun r =>
      (X.upper.closed _).preimage (map_continuous f),ha,Hz,Hi⟩
  let Y : Data Q := ⟨T,upper,left,image⟩
  refine ⟨Y,hw,⟨1,fun u => by simpa [Y] using hs u⟩,?_⟩
  intro r z
  constructor
  · rintro ⟨x,hx,h⟩
    let y : T.W := ⟨z,(hw z).mp (h ▸ x.2)⟩
    have he : x = f y := Subtype.ext h
    exact ⟨y,(e _ _).mpr (he ▸ hx),rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨f y,(e _ _).mp hy,rfl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
