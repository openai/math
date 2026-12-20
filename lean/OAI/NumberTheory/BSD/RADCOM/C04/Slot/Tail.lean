module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Wt

/-!
# Morphisms of radial tables from tail data

If the target has iso shifts at one prime, a morphism on a tail of widths
extends uniquely. In particular, to factor a morphism through an eventual
epimorphism, eventual kernel inclusion suffices.

Used for both local crossings and extending tape morphisms.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table

open Arr Filter

variable {C : Sheet} {X Y Z : C.Radial} {f g : ℝ → C.Arr}

/-- All shifts by this prime are isomorphisms. -/
@[expose] def IsoRad (Y : C.Radial) (p : Nat.Primes) : Prop :=
  ∀ ⦃u v : ℝ⦄, u ≤ v → (Y.rad p u v).Iso

/-- Each vertex embeds into arbitrarily late ones. -/
structure TailSep (Y : C.Radial) : Prop where
  valid : Y.Valid
  mono (u : ℝ) : ∃ᶠ v in atTop, ∃ p, (Y.rad p u v).Mono

attribute [wt_fwd] TailSep.valid

theorem IsoRad.tailSep {p} (hp : Y.IsoRad p) (hy : Y.Valid) : Y.TailSep :=
  ⟨hy, fun u ↦ ((eventually_ge_atTop u).mono fun _ hv ↦ ⟨p, (hp hv).mono⟩).frequently⟩

theorem TailSep.ext (hy : Y.TailSep) (hf : X.IsHom Y f) (hg : X.IsHom Y g)
    (h : f =ᶠ[atTop] g) :
    f = g := by
  funext u
  obtain ⟨v,⟨p,hp⟩,he⟩ := ((hy.mono u).and_eventually h).exists
  apply hp.cancel (by wt) (by wt)
  rw [← hf.rad, ← hg.rad, he]

theorem TailSep.ext_cancel (hy : Y.TailSep) (hf : X.IsHom Y f) (hg : X.IsHom Y g)
    {k : ℝ → C.Arr} (hk : Z.IsHom X k)
    (he : ∀ᶠ w in atTop, (k w).Epi)
    (h : ∀ w, f w ⊚ k w = g w ⊚ k w) :
    f = g :=
  hy.ext hf hg (he.mono fun w epi ↦ epi.cancel (by wt) (by wt) (h w))

variable {P : GoodSet}

/-- Extension of a morphism from a tail. -/
theorem IsoRad.extend {p} (hp : Y.IsoRad p)
    (hx : X.RadialLaws P) (hy : Y.RadialLaws P)
    (b : ℝ) (f : ℝ → C.Arr) (on : ∀ u, f u :ₒ X.obj u ⟶ Y.obj u)
    (comm : ∀ q, ∀ u ≥ b, ∀ v ≥ b, f v ⊚ X.rad q u v = Y.rad q u v ⊚ f u) :
    ∃ g, X.IsHom Y g ∧ ∀ u ≥ b, g u = f u := by
  have ex (u : ℝ) :
      ∃ a, (a :ₒ X.obj u ⟶ Y.obj u) ∧
        ∀ v ≥ b, u ≤ v → Y.rad p u v ⊚ a = f v ⊚ X.rad p u v := by
    let m := max u b
    have hm := hp (show u ≤ m from le_max_left ..)
    refine ⟨(Y.rad p u m).inv ⊚ f m ⊚ X.rad p u m, by wt, ?_⟩
    intro v hb hu
    have hu' : u ≤ m := le_max_left ..
    have hm' : m ≤ v := max_le hu hb
    rwₒ [← hy.rad_comp p hu' hm', ← hx.rad_comp p hu' hm',
      comp_assoc, ← comp_assoc (Y.rad p u m), hm.comp_inv,
      id_comp, ← comp_assoc, ← comm p m (le_max_right ..) v hb, comp_assoc]
  choose g ong sq using ex
  refine ⟨g, isHom_radial ong ?_, ?_⟩
  · intro q u v
    let s := max (max (b-u) (b-v)) 0
    have hs : 0 ≤ s := le_max_right ..
    have hu : b ≤ u+s :=
      sub_le_iff_le_add'.mp ((le_max_left ..).trans (le_max_left ..))
    have hv : b ≤ v+s :=
      sub_le_iff_le_add'.mp ((le_max_right ..).trans (le_max_left ..))
    apply (hp (le_add_of_nonneg_right (a := v) hs)).mono.cancel (by wt) (by wt)
    have diff : v-u = (v+s) - (u+s) := by ring
    rw [← comp_assoc, sq v _ hv (le_add_of_nonneg_right hs),
      comp_assoc, hx.rad_comm q p diff, ← comp_assoc, comm q _ hu _ hv, comp_assoc,
      ← sq u _ hu (le_add_of_nonneg_right hs), ← comp_assoc, ← hy.rad_comm q p diff,
      comp_assoc]
  · intro u hu
    apply (hp (le_refl u)).mono.cancel (by wt) (by wt)
    rw [sq u u hu le_rfl, comm p u hu u hu]

theorem IsoRad.factor {p} (hp : Y.IsoRad p)
    (hx : X.RadialLaws P) (hy : Y.RadialLaws P) {k : ℝ → C.Arr}
    (hk : Z.IsHom X k) (hf : Z.IsHom Y f)
    (he : ∀ᶠ w in atTop, (k w).Epi)
    (hker : ∀ᶠ w in atTop, (k w).ker ≤ (f w).ker) :
    ∃ g, X.IsHom Y g ∧ ∀ w, g w ⊚ k w = f w := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp (he.and hker)
  let m (w : ℝ) := (f w).outOf (k w)
  have on (w : ℝ) : m w :ₒ X.obj w ⟶ Y.obj w := by unfold m; wt
  have out (w : ℝ) (hw : b ≤ w) : m w ⊚ k w = f w :=
    outOf_comp (hb w hw).1 (by wt) (hb w hw).2
  obtain ⟨g,hg,heq⟩ := hp.extend hx hy b m on (by
    intro q u hu v hv
    apply (hb u hu).1.cancel (by wt) (by wt)
    rw [comp_assoc, ← hk.rad, ← comp_assoc, out v hv, hf.rad, comp_assoc, out u hu])
  refine ⟨g,hg, congrFun ?_⟩
  exact (hp.tailSep hy.valid).ext (hg.comp hk) hf ((eventually_ge_atTop b).mono
    fun w hw ↦ show g w ⊚ k w = f w by rw [heq w hw, out w hw])

theorem IsHom.epi_of_tail (hf : X.IsHom Y f) (hx : X.Valid) (hy : Y.Valid)
    {p} (hxp : X.IsoRad p) (hyp : Y.IsoRad p)
    (he : ∀ᶠ w in atTop, (f w).Epi) (w : ℝ) :
    (f w).Epi := by
  obtain ⟨u,hu,he⟩ := ((eventually_ge_atTop w).and he).exists
  have h := (hyp hu).inv.epi.comp (he.comp (hxp hu).epi (by wt)) (by wt)
  rwa [hf.rad, ← comp_assoc, (hyp hu).inv_comp, id_comp (by wt)] at h

end OAI.NumberTheory.BSD.RADCOM.Sheet.Table
