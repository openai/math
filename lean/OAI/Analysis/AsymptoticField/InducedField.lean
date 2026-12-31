module

public import OAI.Analysis.AsymptoticField.IncidentVelocity
public import OAI.Analysis.AsymptoticField.CompactKernelFamilies
import OAI.Analysis.AsymptoticField.Proper


open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField.MovingDomain

open AsymptoticField Set Filter Topology
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

/-!
## Compact modification of an embedding, without a smallness condition

A nonsingular compact modification of a chart remains a chart with
the same image, by extension by identity to a global diffeo (Scales.Col.Proper).
-/

section

open Function

section

variable {S K : Set AsymptoticVector3} {Y Z : AsymptoticVector3 → AsymptoticVector3}

private lemma conjugate (h : IsChange S Y) (hk : Inset S K)
    (hr : RegularOn Z S) (he : EqOn Z Y (S \ K))
    (hd : ∀ x ∈ S, (jacobianWithin univ Z x).det ≠ 0) :
    ∃ f : AsymptoticVector3 → AsymptoticVector3, Bijective f ∧
      EqOn (f ∘ Y) Z S ∧ EqOn f id (Y '' K)ᶜ := by
  let v x := Z x - Y x
  have hi : Inside S K v :=
    inside_iff.mpr fun _ hx hn => sub_eq_zero.mpr (he ⟨hx, hn⟩)
  let f y := put S Y v y + y
  have hf : Regular f := (h.regular_put hk (hr.sub h.reg) hi).add (by fun_prop)
  have hz : EqOn (f ∘ Y) Z S := by
    intro x hx; simp [f, h.put_apply hx, v]
  have ho : EqOn f id (Y '' K)ᶜ := by
    intro y hy; simp [f, (h.inside_put hi).eq_zero trivial hy]
  refine ⟨f, Regular.bijective_of_compact_change hf ?_ (h.inset_image hk).isBounded
    (fun _ hy => ho hy), hz, ho⟩
  intro y
  apply bijective_fderiv_of_det
  by_cases hy : y ∈ Y '' S
  · obtain ⟨x, hx, rfl⟩ := hy
    have e := jacobianWithin_congr (hz.eventuallyEq_of_mem (h.isOpen.mem_nhds hx))
    rw [jacobianWithin_comp (hf.regAt univ_mem).diff (h.regAt hx).diff] at e
    exact left_ne_zero_of_mul (by rw [← Matrix.det_mul, e]; exact hd _ hx)
  · have e : f =ᶠ[𝓝 y] id := by
      filter_upwards [h.eventually_put_off hk hi hy] with _ hw
      simp [f, hw]
    rw [jacobianWithin_congr e]; simp

private lemma image_fixed {f : AsymptoticVector3 → AsymptoticVector3}
    (hf : Bijective f) (he : EqOn f id Kᶜ)
    (hs : K ⊆ S) : f '' S = S := by
  rw [← compl_inj_iff, ← image_compl_eq hf, (he.mono (compl_subset_compl.mpr hs)).image_eq,
    image_id]

lemma _root_.OAI.Analysis.AsymptoticField.SpatialIntegral.IsChange.modify
    (h : IsChange S Y) (hk : Inset S K)
    (hr : RegularOn Z S) (he : EqOn Z Y (S \ K)) (hd : ∀ x ∈ S, (jacobianWithin univ Z x).det ≠ 0) :
    IsChange S Z ∧ Z '' S = Y '' S ∧ Z '' K = Y '' K := by
  obtain ⟨f, hf, hz, ho⟩ := conjugate h hk hr he hd
  rw [← hz.image_eq, ← (hz.mono hk.sub).image_eq, image_comp, image_comp]
  exact ⟨⟨h.op, hr, (hf.1.injOn.comp h.inj (mapsTo_univ ..)).congr hz, hd⟩,
    image_fixed hf ho (image_mono hk.sub), image_fixed hf ho .rfl⟩

lemma Place.modify (h : Place S Y) (hk : Inset S K)
    (hr : RegularOn Z S) (he : EqOn Z Y (S \ K)) (hd : ∀ x ∈ S, (jacobianWithin univ Z x).det = 1) :
    Place S Z ∧ Z '' S = Y '' S ∧ Z '' K = Y '' K := by
  obtain ⟨hz, hh⟩ := h.toIsChange.modify hk hr he fun _ hx => (hd _ hx).symm ▸ one_ne_zero
  exact ⟨⟨hz, hd⟩, hh⟩

end

variable {T : Type} {T₀ : ℕ → Type} [Model T T₀]
  [NormedAddCommGroup T] [NormedSpace 𝓡 T]
variable {S K : Set (T × AsymptoticVector3)} {Y Z : T × AsymptoticVector3 → AsymptoticVector3}

lemma Travel.modify (h : Travel S Y) (hk : ∀ t, Inset (fibre S t) (fibre K t))
    (hr : RegularOn Z S) (he : EqOn Z Y (S \ K)) (hd : ∀ p ∈ S, (frame Z p).det ≠ 0) :
    Travel S Z ∧ along Z '' S = along Y '' S ∧ along Z '' K = along Y '' K := by
  have g (t) := (h.slice t).modify (hk t) (hr.freeze t) (fun _ hx => he hx)
    (fun x hx => hd (t, x) hx)
  refine ⟨.of_slice h.op hr (fun t => (g t).1), ?_, ?_⟩
  · ext ⟨t, x⟩; rw [← mem_fibre, ← mem_fibre, fibre_image, fibre_image, (g t).2.1]
  · ext ⟨t, x⟩; rw [← mem_fibre, ← mem_fibre, fibre_image, fibre_image, (g t).2.2]

lemma Move.modify (h : Move S Y) (hk : ∀ t, Inset (fibre S t) (fibre K t))
    (hr : RegularOn Z S) (he : EqOn Z Y (S \ K)) (hd : ∀ p ∈ S, (frame Z p).det = 1) :
    Move S Z ∧ along Z '' S = along Y '' S ∧ along Z '' K = along Y '' K := by
  obtain ⟨hz, hh⟩ := h.toTravel.modify hk hr he fun _ hp => (hd _ hp).symm ▸ one_ne_zero
  exact ⟨⟨hz, hd⟩, hh⟩

end

/-!
## Constructing velocities at one time
-/

section

variable {Ω K J : Set AsymptoticVector3} {Y Z v w h k : AsymptoticVector3 → AsymptoticVector3}

namespace Place

variable {u q : AsymptoticVector3 → AsymptoticVector3}

lemma inside_label (g : Place Ω Y) (hs : K ⊆ Ω) (hi : Inside univ (Y '' K) u) :
    Inside Ω K (u ∘ Y) := by
  intro x hx hn
  obtain ⟨z, hz, he⟩ := hi (mem_univ (Y x)) hn
  exact g.inj (hs hz) hx he ▸ hz

lemma of_self (g : Place Ω Y) (hk : Inset Ω K) (hu : Regular u)
    (hi : Inside univ (Y '' K) (ccurl univ u)) (hd : cdiv univ u = 0)
    (hb : NearlyInternal.cBs (ccurl univ u) = u) :
    Velocity Ω K Y (u ∘ Y) (fun _ => 0) ∧ glowAt Ω Y (u ∘ Y) = u := by
  have hc : EqOn (curlAt Y (u ∘ Y)) (ccurl univ u ∘ Y) Ω :=
    fun _ hx => g.curlAt_comp hx (hu.regAt univ_mem)
  have hp : put Ω Y (curlAt Y (u ∘ Y)) = ccurl univ u :=
    g.put_unique (fun _ hx => (hc hx).symm)
      (fun _ hn => (hi.weaken (image_mono hk.sub)).eq_zero (mem_univ _) hn)
  have he : glowAt Ω Y (u ∘ Y) = u := (congrArg NearlyInternal.cBs hp).trans hb
  refine ⟨⟨g, hu.comp g.reg (mapsTo_univ _ _), hk, (g.inside_label hk.sub hi).congr hc, ?_, ?_⟩, he⟩
  · intro x hx
    rw [g.divAt_comp hx (hu.regAt univ_mem), hd, Pi.zero_apply]
  · intro x _
    rw [he, zero_add]
    rfl

variable [NearlyInternal.ColKernelTheory]

lemma of_leray (g : Place Ω Y) (hk : Inset Ω K)
    (hq : Regular q) (hs : BoundedSupport q) (hi : Inside univ (Y '' K) (ccurl univ q)) :
    Velocity Ω K Y (NearlyInternal.cLeray q ∘ Y) (fun _ => 0) ∧
      glowAt Ω Y (NearlyInternal.cLeray q ∘ Y) = NearlyInternal.cLeray q := by
  apply g.of_self hk (NearlyInternal.cLeray_op.reg hq hs)
    (by rwa [NearlyInternal.ccurl_cLeray hq hs]) (NearlyInternal.cdiv_cLeray hq hs)
  rw [NearlyInternal.ccurl_cLeray hq hs, NearlyInternal.cBs_ccurl hq hs]

lemma of_impulse (g : Place Ω Y) (hk : Inset Ω K)
    (hj : Inset Ω J) (hr : RegularOn v Ω) (hi : Inside Ω J v)
    (hc : Inside Ω K (curlAt Y v)) :
    Velocity Ω K Y (NearlyInternal.cLeray (put Ω Y v) ∘ Y) (fun _ => 0) ∧
      glowAt Ω Y (NearlyInternal.cLeray (put Ω Y v) ∘ Y) = NearlyInternal.cLeray (put Ω Y v) ∧
      EqOn (curlAt Y (NearlyInternal.cLeray (put Ω Y v) ∘ Y)) (curlAt Y v) Ω := by
  have hq := g.regular_put hj hr hi
  have hs := g.supp_put hj hi
  have he := g.ccurl_put hj hr hi
  obtain ⟨hv, hg⟩ := g.of_leray hk hq hs (by rw [he]; exact g.inside_put hc)
  refine ⟨hv, hg, fun x hx => ?_⟩
  rw [g.curlAt_comp hx ((NearlyInternal.cLeray_op.reg hq hs).regAt univ_mem),
    NearlyInternal.ccurl_cLeray hq hs, he, g.put_apply hx]

lemma compact (g : Place Ω Y) (hk : Inset Ω K)
    (hj : Inset Ω J) (hr : RegularOn v Ω) (hi : Inside Ω J v)
    (hc : Inside Ω K (curlAt Y v)) (hd : ∀ x ∈ Ω, divAt Y v x = 0) :
    Velocity Ω K Y v (fun _ => 0) ∧ glowAt Ω Y v = put Ω Y v := by
  have hd' : cdiv univ (put Ω Y v) = 0 := by
    rw [g.cdiv_put hj hr hi]
    exact g.put_unique (fun _ hx => (hd _ hx).symm) (fun _ _ => rfl)
  have hq := g.regular_put hj hr hi
  have hs := g.supp_put hj hi
  have he : glowAt Ω Y v = put Ω Y v := by
    rw [glowAt, ← g.ccurl_put hj hr hi, NearlyInternal.cBs_ccurl hq hs,
      NearlyInternal.cLeray_of_cdiv_zero hq hs hd']
  refine ⟨⟨g, hr, hk, hc, hd, fun x hx => ?_⟩, he⟩
  rw [he, g.put_apply hx, zero_add]

end Place

namespace Velocity

variable [NearlyInternal.ColKernelTheory]

/-- Change just the velocity field in a core. -/
lemma modify_field (V : Velocity Ω K Y v h)
    (hs : J ⊆ K) (ho : IsOpen (Ω \ J)) (hr : RegularOn w Ω) (hw : EqOn w v (Ω \ J))
    (hd : ∀ x ∈ Ω, divAt Y w x = 0) :
    Velocity Ω K Y w h ∧ EqOn (glowAt Ω Y w) (glowAt Ω Y v) (Y '' J)ᶜ := by
  let u (x) := w x - v x
  have hi : Inside Ω J u := inside_iff.mpr fun _ hx hn => sub_eq_zero.mpr (hw ⟨hx, hn⟩)
  have hc : Inside Ω J (curlAt Y u) :=
    hi.of_local ho fun _ _ he => (curlAt_congr .rfl he).trans (curlAt_const 0)
  have hd' : ∀ x ∈ Ω, divAt Y u x = 0 := by
    intro x hx
    unfold u
    rw [divAt_sub (hr.regAt (V.place.nhds hx)) (V.regAt hx),
      hd x hx, V.div x hx, sub_self]
  have hu : RegularOn u Ω := hr.sub V.reg
  obtain ⟨U, hg⟩ := V.place.compact V.inset (V.inset.right hs) hu hi (hc.weaken hs) hd'
  have he : w = (fun x => u x + v x) := funext fun _ => (sub_add_cancel ..).symm
  rw [he]
  constructor
  · simpa only [zero_add] using U.add V
  rw [U.glow_add V, hg]
  intro x hx
  rw [Pi.add_apply, (V.place.inside_put hi).eq_zero (mem_univ _) hx, zero_add]

/-- Change both placement and velocity in a core. No size restriction on
the changes. The resulting glow is unchanged outside the physical core. -/
lemma modify (V : Velocity Ω K Y v h)
    (hs : J ⊆ K) (ho : IsOpen (Ω \ J))
    (hz : RegularOn Z Ω) (hzy : EqOn Z Y (Ω \ J))
    (hv : ∀ x ∈ Ω, (jacobianWithin univ Z x).det = 1)
    (hr : RegularOn w Ω) (hw : EqOn w v (Ω \ J))
    (hd : ∀ x ∈ Ω, divAt Z w x = 0)
    (hh : ∀ x ∈ Ω, ∀ y ∈ Ω, Z x = Y y → k x = h y) :
    Velocity Ω K Z w k ∧ EqOn (glowAt Ω Z w) (glowAt Ω Y v) (Y '' J)ᶜ := by
  obtain ⟨g, himg, hcore⟩ := V.place.modify (V.inset.right hs) hz hzy hv
  have hm : MapsTo Z Ω (Y '' Ω) := by rw [← himg]; exact mapsTo_image _ _
  let b := put Ω Y id
  have hb : LeftInvOn b Y Ω := fun _ hx => V.place.put_apply hx
  let F := b ∘ Z
  have hF : Place Ω F := (V.place.inverse hb).comp g hm
  have he {x} (hx : x ∈ Ω) : F x ∈ Ω ∧ Z x = Y (F x) := by
    obtain ⟨y, hy, hyx⟩ := hm hx
    unfold F
    rw [Function.comp_apply, ← hyx, hb hy]
    exact ⟨hy, rfl⟩
  have hide {x} (hx : x ∈ Ω \ J) : F x = x := by
    unfold F
    rw [Function.comp_apply, hzy hx, hb hx.1]
  have hc : K ⊆ F '' K := by
    intro y hy
    by_cases hn : y ∈ J
    · have : Y y ∈ Z '' J := hcore.symm ▸ mem_image_of_mem Y hn
      obtain ⟨x, hx, hxy⟩ := this
      exact ⟨x, hs hx, by rw [show F x = b (Z x) from rfl, hxy, hb (V.inset.sub hy)]⟩
    exact ⟨y, hy, hide ⟨V.inset.sub hy, hn⟩⟩
  have hmap : MapsTo F Ω Ω := fun _ hx => (he hx).1
  have heq : EqOn Z (Y ∘ F) Ω := fun _ hx => (he hx).2
  have W := V.comp hF hmap V.inset hc
  have W' : Velocity Ω K Z (v ∘ F) k :=
    W.congr heq (fun _ _ => rfl) (fun x hx => hh x hx _ (hmap hx) (heq hx))
  have hw' : EqOn w (v ∘ F) (Ω \ J) := fun _ hx => by rw [hw hx, Function.comp_apply, hide hx]
  convert W'.modify_field hs ho hr hw' hd using 1
  have heg : glowAt Ω Z (v ∘ F) = glowAt Ω Y v :=
    (W.place.glow_congr heq (fun _ _ => rfl)).trans (V.place.glow_comp hF hmap V.reg
      (V.inside.weaken (hc.trans (image_mono V.inset.sub))))
  rw [heg, hcore]

end Velocity

end

/-!
## Compact changes of a current
-/

section

variable [NearlyInternal.ColKernelTheory]

section
variable {T : Type} {T₀ : ℕ → Type} [Model T T₀]
  [NormedAddCommGroup T] [NormedSpace 𝓡 T]
variable {S K J : Set (T × AsymptoticVector3)}
  {Y Z v w h k : T × AsymptoticVector3 → AsymptoticVector3} {p : T × AsymptoticVector3}

/-- Replacing positions and velocities on a smaller core. -/
lemma Current.modify (V : Current S K Y v h)
    (hs : J ⊆ K) (ho : IsOpen (S \ J))
    (hz : RegularOn Z S) (hzy : EqOn Z Y (S \ J))
    (hv : ∀ p ∈ S, (frame Z p).det = 1)
    (hr : RegularOn w S) (hw : EqOn w v (S \ J))
    (hd : ∀ p ∈ S, divY Z w p = 0)
    (hh : ∀ p ∈ S, ∀ q ∈ S, along Z p = along Y q → k p = h q) :
    Current S K Z w k ∧ EqOn (glow S Z w) (glow S Y v) (along Y '' J)ᶜ := by
  have key (t) := (V.velocity t).modify (k := freeze k t) (fibre_mono hs t) (isOpen_fibre ho t)
    (hz.freeze t) (fun _ hx => hzy hx) (fun x hx => hv (t, x) hx)
    (hr.freeze t) (fun _ hx => hw hx)
    (fun x hx => by rw [← freeze_divY]; exact hd (t, x) hx)
    (fun x hx y hy he => hh (t, x) hx (t, y) hy (Prod.ext rfl he))
  refine ⟨Current.of_velocity V.move.op hz hr (fun t => (key t).1), ?_⟩
  rintro ⟨t, x⟩ hx
  refine (key t).2 (x := x) ?_
  rintro ⟨y, hy, rfl⟩
  exact hx ⟨(t, y), hy, rfl⟩

end

local notation "ST" => (𝓡 × AsymptoticVector3)
variable {S K J : Set ST} {Y Z : ST → AsymptoticVector3}

lemma Current.modify_motion {H : ST → AsymptoticVector3} (V : Current S K Y (dot Y) (H ∘ along Y))
    (hs : J ⊆ K) (ho : IsOpen (S \ J))
    (hz : RegularOn Z S) (hzy : EqOn Z Y (S \ J))
    (hv : ∀ p ∈ S, (frame Z p).det = 1) :
    Current S K Z (dot Z) (H ∘ along Z) ∧
    EqOn (glow S Z (dot Z)) (glow S Y (dot Y)) (along Y '' J)ᶜ ∧
    along Z '' S = along Y '' S ∧ along Z '' J = along Y '' J := by
  obtain ⟨g, himg⟩ := V.move.modify (fun t => (V.inset t).right (fibre_mono hs t)) hz hzy hv
  obtain ⟨W, hg⟩ := V.modify hs ho hz hzy hv g.reg_dot (dot_eqOn ho hzy)
    (fun _ hp => g.div_dot hp) (k := H ∘ along Z) (fun _ _ _ _ he => congrArg H he)
  exact ⟨W, hg, himg⟩

end

/-!
## Joint regularity of the induced velocity and impulse constructions
-/

section

section
variable {T : Type} {S : Set (T × AsymptoticVector3)}
  {Y v : T × AsymptoticVector3 → AsymptoticVector3}

/-- Vorticity in physical coordinates, extended by zero. -/
def bodyCurl (S : Set (T × AsymptoticVector3)) (Y v : T × AsymptoticVector3 → AsymptoticVector3) :
    T × AsymptoticVector3 → AsymptoticVector3 :=
  put2 S Y (curlY Y v)

lemma freeze_bodyCurl (t : T) :
    freeze (bodyCurl S Y v) t =
      put (fibre S t) (freeze Y t) (curlAt (freeze Y t) (freeze v t)) := by
  rw [← freeze_curlY]
  rfl

lemma glow_eq : glow S Y v = NearlyInternal.cSpatial NearlyInternal.cBs (bodyCurl S Y v) := by
  funext ⟨t, x⟩
  change freeze (glow _ _ _) t x = NearlyInternal.cBs (freeze (bodyCurl _ _ _) t) x
  rw [freeze_glow, glowAt, freeze_bodyCurl]

end

variable {T : Type} {T₀ : ℕ → Type} [Model T T₀]
  [NormedAddCommGroup T] [NormedSpace 𝓡 T]
variable {S K : Set (T × AsymptoticVector3)}
  {Y v h : T × AsymptoticVector3 → AsymptoticVector3} {p : T × AsymptoticVector3}
variable {U : Set T}

lemma Move.glow_emit (g : Move S Y) : glow S Y v = emitOp NearlyInternal.cBs S Y (curlY Y v) := by
  rw [glow_eq, bodyCurl, emitOp, g.denPush_eq]

namespace Current

lemma div_body (V : Current S K Y v h) (t : T) : cdiv univ (freeze (bodyCurl S Y v) t) = 0 := by
  rw [freeze_bodyCurl]
  exact (V.velocity t).div_put

lemma lading_curl [ModelVectorSpace T T₀] (V : Current S K Y v h)
    (hk : Inlage U S K) : Lading U S (curlY Y v) :=
  hk.lading V.reg_curl V.inside

lemma lading_body [ModelVectorSpace T T₀] (V : Current S K Y v h) (hk : Inlage U S K) :
    Lading U (U ×ˢ univ) (bodyCurl S Y v) := by
  rw [bodyCurl, ← V.move.denPush_eq]
  exact (V.lading_curl hk).denPush V.move.toTravel

variable [NearlyInternal.ColKernelTheory]

lemma div_glow (V : Current S K Y v h) (t : T) : cdiv univ (freeze (glow S Y v) t) = 0 := by
  rw [freeze_glow]
  exact (V.velocity t).div_glow

lemma curl_glow (V : Current S K Y v h) (t : T) :
    ccurl univ (freeze (glow S Y v) t) = freeze (bodyCurl S Y v) t := by
  rw [freeze_glow, freeze_bodyCurl]
  exact (V.velocity t).curl_glow

variable [ModelVectorSpace T T₀] [FiniteDimensional 𝓡 T]

lemma reg_glow (V : Current S K Y v h) (hk : Inlage U S K) :
    RegularOn (glow S Y v) (U ×ˢ univ) := by
  rw [glow_eq]
  exact COp.reg_lading NearlyInternal.cBs_op (V.lading_body hk)

lemma cds_glow (V : Current S K Y v h) (hk : Inlage U S K)
    (hp : p.1 ∈ U) (ds : List (T × AsymptoticVector3)) :
    cds univ ds (glow S Y v) p = NearlyInternal.cSpatial NearlyInternal.cBs
      (cds univ ds (bodyCurl S Y v)) p := by
  rw [glow_eq]
  exact COp.cds_lading NearlyInternal.cBs_op (V.lading_body hk) hp ds

lemma self_issued (V : Current S K Y v h) (hk : Inlage U S K) :
    Current S K Y (glow S Y v ∘ along Y) (fun _ => 0) :=
  of_velocity V.move.op V.move.reg ((V.reg_glow hk).comp V.move.reg_along
    (fun p hp => ⟨hk.time (p := p) hp, trivial⟩)) fun t => (V.velocity t).self_issued

lemma reg_incident (V : Current S K Y v h) (hk : Inlage U S K) : RegularOn h S :=
  (V.reg.sub (V.self_issued hk).reg).congr fun p hp =>
    (sub_eq_iff_eq_add.mpr (V.velo p hp)).symm

end Current

lemma Move.freeze_emit (g : Move S Y)
    (L : (AsymptoticVector3 → AsymptoticVector3) → AsymptoticVector3 → AsymptoticVector3)
      (v : T × AsymptoticVector3 → AsymptoticVector3) (t : T) :
    freeze (emitOp L S Y v) t =
      L (put (fibre S t) (freeze Y t) (freeze v t)) := by
  rw [emitOp, g.denPush_eq]
  rfl

lemma Move.freeze_pull (g : Move S Y)
    (L : (AsymptoticVector3 → AsymptoticVector3) → AsymptoticVector3 → AsymptoticVector3)
      (v : T × AsymptoticVector3 → AsymptoticVector3) (t : T) :
    freeze (pullOp L S Y v) t =
      L (put (fibre S t) (freeze Y t) (freeze v t)) ∘ freeze Y t := by
  rw [← g.freeze_emit L v t]
  rfl

variable [NearlyInternal.ColKernelTheory] [ModelVectorSpace T T₀] [FiniteDimensional 𝓡 T]

/-- A compact impulse generates a current by Leray projection. -/
lemma Move.of_impulse (g : Move S Y)
    (hk : ∀ t, Inset (fibre S t) (fibre K t)) (hv : Lading U S v)
    (hc : Inside S K (curlY Y v)) :
    Current S K Y (pullOp NearlyInternal.cLeray S Y v) (fun _ => 0) ∧
      glow S Y (pullOp NearlyInternal.cLeray S Y v) = emitOp NearlyInternal.cLeray S Y v ∧
      EqOn (curlY Y (pullOp NearlyInternal.cLeray S Y v)) (curlY Y v) S := by
  obtain ⟨_, hj, hi⟩ := hv.compact
  have key (t) := (g.place t).of_impulse (hk t) (hj.slice t) (hv.reg.freeze t)
    (hi.slice t) (by rw [← freeze_curlY]; exact hc.slice t)
  refine ⟨Current.of_velocity g.op g.reg
    (COp.reg_pullOp NearlyInternal.cLeray_op g.toTravel hv) ?_, ?_, ?_⟩
  · intro t
    rw [g.freeze_pull]
    exact (key t).1
  · funext ⟨t, x⟩
    change freeze (glow _ _ _) t x = freeze (emitOp _ _ _ _) t x
    rw [freeze_glow, g.freeze_pull, g.freeze_emit, (key t).2.1]
  · rintro ⟨t, x⟩ hx
    change freeze (curlY _ _) t x = freeze (curlY _ _) t x
    rw [freeze_curlY, freeze_curlY, g.freeze_pull]
    exact (key t).2.2 hx

end

/-!
## Parameter derivative at fixed physical position

Commutes with physical operators. Applied to a current, gives a current.
-/

local notation "ST" => 𝓡 × AsymptoticVector3
local notation "Vec" => ST → AsymptoticVector3

/-- Parameter derivative at fixed physical position. -/
def snap {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (Y : Vec) (f : ST → E) (p : ST) : E :=
  dirDerivWithin univ (1, -labelDrift Y 1 0 p) f p

variable {S K : Set ST} {U : Set 𝓡} {Y v w h : Vec} {p : ST}

lemma snap_eq (hv : RegularAt v p) :
    snap Y v p = dot v p - jacY Y v p *ᵥ dot Y p := by
  rw [snap, dirDerivWithin_split hv, labelDrift, sub_zero, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    ← sub_eq_add_neg, dot, jacY]

namespace Travel

lemma reg_snap (g : Travel S Y) (hv : RegularOn v S) : RegularOn (snap Y v) S :=
  ((hv.timeDot g.isOpen).sub ((g.reg_jacY hv).mulVec g.reg_dot)).congr fun _ hp =>
    snap_eq (hv.regAt (g.nhds hp))

private lemma jacY_via (g : Travel S Y) (hp : p ∈ S) (hw : RegularAt w (along Y p))
    (eqn : v =ᶠ[𝓝 p] w ∘ along Y) : jacY Y v p = frame w (along Y p) :=
  (jacY_congr (EventuallyEq.refl ..) eqn).trans (jacY_along (g.slice _) hp hw.freeze)

lemma snap_jacY (g : Travel S Y) (hv : RegularOn v S) (hp : p ∈ S) :
    snap Y (jacY Y v) p = jacY Y (snap Y v) p := by
  let w := put2 S Y v
  have hw {q} (hq : q ∈ S) : RegularAt w (along Y q) :=
    (g.reg_put_image hv).regAt (g.opImage.isOpen.mem_nhds ⟨_, hq, rfl⟩)
  have h1 : jacY Y v =ᶠ[𝓝 p] frame w ∘ along Y := by
    filter_upwards [g.nhds hp] with _ hq
    apply g.jacY_via hq (hw hq)
    filter_upwards [g.nhds hq] with _ hr using (g.put_apply hr).symm
  have h2 : snap Y v =ᶠ[𝓝 p] dot w ∘ along Y := by
    filter_upwards [g.nhds hp] with _ hq using (g.dirDerivWithin_put_image hv hq 1 0).symm
  rw [g.jacY_via hp ((hw hp).cd _) h2, snap, dirDerivWithin_congr h1, Function.comp_def,
    (hw hp).frame.cdr.dirDerivWithin_after (g.regAt hp).along.cdr,
      g.dirDerivWithin_labelDrift hp, dirDerivWithin_frame (hw hp)]

lemma snap_divY (g : Travel S Y) (hv : RegularOn v S) (hp : p ∈ S) :
    snap Y (divY Y v) p = divY Y (snap Y v) p := by
  unfold divY
  rw [← g.snap_jacY hv hp]
  exact ((g.reg_jacY hv).regAt (g.nhds hp)).cdr.dirDerivWithin_trace _

lemma snap_curlY (g : Travel S Y) (hv : RegularOn v S) (hp : p ∈ S) :
    snap Y (curlY Y v) p = curlY Y (snap Y v) p := by
  unfold curlY
  rw [← g.snap_jacY hv hp]
  exact dirDerivWithin_axial ((g.reg_jacY hv).regAt (g.nhds hp)) _

lemma curl_snap (g : Travel S Y) (hv : RegularOn v S) (hw : RegularOn w S)
    (eqn : EqOn (curlY Y v) (curlY Y w) S) :
    EqOn (curlY Y (snap Y v)) (curlY Y (snap Y w)) S := by
  intro p hp
  rw [← g.snap_curlY hv hp, ← g.snap_curlY hw hp]
  exact dirDerivWithin_congr (eqn.eventuallyEq_of_mem (g.nhds hp)) _

end Travel

lemma Current.dot_body (V : Current S K Y v h) (hk : Inlage U S K) (hp : p.1 ∈ U) :
    dot (bodyCurl S Y v) p = bodyCurl S Y (snap Y v) p := by
  rw [bodyCurl, bodyCurl, dot, V.move.dirDerivWithin_put hk V.reg_curl V.inside hp]
  by_cases h : p ∈ along Y '' S
  · obtain ⟨q, hq, rfl⟩ := h
    rw [V.move.put_apply hq, V.move.put_apply hq]
    exact V.move.snap_curlY V.reg hq
  · rw [put2_off h, put2_off h]

lemma Current.dot_glow [NearlyInternal.ColKernelTheory] (V : Current S K Y v h) (hk : Inlage U S K)
    (hp : p.1 ∈ U) : dot (glow S Y v) p = glow S Y (snap Y v) p := by
  rw [glow_eq (v := snap Y v)]
  refine (V.cds_glow hk hp [(1, 0)]).trans ?_
  have he : freeze (dot (bodyCurl S Y v)) p.1 = freeze (bodyCurl S Y (snap Y v)) p.1 :=
    funext fun x => V.dot_body hk hp
  exact congrFun (congrArg NearlyInternal.cBs he) p.2

lemma Current.reg_incident_phys [NearlyInternal.ColKernelTheory] (V : Current S K Y v (h ∘ along Y))
    (hk : Inlage U S K) : RegularOn h (along Y '' S) :=
  (V.move.reg_put_image (V.reg_incident hk)).congr (by
    rintro _ ⟨p, hp, rfl⟩; exact (V.move.put_apply (f := h ∘ along Y) hp).symm)

lemma Current.by_snap [NearlyInternal.ColKernelTheory] (V : Current S K Y v (h ∘ along Y))
    (hk : Inlage U S K) (ho : IsOpen (S \ K)) :
    Current S K Y (snap Y v) (dot h ∘ along Y) where
  move := V.move
  reg := V.move.reg_snap V.reg
  inset := V.inset
  inside := V.inside.of_local ho fun p hp he => by
    rw [← V.move.snap_curlY V.reg hp, snap, dirDerivWithin_congr he]
    exact dirDerivWithin_const 0 _
  div p hp := by
    have he : divY Y v =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [V.move.nhds hp] with _ hq using V.div _ hq
    rw [← V.move.snap_divY V.reg hp, snap, dirDerivWithin_congr he, dirDerivWithin_const]
  velo p hp := by
    have nh := V.move.opImage.isOpen.mem_nhds ⟨_, hp, rfl⟩
    have hh := (V.reg_incident_phys hk).regAt nh
    have hg : RegularAt (glow S Y v) (along Y p) := (V.reg_glow hk).regAt
      ((hk.op_base.prod (.univ (X := AsymptoticVector3))).isOpen.mem_nhds ⟨(hk.time hp :), trivial⟩)
    have he : put2 S Y v =ᶠ[𝓝 (along Y p)] fun q => h q + glow S Y v q := by
      filter_upwards [nh]
      rintro _ ⟨q, hq, rfl⟩
      exact (V.move.put_apply hq).trans (V.velo _ hq)
    rw [← V.dot_glow hk (p := along Y p)
      (hk.time hp :), snap, ← V.move.dirDerivWithin_put_image V.reg hp,
      dirDerivWithin_congr he, hh.cdr.dirDerivWithin_add hg.cdr]
    rfl

lemma Move.launch_snap (g : Move S Y) (hv : RegularOn v S) {m : Vec} (hm : RegularOn m S)
    (hl : ∀ t, (fibre S t).Nonempty → Starts S Y v t (freeze m t)) (hz : EqOn (dot Y) 0 S)
    (t : 𝓡) : Starts S Y (snap Y v) t (freeze (dot m) t) := by
  apply Launch.of_curl (g.place t) ((g.reg_snap hv).freeze t) ((hm.timeDot g.isOpen).freeze t)
  intro x hx
  rw [ccurl_eq_axial, ← freeze_curlY]
  let p := (t, x)
  have hp : p ∈ S := hx
  change curlY Y (snap Y v) p = frame Y p *ᵥ axial (frame (dot m) p)
  have he : curlY Y v =ᶠ[𝓝 p] fun q => frame Y q *ᵥ axial (frame m q) := by
    filter_upwards [g.nhds hp] with q hq
    have e := (hl q.1 ⟨q.2, hq⟩).curl_eq (x := q.2) hq
    rw [ccurl_eq_axial, ← freeze_curlY] at e
    exact e
  have ma := ((hm.frame g.isOpen).axial).regAt (g.nhds hp)
  have hz₁ : -labelDrift Y 1 0 p = 0 := by
    have : dirDerivWithin univ (1, 0) Y p = 0 := hz hp
    simp only [labelDrift, this, sub_zero, Matrix.mulVec_zero, neg_zero]
  have hz₂ : dirDerivWithin univ (1, 0) (frame Y) p = 0 :=
    (dirDerivWithin_frame (g.regAt hp) _).trans <|
      (frame_congr (hz.eventuallyEq_of_mem (g.nhds hp))).trans (jacobianWithin_const 0)
  rw [← g.snap_curlY hv hp, snap, dirDerivWithin_congr he,
    hz₁, (g.regAt hp).frame.cdr.dirDerivWithin_mulVec ma.cdr,
    hz₂, Matrix.zero_mulVec, zero_add, dirDerivWithin_axial (hm.regAt (g.nhds hp)).frame,
    dirDerivWithin_frame (hm.regAt (g.nhds hp))]

end AsymptoticField.MovingDomain

end

end OAI.Analysis
