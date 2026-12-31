module

public import OAI.Analysis.AsymptoticField.ChangeOfChart
public import OAI.Analysis.AsymptoticField.SpacetimeFrames
public import OAI.Analysis.AsymptoticField.OpenImage
public import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.MatrixNorm
import OAI.Analysis.AsymptoticField.Material


open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField.MovingDomain

open AsymptoticField Set Filter Topology
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

/-! ## The domains -/

section
variable {T : Type} {T₀ : ℕ → Type} [Model T T₀]
  [NormedAddCommGroup T] [NormedSpace 𝓡 T]
variable {S D : Set (T × AsymptoticVector3)}
  {Y Z : T × AsymptoticVector3 → AsymptoticVector3} {p : T × AsymptoticVector3}

open Function

namespace Travel

lemma slice (h : Travel S Y) (t : T) : IsChange (fibre S t) (freeze Y t) :=
  ⟨OpenRep.fibre h.op t, h.reg.freeze t, h.inj t, fun x hx => h.det (t, x) hx⟩

lemma of_slice (ho : OpenRep S) (hr : RegularOn Y S)
    (hi : ∀ t, IsChange (fibre S t) (freeze Y t)) : Travel S Y :=
  ⟨ho, hr, fun t => (hi t).inj, fun p hp => (hi p.1).det p.2 hp⟩

lemma reg_along (h : Travel S Y) : RegularOn (along Y) S :=
  h.reg.along

lemma inj_along (h : Travel S Y) : InjOn (along Y) S := by
  rintro ⟨s, x⟩ hx ⟨t, y⟩ hy he
  cases (congrArg Prod.fst he : s = t)
  exact Prod.ext rfl (h.inj _ hx hy (congrArg Prod.snd he))

lemma mono (h : Travel S Y) (ho : OpenRep D) (hs : D ⊆ S) : Travel D Y :=
  ⟨ho, h.reg.mono hs, fun t => (h.inj t).mono (fun _ hx => hs hx), fun _ hp => h.det _ (hs hp)⟩

lemma congr (h : Travel S Y) (he : EqOn Z Y S) : Travel S Z :=
  of_slice h.op (h.reg.congr he) fun t => (h.slice t).congr fun _ hx => he hx

lemma comp (g : Travel D Z) (h : Travel S Y) (hm : MapsTo (along Y) S D) :
    Travel S (fun q => Z (along Y q)) :=
  of_slice h.op (g.reg.comp h.reg_along hm) fun t =>
    (g.slice t).comp (h.slice t) fun _ hx => hm hx

variable [ModelVectorSpace T T₀]

lemma isOpen (h : Travel S Y) : IsOpen S := h.op.isOpen

lemma nhds (h : Travel S Y) (hp : p ∈ S) : S ∈ 𝓝 p := h.isOpen.mem_nhds hp

lemma regAt (h : Travel S Y) (hp : p ∈ S) : RegularAt Y p := h.reg.regAt (h.nhds hp)

lemma reg_frame (h : Travel S Y) : RegularOn (frame Y) S :=
  h.reg.frame h.isOpen

lemma reg_inv (h : Travel S Y) : RegularOn (fun q => (frame Y q)⁻¹) S :=
  h.reg_frame.matInv h.det

lemma bijective_fderiv (h : Travel S Y) (p : T × AsymptoticVector3) (hp : p ∈ S) :
    Bijective (fderiv 𝓡 (along Y) p) :=
  bijective_fderiv_fiber (p := freeze Y) (h.regAt hp).diff ((h.slice _).bijective _ hp)

lemma opImage (h : Travel S Y) : OpenRep (along Y '' S) :=
  OpenRep.image_of_reg h.op h.reg_along h.bijective_fderiv

lemma inverse (h : Travel S Y) (he : ∀ p ∈ S, Z (along Y p) = p.2) :
    Travel (along Y '' S) Z := by
  have hr : RegularOn (Z ∘ along Y) S :=
    (show RegularOn Prod.snd S by fun_prop).congr fun p hp => he p hp
  refine of_slice h.opImage (h.reg_along.descend hr h.op h.bijective_fderiv) fun t => ?_
  rw [fibre_image]
  exact (h.slice t).inverse fun x hx => he (t, x) hx

lemma inlage_image {U : Set T} {K : Set (T × AsymptoticVector3)} (h : Travel S Y)
    (hk : Inlage U S K) : Inlage U (along Y '' S) (along Y '' K) := by
  refine ⟨hk.op_base, h.opImage, ?_, image_mono hk.sub, fun _ hb hs => ?_⟩
  · rintro _ ⟨_, hp, rfl⟩
    rw [along_fst]; exact hk.time hp
  · apply ((hk.inner hb hs).image h.reg_along.ni).right
    rintro _ ⟨⟨p, hp, rfl⟩, hu⟩
    exact ⟨p, ⟨hp, hu.1, trivial⟩, rfl⟩

end Travel

namespace Move

lemma place (h : Move S Y) (t : T) : Place (fibre S t) (freeze Y t) :=
  ⟨h.slice t, fun x hx => h.vol (t, x) hx⟩

lemma of_slice (ho : OpenRep S) (hr : RegularOn Y S)
    (hi : ∀ t, Place (fibre S t) (freeze Y t)) : Move S Y :=
  ⟨Travel.of_slice ho hr fun t => (hi t).toIsChange,
    fun p hp => (hi p.1).vol p.2 hp⟩

lemma build (ho : OpenRep S) (hr : RegularOn Y S)
    (hi : ∀ t, InjOn (freeze Y t) (fibre S t))
    (hv : ∀ p ∈ S, (frame Y p).det = 1) : Move S Y :=
  ⟨⟨ho, hr, hi, fun _ hp => (hv _ hp).symm ▸ one_ne_zero⟩, hv⟩

lemma snd (ho : OpenRep S) : Move S Prod.snd :=
  of_slice ho (by fun_prop) fun _ => Place.id (OpenRep.fibre ho _)

lemma mono (h : Move S Y) (ho : OpenRep D) (hs : D ⊆ S) : Move D Y :=
  ⟨h.toTravel.mono ho hs, fun _ hp => h.vol _ (hs hp)⟩

lemma congr (h : Move S Y) (he : EqOn Z Y S) : Move S Z :=
  of_slice h.op (h.reg.congr he) fun t => (h.place t).congr fun _ hx => he hx

lemma comp (g : Move D Z) (h : Move S Y) (hm : MapsTo (along Y) S D) :
    Move S (fun q => Z (along Y q)) :=
  of_slice h.op (g.reg.comp h.reg_along hm) fun t =>
    (g.place t).comp (h.place t) fun _ hx => hm hx

lemma inverse [ModelVectorSpace T T₀] (h : Move S Y) (he : ∀ p ∈ S, Z (along Y p) = p.2) :
    Move (along Y '' S) Z := by
  refine of_slice h.opImage (h.toTravel.inverse he).reg fun t => ?_
  rw [fibre_image]
  exact (h.place t).inverse fun x hx => he (t, x) hx

end Move

variable {A : Type} {A₀ : ℕ → Type} [Model A A₀]
  [NormedAddCommGroup A] [NormedSpace 𝓡 A]
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {f : A → T} {U : Set A} {W : Set (A × AsymptoticVector3)}

lemma _root_.OAI.Analysis.AsymptoticField.RegularOn.feed (hf : RegularOn f U) :
    RegularOn (feed f) (U ×ˢ (univ : Set X)) := by
  unfold MovingDomain.feed
  exact (hf.comp (f := Prod.fst) (by fun_prop) fun _ hp => hp.1).prod (by fun_prop)

lemma Travel.baseOn (h : Travel S Y) (hw : OpenRep W)
    (hr : RegularOn (feed f) W) (hm : MapsTo (feed f) W S) :
    Travel W (fun q => Y (feed f q)) :=
  .of_slice hw (h.reg.comp hr hm) fun a =>
    (h.slice (f a)).mono (OpenRep.fibre hw _) fun _ hx => hm hx

lemma _root_.OAI.Analysis.AsymptoticField.OpenRep.feed
    [ModelVectorSpace X X₀] {S : Set (T × X)} (ho : OpenRep S)
    (hu : OpenRep U) (hf : RegularOn f U) :
    OpenRep ((U ×ˢ univ) ∩ feed f ⁻¹' S) :=
  (hu.prod .univ).inter_preimage hf.feed.ni ho

lemma Travel.base (h : Travel S Y) (hu : OpenRep U) (hf : RegularOn f U) :
    Travel ((U ×ˢ univ) ∩ feed f ⁻¹' S) (fun q => Y (feed f q)) :=
  h.baseOn (OpenRep.feed h.op hu hf) (hf.feed.mono inter_subset_left) inter_subset_right

end

omit [Scale] in
lemma fibre_base {T X A : Type} {S : Set (T × X)} {U : Set A}
    {a : A} (ha : a ∈ U) (f : A → T) :
    fibre ((U ×ˢ univ) ∩ feed f ⁻¹' S) a = fibre S (f a) := by
  ext; simp [feed, ha]

/-! ## Pushing -/

section
variable {T E : Type} [NormedAddCommGroup E]
variable {S K : Set (T × AsymptoticVector3)} {Y : T × AsymptoticVector3 → AsymptoticVector3}
  {p : T × AsymptoticVector3} {f g : T × AsymptoticVector3 → E}

lemma put2_off (hp : p ∉ along Y '' S) : put2 S Y f p = 0 := by
  apply put_off
  rwa [← fibre_image, mem_fibre]

lemma denPush2_off [NormedSpace 𝓡 E] (hp : p ∉ along Y '' S) : denPush2 S Y f p = 0 := by
  apply denPush_off
  rwa [← fibre_image, mem_fibre]

section
variable {A : Type} (Y : T × AsymptoticVector3 → AsymptoticVector3) (f : T × AsymptoticVector3 → E)
  (k : A → T) {U : Set A} {q : A × AsymptoticVector3}

lemma denPush2_base [NormedSpace 𝓡 E] (hq : q.1 ∈ U) :
    denPush2 ((U ×ˢ univ) ∩ feed k ⁻¹' S) (Y ∘ feed k) (f ∘ feed k) q =
      denPush2 S Y f (feed k q) := by
  simp only [denPush2, fibre_base hq]; rfl

end

lemma denPush2_eq [NormedSpace 𝓡 E] :
    denPush2 S Y f = put2 S Y (fun q => |(frame Y q).det|⁻¹ • f q) := rfl

variable {T₀ : ℕ → Type} [Model T T₀] [NormedAddCommGroup T]
  [NormedSpace 𝓡 T] {U : Set T}

namespace Travel

lemma put_apply (h : Travel S Y) (hp : p ∈ S) : put2 S Y f (along Y p) = f p :=
  (h.slice p.1).put_apply (x := p.2) (f := freeze f p.1) hp

lemma put_unique (h : Travel S Y) (he : ∀ p ∈ S, g (along Y p) = f p)
    (hz : ∀ q, q ∉ along Y '' S → g q = 0) : put2 S Y f = g := by
  funext q
  by_cases hq : q ∈ along Y '' S
  · obtain ⟨p, hp, rfl⟩ := hq
    rw [h.put_apply hp, he _ hp]
  · rw [put2_off hq, hz _ hq]

lemma inside_put (h : Travel S Y) (hi : Inside S K f) :
    Inside univ (along Y '' K) (put2 S Y f) := by
  intro q _ hn
  by_cases hq : q ∈ along Y '' S
  · obtain ⟨p, hp, rfl⟩ := hq
    rw [h.put_apply hp] at hn
    exact ⟨p, hi hp hn, rfl⟩
  · exact (hn (put2_off hq)).elim

lemma eventually_put_off [ModelVectorSpace T T₀]
    (h : Travel S Y) (hk : Inlage U S K) (hi : Inside S K f)
    (ht : p.1 ∈ U) (hp : p ∉ along Y '' S) : put2 S Y f =ᶠ[𝓝 p] 0 := by
  obtain ⟨V, hv, he, h₂⟩ := (h.inlage_image hk).gap
  have hm : p ∈ along Y '' S ∪ V := he.symm ▸ (show p ∈ U ×ˢ univ from ⟨ht, trivial⟩)
  filter_upwards [hv.isOpen.mem_nhds (Or.resolve_left hm hp)] with _ hq
  exact (h.inside_put hi).eq_zero trivial (h₂ hq)

variable [NormedSpace 𝓡 E]

lemma denPush_apply (h : Travel S Y) (hp : p ∈ S) :
    denPush2 S Y f (along Y p) = |(frame Y p).det|⁻¹ • f p := by
  rw [denPush2_eq, h.put_apply hp]

lemma inside_denPush (h : Travel S Y) (hi : Inside S K f) :
    Inside univ (along Y '' K) (denPush2 S Y f) := by
  rw [denPush2_eq]
  exact h.inside_put (hi.smul _)

variable [ModelVectorSpace T T₀]

lemma eventually_denPush_off (h : Travel S Y) (hk : Inlage U S K) (hi : Inside S K f)
    (ht : p.1 ∈ U) (hp : p ∉ along Y '' S) : denPush2 S Y f =ᶠ[𝓝 p] 0 := by
  rw [denPush2_eq]
  exact h.eventually_put_off hk (hi.smul _) ht hp

variable {E₀ : ℕ → Type} [Model E E₀] [ModelVectorSpace E E₀]

lemma reg_put_image (h : Travel S Y) (hr : RegularOn f S) :
    RegularOn (put2 S Y f) (along Y '' S) :=
  h.reg_along.descend (hr.congr fun _ hp => h.put_apply hp) h.op h.bijective_fderiv

lemma reg_put (h : Travel S Y) (hk : Inlage U S K) (hr : RegularOn f S) (hi : Inside S K f) :
    RegularOn (put2 S Y f) (U ×ˢ univ) :=
  (h.inlage_image hk).reg (h.reg_put_image hr) ((h.inside_put hi).mono (subset_univ _))

lemma reg_abs_det (h : Travel S Y) :
    RegularOn (fun p => |(frame Y p).det|) S :=
  RegOn.abs h.reg_frame.det h.det

lemma reg_inv_abs_det (h : Travel S Y) :
    RegularOn (fun p => |(frame Y p).det|⁻¹) S :=
  h.reg_abs_det.inv fun _ hp => abs_ne_zero.mpr (h.det _ hp)

lemma reg_denPush (h : Travel S Y) (hk : Inlage U S K) (hr : RegularOn f S) (hi : Inside S K f) :
    RegularOn (denPush2 S Y f) (U ×ˢ univ) := by
  rw [denPush2_eq]
  exact h.reg_put hk (h.reg_inv_abs_det.smul hr) (hi.smul _)

end Travel

lemma Move.denPush_eq [NormedSpace 𝓡 E] (h : Move S Y) :
    denPush2 S Y f = put2 S Y f := by
  funext q
  rw [denPush2, (h.place q.1).denPush_eq]; rfl

end

/-! ## Drift: differentiating pushed densities

To differentiate a pushforward, pull back the direction first. For a
density there is an additional trace term from differentiating the
volume element. Here we derive the strong continuity equation
`dirDerivWithin_denPush` directly, without dualizing.
-/

variable {T E : Type} [NormedAddCommGroup T] [NormedSpace 𝓡 T]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- Label drift for parameter direction `d` and physical direction `v`.
`(d, -labelDrift Y d v p)` maps by the derivative of `along Y` to `(d, v)`. -/
def labelDrift (Y : T × AsymptoticVector3 → AsymptoticVector3) (d : T)
    (v : AsymptoticVector3) (p : T × AsymptoticVector3) : AsymptoticVector3 :=
  (frame Y p)⁻¹ *ᵥ (dirDerivWithin univ (d, 0) Y p - v)

/-- Divergence of the mass flux with velocity `L`. -/
def massDiv (L : T × AsymptoticVector3 → AsymptoticVector3)
    (f : T × AsymptoticVector3 → E) (p : T × AsymptoticVector3) : E :=
  dirDerivWithin univ (0, L p) f p + (frame L p).trace • f p

variable {S K : Set (T × AsymptoticVector3)}
  {Y L : T × AsymptoticVector3 → AsymptoticVector3} {p : T × AsymptoticVector3}
  {f : T × AsymptoticVector3 → E}

lemma Inside.massDiv (hi : Inside S K f) (ho : IsOpen (S \ K)) :
    Inside S K (massDiv L f) :=
  hi.of_local ho fun _ _ he => by
    rw [MovingDomain.massDiv, dirDerivWithin_congr he, he.eq_of_nhds]; simp
      [AsymptoticField.dirDerivWithin]

variable {T₀ E₀ : ℕ → Type} [Model T T₀] [Model E E₀]

lemma massDiv_eq (hl : RegularAt L p) (hf : RegularAt f p) :
    massDiv L f p = ∑ i, dirDerivWithin univ (0, asymptoticUnitVec i) (fun q => L q i • f q) p := by
  have he : ((0 : T), L p) = ∑ i, L p i • ((0 : T), (asymptoticUnitVec i : AsymptoticVector3)) := by
    ext i <;> simp [asymptoticUnitVec, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  simp only [(hl.apply _).cdr.dirDerivWithin_smul hf.cdr,
    hl.cdr.dirDerivWithin_apply, Finset.sum_add_distrib]
  rw [massDiv, add_comm, Matrix.trace, Finset.sum_smul, he]
  simp only [Matrix.diag_apply, frame_apply hl, dirDerivWithin_univ, map_sum, map_smul]

lemma _root_.OAI.Analysis.AsymptoticField.RegularOn.massDiv [ModelVectorSpace E E₀]
    (hl : RegularOn L S) (hf : RegularOn f S) (ho : IsOpen S) :
    RegularOn (massDiv L f) S := by
  have hr (i : Fin 3) : RegularOn (AsymptoticField.dirDerivWithin univ
    (0, asymptoticUnitVec i) (fun q => L q i • f q)) S :=
    ((hl.apply i).smul hf).cds_univ ho [_]
  have hg : RegularOn (fun p => ∑ i, AsymptoticField.dirDerivWithin univ
    (0, asymptoticUnitVec i) (fun q => L q i • f q) p) S := by
    fun_prop
  exact hg.congr fun _ hp => massDiv_eq (hl.regAt (ho.mem_nhds hp)) (hf.regAt (ho.mem_nhds hp))

lemma Travel.mulVec_labelDrift (h : Travel S Y) (hp : p ∈ S) (d : T) (v : AsymptoticVector3) :
    frame Y p *ᵥ labelDrift Y d v p = dirDerivWithin univ (d, 0) Y p - v := by
  rw [labelDrift, mulVec_inv _ (h.det _ hp).isUnit]

variable [ModelVectorSpace T T₀]

namespace Travel

lemma reg_labelDrift (h : Travel S Y) (d : T) (v : AsymptoticVector3) :
    RegularOn (labelDrift Y d v) S :=
  h.reg_inv.mulVec ((h.reg.cds_univ h.isOpen [(d, 0)]).sub (by fun_prop))

lemma dirDerivWithin_lift (h : Travel S Y) (hp : p ∈ S) (d : T) (v : AsymptoticVector3) :
    dirDerivWithin univ (d, -labelDrift Y d v p) Y p = v := by
  rw [dirDerivWithin_split (h.regAt hp), Matrix.mulVec_neg, h.mulVec_labelDrift hp]
  simp

lemma dirDerivWithin_labelDrift (h : Travel S Y) (hp : p ∈ S) (d : T) (v : AsymptoticVector3) :
    dirDerivWithin univ (d, -labelDrift Y d v p) (along Y) p = (d, v) := by
  rw [dirDerivWithin_along (h.regAt hp), h.dirDerivWithin_lift hp]

lemma dirDerivWithin_det_labelDrift (h : Travel S Y) (hp : p ∈ S) (d : T) (v : AsymptoticVector3) :
    dirDerivWithin univ (d, -labelDrift Y d v p) (fun q => (frame Y q).det) p =
      (frame Y p).det * (frame (labelDrift Y d v) p).trace := by
  -- Velocity -drift in the chart is v in space; determinant's logarithmic
  -- rate is therefore div v - div (-drift).
  have hf := ((h.reg_labelDrift d v).regAt (h.nhds hp)).freeze
  refine (Material.change_det (P := freeze Y) (d := d) (t := p.1) (x := p.2)
    (h.regAt hp) hf.neg (.const v) ?_).trans ?_
  · filter_upwards [(h.slice _).op.isOpen.mem_nhds hp] with y hy using h.dirDerivWithin_lift hy d v
  · have e := (RegularAt.const 0).cdiv_sub hf
    simp only [zero_sub, cdiv_const] at e
    rw [e, cdiv_const, zero_sub, neg_neg, ← trace_jacobianWithin]; rfl

lemma dirDerivWithin_abs_det_labelDrift (h : Travel S Y)
    (hp : p ∈ S) (d : T) (v : AsymptoticVector3) :
    dirDerivWithin univ (d, -labelDrift Y d v p) (fun q => |(frame Y q).det|) p =
      |(frame Y p).det| * (frame (labelDrift Y d v) p).trace := by
  have hr := (h.regAt hp).frame.det
  rcases lt_or_gt_of_ne (h.det _ hp) with hn | hn
  · have he : (fun q => |(frame Y q).det|) =ᶠ[𝓝 p] (fun q => -(frame Y q).det) :=
      (hr.diff.continuousAt.eventually (gt_mem_nhds hn)).mono fun _ hq => abs_of_neg hq
    rw [dirDerivWithin_congr he, hr.cdr.dirDerivWithin_neg,
      h.dirDerivWithin_det_labelDrift hp, abs_of_neg hn, neg_mul]
  · have he : (fun q => |(frame Y q).det|) =ᶠ[𝓝 p] (fun q => (frame Y q).det) :=
      (hr.diff.continuousAt.eventually (lt_mem_nhds hn)).mono fun _ hq => abs_of_pos hq
    rw [dirDerivWithin_congr he, h.dirDerivWithin_det_labelDrift hp, abs_of_pos hn]

variable [ModelVectorSpace E E₀]

lemma dirDerivWithin_put_image (h : Travel S Y) (hr : RegularOn f S)
    (hp : p ∈ S) (d : T) (v : AsymptoticVector3) :
    dirDerivWithin univ (d, v) (put2 S Y f)
      (along Y p) = dirDerivWithin univ (d, -labelDrift Y d v p) f p := by
  have hg := (h.reg_put_image hr).regAt (h.opImage.isOpen.mem_nhds ⟨p, hp, rfl⟩)
  have he : (fun q => put2 S Y f (along Y q)) =ᶠ[𝓝 p] f := by
    filter_upwards [h.nhds hp] with _ hq using h.put_apply hq
  rw [← dirDerivWithin_congr he, hg.cdr.dirDerivWithin_after
    (h.regAt hp).along.cdr, h.dirDerivWithin_labelDrift hp]

lemma dirDerivWithin_denPush_image (h : Travel S Y) (hr : RegularOn f S) (hp : p ∈ S)
    (d : T) (v : AsymptoticVector3) :
    dirDerivWithin univ (d, v) (denPush2 S Y f) (along Y p) =
      |(frame Y p).det|⁻¹ • (dirDerivWithin univ (d, 0) f p - massDiv (labelDrift Y d v) f p) := by
  have ha := h.reg_abs_det.regAt (h.nhds hp)
  have hn := abs_ne_zero.mpr (h.det _ hp)
  have hi := h.reg_inv_abs_det.regAt (h.nhds hp)
  rw [denPush2_eq, h.dirDerivWithin_put_image (h.reg_inv_abs_det.smul hr) hp,
    hi.cdr.dirDerivWithin_smul (hr.regAt (h.nhds hp)).cdr,
      ha.cdr.dirDerivWithin_inv hn, h.dirDerivWithin_abs_det_labelDrift hp,
    show (d, -labelDrift Y d v p) = (d, 0) + -(0, labelDrift Y d v p) by simp,
    dirDerivWithin_add_dir, dirDerivWithin_neg_dir, massDiv]
  have e (a b : 𝓡) (h : a ≠ 0) : a * b / a ^ 2 = a⁻¹ * b := by field_simp
  rw [e _ _ hn]
  module

variable {U : Set T}

lemma dirDerivWithin_put (h : Travel S Y) (hk : Inlage U S K) (hr : RegularOn f S) (hi : Inside S K f)
    (ht : p.1 ∈ U) (d : T) (v : AsymptoticVector3) :
    dirDerivWithin univ (d, v) (put2 S Y f) p =
      put2 S Y (fun q => dirDerivWithin univ (d, -labelDrift Y d v q) f q) p := by
  by_cases hp : p ∈ along Y '' S
  · obtain ⟨x, hx, rfl⟩ := hp
    rw [h.put_apply hx, h.dirDerivWithin_put_image hr hx]
  · rw [put2_off hp, dirDerivWithin_congr (h.eventually_put_off hk hi ht hp)]
    simp [dirDerivWithin]

/-- A physical derivative of a pushed density equals the push of
(direct parameter derivative minus divergence of label drift flux).
Here the drift has sign such that holding position fixed moves labels
by minus the drift (for `v = 0`). See `labelDrift`. -/
lemma dirDerivWithin_denPush (h : Travel S Y)
    (hk : Inlage U S K) (hr : RegularOn f S) (hi : Inside S K f)
    (ht : p.1 ∈ U) (d : T) (v : AsymptoticVector3) :
    dirDerivWithin univ (d, v) (denPush2 S Y f) p =
      denPush2 S Y (fun q => dirDerivWithin univ (d, 0) f q - massDiv (labelDrift Y d v) f q) p := by
  by_cases hp : p ∈ along Y '' S
  · obtain ⟨x, hx, rfl⟩ := hp
    rw [h.denPush_apply hx, h.dirDerivWithin_denPush_image hr hx]
  · rw [denPush2_off hp, dirDerivWithin_congr (h.eventually_denPush_off hk hi ht hp)]
    simp [dirDerivWithin]

end Travel

lemma Move.dirDerivWithin_det_zero (h : Move S Y) (hp : p ∈ S) (d : T × AsymptoticVector3) :
    dirDerivWithin univ d (fun q => (frame Y q).det) p = 0 := by
  have he : (fun q => (frame Y q).det) =ᶠ[𝓝 p] (fun _ => 1) := by
    filter_upwards [h.nhds hp] with _ hq using h.vol _ hq
  rw [dirDerivWithin_congr he, dirDerivWithin_const]

end AsymptoticField.MovingDomain

end

end OAI.Analysis
