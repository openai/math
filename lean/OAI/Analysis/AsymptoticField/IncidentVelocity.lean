module

import OAI.Analysis.AsymptoticField.ChangeOfChart
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Definition
public import OAI.Analysis.AsymptoticField.MotionOperators


open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField.MovingDomain

open AsymptoticField Set Filter Topology
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

/-!
## Velocity at one time
-/

section

variable {Ω D K J : Set AsymptoticVector3}
  {Y Z v w h k : AsymptoticVector3 → AsymptoticVector3} {x : AsymptoticVector3}

lemma _root_.OAI.Analysis.AsymptoticField.SpatialIntegral.IsChange.supp_put {E : Type}
    [NormedAddCommGroup E] {f : AsymptoticVector3 → E}
    (g : IsChange Ω Y) (hk : Inset Ω K) (hi : Inside Ω K f) :
    BoundedSupport (put Ω Y f) :=
  BoundedSupport.iff_isBounded.mpr ((g.inset_image hk).isBounded.subset (g.inside_put hi).support)

lemma Place.glow_eq (g : Place Ω Y) (he : EqOn (curlAt Y w) (curlAt Y v) Ω) :
    glowAt Ω Y w = glowAt Ω Y v :=
  congrArg NearlyInternal.cBs (g.put_congr (fun _ _ => rfl) he)

lemma Place.glow_congr (g : Place Ω Y) (hy : EqOn Z Y Ω) (hv : EqOn w v Ω) :
    glowAt Ω Z w = glowAt Ω Y v :=
  congrArg NearlyInternal.cBs
    (g.put_congr hy fun _ hx => curlAt_congr (hy.eventuallyEq_of_mem (g.nhds hx))
    (hv.eventuallyEq_of_mem (g.nhds hx)))

lemma Place.glow_restrict (g : Place Ω Y) (ho : OpenRep D) (hs : D ⊆ Ω)
    (hi : Inside Ω D (curlAt Y v)) : glowAt D Y v = glowAt Ω Y v :=
  congrArg NearlyInternal.cBs (g.put_restrict ho hs hi)

namespace Velocity

lemma regAt (V : Velocity Ω K Y v h) (hx : x ∈ Ω) : RegularAt v x :=
  V.reg.regAt (V.place.nhds hx)

lemma reg_curl (V : Velocity Ω K Y v h) : RegularOn (curlAt Y v) Ω :=
  V.place.reg_curlAt V.reg

lemma regular_put (V : Velocity Ω K Y v h) : Regular (put Ω Y (curlAt Y v)) :=
  V.place.regular_put V.inset V.reg_curl V.inside

lemma supp_put (V : Velocity Ω K Y v h) : BoundedSupport (put Ω Y (curlAt Y v)) :=
  V.place.supp_put V.inset V.inside

lemma div_put (V : Velocity Ω K Y v h) :
    cdiv univ (put Ω Y (curlAt Y v)) = 0 := by
  rw [V.place.cdiv_put V.inset V.reg_curl V.inside]
  exact V.place.put_unique (fun _ hx => (V.place.div_curlAt V.reg hx).symm) (fun _ _ => rfl)

lemma congr (V : Velocity Ω K Y v h)
    (hy : EqOn Z Y Ω) (hv : EqOn w v Ω) (hh : EqOn k h Ω) :
    Velocity Ω K Z w k where
  place := V.place.congr hy
  reg := V.reg.congr hv
  inset := V.inset
  inside := V.inside.congr fun _ hx => curlAt_congr
    (hy.eventuallyEq_of_mem (V.place.nhds hx)) (hv.eventuallyEq_of_mem (V.place.nhds hx))
  div _ hx := (divAt_congr (hy.eventuallyEq_of_mem (V.place.nhds hx))
    (hv.eventuallyEq_of_mem (V.place.nhds hx))).trans (V.div _ hx)
  velo _ hx := by rw [hv hx, hh hx, hy hx, V.place.glow_congr hy hv]; exact V.velo _ hx

lemma narrow (V : Velocity Ω K Y v h) (hk : Inset Ω J) (hi : Inside Ω J (curlAt Y v)) :
    Velocity Ω J Y v h :=
  { V with inset := hk, inside := hi }

lemma widen (V : Velocity Ω K Y v h) (hk : Inset Ω J) (hs : K ⊆ J) :
    Velocity Ω J Y v h :=
  V.narrow hk (V.inside.weaken hs)

lemma restrict (V : Velocity Ω K Y v h) (ho : OpenRep D) (hs : D ⊆ Ω) (hk : Inset D K) :
    Velocity D K Y v h where
  place := V.place.mono ho hs
  reg := V.reg.mono hs
  inset := hk
  inside := V.inside.mono hs
  div _ hx := V.div _ (hs hx)
  velo _ hx := by
    rw [V.place.glow_restrict ho hs (V.inside.weaken hk.sub)]
    exact V.velo _ (hs hx)

lemma eq_of_curl (V : Velocity Ω K Y v h) (W : Velocity Ω J Y w k) (hh : EqOn h k Ω)
    (he : EqOn (curlAt Y v) (curlAt Y w) Ω) : EqOn v w Ω := by
  intro x hx
  rw [V.velo x hx, W.velo x hx, hh hx, V.place.glow_eq he]

variable [NearlyInternal.ColKernelTheory]

lemma regular_glow (V : Velocity Ω K Y v h) : Regular (glowAt Ω Y v) :=
  NearlyInternal.cBs_op.reg V.regular_put V.supp_put

lemma div_glow (V : Velocity Ω K Y v h) :
    cdiv univ (glowAt Ω Y v) = 0 :=
  NearlyInternal.cdiv_cBs V.regular_put V.supp_put

lemma curl_glow (V : Velocity Ω K Y v h) :
    ccurl univ (glowAt Ω Y v) = put Ω Y (curlAt Y v) :=
  (NearlyInternal.ccurl_cBs V.regular_put V.supp_put).trans
    (NearlyInternal.cLeray_of_cdiv_zero V.regular_put V.supp_put V.div_put)

omit [NearlyInternal.ColKernelTheory] in
private lemma incident_eq (V : Velocity Ω K Y v h) :
    EqOn h (fun z => v z - (glowAt Ω Y v ∘ Y) z) Ω :=
  fun _ hz => (sub_eq_iff_eq_add.mpr (V.velo _ hz)).symm

lemma reg_incident (V : Velocity Ω K Y v h) : RegularOn h Ω :=
  (V.reg.sub (V.regular_glow.comp V.place.reg (mapsTo_univ _ _))).congr V.incident_eq

lemma div_incident (V : Velocity Ω K Y v h) (hx : x ∈ Ω) : divAt Y h x = 0 := by
  have hr := V.regular_glow.regAt (x := Y x) univ_mem
  have he := V.incident_eq.eventuallyEq_of_mem (V.place.nhds hx)
  have hc : RegularAt (glowAt Ω Y v ∘ Y) x := hr.comp (V.place.regAt hx)
  rw [divAt_congr .rfl he, divAt_sub (V.regAt hx) hc, V.div x hx, V.place.divAt_comp hx hr,
    V.div_glow, Pi.zero_apply, sub_self]

lemma curl_incident (V : Velocity Ω K Y v h) (hx : x ∈ Ω) : curlAt Y h x = 0 := by
  have hr := V.regular_glow.regAt (x := Y x) univ_mem
  have he := V.incident_eq.eventuallyEq_of_mem (V.place.nhds hx)
  have hc : RegularAt (glowAt Ω Y v ∘ Y) x := hr.comp (V.place.regAt hx)
  rw [curlAt_congr .rfl he, curlAt_sub (V.regAt hx) hc, V.place.curlAt_comp hx hr,
    V.curl_glow, V.place.put_apply hx, sub_self]

lemma glow_add (V : Velocity Ω K Y v h) (W : Velocity Ω J Y w k) :
    glowAt Ω Y (fun z => v z + w z) = glowAt Ω Y v + glowAt Ω Y w := by
  have he : EqOn (curlAt Y (fun z => v z + w z))
      (fun z => curlAt Y v z + curlAt Y w z) Ω :=
    fun _ hx => curlAt_add (V.regAt hx) (W.regAt hx)
  unfold glowAt
  rw [V.place.put_congr (fun _ _ => rfl) he, put_add]
  exact NearlyInternal.cBs_op.add V.regular_put W.regular_put V.supp_put W.supp_put

lemma add (V : Velocity Ω K Y v h) (W : Velocity Ω K Y w k) :
    Velocity Ω K Y (fun z => v z + w z) (fun z => h z + k z) where
  place := V.place
  reg := V.reg.add W.reg
  inset := V.inset
  inside := (V.inside.add W.inside).congr fun _ hx => curlAt_add (V.regAt hx) (W.regAt hx)
  div x hx := by
    rw [divAt_add (V.regAt hx) (W.regAt hx), V.div x hx, W.div x hx, add_zero]
  velo x hx := by
    rw [V.glow_add W, Pi.add_apply, V.velo x hx, W.velo x hx]
    abel

lemma glow_smul (V : Velocity Ω K Y v h) (a : 𝓡) :
    glowAt Ω Y (fun z => a • v z) = a • glowAt Ω Y v := by
  have he : EqOn (curlAt Y (fun z => a • v z)) (fun z => a • curlAt Y v z) Ω :=
    fun _ _ => curlAt_const_smul v _
  unfold glowAt
  rw [V.place.put_congr (fun _ _ => rfl) he, put_smul]
  exact NearlyInternal.cBs_op.smul a V.regular_put V.supp_put

lemma smul (V : Velocity Ω K Y v h) (a : 𝓡) :
    Velocity Ω K Y (fun z => a • v z) (fun z => a • h z) where
  place := V.place
  reg := .smul (by fun_prop) V.reg
  inset := V.inset
  inside := (V.inside.smul (fun _ => a)).congr fun _ _ => curlAt_const_smul v _
  div x hx := by rw [divAt_const_smul, V.div x hx, smul_zero]
  velo x hx := by rw [V.glow_smul a, Pi.smul_apply, V.velo x hx, smul_add]

lemma glow_sub (V : Velocity Ω K Y v h) (W : Velocity Ω J Y w k) :
    glowAt Ω Y (fun z => v z - w z) = glowAt Ω Y v - glowAt Ω Y w := by
  have ha := V.glow_add (W.smul (-1))
  rw [W.glow_smul] at ha
  simpa only [sub_eq_add_neg, neg_one_smul] using ha

lemma sub (V : Velocity Ω K Y v h) (W : Velocity Ω K Y w k) :
    Velocity Ω K Y (fun z => v z - w z) (fun z => h z - k z) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using V.add (W.smul (-1))

lemma _root_.OAI.Analysis.AsymptoticField.MovingDomain.Place.glow_zero (g : Place Ω Y)
    (hc : ∀ x ∈ Ω, curlAt Y v x = 0) :
    glowAt Ω Y v = 0 := by
  have he : put Ω Y (curlAt Y v) = 0 :=
    g.put_unique (fun _ hx => (hc _ hx).symm) (fun _ _ => rfl)
  rw [glowAt, he, NearlyInternal.cBs_op.zero]

lemma of_incident (g : Place Ω Y) (hk : Inset Ω K) (hr : RegularOn h Ω)
    (hd : ∀ x ∈ Ω, divAt Y h x = 0) (hc : ∀ x ∈ Ω, curlAt Y h x = 0) :
    Velocity Ω K Y h h where
  place := g
  reg := hr
  inset := hk
  inside := inside_iff.mpr fun _ hx _ => hc _ hx
  div := hd
  velo _ _ := by rw [g.glow_zero hc, Pi.zero_apply, add_zero]

lemma zero (g : Place Ω Y) (hk : Inset Ω K) :
    Velocity Ω K Y (fun _ => 0) (fun _ => 0) :=
  of_incident g hk (by fun_prop) (fun _ _ => divAt_const 0) (fun _ _ => curlAt_const 0)

lemma incident (V : Velocity Ω K Y v h) : Velocity Ω K Y h h :=
  of_incident V.place V.inset V.reg_incident (fun _ => V.div_incident)
    (fun _ => V.curl_incident)

lemma self_issued (V : Velocity Ω K Y v h) :
    Velocity Ω K Y (glowAt Ω Y v ∘ Y) (fun _ => 0) :=
  (V.sub V.incident).congr (fun _ _ => rfl)
    (fun x hx => by dsimp; rw [V.velo x hx, add_sub_cancel_left])
    (fun _ _ => (sub_self _).symm)

end Velocity

/-! ### Change of labels -/

/-- Rebase on a label subchart that covers the vorticity. -/
lemma Place.glow_comp (f : Place Ω Y) (g : Place D Z) (hm : MapsTo Z D Ω)
    (hr : RegularOn v Ω) (hi : Inside Ω (Z '' D) (curlAt Y v)) :
    glowAt D (Y ∘ Z) (v ∘ Z) = glowAt Ω Y v := by
  have he (x) (hx : x ∈ D) : curlAt (Y ∘ Z) (v ∘ Z) x = curlAt Y v (Z x) :=
    curlAt_comp (g.regAt hx) (g.det _ hx) (f.regAt (hm hx))
      (hr.regAt (f.nhds (hm hx)))
  have hp : put D Z (curlAt (Y ∘ Z) (v ∘ Z)) = Ω.indicator (curlAt Y v) := by
    refine g.put_unique (fun x hx => ?_) (fun x hx => ?_)
    · rw [he x hx, indicator_of_mem (hm hx)]
    · by_cases hn : x ∈ Ω
      · rw [indicator_of_mem hn]
        exact hi.eq_zero hn hx
      · exact indicator_of_notMem hn _
  unfold glowAt
  rw [f.put_comp g.toIsChange hm, hp]
  exact congrArg NearlyInternal.cBs (f.put_congr (fun _ _ => rfl) fun _ hx => indicator_of_mem hx _)

lemma Velocity.comp (V : Velocity Ω K Y v h) (g : Place D Z) (hm : MapsTo Z D Ω)
    (hj : Inset D J) (hc : K ⊆ Z '' J) :
    Velocity D J (Y ∘ Z) (v ∘ Z) (h ∘ Z) where
  place := V.place.comp g hm
  reg := V.reg.comp g.reg hm
  inset := hj
  inside := by
    intro x hx hn
    rw [curlAt_comp (g.regAt hx) (g.det _ hx)
      (V.place.regAt (hm hx)) (V.regAt (hm hx))] at hn
    obtain ⟨z, hz, he⟩ := hc (V.inside (hm hx) hn)
    exact g.inj (hj.sub hz) hx he ▸ hz
  div x hx := by
    rw [divAt_comp (g.regAt hx) (g.det _ hx)
      (V.place.regAt (hm hx)) (V.regAt (hm hx)), V.div _ (hm hx)]
  velo x hx := by
    rw [V.place.glow_comp g hm V.reg (V.inside.weaken (hc.trans (image_mono hj.sub)))]
    exact V.velo _ (hm hx)

end

/-!
## Operations on currents
-/

section

variable {T : Type}
variable {S D K J : Set (T × AsymptoticVector3)}
  {Y Z v w h k : T × AsymptoticVector3 → AsymptoticVector3} {p : T × AsymptoticVector3}

lemma freeze_glow (t : T) :
    freeze (glow S Y v) t = glowAt (fibre S t) (freeze Y t) (freeze v t) := rfl

variable {T₀ : ℕ → Type} [Model T T₀]
  [NormedAddCommGroup T] [NormedSpace 𝓡 T]

lemma Move.glow_congr (g : Move S Y) (hy : EqOn Z Y S) (hv : EqOn w v S) :
    glow S Z w = glow S Y v := by
  funext ⟨t, x⟩
  exact congrFun ((g.place t).glow_congr (Z := freeze Z t) (w := freeze w t)
    (v := freeze v t) (fun _ hx => hy hx) (fun _ hx => hv hx)) x

lemma Move.glow_restrict (g : Move S Y) (ho : OpenRep D) (hs : D ⊆ S)
    (hi : Inside S D (curlY Y v)) : glow D Y v = glow S Y v := by
  funext ⟨t, x⟩
  have hc := hi.slice t
  rw [freeze_curlY] at hc
  exact congrFun ((g.place t).glow_restrict (OpenRep.fibre ho t) (fibre_mono hs t) hc) x

namespace Current

lemma velocity (V : Current S K Y v h) (t : T) :
    Velocity (fibre S t) (fibre K t) (freeze Y t) (freeze v t) (freeze h t) where
  place := V.move.place t
  reg := V.reg.freeze t
  inset := V.inset t
  inside := by rw [← freeze_curlY]; exact V.inside.slice t
  div x hx := by rw [← freeze_divY]; exact V.div (t, x) hx
  velo x hx := V.velo (t, x) hx

lemma velocity_prod {U : Set T} {Ω K : Set AsymptoticVector3}
    (V : Current (U ×ˢ Ω) (U ×ˢ K) Y v h) {t} (ht : t ∈ U) :
    Velocity Ω K (freeze Y t) (freeze v t) (freeze h t) := by
  simpa only [fibre_prod_of_mem ht] using V.velocity t

lemma of_velocity (ho : OpenRep S) (hy : RegularOn Y S) (hv : RegularOn v S)
    (H : ∀ t, Velocity (fibre S t) (fibre K t) (freeze Y t) (freeze v t) (freeze h t)) :
    Current S K Y v h where
  move := Move.of_slice ho hy fun t => (H t).place
  reg := hv
  inset t := (H t).inset
  inside := by
    rintro ⟨t, x⟩ hx hn
    apply (H t).inside (p := x) hx
    rw [← freeze_curlY]
    exact hn
  div := by
    rintro ⟨t, x⟩ hx
    change freeze (divY Y v) t x = 0
    rw [freeze_divY]
    exact (H t).div x hx
  velo p hp := (H p.1).velo p.2 hp

lemma sub_core (V : Current S K Y v h) : K ⊆ S :=
  fun p hp => (V.inset p.1).sub (a := p.2) hp

lemma regAt [ModelVectorSpace T T₀] (V : Current S K Y v h) (hp : p ∈ S) : RegularAt v p :=
  V.reg.regAt (V.move.nhds hp)

lemma reg_curl [ModelVectorSpace T T₀] (V : Current S K Y v h) : RegularOn (curlY Y v) S :=
  V.move.reg_curlY V.reg

lemma of_velocity_on (ho : OpenRep S) (hy : RegularOn Y S) (hv : RegularOn v S) (hs : K ⊆ S)
    (H : ∀ t, (fibre S t).Nonempty →
      Velocity (fibre S t) (fibre K t) (freeze Y t) (freeze v t) (freeze h t)) :
    Current S K Y v h := by
  apply of_velocity ho hy hv
  intro t
  by_cases ht : (fibre S t).Nonempty
  · exact H t ht
  have n : ∀ x, x ∉ fibre S t := fun x hx => ht ⟨x, hx⟩
  exact ⟨.build (OpenRep.fibre ho t) (hy.freeze t)
    (fun _ hx => (n _ hx).elim) (fun _ hx => (n _ hx).elim),
    hv.freeze t, Inset.empty.right (fun _ hx => (n _ (fibre_mono hs t hx)).elim),
    fun _ hx => (n _ hx).elim, fun _ hx => (n _ hx).elim, fun _ hx => (n _ hx).elim⟩

lemma congr (V : Current S K Y v h)
    (hy : EqOn Z Y S) (hv : EqOn w v S) (hh : EqOn k h S) :
    Current S K Z w k :=
  of_velocity V.move.op (V.move.reg.congr hy) (V.reg.congr hv)
    fun t => (V.velocity t).congr (fun _ hx => hy hx) (fun _ hx => hv hx) (fun _ hx => hh hx)

lemma comp (V : Current S K Y v h)
    (g : Move D Z) (hm : MapsTo (along Z) D S)
    (hj : ∀ t, Inset (fibre D t) (fibre J t))
    (hc : ∀ t, (fibre D t).Nonempty → fibre K t ⊆ freeze Z t '' fibre J t) :
    Current D J (Y ∘ along Z) (v ∘ along Z) (h ∘ along Z) :=
  of_velocity_on g.op (V.move.reg.comp g.reg_along hm) (V.reg.comp g.reg_along hm)
    (fun p hp => (hj p.1).sub (a := p.2) hp) fun t ht =>
      (V.velocity t).comp (g.place t) (fun _ hx => hm hx) (hj t) (hc t ht)

variable [NearlyInternal.ColKernelTheory]

lemma zero (g : Move S Y) (hk : ∀ t, Inset (fibre S t) (fibre K t)) :
    Current S K Y (fun _ => 0) (fun _ => 0) :=
  of_velocity g.op g.reg (by fun_prop) fun t => Velocity.zero (g.place t) (hk t)

lemma add (V : Current S K Y v h) (W : Current S K Y w k) :
    Current S K Y (fun p => v p + w p) (fun p => h p + k p) :=
  of_velocity V.move.op V.move.reg (V.reg.add W.reg)
    fun t => (V.velocity t).add (W.velocity t)

lemma glow_add (V : Current S K Y v h) (W : Current S J Y w k) :
    glow S Y (fun p => v p + w p) = glow S Y v + glow S Y w := by
  funext ⟨t, x⟩
  exact congrFun ((V.velocity t).glow_add (W.velocity t)) x

lemma sub (V : Current S K Y v h) (W : Current S K Y w k) :
    Current S K Y (fun p => v p - w p) (fun p => h p - k p) :=
  of_velocity V.move.op V.move.reg (V.reg.sub W.reg)
    fun t => (V.velocity t).sub (W.velocity t)

lemma glow_sub (V : Current S K Y v h) (W : Current S J Y w k) :
    glow S Y (fun p => v p - w p) = glow S Y v - glow S Y w := by
  funext ⟨t, x⟩
  exact congrFun ((V.velocity t).glow_sub (W.velocity t)) x

lemma smul_time (V : Current S K Y v h) {a : T → 𝓡}
    (ha : RegularOn (fun p => a p.1) S) :
    Current S K Y (fun p => a p.1 • v p) (fun p => a p.1 • h p) :=
  of_velocity V.move.op V.move.reg (ha.smul V.reg)
    fun t => (V.velocity t).smul (a t)

lemma smul (V : Current S K Y v h) (a : 𝓡) :
    Current S K Y (fun p => a • v p) (fun p => a • h p) :=
  V.smul_time (a := fun _ => a) (by fun_prop)

lemma glow_smul (V : Current S K Y v h) (a : T → 𝓡) (p : T × AsymptoticVector3) :
    glow S Y (fun q => a q.1 • v q) p = a p.1 • glow S Y v p :=
  congrFun ((V.velocity p.1).glow_smul (a p.1)) p.2

lemma div_incident (V : Current S K Y v h) (hp : p ∈ S) : divY Y h p = 0 := by
  change freeze (divY Y h) p.1 p.2 = 0
  rw [freeze_divY]
  exact (V.velocity p.1).div_incident hp

lemma curl_incident (V : Current S K Y v h) (hp : p ∈ S) : curlY Y h p = 0 := by
  change freeze (curlY Y h) p.1 p.2 = 0
  rw [freeze_curlY]
  exact (V.velocity p.1).curl_incident hp

end Current

end

/-!
## Stability of glow at a fixed motion
-/

section

variable [NearlyInternal.ColKernelTheory]

private lemma biotSavart_gap {S K : Set AsymptoticVector3}
    {Y u v : AsymptoticVector3 → AsymptoticVector3} (g : IsChange S Y)
    (hk : Inset S K) (safe : ∀ x ∈ S, ‖Y x‖ ≤ 1)
    (ru : RegularOn u S) (rv : RegularOn v S) (iu : Inside S K u) (iv : Inside S K v)
    {ε} (he : 0 ≤ ε) (h : ∀ x ∈ S, ‖u x - v x‖ ≤ ε) (y) :
    ‖NearlyInternal.cBs (put S Y u) y - NearlyInternal.cBs (put S Y v) y‖ ≤ ε := by
  have a := g.regular_put hk ru iu
  have b := g.regular_put hk rv iv
  rw [← Pi.sub_apply, ← NearlyInternal.cBs_op.sub a b (g.supp_put hk iu) (g.supp_put hk iv)]
  refine (NearlyInternal.cBs_op.norm (a.sub b) one_pos
    (c := 0) ?_ (A := ε) ?_ y (.inl (by norm_num))).trans ?_
  · intro x hn
    by_cases hx : x ∈ Y '' S
    · obtain ⟨z, hz, rfl⟩ := hx
      exact mem_closedBall_zero_iff.mpr (safe _ hz)
    · exact (hn (by dsimp; rw [put_off hx, put_off hx, sub_zero])).elim
  · intro x
    have := put_norm_le (Y := Y) (f := fun z => u z - v z) he h x
    rw [put_sub] at this
    exact this
  · rw [Real.one_rpow, one_mul]

variable {T : Type} {T₀ : ℕ → Type} [Model T T₀]
  [NormedAddCommGroup T] [NormedSpace 𝓡 T] [ModelVectorSpace T T₀]

lemma Current.glow_gap {S K : Set (T × AsymptoticVector3)}
    {Y v w h : T × AsymptoticVector3 → AsymptoticVector3}
    (V : Current S K Y v h)
    (safe : ∀ p ∈ S, ‖Y p‖ ≤ 1)
    (reg : RegularOn (curlY Y w) S) (inside : Inside S K (curlY Y w))
    {ε} (he : 0 ≤ ε) (gap : ∀ p ∈ S, ‖curlY Y v p - curlY Y w p‖ ≤ ε) (p) :
    ‖glow S Y v p - glow S Y w p‖ ≤ ε := by
  obtain ⟨t, y⟩ := p
  change ‖freeze (glow _ _ _) t y - freeze (glow _ _ _) t y‖ ≤ _
  rw [freeze_glow, freeze_glow, glowAt, glowAt, ← freeze_curlY, ← freeze_curlY]
  exact biotSavart_gap (V.move.place t).toIsChange (V.inset t)
    (fun _ hp => safe _ hp)
    (V.reg_curl.freeze t) (reg.freeze t) (V.inside.slice t) (inside.slice t) he
    (fun _ hp => gap _ hp) y

end

/-!
## Operations on evolution laws
-/

section

local notation "ST" => (𝓡 × AsymptoticVector3)
variable {S D K J : Set ST} {Y Z v w h k f g : ST → AsymptoticVector3} {p : ST}

lemma Euler.congr (e : Euler S K Y h f) (hy : EqOn Z Y S)
    (hh : EqOn k h S) (hf : EqOn g f S) : Euler S K Z k g where
  toCurrent := e.toCurrent.congr hy (dot_eqOn e.move.isOpen hy) hh
  reg_force := e.reg_force.congr hf
  eqn p hp := by
    have he := hy.eventuallyEq_of_mem (e.move.nhds hp)
    rw [curlY_congr he (eventually_dot (eventually_dot he)),
      curlY_congr he (hf.eventuallyEq_of_mem (e.move.nhds hp)), e.eqn p hp]

lemma eventually_recoil (hy : Y =ᶠ[𝓝 p] Z) (hv : v =ᶠ[𝓝 p] w) :
    recoil Y v =ᶠ[𝓝 p] recoil Z w :=
  (hy.eventuallyEq_nhds.and hv.eventuallyEq_nhds).mono fun _ hq =>
    recoil_congr hq.1 hq.2

lemma Delta.congr (e : Delta S K Y v h f) (hy : EqOn Z Y S) (hv : EqOn w v S)
    (hh : EqOn k h S) (hf : EqOn g f S) : Delta S K Z w k g where
  toCurrent := e.toCurrent.congr hy hv hh
  reg_force := e.reg_force.congr hf
  eqn p hp := by
    have he := hy.eventuallyEq_of_mem (e.move.nhds hp)
    rw [curlY_congr he (eventually_recoil he (hv.eventuallyEq_of_mem (e.move.nhds hp))),
      curlY_congr he (hf.eventuallyEq_of_mem (e.move.nhds hp)), e.eqn p hp]

section Relabel
variable (R : Move D Z) (hm : MapsTo (along Z) D S)
    (hz : ∀ p ∈ D, dot Z p = 0)
    (hj : ∀ t, Inset (fibre D t) (fibre J t))
    (hc : ∀ t, (fibre D t).Nonempty → fibre K t ⊆ freeze Z t '' fibre J t)

include R hm hz

lemma dot_relabel (ho : IsOpen S) (hv : RegularOn v S) :
    EqOn (dot (v ∘ along Z)) (dot v ∘ along Z) D := by
  intro p hp
  have hv' := hv.regAt (ho.mem_nhds (hm hp))
  rw [Function.comp_def v, dot_comp hv' (R.regAt hp), hz p hp,
    Matrix.mulVec_zero, add_zero, Function.comp_apply]

omit hz in
lemma curl_relabel (G : Travel S Y) (hv : RegularOn v S) (hp : p ∈ D) :
    curlY (Y ∘ along Z) (v ∘ along Z) p = curlY Y v (along Z p) :=
  curlY_comp (R.regAt hp) (R.det _ hp) (G.regAt (hm hp)) (hv.regAt (G.nhds (hm hp)))

include hj hc

lemma Euler.comp (e : Euler S K Y h f) :
    Euler D J (Y ∘ along Z) (h ∘ along Z) (f ∘ along Z) := by
  have he := dot_relabel R hm hz e.move.isOpen e.move.reg
  have ha : EqOn (dot (dot (Y ∘ along Z))) (dot (dot Y) ∘ along Z) D :=
    (dot_eqOn R.isOpen he).trans (dot_relabel R hm hz e.move.isOpen e.reg)
  refine ⟨(e.toCurrent.comp R hm hj hc).congr (fun _ _ => rfl) he (fun _ _ => rfl),
    e.reg_force.comp R.reg_along hm, ?_⟩
  intro p hp
  rw [curlY_congr .rfl (ha.eventuallyEq_of_mem (R.nhds hp)),
    curl_relabel R hm e.move.toTravel (e.reg.timeDot e.move.isOpen) hp,
    curl_relabel R hm e.move.toTravel e.reg_force hp]
  exact e.eqn _ (hm hp)

end Relabel

namespace Delta

lemma regularAt_recoil (e : Delta S K Y v h f) (hp : p ∈ S) : RegularAt (recoil Y v) p :=
  (e.move.reg_recoil e.reg).regAt (e.move.nhds hp)

lemma regularAt_force (e : Delta S K Y v h f) (hp : p ∈ S) : RegularAt f p :=
  e.reg_force.regAt (e.move.nhds hp)

variable [NearlyInternal.ColKernelTheory]

lemma add (e : Delta S K Y v h f) (d : Delta S K Y w k g) :
    Delta S K Y (fun p => v p + w p) (fun p => h p + k p) (fun p => f p + g p) where
  toCurrent := e.toCurrent.add d.toCurrent
  reg_force := e.reg_force.add d.reg_force
  eqn p hp := by
    have he : recoil Y (fun q => v q + w q) =ᶠ[𝓝 p] fun q => recoil Y v q + recoil Y w q :=
      mem_of_superset (e.move.nhds hp) fun _ hq => recoil_add (e.regAt hq) (d.regAt hq)
    rw [curlY_congr .rfl he, curlY_add (e.regularAt_recoil hp) (d.regularAt_recoil hp),
      e.eqn p hp, d.eqn p hp, curlY_add (e.regularAt_force hp) (d.regularAt_force hp)]

lemma smul (e : Delta S K Y v h f) (a : 𝓡) :
    Delta S K Y (fun p => a • v p) (fun p => a • h p) (fun p => a • f p) where
  toCurrent := e.toCurrent.smul a
  reg_force := .smul (by fun_prop) e.reg_force
  eqn p hp := by
    have he : recoil Y (fun q => a • v q) =ᶠ[𝓝 p] fun q => a • recoil Y v q :=
      Eventually.of_forall fun _ => recoil_const_smul v _
    rw [curlY_congr .rfl he, curlY_const_smul,
      e.eqn p hp, curlY_const_smul]

lemma zero (G : Move S Y) (hk : ∀ t, Inset (fibre S t) (fibre K t)) :
    Delta S K Y (fun _ => 0) (fun _ => 0) (fun _ => 0) where
  toCurrent := .zero G hk
  reg_force := by fun_prop
  eqn _ _ := by rw [show recoil Y (fun _ => 0) = (fun _ => 0) from funext fun _ => recoil_zero]

end Delta

end

end AsymptoticField.MovingDomain

end

end OAI.Analysis
