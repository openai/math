module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Flow.Satellite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PrincipalFogCap

/-!
# Analytic discs in modulated chambers

Reflecting proof (ADS §hmem). We need analytic arcs in the branch
and control of Taylor coefficients (through prescribed order, with
at most haze losses).
As the radius for modulation is bigger than any positive price,
we can do this by an interpolation test: feed finite polynomial
interpolants to the same nonlinear stationarity equation, around the
solution at disc center. Use an estimated inverse to turn vanishing
estimates on the residual into divided-difference estimates for the
branch.

This works separately on the active system and the passive satellite;
for the latter we recenter the potential to compensate its small
spectral gap, also in the interpolant test.

Final module establishing `Flow.API`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Flow

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open Pack ZoomCalc
open scoped ComplexConjugate

open scoped ZoomCalc.KGrow

variable [Zoom]

variable [Engine] [FogTrapTheory]

-- As with Engine elsewhere, we carry the two main input assumptions
-- for convenience.

set_option linter.unusedSectionVars false

variable {c : Parameters} {n : ℕ} {M : K} {t : K} {i : Species}

section

theorem fog_defect {x y z : K → Orbital}
    (h : FogCap haze n 1 x) (k : FogCap haze n 1 y)
    (a : FogCap haze n M z) :
    FogCap haze n M (fun t => defect (x t) (y t) (z t)) :=
  a.sub ((k.csmul (h.pair a)).mono (by kgrow []))

variable {u : K → Orbital}

theorem fog_ray (h : FogCap haze n 1 u) (a : Around i (u 0)) :
    FogCap haze n 1 (fun t => ray (u t)) := by
  have k : Fog haze n 1 (fun t => knorm2 (u t)^2) := by
    refine (((h.pair h).mono (by kgrow [])).re).congr fun t ht => ?_
    have s := (schwartzCap_iff_sob.mp (h.cap ht)).1.softZ
    beta_reduce; rw [kip_self s, sob_zero s, KC.ofK_re]
  have f : Fog haze n 1 (fun t => knorm2 (u t)) := by
    have j := k.sqrt (by kgrow [a.norm]) (sq_pos_of_ne_zero a.nz)
    simp only [K.sqrt_sq (knorm2_nonneg _)] at j
    exact j.mono a.norm.1.up
  exact (h.smul (f.inv a.norm.2.up)).mono (by kgrow [])

theorem fog_cinv {f : K → KC} (h : Fog haze n 1 f) (k : (f 0).abs ≐ₖ 1) :
    Fog haze n 1 (fun t => (f t)⁻¹) := by
  have sq : Fog haze n 1 (fun t => (f t).normSq) := by
    simp only [KC.normSq_apply]
    exact ((h.re.pow 2).add (h.im.pow 2)).mono (by kgrow [])
  simp only [KC.inv_def]
  exact ((sq.inv (by rw [←KC.sq_abs]; kgrow [k])).smul h.conj).mono (by kgrow [])

theorem fog_shape {w : Orbital} (h : GoodShape i w) :
    FogCap haze n 1 (fun _ => w) :=
  (FogCap.const h.tame).up (Ultra.Budget.base_le _)

theorem fog_dress (h : FogCap haze n 1 u) (a : Around i (u 0)) :
    FogCap haze n 1 (fun t => dress i (u t)) := by
  have k := around_template i
  have l : Fog haze n 1 (fun t => (kip2 i.template (u t))⁻¹) :=
    fog_cinv (((fog_shape i.template_good).pair h).mono (by kgrow [])) (k.kip a)
  exact fog_ray ((h.csmul l).mono (by kgrow [])) (k.around_chart a)
end

/-! ## Newton test helpers -/

variable {l : List K} {b : Ultra.Budget}

def weightOK (n : ℕ) (l : List K) (b : Ultra.Budget) :=
  b = thin ∨ b = haze ∧ l.length ≤ n

theorem weightOK.ge (h : weightOK n l b) : haze ≤ b := by
  rcases h with rfl|⟨rfl,_⟩
  · exact haze_le_thin
  · exact le_rfl

theorem all_fog {u : K → Orbital} (h : FogCap haze n M u) (m : ℕ) :
    FogCap thin m M u :=
  .basic h.arc (fun _ ht => (h.up haze_le_thin).cap ht)

theorem fee_vanish {u : K → Orbital} (h : FogCap haze n M u)
    (hl : Nodes l) (z : ∀ x ∈ l, u x = 0)
    (hb : weightOK n l b) (ht : t ∈ delta) :
    SchwartzCap b (nodeProd l t * M) (u t) := by
  rcases hb with rfl|⟨rfl,s⟩
  · exact (all_fog h _).vanishing hl z le_rfl t ht
  · exact h.vanishing hl z s t ht

theorem orbital_test {ι : Type} {f : ι → K → Orbital}
    (band : ∀ i, ∀ t ∈ delta, Band 0 (f i t))
    (zero : ∀ i, SchwartzCap haze 1 (f i 0))
    (gap : ∀ l, Nodes l → 0 ∈ l →
      (∀ i, FogCap haze n 1 (newton (f i) l)) →
      ∀ b, weightOK n l b → ∀ t ∈ delta, ∀ i, ∀ j, 8 ≤ j →
        sob j (newton (f i) l t - f i t) ≲ₖ[b] nodeProd l t) :
    ∀ i, FogCap haze n 1 (f i) := by
  refine (FogCap.of_nodes (κ := Empty) (g := fun _ _ => 0) (N := fun _ => 0)
    band zero (fun x => x.elim) (fun l hl z fog _ b hb t ht ht' =>
      ⟨fun i => ?_,fun x => x.elim⟩)).1
  have bd : Band 0 (f i t - newton (f i) l t) := (band i t ht).sub (fog i |>.cap ht).band
  refine schwartzCap_iff_sob.mpr ⟨bd.const_smul (nodeProd l t)⁻¹, fun j => ?_⟩
  have s : sob j (f i t - newton (f i) l t) ≲ₖ[b] nodeProd l t := by
    refine (KBound.of_le (sob_nonneg ..) (sob_mono bd.softZ (le_max_left j 8))).trans ?_
    rw [←neg_sub (newton _ _ _) _,sob_neg]
    exact gap l hl z fog b hb t ht i _ (le_max_right ..)
  rw [newtonErr,sob_smulK]
  kgrow [s]
theorem cap_increment {u : K → Orbital} (h : FogCap haze n 1 u)
    (ht : t ∈ delta) (j) :
    Holds j tol (u t - u 0) := by
  have d := ((all_fog h 1).dd zero_mem_delta).cap ht
  rw [←smul_ddZ,sub_zero]
  refine ⟨d.band.softZ.const_smul t,?_⟩
  rw [sob_smulK]
  kgrow [(schwartzCap_iff_sob.mp d).2 j,ht,tol_pow]

theorem increment {u : K → K} (h : Fog haze n M u)
    (ht : t ∈ delta) : u 0 - u t ≲ₖ[haze] tol * M := by
  rw [←neg_sub,←smul_ddZ,sub_zero,smul_eq_mul]
  kgrow [((h.thin_all 1).dd zero_mem_delta).val ht,ht,tol_pow]

/-- Use a pointwise family-to-scalar estimate at haze budget to
pass control with larger losses. -/
theorem upgrade {ι : Type} {g : ι → K} {x : K}
    (hb : haze ≤ b)
    (hs : ∀ i, g i ≲ₖ[b] M)
    (p : ∀ δ : K, (∀ i, g i ≲ₖ[haze] δ) → x ≲ₖ[haze] δ) :
    x ≲ₖ[b] M := by
  by_contra h
  change M ≺ₖ[b] x at h
  have l := p (K.sqrt (|M| * |x|)) (fun i => by kgrow [hs i,h,hb])
  exact h (by kgrow [l,hb])

/-! ## Disc inputs -/

structure Disc (c : Parameters) (n : ℕ) (p : K → Pairing) : Prop where
  fog : Pairing.Foggy n p
  data {t : K} : t ∈ delta → Data c false (p t)

variable {p : K → Pairing}
namespace Disc
variable (h : Disc c n p)
include h

theorem base : Data c false (p 0) := h.data zero_mem_delta

theorem radius (ht : t ∈ delta) : (p t).R = 1 :=
  (show c.Distant (p t) from (h.data ht).allow).radius

theorem change (ht : t ∈ delta) : Close false (p 0) (p t) tol :=
  h.base.close (h.data ht) {
    radius := by rw [h.radius ht,h.radius zero_mem_delta,sub_self]; exact .zero
    freq i _ ψ := increment (h.fog.freq i ψ) ht
    mass i hi ψ := by simpa using increment (h.fog.mass i hi ψ) ht }

theorem weight_fog (hi : i ∈ active false) (ψ s) :
    Fog haze n 1 (fun t => weight (p t) i ψ s) :=
  (Fog.constK (a := 1-K.cos s) (by kgrow [])).mul_left (h.fog.mass i hi _)

theorem width_fog (i ψ) :
    Fog haze n ((p 0).width i ψ) (fun t => (p t).width i ψ) := by
  have e {t} (ht : t ∈ delta) :
      (p t).width i ψ = (K.sqrt ((p t).f i ψ))⁻¹ := by
    rw [Pairing.width,Pairing.D,h.radius ht, one_mul, one_div]
  rw [e zero_mem_delta]
  exact (((h.fog.freq i ψ).sqrt .rfl (h.base.sound.freq_pos (present_false i) ψ)).inv .rfl).congr
    fun _ ht => (e ht).symm

theorem op {w : K → States}
    (fog : ∀ i ∈ active false, ∀ ψ, FogCap haze n 1 (fun t => w t i ψ))
    (cov : ∀ t ∈ delta, Covered false 10 (w t))
    {u : K → Orbital} (a : FogCap haze n 1 u)
    (hi : i ∈ active false) (ψ) :
    FogCap haze n 1 (fun t => (p t).op false (w t) i ψ (u t)) := by
  unfold Pairing.op Pairing.potential
  apply FogCap.sum
  intro j hj
  have hj := (Finset.mem_filter.mp hj).1
  refine FogCap.integral_circle (f := fun t s =>
    (p t).ray j (w t j) (w t j) ((p t).width i ψ) s (ψ-s) (u t)) ?_ ?_
  · intro s
    have x := h.base.width hi ψ
    have y := (h.base.width hj (ψ-s)).size
    have v := fog j hj (ψ-s)
    have d := v.rawTrap (s := fun t => (p t).width i ψ) v a (h.width_fog i ψ) ((h.width_fog j (ψ-s)).mono y.1)
      x.pos.ne' x.size.1 y (d := []) (by simp) (-j.σ*s/2)
    exact (d.smul (h.weight_fog hj ψ s)).mono (by kgrow [])
  · intro t ht
    have k := cov t ht j hj
    have x := (h.data ht).width hi ψ
    have bd : Band 10 (u t) := (a.cap ht).band.mono (by norm_num) (by norm_num)
    simpa using ((h.data ht).sound.clear_ray hj (by norm_num) (by norm_num) k k bd x.pos.ne'
      (by kgrow [x.size]) ψ).lifts
end Disc

/-! ## Test for the active chart -/

def focus (p : K → Pairing) := branch false (p 0)
def view (p : K → Pairing) (t : K) := encode false (focus p) (branch false (p t))

abbrev Entry := {i // i ∈ active false} × K
def Entry.atState (x : Entry) : States →ₗ[K] Orbital where
  toFun w := w x.1.val x.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace Disc
variable (h : Disc c n p)
include h

theorem place {j : ℕ} (hj : 8 ≤ j) : Locale false (p 0) (focus p) j tol :=
  ⟨h.base.stable,hj,tol_haze⟩

theorem front : Backdrop false (p 0) (focus p) := h.base.stable.toBackdrop

theorem follows (ht : t ∈ delta) (j) : Bud false (focus p) j tol (view p t) :=
  h.front.encode_bud (h.data ht).stable.toBackdrop
    ((h.base.near (h.data ht) (h.change ht)).caps j).symm

theorem band_view (x : Entry) (ht : t ∈ delta) : Band 0 (x.atState (view p t)) :=
  (h.front.encode_cov (h.data ht).stable.toBackdrop).band x.1.property x.2

theorem cap_view (x : Entry) (ht : t ∈ delta) :
    SchwartzCap haze 1 (x.atState (view p t)) :=
  schwartzCap_iff_sob.mpr ⟨h.band_view x ht,
    fun j => ((h.follows ht j).caps.at_angle x.1.property x.2).bound.trans tol_haze.bound⟩

end Disc

structure Vista (c : Parameters) (n : ℕ) (p : K → Pairing)
    (l : List K) (x : K → States) : Prop extends Disc c n p where
  nodes : Nodes l
  z : 0 ∈ l
  matches_nodes (s) : s ∈ l → x s = view p s
  slice (t : K) : Slice false (focus p) (x t)
  interp {i : Species} : i ∈ active false → ∀ ψ, FogCap haze n 1 (fun t => x t i ψ)

namespace Vista
variable {x : K → States} (h : Vista c n p l x)
include h

theorem bud (ht : t ∈ delta) (j) :
    Bud false (focus p) j tol (x t) := by
  have w : Caps false j tol (x 0) := by
    rw [h.matches_nodes 0 h.z]
    exact (h.follows zero_mem_delta j).caps
  have k : Caps false j tol (x t - x 0) := ⟨(h.slice t).cov.sub w.cov,
    fun hi ψ => cap_increment (h.interp hi ψ) ht j⟩
  exact ⟨h.slice t,by simpa using k.add w⟩

theorem spot (ht : t ∈ delta) : Spot false (focus p) (x t) :=
  (h.place le_rfl).spot (h.bud ht 8)

theorem fog_residual (hi : i ∈ active false) (ψ) :
    FogCap haze n 1 (fun t => residual false (p t) (focus p) (x t) i ψ) := by
  have w {i} (hi : i ∈ active false) ψ :
      FogCap haze n 1 (fun _ => focus p i ψ) := fog_shape (h.front.good hi ψ)
  have u := fun i hi ψ => (w (i := i) hi ψ).add (h.interp hi ψ)
  exact fog_defect (w hi ψ) (u i hi ψ)
    (h.op (w := fun t => rays (focus p+x t))
      (fun a ha φ => fog_ray (u a ha φ) ((h.spot zero_mem_delta).around ha φ))
      (fun _ ht => ((h.place le_rfl).rays_full (h.bud ht _)).cov) (u i hi ψ) hi ψ)
theorem estimate (hb : weightOK n l b) (ht : t ∈ delta)
    (hi : i ∈ active false) (ψ j) :
    sob j (residual false (p t) (focus p) (x t) i ψ) ≲ₖ[b] nodeProd l t := by
  have z s (hs : s ∈ l) :
      residual false (p s) (focus p) (x s) i ψ = 0 := by
    rw [h.matches_nodes s hs]
    exact h.front.encode_resid (h.data (h.nodes.mem hs)).stable.toBackdrop hi ψ
  have d := fee_vanish (h.fog_residual hi ψ) h.nodes z hb ht
  rw [mul_one] at d
  exact (schwartzCap_iff_sob.mp d).2 j

theorem gap (hb : weightOK n l b) (ht : t ∈ delta) (e : Entry)
    {j : ℕ} (hj : 8 ≤ j) :
    sob j (e.atState (x t) - e.atState (view p t)) ≲ₖ[b] nodeProd l t := by
  refine upgrade hb.ge (g := fun e : Entry =>
    sob j (e.atState (residual false (p t) (focus p) (x t))))
    (fun _ => h.estimate hb ht (Subtype.property _) _ j) ?_
  intro δ est
  have w := h.place hj
  have r := h.data ht
  have y := h.follows ht j
  have cap : Caps false j δ (residual false (p t) (focus p) (x t)) :=
    .of (h.front.covResid r.sound (h.spot ht)) (fun i hi ψ => est (⟨i,hi⟩,ψ))
  have d := w.residual_gap (h.bud ht _) y (h.change ht) cap
    ((w.step_iff r.sound (w.spot y)).mpr (w.encode_root r.stable.toBackdrop))
  exact (d.at_angle e.1.property e.2).bound

end Vista
namespace Disc
variable (h : Disc c n p)
include h

theorem fog_view : ∀ e : Entry, FogCap haze n 1 (fun t => e.atState (view p t)) := by
  refine orbital_test (fun e _ => h.band_view e)
    (fun e => h.cap_view e zero_mem_delta) ?_
  intro l hl z hf b hb t ht e j hj
  have v : Vista c n p l (newton (view p) l) := {
    toDisc := h
    nodes := hl
    z := z
    matches_nodes := fun _ hs => newton_at _ hs
    slice := newton_on (fun _ hs => (h.follows (hl.mem hs) 8).toSlice)
      Slice.zero (fun _ _ => Slice.add) (fun a _ s => s.smul a)
    interp := fun {i} hi ψ => (hf (⟨i,hi⟩,ψ)).congr (fun _ _ => newton_map ..) }
  rw [newton_map]
  exact v.gap hb ht e hj

theorem fog_active (hi : i ∈ active false) (ψ) :
    FogCap haze n 1 (fun t => branch false (p t) i ψ) := by
  have f : FogCap haze n 1 (fun t => focus p i ψ + view p t i ψ) :=
    (fog_shape (h.front.good hi ψ)).add (h.fog_view (⟨i,hi⟩,ψ))
  have sp : Spot false (focus p) (view p 0) := h.front.encode_spot h.front
  refine (fog_dress f (sp.around hi ψ)).congr (fun _ ht => ?_)
  exact h.front.decode (h.data ht).stable.toBackdrop (h.data ht).output_ok.aligned hi ψ

/-! ## Satellite test

Here we need the recentered potential (variation of the scalar
removed by using the projective residual itself). -/
theorem recenter {u : K → Orbital} (a : FogCap haze n 1 u) (ψ) :
    FogCap haze n (slim (p 0) ψ ^ 2) (fun t => recentered (p t) ψ (u t)) := by
  unfold recentered
  apply FogCap.sum
  intro i hi
  have hi := (Finset.mem_filter.mp hi).1
  refine FogCap.integral_circle (f := fun t => piece (p t) ψ i (u t)) ?_ ?_
  · intro s
    have x := h.base.slim_ok ψ
    have y := h.base.width hi (ψ-s)
    have v := h.fog_active hi (ψ-s)
    have rev := fun t (ht : t ∈ delta) => Starlet.rev ((h.data ht).starlet hi (ψ-s)).center
    have d := v.centerTrap v a (s := fun t => slim (p t) ψ)
      (t := fun t => (p t).width i (ψ-s))
      (h.width_fog .sat ψ) (h.width_fog i _) x.nz (x.tiny.bound.trans y.size.2)
      (.inr ⟨rfl,i.parity,by rw [sq,i.parity_mul],rev,rev⟩) (d := []) (by simp) (-i.σ*s/2)
    exact (d.smul (h.weight_fog hi ψ s)).mono (by kgrow [y.size])
  · intro t ht
    simpa using ((h.data ht).clear_piece le_rfl (a.cap ht).band hi ψ).lifts
end Disc

theorem const_interp {f : K → KC} (nz : l ≠ []) (a : ∀ s ∈ l, f s = 1) (t) :
    newton f l t = 1 := by
  induction l generalizing t with
  | nil => exact False.elim (nz rfl)
  | cons x l ih =>
    rw [newton,a _ List.mem_cons_self]
    by_cases e : l = []
    · subst l; simp [newton,nodeProd]
    · simp [ih e (fun s hs => a s (List.mem_cons_of_mem x hs))]

theorem kip_interp {u : K → Orbital} (nz : l ≠ []) (w)
    (a : ∀ s ∈ l, kip2 w (u s) = 1) (t) :
    kip2 w (newton u l t) = 1 := by
  let L : Orbital →ₗ[KC] KC := {
    toFun := kip2 w
    map_add' := kip2_add_right w
    map_smul' := kip2_smul_right w }
  exact (newton_map (L.restrictScalars K) u l t).symm.trans (const_interp nz a t)

namespace Disc
variable (h : Disc c n p)
include h

theorem moon_gap {u : K → Orbital} (hl : Nodes l) (z : 0 ∈ l)
    (a : FogCap haze n 1 u) (ψ)
    (e : ∀ s ∈ l, u s = moon (p s) ψ)
    (kip : ∀ s, kip2 squeezed (u s) = 1)
    (hb : weightOK n l b) (ht : t ∈ delta) (j : ℕ) :
    sob j (u t - moon (p t) ψ) ≲ₖ[b] nodeProd l t := by
  have f := fog_defect (fog_shape squeeze_ok) a (h.recenter a ψ)
  have d := f.congr (fun s _ => (crater_recentered (kip s) (p s) ψ).symm)
  have vanish s (hs : s ∈ l) : crater (p s) ψ (u s) = 0 := by
    rw [e s hs]
    exact (h.data (hl.mem hs)).flat ψ
  have error := fee_vanish d hl vanish hb ht
  have sample : Sample j (u t) := by
    refine ⟨gal_ceiling le_rfl (by norm_num) (a.cap ht).band,kip t,?_⟩
    have k : Sample j (u 0) := by rw [e 0 z]; exact h.base.sample ψ j
    have g := cap_increment a ht j
    rw [← sub_add_cancel (u t) (u 0)]
    exact (KBound.of_le (sob_nonneg ..) (sob_add_le g.soft k.soft j)).trans
      ((g.bound.trans_strict tol_haze).down.bound.add k.bound)
  refine (((h.data ht).crater_bound sample (Holds.self error.band.softZ j)).bound.mono hb.ge).trans ?_
  have same : (p t).f .sat ψ ≲ₖ[b] (p 0).f .sat ψ := ((h.fog.freq .sat ψ).val ht).mono hb.ge
  kgrow [same,(schwartzCap_iff_sob.mp error).2 j,h.base.fee_eq ψ]

theorem fog_moon (ψ) : FogCap haze n 1 (fun t => moon (p t) ψ) := by
  refine orbital_test (f := fun (_ : Unit) t => moon (p t) ψ)
    (fun _ _ ht => (h.data ht).moon_band ψ)
    (fun _ => schwartzCap_iff_sob.mpr
      ⟨h.base.moon_band ψ, fun j => (h.base.sample ψ j).bound.up⟩)
    (fun l hl z fog _ hb _ ht _ j _ => h.moon_gap hl z (fog ()) ψ
      (fun _ => newton_at _)
      (kip_interp (List.ne_nil_of_mem z) _ (fun _ hs =>
        ((h.data (hl.mem hs)).sample ψ j).kip)) hb ht j) ()
theorem branch_fog (i ψ) : FogCap haze n 1 (fun t => branch false (p t) i ψ) := by
  rcases present_cases (present_false i) with hi|⟨_,rfl⟩
  · exact h.fog_active hi ψ
  exact (fog_dress (h.fog_moon ψ) (h.base.orbit ψ)).congr (fun _ ht => (h.data ht).dress_moon ψ)

end Disc

/-! ## Assembly -/

omit [Zoom] in
theorem api : API where
  build := ⟨team, fun hc => ready hc (fun hf hp =>
    Disc.branch_fog ⟨hf, fun ht => ⟨hc,hp _ ht⟩⟩)⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Hart.Flow.api

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Flow
