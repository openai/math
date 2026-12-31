module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Decode.Light
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.RenderBase
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabLaserVenue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Decode

open scoped Names

open_stabilization_methods

/-!
# Decoder correctness

We show the organ of a live console satisfies the remaining decoding
properties. First the exact smoothness, echo and capsule compatibility
at seen inputs. The cusp estimates use forward playback: in the sector
the film is chart-aligned, and on exterior points away from the tip
halo all estimates are entirely smooth in the physical variables.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior
open Filter Topology SmoothBranching.Ultra Set Function Branching.Wedge SmoothBranching.Wedge Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.EAlg SmoothBranching.EAlg
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise Cusp.Fast

variable {θ : Turf} {B : Board θ}

/-! ## Echo and smoothness of assembly -/

variable {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
variable {U V : Set Sp} {z : ℂ} {f g : Duo (Sp → R)}

structure Tone (B : Board θ) (z : ℂ) (U : Set Sp) (f : Duo (Sp → R)) : Prop where
  echo : Repeats z (tx B.P 0) U f
  cd (i) : ∀ x ∈ U, ContDiffAt ℝ ∞ (f i) x

namespace Tone

lemma add (hf : Tone B z U f) (hg : Tone B z U g) :
    Tone B z U (fun i => f i + g i) :=
  ⟨hf.echo.add hg.echo, fun i x hx => (hf.cd i x hx).add (hg.cd i x hx)⟩

lemma sub (hf : Tone B z U f) (hg : Tone B z U g) :
    Tone B z U (fun i => f i - g i) :=
  ⟨hf.echo.sub hg.echo, fun i x hx => (hf.cd i x hx).sub (hg.cd i x hx)⟩

lemma glow (a : B.Axle) (hf : Tone B z U f) :
    Tone B z U (fun i => glow B (f i)) :=
  ⟨glow_echo a hf.echo,
    fun i x hx => a.lamp_cd.contDiffAt.smul (hf.cd i x hx)⟩

lemma comp (hf : Tone B z V f) {Y : Endo} (h : MapsTo Y U V)
    (d : ContDiff ℝ ∞ Y) (e : ∀ x, Y (x + tx B.P 0) = Y x + tx B.P 0) :
    Tone B z U (fun i => f i ∘ Y) :=
  ⟨hf.echo.comp h fun x _ => e x, fun i x hx => (hf.cd i _ (h hx)).comp x d.contDiffAt⟩

lemma drift {g : Sp → R} (hg : Tone B 1 V (fun _ => g)) (o : IsOpen V)
    {Y : Endo} (h : MapsTo Y U V)
    (d : ContDiff ℝ ∞ Y) (e : ∀ x, Y (x + tx B.P 0) = Y x + tx B.P 0)
    {v : Duo Endo} (hv : Tone B z U v) :
    Tone B z U (fun i x => fderiv ℝ g (Y x) (v i x)) := by
  refine ⟨hv.echo.apply_clm ?_, fun i x hx => ?_⟩
  · intro x hx
    rw [e]
    exact fderiv_periodicOn o (repeats_one_diag.mp hg.echo) _ (h hx)
  · exact (((hg.cd false _ (h hx)).fderiv_right le_rfl).comp x d.contDiffAt).clm_apply
      (hv.cd i x hx)

end Tone

lemma Light.cd (a : B.Axle) {d : ℝ} {S : Shape θ}
    {f : S.X → Sp → R} (h : Light B .base z S.U d f)
    {p} (hp : p ∈ S.U) {x} (hx : x ∈ B.E) :
    ContDiffAt ℝ ∞ (f p) x :=
  cd_of_size (jet_slice (h.away p (.of_forall hp) x (.of_forall hx)
    (.of_big (Asymptotics.isBigO_const_const _
      (norm_ne_zero_iff.mpr (a.coord_ne hx.1)) _))))

def gapRaw (s : Slow θ) := s.field - s.shadow

lemma seen_gap (a : B.Axle) :
    ∀ᶠ q in seen B,
      Tone B 1 B.E (fun _ => gapRaw q.s) ∧ Tone B q.z B.E (fun i => gapRaw (q.v i)) := by
  have c : ∀ᶠ q in seen B,
      (∀ x ∈ B.E, ContDiffAt ℝ ∞ (gapRaw q.s) x) ∧
      ∀ i, ∀ x ∈ B.E, ContDiffAt ℝ ∞ (gapRaw (q.v i)) x := by
    refine seen_low (sized_input B) fun S F h _ hp => ?_
    exact ⟨fun _ hx => (of_soft h.base.field h.base.shadow a).cd a hp hx,
      fun i _ hx => (of_soft (h.var i).field (h.var i).shadow a).cd a hp hx⟩
  filter_upwards [seen_echo B, c] with q h d
  exact ⟨⟨h.1.field.sub (h.1.shadow.mono (subset_univ _)), fun _ => d.1⟩,
    ⟨h.2.field.sub (h.2.shadow.mono (subset_univ _)), d.2⟩⟩

variable [Cusp.Engine]

structure Draft (B : Board θ) (z : ℂ) (l : Lilt θ) (d : Duo (Lilt θ)) : Prop where
  play : B.Play l l.pages
  pair : B.PlayPair z d (fun i => (d i).pages)
  var (i) : B.FitVar l (d i)
  law : (B.stem l).Law univ
  dlaw (i) : (B.stem l).DLaw (B.dStem (d i)) univ
  foot : (B.stage l).Foot univ
  pages (j) : Function.support (l.pages j) ⊆ Page.box B.venue
  dpages (i j) : Function.support ((d i).pages j) ⊆ Page.box B.venue

variable {k : Console B}

section

variable [Tracks] {page : Page}

lemma Hall.tone [Cusp.EmitAPI] (h : Hall B page) :
    Tone B 1 B.E (fun _ => residue B) where
  echo := repeats_one_diag.mpr fun _ _ => h.residue_periodic _
  cd _ _ hx := ((h.base_cd hx).sub (h.axle.lamp_cd.contDiffAt.smul (h.chant_cd hx))).sub
    h.shade_cd.contDiffAt

variable [TipMakeAPI] [Cusp.LocatorAPI] [Cusp.TwistAPI] [Cusp.CastAPI]

lemma Console.Live.draft (h : k.Live) :
    ∀ᶠ q in seen B, Draft B q.z (k.l q.s) (k.d q) := by
  have s := h.slots h.toStage
  filter_upwards [
    h.cast h.toStage, h.small h.f h.f0,
    s.reg.seen_cd, s.reg.seen_cd_d, s.echo,
    h.u.reg.seen_cd, h.u.reg.seen_cd_d, h.u.echo,
    (h.ξ h.toStage).inverse h.ξ_zero, (h.ζ h.toStage).reg.seen_cd, seen_echo B
  ] with q c sm sc ds es uc du eu inv zd w
  have pages (j) : Function.support ((k.l q.s).pages j) ⊆ Page.box B.venue :=
    (Function.support_add ..).trans (union_subset h.box (w.1.box false j))
  have b := h.hall.box_venue
  exact ⟨⟨⟨fun _ => c.base.1.ok _ trivial, sc, k.ξ_read _, inv.1, inv.2.1, zd⟩, uc,
      ⟨c.base.1.toFine, sm.cut, sm.small⟩,
      repeats_one_univ_diag.mpr es.periodic, repeats_one_univ_diag.mpr eu.periodic,
      ((repeats_one_diag (f := rows k.page)).mpr (fun _ _ => rfl)).add w.1.pages,
      fun j => (pages j).trans b⟩,
    ⟨ds, du, es.repeats, eu.repeats, w.2.pages, fun i j => (w.2.box i j).trans b, w.2.pin⟩,
    (fun i => ⟨ds i, k.ξ_d q i, inv.2.2 i⟩),
    c.base.2, c.dlaw, sm.foot, pages, w.2.box⟩

end

section
variable {l : Lilt θ} {d : Duo (Lilt θ)} {q : Probe θ}

lemma Draft.finish (r : Draft B q.z l d) (a : B.Axle)
    (hc : B.RingPair l 1 (fun _ => l.cusp))
    (hd : B.RingPair l q.z (fun i => (d i).cusp))
    (g : l.g = joinField B q.s l)
    (dg : ∀ i, (d i).g = djoinField B l (q.v i) (d i))
    (hs : Tone B 1 B.E (fun _ => gapRaw q.s))
    (hv : Tone B q.z B.E (fun i => gapRaw (q.v i)))
    (hr : Tone B 1 B.E (fun _ => residue B))
    (ex : Repeats 1 (tx B.P 0) univ (fun _ => l.ξ))
    (ez : Repeats 1 (tx B.P 0) univ (fun _ => l.ζ))
    (dx : Repeats q.z (tx B.P 0) univ (fun i => (d i).ξ))
    (dz : Repeats q.z (tx B.P 0) univ (fun i => (d i).ζ)) :
    B.LiltProper l ∧ B.LiltPair l q.z d := by
  have c : Tone B 1 (B.now l) (fun _ => l.cusp) :=
    ⟨hc.echo.mono (subset_univ _), fun i => (hc.ring i).cd⟩
  have u : Tone B 1 (B.now l) (fun _ => l.under) :=
    ⟨r.play.under_echo.mono (subset_univ _), fun _ _ _ => r.play.under.contDiffAt⟩
  have dc : Tone B q.z (B.now l) (fun i => (d i).cusp) :=
    ⟨hd.echo.mono (subset_univ _), fun i => (hd.ring i).cd⟩
  have du : Tone B q.z (B.now l) (fun i => (d i).under) :=
    ⟨r.pair.under_echo.mono (subset_univ _), fun i _ _ => (r.pair.under i).contDiffAt⟩
  have f := r.play.fit
  have x : Tone B q.z B.E (fun i => (d i).ξ) :=
    ⟨dx.mono (subset_univ _), fun i _ _ => (a.dξ_cd (r.var i)).contDiffAt⟩
  have my : MapsTo l.Y B.E (B.now l) := fun _ => f.Y_mem_now.mpr
  have mz : MapsTo l.Z (B.now l) B.E := fun _ => f.mem_now.mp
  have p := repeats_one_univ_diag.mp r.play.slot_echo
  have y := a.Y_cd f
  have e := a.Y_add f p
  have o := a.isOpen_now f
  have G : Tone B 1 (B.now l) (fun _ => l.g) := by
    rw [g]
    exact (hr.add ((hs.add ((c.comp my y e).glow a)).add (u.comp my y e))).comp
      mz f.Z_cd (a.Z_add f p)
  have D : Tone B q.z (B.now l) (fun i => (d i).g) := by
    simp only [dg]
    have C := (dc.comp my y e).add (c.drift o my y e x)
    have T := (du.comp my y e).add (u.drift o my y e x)
    exact (((hv.add (C.glow a)).add T).sub (G.drift o my y e x)).comp
      mz f.Z_cd (a.Z_add f p)
  exact ⟨⟨f, ⟨r.pages, r.play.under, G.cd false, c.cd false, (hc.ring false).high⟩,
      r.play.slot_echo, r.play.pages_echo, ex, ez, r.play.under_echo, hc.echo, G.echo⟩,
    ⟨r.var, fun i => ⟨r.dpages i, r.pair.under i, D.cd i, dc.cd i, (hd.ring i).high⟩,
      r.pair.slot_echo, r.pair.pages_echo, dx, dz, r.pair.under_echo, hd.echo, D.echo⟩⟩

end

section
variable [Tracks] [TipMakeAPI] [Cusp.LocatorAPI] [Cusp.TwistAPI] [Cusp.CastAPI] [Cusp.EmitAPI] [Cusp.FlashAPI]

lemma Console.Live.proper (h : k.Live) :
    ∀ᶠ q in seen B, B.LiltProper (k.l q.s) ∧ B.LiltPair (k.l q.s) q.z (k.d q) := by
  filter_upwards [h.draft, seen_gap h.axle, (h.ξ h.toStage).echo, (h.ζ h.toStage).echo]
    with q r w x z
  exact r.finish h.axle (h.hall.play r.play) (h.hall.dplay r.play (d := k.d q) r.pair)
    (k.g _) (k.dg _) w.1 w.2 h.tone (repeats_one_univ_diag.mpr x.periodic)
    (repeats_one_univ_diag.mpr z.periodic) x.repeats z.repeats

end

/-- Off-chip identity. -/
structure Outside (B : Board θ) (q : Probe θ) (l : Lilt θ) (d : Duo (Lilt θ)) : Prop where
  base : EqOn l.g (B.key.base + q.s.field) (B.E \ B.chip)
  var (i) : EqOn (d i).g (q.v i).field (B.E \ B.chip)

lemma Console.Live.outside [Tracks] [TipMakeAPI] [Cusp.LocatorAPI] [Cusp.TwistAPI] [Cusp.CastAPI]
    (h : k.Live) :
    ∀ᶠ q in seen B, Outside B q (k.l q.s) (k.d q) := by
  filter_upwards [h.off, h.draft] with q off r
  have a := h.axle
  have f := r.play.fit
  refine ⟨?_, ?_⟩
  · intro x hx
    have e : (k.l q.s).film.under x = shade B x + q.s.shadow x := by
      change (k.l q.s).under ((k.l q.s).Y x) = _
      rw [a.Y_off f hx.2]
      exact (off _ hx.2).1
    rw [k.g, joinField, comp_apply, a.Z_off f hx.2]
    change _ = base B x + q.s.field x
    simp only [residue, veil, ink, Pi.add_apply, Pi.sub_apply, glow, a.lamp_off hx.2, zero_smul, e]
    abel
  · intro i x hx
    have dx := a.dξ_off (r.var i) hx.2
    have e : ((k.l q.s).dfilm (k.d q i)).under x = (q.v i).shadow x := by
      change (k.d q i).under _ + _ = _
      rw [dx, map_zero, add_zero, a.Y_off f hx.2]
      exact (off _ hx.2).2 _
    rw [k.dg, djoinField, comp_apply, a.Z_off f hx.2]
    simp only [ink, Pi.add_apply, Pi.sub_apply, glow, a.lamp_off hx.2, zero_smul, e, dx, map_zero]
    abel

end

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior
open Filter Topology SmoothBranching.Ultra Set Function Branching.Wedge SmoothBranching.Wedge Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.EAlg SmoothBranching.EAlg
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise Cusp.Fast

variable {θ : Turf} {B : Board θ}

/-! ## Differentiation through the decoder -/

variable {X R : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup R] [NormedSpace ℝ R]

structure Path (f : ℝ → X → R) (v : X → R) : Prop where
  diff (x) : DifferentiableAt ℝ (uncurry f) (0, x)
  spec (x) : HasDerivAt (fun y => f y x) (v x) 0

lemma Trace.path {w : Wire θ X R} {q : Probe θ} (h : Trace w q) (ha : q.active = true) (i) :
    Path (fun y => w.read ((q.step i).s y)) (w.d q i) := by
  simp only [← h.actual ha]
  exact ⟨fun _ => (h.cd i _).differentiableAt (by simp), h.spec i⟩

lemma Path.apply {f : ℝ → X → R} {v : X → R} (h : Path f v)
    {x : ℝ → X} {w} (d : HasDerivAt x w 0) :
    HasDerivAt (fun y => f y (x y)) (v (x 0) + fderiv ℝ (f 0) (x 0) w) 0 := by
  have e : delta f = v := funext fun _ => (h.spec _).deriv
  simpa only [e, d.deriv] using delta_apply (h.diff _) d.differentiableAt

lemma path_view {l : ℝ → Lilt θ} {d : Lilt θ}
    (hs : Path (fun y => (l y).slots) d.slots)
    (h : Path (fun y => (l y).under) d.under) (B : Board θ) :
    Path (fun y => (B.stem (l y)).view) ((B.stem (l 0)).dview (B.dStem d)) := by
  unfold Cusp.Input.view Cusp.Input.dview Cusp.Input.tip
  simp only [← tip_add]
  have eu (k) : (B.stem k).u.uncurry = k.under := Ground.uncurry_curry _
  simp only [eu, show (B.dStem d).u.uncurry = d.under from Ground.uncurry_curry _]
  refine ⟨fun t => ?_, fun t => ?_⟩
  · refine (differentiableAt_const _).prodMk ((hs.diff t).prodMk ?_)
    exact (h.diff _).comp (f := fun a : ℝ × ℝ => (a.1, txTime a.2 + tipMove _ ((l a.1).frame a.2))) _
      (differentiableAt_fst.prodMk
        ((txTime.differentiableAt.comp _ differentiableAt_snd).add
          ((tipMove _).differentiableAt.comp _ (hs.diff t).fst)))
  · refine (hasDerivAt_const ..).prodMk ((hs.spec t).prodMk (h.apply ?_))
    rw [map_zero, zero_add]
    exact ((tipMove _).hasFDerivAt.comp_hasDerivAt _ (hs.spec t).fst).const_add _

variable [Cusp.Engine] [Cusp.EmitAPI]

lemma path_play (hθ : θ.Valid) {P cut : ℝ} (hp : 0 < P)
    {j : ℝ → Cusp.Input θ} {v : Cusp.Input θ}
    (hw : (j 0).Well cut univ)
    (h : Path (fun y => (j y).view) ((j 0).dview v))
    (t dt : RunList) :
    Path (fun y => ((j y).play cut P (t + y • dt)).uncurry)
      ((j 0).dplay v cut P t dt).uncurry := by
  unfold Ground.uncurry
  simp only [Cusp.EmitAPI.play, Cusp.EmitAPI.dplay hθ hp _ _ (hw.view trivial),
    tx_sp, map_add, map_smul, Pi.add_apply, Pi.smul_apply]
  let E := Cusp.emit θ cut P
  let f (x : Sp) (y) := (x, (j y).view (x 0))
  have de r x : DifferentiableAt ℝ (E r) (f x 0) :=
    (Cusp.EmitAPI.cd hθ hp (Cusp.plays_three hθ P r) (hw.view trivial) x).differentiableAt (by decide)
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have df : DifferentiableAt ℝ (fun a : ℝ × Sp => f a.2 a.1) (0,x) :=
      differentiableAt_snd.prodMk ((h.diff _).comp (f := fun a : ℝ × Sp => (a.1, a.2 0)) (0,x)
        (differentiableAt_fst.prodMk
          (Axial.clock.differentiableAt.comp (f := Prod.snd) (0,x) differentiableAt_snd)))
    have d r := (de r x).comp (f := fun a : ℝ × Sp => f a.2 a.1) _ df
    exact (d t).add (differentiableAt_fst.smul (d dt))
  · have d r := (de r x).hasFDerivAt.comp_hasDerivAt (f := f x) 0
      ((hasDerivAt_const _ x).prodMk (h.spec _))
    apply (d t).add
    simpa using! (hasDerivAt_id' (0 : ℝ)).smul (d dt)

lemma path_cusp (hθ : θ.Valid) (hp : 0 < B.P)
    {l : ℝ → Lilt θ} {d : Lilt θ}
    (hw : (B.stem (l 0)).Well B.τ.cut univ)
    (hs : Path (fun y => (l y).slots) d.slots)
    (h : Path (fun y => (l y).under) d.under)
    (pages : ∀ y, (l y).pages = (l 0).pages + y • d.pages) :
    Path (fun y => B.capsule.cusp (B.muted (l y)))
      (B.capsule.dcusp (B.muted (l 0)) (B.muteVar d)) := by
  have e (y) : (B.muted (l y)).tape = (B.muted (l 0)).tape + y • (B.muteVar d).tape := by
    funext j
    change Page.long θ ((l y).pages j) = _
    rw [pages y, Pi.add_apply, Pi.smul_apply, map_add, map_smul]
    rfl
  -- Use a non-looping rewrite in the family alone.
  have eq : (fun y => B.capsule.cusp (B.muted (l y))) =
      fun y => ((B.stem (l y)).play B.τ.cut B.P
        ((B.muted (l 0)).tape + y • (B.muteVar d).tape)).uncurry := by
    funext y
    rw [← e]
    rfl
  rw [eq]
  exact path_play hθ hp hw (path_view hs h B) _ _

omit [Cusp.Engine] [Cusp.EmitAPI] in
lemma affine (x v : X) : HasDerivAt (fun y : ℝ => x + y • v) v 0 := by
  simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)

omit [Cusp.EmitAPI] in
lemma line {l : ℝ → Lilt θ} {d : Lilt θ} {s v : Slow θ}
    (hs : Path (fun y => (l y).slots) d.slots)
    (h : Path (fun y => (l y).under) d.under)
    (hc : Path (fun y => (l y).cusp) d.cusp)
    (hx : Path (fun y => (l y).ξ) d.ξ)
    (hz : Path (fun y => (l y).ζ) d.ζ)
    (pages : ∀ y, (l y).pages = (l 0).pages + y • d.pages)
    (g : ∀ᶠ y in 𝓝 (0 : ℝ),
      (l y).film.g = residue B + ink B (s + y • v) (l y).film)
    (dg : ((l 0).dfilm d).g = ink B v ((l 0).dfilm d)) :
    B.Line (fun y => (l y).film) ((l 0).dfilm d) := by
  have dY x : HasDerivAt (fun y => (l y).Y x) (d.ξ x) 0 := (hx.spec x).const_add x
  refine ⟨hs.spec, ?_, hx.spec, hz.spec, fun x => h.apply (dY x), ?_, fun x _ => hc.apply (dY x)⟩
  · intro j x
    refine (affine ((l 0).pages j x) (d.pages j x)).congr_of_eventuallyEq ?_
    exact .of_forall fun y => congrArg (fun p : RunList => p j x) (pages y)
  · intro x _
    rw [dg]
    have da := (affine (s.field x) (v.field x)).sub (affine (s.shadow x) (v.shadow x))
    exact (((da.add ((hc.apply (dY x)).const_smul (B.lamp x))).add (h.apply (dY x))).const_add
      (residue B x)).congr_of_eventuallyEq (g.mono fun y e => congrFun e x)

variable [Tracks] [TipMakeAPI] [Cusp.LocatorAPI] [Cusp.TwistAPI] [Cusp.CastAPI] {k : Console B}

lemma Console.Live.active (h : k.Live) :
    ∀ᶠ q in seen B, q.active = true → ∀ i,
      B.Line (fun y => (k.l ((q.step i).s y)).film) ((k.l q.s).dfilm (k.d q i)) := by
  filter_upwards [h.draft, eventually_all.mpr (step_seen h.draft),
    (h.slots h.toStage).trace, h.u.trace, (h.ξ h.toStage).trace, (h.ζ h.toStage).trace]
    with q r st s u x z
  intro ha i
  let l y := k.l ((q.step i).s y)
  have e : l 0 = k.l q.s := congrArg k.l (q.step_zero i)
  have p (y) : (l y).pages = (l 0).pages + y • (k.d q i).pages := by
    rw [e]
    exact (add_assoc ..).symm
  rw [← e]
  refine line (l := l) (s := q.s) (v := q.v i)
    (s.path ha i) (u.path ha i) ?_ (x.path ha i) (z.path ha i) p ?_ ?_
  · have a := path_cusp h.valid h.pos (by rw [e]; exact r.play.well)
      (s.path ha i) (u.path ha i) p
    rw [e] at a
    exact a
  · exact Metric.eventually_nhds_iff_ball.mpr
      ⟨1, zero_lt_one, fun y hy => k.film (st i ha y hy).play.fit.left⟩
  · rw [e]
    exact k.dfilm r.play.fit.left i

end

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior
open Filter Topology SmoothBranching.Ultra Set Function Branching.Wedge SmoothBranching.Wedge Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.EAlg SmoothBranching.EAlg
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise Cusp.Fast

variable {θ : Turf} {B : Board θ}

/-! ## Ripple estimates in film coordinates -/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {U : Set P} {l : Hy (P → Lilt θ)}
  {p : Hy P} {x : Hy Sp}

variable {β : Budget}

lemma move_lower (m : B.Motion β U l) (hp : Ev (p ∈ U)) (x y : Hy Sp) :
    ‖x-y‖ ≲[β] ‖(l p).Y x - (l p).Y y‖ := by
  let u : Hy Sp := (l p).Y x
  let v : Hy Sp := (l p).Y y
  have h : ‖(l p).ζ u - (l p).ζ v‖ ≲[β] ‖u - v‖ :=
    segment_lipschitz (f := (l p).ζ) fun z _ => by
      simpa only [Board.fee, fare_one, one_mul] using! jet_slice (m.ζ _ hp z) 1
  have t : ‖u-v + ((l p).ζ u - (l p).ζ v)‖ ≲[β] ‖u-v‖ :=
    .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..))) (.add .rfl h)
  refine Budget.Bound.trans (.of_ev_eq ?_) t
  filter_upwards [hp, m.fit] with _ hp f
  rw [sub_add_sub_comm]
  exact congrArg _ (congrArg₂ (· - ·) ((f _ hp).left x).symm ((f _ hp).left y).symm)

lemma separate (a : B.Axle) (m : B.Motion β U l) (hp : Ev (p ∈ U))
    (hx : Ev (x ∈ B.E)) :
    ‖B.tag.coord x‖ ≲[β] ‖(l p).Y x - (B.stem (l p)).tip ((l p).Y x 0)‖ := by
  let y : Hy Sp := B.X (tx (x 0) 0)
  have box t : sp (tx t 0) ∈ B.M.box B.tag := by rw [sp_tx]; exact a.zero_box
  have h : ‖B.tag.coord x - B.tag.coord y‖ ≲[β] ‖x - y‖ := by
    let L : Sp →ₗ[ℝ] V 3 := ⟨⟨sp, sp_add⟩, fun _ _ => sp_smul ..⟩
    refine segment_lipschitz (f := B.tag.coord) fun z hz => a.coord_jet β (C := 0.25) ?_ 1
    filter_upwards [hz, hx] with _ hz hx
    exact mem_closedBall_zero_iff.mp <|
      ((convex_closedBall ..).linear_preimage L).segment_subset
        (mem_closedBall_zero_iff.mpr (a.E_sp hx))
        (mem_closedBall_zero_iff.mpr (a.chip_sp (a.X_box_chip (box _)))) hz
  simp only [y, a.tag_X, sp_tx, sub_zero] at h
  refine (h.trans (move_lower m hp x y)).trans (.of_ev_eq ?_)
  filter_upwards [m.fit, hp] with _ f hp
  unfold y
  rw [a.Y_box (f _ hp) (box _), (f _ hp).Y_time, Frame.chart, tx_zero, sp_tx]
  rfl

variable {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] {a : Hy ℝ} {z : Hy ℂ}

lemma move_jet (m : B.Motion β U l) (hp : Ev (p ∈ U)) {f : Hy (P → Sp → R)}
    (h : AllJetAt β a (uncurry f) (p, (l p).Y x)) :
    AllJetAt β a (fun u => f u.1 ((l u.1).Y u.2)) (p, x) := by
  have j := m.ξ p hp x
  simp only [Board.fee, fare_one, one_mul] at j
  exact AllJetAt.comp_centered (f := fun u : P × Sp => (u.1, (l u.1).Y u.2)) h
    (drift_center (ContinuousLinearMap.id ..) j)

variable {d : Hy (P → Lilt θ)}

lemma follow_jet (m : B.Motion β U l) (hp : Ev (p ∈ U)) {f g : Hy (P → Sp → R)}
    (h : AllJetAt β 1 (uncurry f) (p, (l p).Y x))
    (k : AllJetAt β (B.fee z x) (uncurry g) (p, (l p).Y x))
    (dx : B.All β 1 z U (fun p => (d p).ξ)) :
    AllJetAt β (B.fee z x)
      (fun u => (l u.1).follow (d u.1) (f u.1) (g u.1) u.2) (p, x) := by
  apply (move_jet m hp k).add
  simpa only [one_mul] using!
    (move_jet m hp (f := fun p => fderiv ℝ (f p)) (jet_dx h)).clm_apply (dx p hp x)

variable {r : ℝ} {t : Hy (P → RunList)}

lemma ripple_away (m : B.Motion β U l) (ax : B.Axle) {A : Hy (ℝ → ℝ)}
    {f : Hy (P → TenField)}
    (h : B.capsule.Ripple β U A r (fun p => B.packet (l p) (t p)) f)
    (hp : Ev (p ∈ U)) (hx : Ev (x ∈ B.E)) (c : 1 ≲ ‖B.tag.coord x‖) :
    AllJetAt β (A (x 0)) (uncurry f) (p, (l p).Y x) := by
  refine (h.away p hp _ ?_ ((β.of_bound c).trans (separate ax m hp hx))).mono (.of_ev_eq ?_)
  · filter_upwards [hp, hx, m.fit] with _ hp hx d
    exact (ax.now_sp (d _ hp) ((d _ hp).Y_mem_now.mpr hx)).trans (by norm_num)
  · filter_upwards [hp, m.fit] with _ hp d
    rw [(d _ hp).Y_time]

lemma ripple_light (m : B.Motion β U l) (ax : B.Axle)
    {f : Hy (P → TenField)}
    (h : B.capsule.Ripple β U (fare B.P z) r (fun p => B.packet (l p) (t p)) f) :
    Light B β z U r (fun p => f p ∘ (l p).Y) where
  away _ hp _ hx c := move_jet m hp (ripple_away m ax h hp hx c)
  pure := h.pure.congr (.of_forall m.isOpen) ax.sector_valid.wvalid (m.fit.mono fun hf p hp _ hy =>
    congrArg _ (ax.Y_sector (hf p hp) hy))

variable [Cusp.Engine] [Capsule.ForwardAPI]
variable (m : B.Motion β U l) (ax : B.Axle)
    (h : B.capsule.Ready β U (fun p => B.packet (l p) (t p)))
include m ax h

lemma cusp_light :
    Light B β 1 U B.capsule.lead
      (fun p => B.capsule.cusp (B.packet (l p) (t p)) ∘ (l p).Y) := by
  apply ripple_light (t := t) m ax
  simpa only [show fare B.P 1 = 1 from funext (fare_one _)] using! h.forward.ripple

lemma dcusp_light {dt : Hy (P → RunList)}
    (hv : B.capsule.Variation β U (fare B.P z)
      (fun p => B.packet (l p) (t p)) (fun p => B.pvar (d p) (dt p)))
    (dx : B.All β 1 z U (fun p => (d p).ξ))
    (var : Ev (∀ p ∈ U, B.FitVar (l p) (d p))) :
    Light B β z U B.capsule.lead
      (fun p => let j := B.packet (l p) (t p)
                (l p).follow (d p) (B.capsule.cusp j) (B.capsule.dcusp j (B.pvar (d p) (dt p)))) where
  away _ hp _ hx c := follow_jet m hp (ripple_away m ax h.forward.ripple hp hx c)
    (ripple_away m ax (h.forwardD hv).ripple hp hx c) dx
  pure := (h.forwardD hv).follow.congr (.of_forall m.isOpen) ax.sector_valid.wvalid (by
    filter_upwards [m.fit, var] with _ f v p hp y hy
    rw [comp_apply, Lilt.follow, along, ax.Y_sector (f _ hp) hy,
      ax.dξ_box (v _ hp) (ax.sector_box hy.2), Frame.chart, Frame.chart, sp_tx]
    rfl)

end

section
open scoped SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior
open Filter Topology SmoothBranching.Ultra Set Function Branching.Wedge SmoothBranching.Wedge Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.EAlg SmoothBranching.EAlg
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise Cusp.Fast

variable {θ : Turf} {B : Board θ}

/-! ## Estimating through assembly -/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {z : Hy ℂ} {U : Set P} {r : ℝ}

local notation "H" => (θ.prominence : ℝ)

variable [Cusp.Engine] [Tracks]

lemma Stage.drops (h : Stage B) :
    1 ≤ B.baseDrop ∧ B.baseDrop ≤ H ∧ B.baseDrop ≤ B.capsule.lead := by
  have s : 100 ≤ (θ.S : ℝ) := by upar at h.valid.tower
  unfold Board.baseDrop
  refine ⟨by linarith, ?_, ?_⟩
  · unfold Turf.prominence; push_cast; linarith [Nat.cast_nonneg (α := ℝ) θ.B]
  · have n : -0.01 < B.τ.rates.s - (θ.S - 0.2) := (abs_lt.mp h.live.reg.bright.near).1
    change _ ≤ B.τ.rates.m
    unfold Frame.Rates.m Frame.Rates.mean
    linarith [h.rates.α_small 0, h.rates.α_small 1]

lemma grade (h : Stage B) (o : IsOpen U) (hr : H ≤ r)
    {k : Hy (P → Lilt θ)}
    (s : B.Times .base 1 z U (fun p => (k p).slots))
    (n : B.Notes .base 1 z U (fun p => (k p).pages))
    (x : B.All .base 1 z U (fun p => (k p).ξ))
    (y : B.All .base 1 z U (fun p => (k p).ζ))
    (u : B.All .base 1 z U (fun p => (k p).under))
    (c : Light B .base z U B.capsule.lead (fun p => (k p).cusp))
    {w : Hy (P → TenField)}
    (e : Light B .base z U r w)
    (g : Ev (∀ p ∈ U, (k p).g = w p + glow B (k p).cusp + (k p).under)) :
    B.LiltGrade .base 1 z U r k := by
  have b := h.axle
  have l : Light B .base z U r (fun p => (k p).rem - (k p).under) := by
    refine (e.add (c.away.glow_error b o r)).congr b o ?_
    filter_upwards [g] with _ g p hp
    simp only [Lilt.rem, g p hp, Pi.add_apply, Pi.sub_apply]
    abel
  refine ⟨s, n, x, y, u, Light.soft ?_ b o u, Light.soft l b o u⟩
  refine ((l.mono b (h.drops.2.1.trans hr)).add (c.mono b h.drops.2.2)).congr b o ?_
  exact .of_forall fun _ _ => by simp only [Pi.sub_apply, Pi.add_apply, Lilt.rem]; abel

end

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior
open Filter Topology SmoothBranching.Ultra Set Function Branching.Wedge SmoothBranching.Wedge Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.EAlg SmoothBranching.EAlg
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise Cusp.Fast

variable {θ : Turf} {B : Board θ}

/-! ## A batch of decodings -/

variable {S : Shape θ}

lemma Size.all {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    {w : Wire θ Sp R} {F : Hy (Family S)} (h : Size B w F) :
    B.All .base 1 1 S.U (fun p => w.read (F.s p)) := by
  intro p hp x
  simpa only [Board.fee, fare_one, one_mul] using! h.base p hp x

lemma Size.dall {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    {w : Wire θ Sp R} {F : Hy (Family S)} (h : Size B w F) (i) :
    B.All .base 1 F.z S.U (fun p => w.d (F.probe p) i) := by
  intro p hp x
  simpa only [one_mul] using! h.var p hp x i

lemma page_jet (f : Page) (x : Hy (V 3)) : AllJetAt .base 1 f x := by
  intro k
  refine JetAt.of_bound (.const (Weyl.size k f)) (.of_forall
    ⟨(f.smooth _).contDiffAt, jnorm_le_iff.mpr fun j hj => ?_⟩)
  simpa only [pow_zero, one_mul] using Weyl.le_size (Nat.zero_le k) hj f x

lemma Permit.steady {pin : Bool} {z : Hy ℂ} (h : Permit B pin z) :
    Steady (fare B.P z) :=
  ⟨.of_forall fun _ => Real.exp_pos _, .of_forall (continuous_const.mul continuous_id).rexp,
    fun _ _ d => (fare_comparable _ h.unit_size d).1⟩

namespace Console

variable [Cusp.Engine] [Tracks]

structure Batch (k : Console B) (F : Hy (Family S)) : Prop where
  live : k.Live
  input : InputSize B F
  draft : Ev (∀ p ∈ S.U, Draft B F.z (k.l (F.s p)) (k.d (F.probe p)))
  slots : Size B k.slots F
  stem : Size B k.u F
  ξ : Size B k.ξ F
  ζ : Size B k.ζ F
  frames : ∃ K, IsCompact K ∧ K ⊆ Rig.frames B ∧
    Ev (∀ p ∈ S.U, ∀ t, (k.l (F.s p)).frame t ∈ K)
  safe : ∃ K, IsCompact K ∧ (∀ u ∈ K, Reduced.Good u) ∧
    Ev (∀ p ∈ S.U, ∀ x, (k.l (F.s p)).under x ∈ K)

variable {k : Console B} {F : Hy (Family S)}

lemma Live.batch [TipMakeAPI] [Cusp.LocatorAPI] [Cusp.TwistAPI] [Cusp.CastAPI]
    (h : k.Live) (S : Shape θ) :
    ∀ᶠ F in sized B S, k.Batch F := by
  obtain ⟨_, ck, vk, tk⟩ := h.frame_safe h.toStage
  obtain ⟨_, cw, vw, tw⟩ := h.toReady.safe h.toStage
  filter_upwards [sized_input B S, sized_of_seen S h.draft,
    (h.slots h.toStage).reg S, h.u.reg S, (h.ξ h.toStage).reg S, (h.ζ h.toStage).reg S,
    sized_of_seen S tk, sized_of_seen S tw] with F n d s u x z m v
  exact ⟨h, n, d, s, u, x, z, ⟨_, ck, vk, m⟩, ⟨_, cw, fun _ hu => vw hu, v⟩⟩

namespace Batch

variable (b : k.Batch F)
include b

-- These local abbreviations are pointwise inside Hy.

local notation "L" => (fun p => k.l (F.s p))
local notation "D" => (fun p => k.d (F.probe p))

lemma motion : B.Motion .base S.U L :=
  ⟨S.isOpen, b.draft.mono (fun r _ hp => (r _ hp).play.fit), b.ξ.all, b.ζ.all⟩

lemma notes : B.Notes .base 1 1 S.U (fun p => (L p).pages) := by
  intro p hp j x
  have t := b.input.base.pages p hp j x
  simp only [fare_one, one_mul] at t ⊢
  exact (jet_snd (page_jet k.page x) p).add t

lemma ready : B.capsule.Ready .base S.U (fun p => B.muted (L p)) where
  valid := b.live.valid
  sector := b.live.axle.sector_valid
  time := rfl
  rates := .of_forall fun _ _ => rfl
  period := b.live.pos
  region := S.region
  well := b.draft.mono fun r _ hp => (r _ hp).play.well
  law := b.draft.mono fun r _ hp => (r _ hp).law
  frames := by
    obtain ⟨_, c, v, t⟩ := b.frames
    exact ⟨_, c, fun _ hv => v hv, t⟩
  safe := by
    obtain ⟨_, c, v, t⟩ := b.safe
    exact ⟨_, c, v, t.mono fun r _ hp _ _ => by rw [B.packet_stem]; exact r _ hp _⟩
  central := by
    have a := b.live.axle
    filter_upwards [b.motion.fit] with _ f p hp x hx
    change ‖sp (Frame.chart (L p).frame x)‖ ≤ 0.4
    rw [← a.Y_sector (f _ hp) hx]
    exact (a.now_sp (f _ hp) ⟨_, a.sector_sub ⟨_, hx, rfl⟩, rfl⟩).trans (by norm_num)
  slots := b.slots.base
  settings p _ x _ := jet_snd
    (profile_jet b.live.setting_profile b.live.pos b.live.live.periodic.s x) p
  stem := by
    simp only [Board.muted, B.packet_stem]
    exact fun p hp x _ => b.stem.base p hp x
  tapes := b.live.hall.tapes_one b.notes S.isOpen
    (b.draft.mono fun r _ hp => (r _ hp).play.box)

lemma variation (i) :
    B.capsule.Variation .base S.U (fare B.P F.z)
      (fun p => B.muted (L p)) (fun p => B.muteVar (D p i)) where
  steady := b.input.hz.steady
  rates := .of_forall fun _ _ => rfl
  settings := .of_forall fun _ _ => rfl
  law := b.draft.mono fun r _ hp => (r _ hp).dlaw i
  slots p hp t := b.slots.var p hp t i
  stem := by
    simp only [Board.muteVar, B.pvar_stem]
    exact fun p hp x _ => b.stem.var p hp x i
  tapes := by
    refine b.live.hall.tapes (b.input.var i).pages S.isOpen
      (b.draft.mono fun r _ hp => (r _ hp).pair.box i) ?_
    cases e : S.pin
    · exact (b.input.hz.unit e).mono Or.inl
    · exact (b.input.var i).tag.mono fun t => .inr fun p hp => (t _ hp).2 e

lemma film : B.All .base 1 1 S.U (fun p => (L p).film.under) := by
  intro p hp x
  simpa only [Board.fee, fare_one, one_mul] using!
    move_jet b.motion hp (x := x) (f := fun p => (L p).under) (b.stem.base p hp _)

lemma dfilm (i) :
    B.All .base 1 F.z S.U (fun p => ((L p).dfilm (D p i)).under) := by
  intro p hp x
  simp only [one_mul]
  refine follow_jet b.motion hp (f := fun p => (L p).under)
    (g := fun p => (D p i).under) (d := fun p => D p i)
    (b.stem.base p hp _) ((b.stem.var p hp _ i).mono (.of_ev_eq ?_)) (b.ξ.dall i)
  filter_upwards [hp, b.motion.fit] with _ hp f
  change B.fee F.z ((L p).Y x) = _
  rw [Board.fee, (f _ hp).Y_time]
  rfl

variable [Capsule.ForwardAPI]
local notation "H" => (θ.prominence : ℝ)

lemma grade : B.LiltGrade .base 1 1 S.U (H + 4) (fun p => (L p).film) := by
  have a := b.live.axle
  have t := (of_soft b.input.base.field b.input.base.shadow a)
  refine Decode.grade b.live.toStage S.isOpen (by linarith) ?_ b.notes b.ξ.all b.ζ.all
    b.film (cusp_light (l := L) b.motion a b.ready)
    (((b.live.toStage.residue S.isOpen).mono a (by linarith)).add t) ?_
  · intro p hp x; simpa only [fare_one, one_mul] using! b.slots.base p hp x
  · filter_upwards [b.motion.fit] with _ h p hp
    rw [k.film (h _ hp).left]
    simp only [ink, Pi.add_apply, Pi.sub_apply, add_assoc]

lemma dgrade (i) :
    B.LiltGrade .base 1 F.z S.U H (fun p => (L p).dfilm (D p i)) := by
  have a := b.live.axle
  have v := b.input.var i
  have t := (of_soft v.field v.shadow a).mono a
    (show H ≤ S.d by rcases S.hd with e|e <;> rw [e]; linarith)
  have c := dcusp_light b.motion a b.ready (d := fun p => D p i)
    (b.variation i) (b.ξ.dall i) (b.draft.mono fun r _ hp => (r _ hp).var i)
  refine Decode.grade b.live.toStage S.isOpen le_rfl ?_ v.pages (b.ξ.dall i) (b.ζ.dall i)
    (b.dfilm i) c t (b.motion.fit.mono fun f p hp => k.dfilm (q := F.probe p) (f _ hp).left i)
  intro p hp x
  simpa only [one_mul] using! b.slots.var p hp x i

end Batch

namespace Live

variable [TipMakeAPI] [Cusp.LocatorAPI] [Cusp.TwistAPI] [Cusp.CastAPI] [Capsule.ForwardAPI]
variable (h : k.Live)
include h

lemma lightly : Lightly B (fun s => (k.l s).film.g) B.E := by
  filter_upwards [h.batch _] with F b
  intro p hp x hx
  have t := b.grade
  simpa only [Board.fee, fare_one, one_mul] using!
    h.axle.soft_jet t.g t.under hp hx 1 (.inr (by simpa using h.drops.1))

lemma film_safe :
    ∃ K, IsCompact K ∧ (∀ u ∈ K, Reduced.Good u) ∧
      ∀ᶠ q in seen B, ∀ x ∈ B.now (k.l q.s), (k.l q.s).g x ∈ K := by
  obtain ⟨K, c, g, v⟩ := h.toStage.safe
  obtain ⟨_, c, g, r⟩ := h.lightly.safe c Reduced.isOpen_good (fun _ hx => g _ hx) (by
    change ∀ x ∈ B.E, (k.l 0).g ((k.l 0).Y x) ∈ K
    rw [h.g_zero, h.Y_zero]; exact v)
  exact ⟨_, c, fun _ hx => g hx, r.mono fun _ w _ ⟨_, hx, hy⟩ => hy ▸ w _ hx⟩

variable [Cusp.EmitAPI] [Cusp.FlashAPI]

lemma medium (S : Shape θ) :
    ∀ᶠ F in sized B S,
      B.Medium S.U (fun p => k.l (F.s p)) ∧
      B.MediumPair F.z S.U (fun p => k.l (F.s p)) (fun p => k.d (F.probe p)) := by
  obtain ⟨_, c, g, r⟩ := h.film_safe
  filter_upwards [h.batch S, sized_of_seen S h.proper, sized_of_seen S r] with F b t v
  exact ⟨⟨t.mono (fun u _ hp => (u _ hp).1), b.grade, ⟨_, c, g, v⟩,
      .of_forall (fun _ _ => rfl), b.ready, b.draft.mono fun d _ hp => (d _ hp).foot⟩,
    ⟨t.mono (fun u _ hp => (u _ hp).2), b.dgrade,
      .of_forall (fun _ _ _ => rfl), b.variation⟩⟩

omit [Capsule.ForwardAPI] [TipMakeAPI] [Cusp.EmitAPI] [Cusp.FlashAPI] in
lemma tracks (t : Test B F) :
    B.capsule.Tracks S.U (fun p => B.muted (k.l (F.s p))) := by
  refine ⟨B.τ.tip, rfl, h.live.reg, ?_, h.live.periodic, h.live.law, h.live.damped, ?_⟩
  · intro x _
    exact ev_const.mp (h.sounds.slots x (Cusp.buffer θ)).cd
  · intro p hp x _
    let n := Cusp.focus θ
    let w : Wire θ ℝ (Cusp.Lens θ n) :=
      (standing (fun _ => B.τ.tip.r)).prod (k.slots.prod ((k.aux.jar n).tip k.f))
    have hw : Smooth B w :=
      (smooth_const B _).prod
        ((h.slots h.toStage).prod (((h.aux h.toStage).jar _).tip h.f))
    have e s : (B.stem (k.l s)).lens n = w.read s := by
      have g : (B.stem (k.l s)).g = k.aux.read s := k.seed_g s
      funext y
      rw [Cusp.Input.lens, g]
      rfl
    change ‖(B.stem (k.l (F.s p))).lens n x - B.τ.tip.lens (Cusp.focus θ) x‖ ≺₀ 1
    have e0 : B.τ.tip.lens (Cusp.focus θ) = w.read 0 := h.lens.symm.trans (e 0)
    simp only [e, e0, ← dist_eq_norm]
    exact (hw.reg.lightly.close t hp (.of_forall trivial)).little

lemma hums (t : Test B F) :
    B.Hums k.organ S.U F.s ∧ B.HumsPair k.organ S.pin F.z S.U F.s F.v := by
  have m := t.hi (h.medium S)
  have l := t.lo (h.medium S)
  have o := t.hi (sized_of_seen S h.outside)
  have w := h.tracks t
  simp only [ordinary, show k.l = k.organ.run from rfl, d, Family.probe] at m l o w
  exact ⟨⟨m.1, l.mono (fun a => a.1), w, o.mono fun a _ hp => (a _ hp).base⟩,
    ⟨m.2, l.mono (fun a => a.2), o.mono (fun a _ hp => (a _ hp).var), fun e =>
      (eventually_all.mpr fun i => ((t.hi (sized_input B S)).var i).tag).mono
        fun _ u _ hp i => (u i _ hp).2 e⟩⟩

theorem tuned : B.Tuned k.organ k.page where
  root := h.root
  lens := h.lens
  play {X} _ _ _ {r} hr {s ε} hp he hs := by
    let mk pin d hd : Shape θ :=
      ⟨X, Metric.ball 0 r, Metric.isOpen_ball, .ball_const _ _ hr, pin, d, hd⟩
    constructor
    · exact (h.hums (S := mk false _ (.inr rfl)) (F := ⟨s, 1, 0, false⟩) (Good.test
        ⟨permit_one B _, ⟨ε, hp, he, hs⟩, (baseValid B).fzero⟩ (.of_forall rfl))).1
    · exact fun {pin z v d} hz hd hv =>
        (h.hums (S := mk pin d hd) (F := ⟨s, z, v, false⟩)
          (Good.test ⟨permit B hz, ⟨ε, hp, he, hs⟩, hv⟩ (.of_forall rfl))).2

  line hp he hv := by
    filter_upwards [seen_line hp he hv h.active] with _ r i
    simpa only [Probe.step, zero_add] using! r rfl i
  insert_song hz hd := h.recovery.song h.toHall hz hd
  insert_field hz hd := h.recovery.field hz hd

end Live
end Console
end

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior
open Branching.Wedge SmoothBranching.Wedge

variable [Keys] [Album.Base] [Port.Control.Base] [Ray.Layout] [Plan] [Mount]
    [Cusp.Engine]

def console (e : Cal.Env) : Console (board e) :=
  ⟨(raw _).edit, (Album.Base.zero e).band.page⟩

@[instance_reducible]
def make : Decoder where
  organ e := (console e).organ

attribute [local instance] make

theorem api [Requested] [Plan.API] [Mount.API] [Tracks] [Album.Media]
    [Stab.Stage] [Port.Control.RenderBaseAPI] [Gear.Climate]
    [Wedge.StageAPI] [RegularityAPI] [PrimerAPI]
    [Frame.InstantAPI] [Play.Lock.API]
    [TipMakeAPI] [Cusp.LocatorAPI] [Cusp.TwistAPI] [Cusp.CastAPI]
    [Cusp.EmitAPI] [Cusp.FlashAPI] [Capsule.ForwardAPI] :
    Decoder.API where
  tuned {e} he := by
    have a := Mount.API.axle he
    have g := Plan.good he
    have m := Album.Media.good he
    have w := g.vocal (Port.Control.RenderBaseAPI.rendered he)
    have s : Stage (board e) := Stage.of_vocal w rfl a (by
      intro x hx
      exact (g.cap x (lt_trans hx.1.1 (by norm_num)).le).le.trans (by norm_num))
    refine Console.Live.tuned (k := console e)
      ⟨⟨s, a.auditorium g s.live, ?_, m.box⟩, Rig.perfect s⟩
    exact congrArg (fun u : Run e.θ => u.tape) m.base.symm

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Exterior.Decode.make
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Exterior.Decode.api

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Decode
