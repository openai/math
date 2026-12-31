module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Tube
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWinds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Shadow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondWideAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ZoomAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Exits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.SixthHorizonLinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# The flight tube with wide extension

This deterministic transport lemma (`Tube.wide`) lets us place
the tube first on core metrics, then use it equally on the wider
extension. `Broad` is just `Winds`, as a local namespace.

Wide and core metrics agree on the closed tube. Even on segments
touching its boundary the relevant derivatives agree. For the flow
we reuse metric comparison of jets (on constant sequences). Through
the switch we can use literal equality of intermediate data on a
neighborhood of the initial point.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage

set_option autoImplicit false

open scoped Accelerate FastAdditive

noncomputable section

open Set

open scoped Price
open Cyl

open Ray Wedge Filter Topology

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type} [Axes E ι]

/-- Equality of values and first derivatives (and C¹ regularity),
recorded using constant families to leverage composition calculus. -/
abbrev Twin (f g : E → F) (x : E) := CvJet 1 f x g x

lemma twin {f : E → F} {x} (h : CAt 1 f x) : Twin f f x := CvJet.fixed h cv_const

variable {f g : E → F} {x : E}

lemma Twin.eqn (h : Twin f g x) : g x = f x := tendsto_nhds_unique h.val cv_const

lemma Twin.der [Fintype ι] (h : Twin f g x) : fderiv ℝ g x = fderiv ℝ f x :=
  tendsto_nhds_unique (h.fderiv_cv le_rfl) cv_const

lemma Twin.into {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {κ : Type} [Axes F κ] [Fintype κ] {r s : F → G}
    (h : Twin f g x) (p : Twin r s (f x)) :
    Twin (r ∘ f) (s ∘ g) x :=
  CvJet.comp (by rw [h.eqn]; exact p) h

end

def Broad {c : Source.Config} (S : Station c) := S.Winds

namespace Broad
variable {c : Source.Config} {S : Station c} (b : Broad S)
include b

lemma winds : S.Winds := b

lemma good : Cyl.Good 3 S.G :=
  b.winds.opt.good.of_le (by have := b.winds.many; norm_cast; omega)

lemma vast : Cyl.Good 3 S.wide :=
  CoreModel.wide_good (k := 3) b.good b.winds.opt.pos b.winds.opt.periodic

lemma agrees (s : Side) : EqOn (S.wide s) (S.G s) (tube 1) :=
  CoreModel.wide_eq (k := 3) b.good b.winds.opt.pos b.winds.opt.periodic s

lemma met (s : Side) : MetCmp 2 (S.G s) 0 (S.wide s) := by
  intro t u x y ht hx hb
  simp only [sub_zero] at ht
  have p : X.cons u y ∈ tube 1 := hx.mem_closed (ball_compact _).isClosed hb
  have e := CoreModel.wide_tape (k := 2) (b.good.of_le (by decide)) b.winds.opt.pos
    b.winds.opt.periodic s _ p
  have c := CvJet.fixed (k := 2) ((b.good.good s _ p).smooth.lower (by decide)) (ht.consC hx)
  refine ⟨c.uc, (b.vast.good s _ p).smooth.lower (by decide), fun w hw => ?_⟩
  have he : pds w (S.wide s) (X.cons u y) = pds w (S.G s) (X.cons u y) :=
    congrFun e ⟨w, by exact_mod_cast hw⟩
  rw [he]
  exact c.cv w hw

/-! ### Segments and rays through the switch -/

variable {s : Side} {u t : ℝ} {z : Phase 3}

section
variable (p : Segment (S.G s) u t z (tube 1))
include p

lemma segment :
    Segment (S.wide s) u t z (tube 1) ∧
    Twin (fun x => flow (S.G s) 0 x.1 x.2.1 x.2.2)
      (fun x => flow (S.wide s) 0 x.1 x.2.1 x.2.2) (u, t, z) := by
  have h := MetCmp.segment (k := 1) (b.met s) (.all ((b.good.side s).of_le (by decide)))
    ((b.vast.side s).of_le (by decide)) (Cv.zero_centerC u) (Cv.zero_centerC t)
    cv_const p.flows.ne_start (.all p)
  exact ⟨h.1, h.2.1⟩

lemma leaf : Twin (flow (S.G s) 0 u t) (flow (S.wide s) 0 u t) z :=
  (b.segment p).2.right.right

lemma leaf_eq : flow (S.wide s) 0 u t z = flow (S.G s) 0 u t z :=
  (b.leaf p).eqn

lemma lag_eq (L : Plane) : prop (S.wide s) u t z L = prop (S.G s) u t z L := by
  rw [prop, prop, (b.leaf p).der]

end

lemma sample (p : Segment (S.G .inner) u t z (tube 1)) (r : ℝ) :
    S.wideZoom.sample r u z t = S.zoom.sample r u z t := by
  change S.zoom.read r t (flow (S.wide .inner) 0 u t z) = _
  rw [b.leaf_eq p]
  rfl

section Through
variable (r : Exits S.G u z)
include r

lemma exits : Exits S.wide u z ∧ endTime S.wide u z = endTime S.G u z :=
  Exits.of_seg b.vast r.start r.lt.le (b.segment r.seg).1 (by rw [b.leaf_eq r.seg]; exact r.rim)

lemma spawn :
    birth S.wide u z = birth S.G u z ∧ newborn S.wide u z = newborn S.G u z := by
  let τ := rimTime S.G 0.5 u z
  have m : (0.5 : ℝ) ∈ Icc 0.5 1 := left_mem_Icc.mpr (by norm_num)
  have h : τ ≤ endTime S.G u z := (r.rimTime_mem b.good m).2
  have ht : τ ≤ endTime S.wide u z := by rwa [(b.exits r).2]
  have leaf := b.leaf_eq ((r.inner_iff b.good).mpr h)
  have eq : τ = rimTime S.wide 0.5 u z := by
    apply ((b.exits r).1.len_eq_iff b.vast m ht).mp
    rw [through, leaf]
    exact (r.len_eq_iff b.good m h).mpr rfl
  have met := b.agrees .inner (r.mem b.good (s := .inner) h)
  rw [through] at met
  simp only [birth, newborn, ← eq, leaf, crossPhase, met, τ, and_self]

lemma switch (t : ℝ) :
    Twin (fun x => (birth S.G x.1 x.2, t, newborn S.G x.1 x.2))
      (fun x => (birth S.wide x.1 x.2, t, newborn S.wide x.1 x.2)) (u, z) := by
  have reg := (r.reg_birth b.good).prodMk
    ((contDiffAt_const (c := t)).prodMk (r.reg_newborn b.good))
  apply (twin (reg.of_le (by decide))).congr (.all (.refl ..))
  filter_upwards [r.eventually b.good] with x hx
  rw [(b.spawn hx).1, (b.spawn hx).2]

lemma belt (hw : Window S.G s u t z) :
    Twin (fun x => through S.G s x.1 t x.2) (fun x => through S.wide s x.1 t x.2) (u, z) := by
  cases s
  · have seg := (r.inner_iff b.good).mpr hw
    have h := twin (f := fun x => (x.1, t, x.2)) (x := (u, z))
      (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))
    exact (h.into (b.segment seg).2 :)
  · exact ((b.switch r t).into (b.segment (r.outer b.good hw)).2 :)

lemma scene (hw : Window S.G s u t z) :
    through S.wide s u t z = through S.G s u t z :=
  (b.belt r hw).eqn

lemma lag_switch (hw : Window S.G s u t z) (L : Plane) :
    relay S.wide s u t z L = relay S.G s u t z L := by
  have c : Twin (through S.G s u t) (through S.wide s u t) z := (b.belt r hw).right
  rw [relay, relay, c.der]

end Through

/-! ### Comoving labels and interior agreement -/

section
variable (hx : len z.1 < 1) (hn : z.2 ≠ 0)
include hx hn

lemma label_eq (r t : ℝ) : yLabel S.wideZoom r t z = yLabel S.zoom r t z := by
  have e : S.wideZoom.sample r t z =ᶠ[atBot] S.zoom.sample r t z :=
    (eventually_le_atBot t).mono fun _ => b.winds.sample_wide hn hx
  have ep : (fun q => Tendsto (S.wideZoom.sample r t z) atBot (𝓝 q)) =
      (fun q => Tendsto (S.zoom.sample r t z) atBot (𝓝 q)) :=
    funext fun _ => propext ⟨fun h => h.congr' e, fun h => h.congr' e.symm⟩
  rw [yLabel, Zoom.label, ep]; rfl

lemma near : ∀ᶠ y in 𝓝 z, ∀ r t, yLabel S.wideZoom r t y = yLabel S.zoom r t y := by
  filter_upwards [(continuous_len.comp continuous_fst).continuousAt.eventually
    (gt_mem_nhds hx), continuousAt_snd.eventually (eventually_ne_nhds hn)] with y hy ne
  exact b.label_eq hy ne

end

lemma localEq (s : Side) {x : X 4} (hx : rad x < 1) :
    S.wide s =ᶠ[𝓝 x] S.G s :=
  (continuous_rad.continuousAt.eventually (gt_mem_nhds hx)).mono fun _ h =>
    b.agrees s (le_of_lt h)

lemma rhs_eq (s : Side) (t : ℝ) {x : X 3} (hx : len x < 1) (q : X 3) :
    rhs (S.wide s) 0 t (x, q) = rhs (S.G s) 0 t (x, q) := by
  have e : H (S.wide s) 0 t =ᶠ[𝓝 (x, q)] H (S.G s) 0 t := by
    have c := continuous_len.comp (continuous_fst (X := X 3) (Y := X 3))
    filter_upwards [(c.continuousAt (x := (x, q))).eventually (gt_mem_nhds hx)] with z hz
    rw [H, H, b.agrees s (show event t z ∈ tube 1 from le_of_lt hz)]
  simp only [rhs, hamil, fun i => pd_congr i e]

lemma front (u : ℝ) (hx : len z.1 < 1) :
    Tune.frontSeed (S.wide .inner) u z = Tune.frontSeed (S.G .inner) u z := by
  have e := b.localEq .inner (x := event u z) hx
  funext i j
  simp only [Tune.frontSeed, Tune.pCov, christ, e.eq_of_nhds, fun i => pd_congr i e]

/-! ### Transport tube properties -/

variable {d : Design} {n : ℕ}

section
variable (r : Exits S.G u z)
include r

lemma brief (e : Brief S.G (S.H .inner) d u z) : Brief S.wide (S.H .inner) d u z := by
  unfold Brief
  rw [(b.exits r).2]
  intro t ht
  rw [b.leaf_eq ((r.inner_iff b.good).mpr ht)]
  exact e t ht

lemma run (p : Run S.G (S.H .inner) S.zoom d u z) :
    Run S.wide (S.H .inner) S.wideZoom d u z := by
  have hx : len z.1 < 1 := lt_trans r.start (by norm_num)
  have ne := r.seg.flows.ne_start
  constructor
  · exact (b.winds.basin_wide hx).mpr p.basin
  · rw [b.label_eq hx ne]; exact p.label
  · have eq : yLabel S.wideZoom u u =ᶠ[𝓝 z] yLabel S.zoom u u :=
      (b.near hx ne).mono fun _ e => e u u
    rw [eq.fderiv_eq]
    exact p.rank
  · rw [(b.exits r).2]
    intro t ht
    have seg := (r.inner_iff b.good).mpr ht
    rw [b.leaf_eq seg, b.sample seg u]
    exact p.bounds t ht
  · intro t ht
    rw [b.lag_eq ((r.inner_iff b.good).mpr (ht.le.trans r.lt.le))]
    exact p.past t ht

lemma transverse (hw : Window S.G s u t z)
    (h : Transverse S.G S.H S.zoom d s u t z) :
    Transverse S.wide S.H S.wideZoom d s u t z := by
  dsimp only [Transverse]
  rw [b.scene r hw]
  intro hg
  have hx : len z.1 < 1 := lt_trans r.start (by norm_num)
  let w := through S.G s u t z
  have hy : len (through S.G s u t z).1 < 1 :=
    lt_trans ((b.winds.opt.horizon s).rad_mem
      (x := event t w) (mem_univ _) hg).2 (by norm_num)
  have vy : rhs (S.wide s) 0 t (through S.G s u t z) = rhs (S.G s) 0 t w :=
    b.rhs_eq s t hy _
  have e : (fun x => yLabel S.wideZoom u x.1 x.2) =ᶠ[𝓝 (u, z)]
      fun x => yLabel S.zoom u x.1 x.2 :=
    (continuousAt_snd.eventually (b.near (z := z) hx r.seg.flows.ne_start)).mono fun _ h => h _ _
  rw [vy, b.rhs_eq s t hy, e.fderiv_eq, (b.belt r hw).der]
  intro p
  rw [b.rhs_eq _ _ hx]
  exact h hg p

lemma gap_eq (ht : birth S.G u z ≤ t) :
    gapOut S.wide S.H u z t = gapOut S.G S.H u z t := by
  rw [gapOut, b.scene r (s := .outer) ht]
  rfl

lemma patches {a v : ℝ} (le : a ≤ v) (ha : Window S.G s u a z) (hv : Window S.G s u v z)
    (p : Patches (ClearLag (S.G s) (fun t => through S.G s u t z)) n a v) :
    Patches (ClearLag (S.wide s) (fun t => through S.wide s u t z)) n a v := by
  refine p.map le ?_
  rintro x y h₁ h₂ h₃ ⟨L, hL, hp⟩
  have hx := window_between ha hv ⟨h₁, h₂.trans h₃⟩
  dsimp only [ClearLag]
  rw [b.scene r hx]
  refine ⟨L, hL, fun t ht => ?_⟩
  have hw := window_between ha hv ⟨h₁.trans ht.1, ht.2.trans h₃⟩
  rw [b.lag_eq (r.change b.good hx hw)]
  exact hp t ht

lemma aim {stop : ℝ} (p : Aimed n S.G S.H S.zoom d u z stop) :
    Aimed n S.wide S.H S.wideZoom d u z stop := by
  constructor
  · rw [(b.spawn r).1]; exact p.after
  · rw [b.gap_eq r p.after.le]; exact p.gap
  · rw [(b.spawn r).1]
    intro t ht
    have hw : Window S.G .outer u t z := ht.1
    rw [b.scene r hw, b.lag_switch r hw, b.gap_eq r ht.1]
    obtain ⟨i, j, k, l, o⟩ := p.outer t ht
    exact ⟨i, j, k, l, b.transverse r hw o⟩
  · rw [(b.exits r).2]
    intro t ht
    rw [b.lag_eq ((r.inner_iff b.good).mpr ht)]
    obtain ⟨i, j, k⟩ := p.inner t ht
    exact ⟨i, j, b.transverse r (s := .inner) ht k⟩
  · rw [(b.exits r).2]
    exact fun a v h k => b.patches r h (h.trans k) k (p.innerPatches _ _ h k)
  · rw [(b.spawn r).1]
    exact fun a v h k l => b.patches r h k (k.trans h) (p.outerPatches _ _ h k l)

end

/-- Position transfer in sample coordinates, fixing input momentum to `emit`. -/
def slide (Z : Zoom) (u : ℝ) (z : Phase 3) (t : ℝ) (x : X 3) :=
  (Z.sample u u (Z.emit u u (x, (Z.read u u z).2)) t).1

lemma slot (seg : Segment (S.G .inner) u t z (tube 1)) :
    Twin (slide S.zoom u z t) (slide S.wideZoom u z t) (S.zoom.read u u z).1 := by
  let q := S.zoom.read u u z
  let f (x : X 3) := S.zoom.emit u u (x, q.2)
  let g (w : Phase 3) := (S.zoom.read u t w).1
  have h := b.winds.charted
  have eq : f q.1 = z := h.emit_read _ _ _
  have rf : Twin f f q.1 :=
    (twin ((h.emit_reg _ (mem_univ (u, u, (q.1, q.2)))).lower (by decide))).right.right.left
  have rg (w) : Twin g g w :=
    (twin ((h.read_reg _ (mem_univ (u, t, w))).lower (by decide))).right.right.fst
  have mid := (b.leaf seg).into (rg _)
  rw [← eq] at mid
  exact (rf.into mid :)

lemma short (p : Short (S.G .inner) d) : Short (S.wide .inner) d := by
  constructor
  · intro u t ht z hx hn
    obtain ⟨s, n⟩ := p.good u t ht z hx hn
    refine ⟨(b.segment s).1, ?_⟩
    have eq (B : Mat 3) :
        Tune.frontD (S.wide .inner) u z t B = Tune.frontD (S.G .inner) u z t B := by
      unfold Tune.frontD
      rw [(b.leaf s).der]
    rw [eq, b.front u (lt_of_le_of_lt hx (by norm_num))]
    exact n
  · intro u t ht x v w hx hv hw
    rw [b.leaf_eq (p.good u t ht (x, v) hx hv).1, b.leaf_eq (p.good u t ht (x, w) hx hw).1]
    exact p.sky u t ht x v w hx hv hw

lemma ink (s : Short (S.G .inner) d) (hx : len z.1 ≤ 0.4) (hn : freq z = 1)
    (p : Ink S.zoom d u z) : Ink S.wideZoom d u z := by
  have eq (t) (ht : |t - u| ≤ d.τ) : flow S.wideZoom.g 0 u t z = _ :=
    b.leaf_eq (s.good u t ht z hx hn).1
  constructor
  · intro t ht
    rw [eq t ht]
    exact p.near t ht
  · intro a t ha ht le
    rw [inkPos, inkPos, eq t ht, eq a ha]
    exact p.secant a t ha ht le

variable (p : Tube n S.G S.H S.zoom d)
include p

lemma ok : d.district.Ok (S.wide .inner) :=
  { p.ok with
    velocity := fun t => by
      have h := (p.region _ (subset_closure (p.ok.line t))).1
      rw [b.agrees _ (show d.district.event t ∈ tube 1 from
        h.le.trans (by norm_num))]
      exact p.ok.velocity t }

omit p b in
lemma region {x : X 4} {v : X 3} (e : d.Admits x v) :
    x ∈ closure d.district.region := by
  have h (c : X 4 → Set (X 3)) (hc : d.Cone c x v) : x ∈ closure d.district.region := by
    change (x, v) ∈ Prod.fst ⁻¹' closure d.district.region
    refine closure_minimal ?_ (isClosed_closure.preimage continuous_fst) hc
    exact fun _ h => subset_closure h.1
  exact e.elim (h _) (h _)

lemma sep {x v w : X 3} (hv : len v = 1) (hw : len w = 1)
    (ha : d.Admits (X.cons u x) v) (hb : d.Admits (X.cons u x) w) :
    Separation S.wideZoom d u x v w := by
  have old := p.sep u x v w hv hw ha hb
  have hx : len x < 1 := lt_trans (p.region _ (region ha)).1 (by norm_num)
  have nv := ne_zero_of_mem_shell hv
  have nw := ne_zero_of_mem_shell hw
  constructor
  · intro t ht
    have le : t ≤ u := by price only [ht, p.time]
    rw [b.winds.sample_wide (p := (x, v)) nv hx le,
      b.winds.sample_wide (p := (x, w)) nw hx le]
    exact old.tail t ht
  · rw [b.label_eq (z := (x, v)) hx nv, b.label_eq (z := (x, w)) hx nw]
    exact old.limit

end Broad

variable {c : Source.Config} {S : Station c} (hs : S.Winds) {n : ℕ} {d : Design}
  (p : Tube n S.G S.H S.zoom d)
include hs p

/-- Widening the metrics preserves the flight tube. -/
public theorem Tube.wide : Tube n S.wide S.H S.wideZoom d :=
  have b : Broad S := hs
  { p with
    ok := b.ok p
    short := b.short p.short
    exits := fun u z hx hn => by
      obtain ⟨r, h⟩ := p.exits u z hx hn
      exact ⟨(b.exits r).1, (b.exits r).2.trans_le h⟩
    run := fun u z hn ha =>
      b.run (p.exits _ _ (Broad.region ha) hn).1 (p.run u z hn ha)
    sep := fun _ _ _ _ => b.sep p
    aim := fun u z hn ha => by
      obtain ⟨h, e, t, a⟩ := p.aim u z hn ha
      have r := (p.exits u z (Broad.region (.inr ha)) hn).1
      exact ⟨h, b.brief r e, t, b.aim r a⟩
    fanCone := fun u z hn hx hp => by
      obtain ⟨h, e⟩ := p.fanCone u z hn hx hp
      have r := (p.exits u z (subset_closure (p.site _ hx)) hn).1
      exact ⟨h, b.brief r e⟩
    spatial := fun u z hn hx hp t ht hg => by
      have r := (p.exits u z (subset_closure (p.site _ hx)) hn).1
      rw [(b.exits r).2] at ht
      have s := (r.inner_iff b.good).mpr ht
      rw [b.leaf_eq s] at hg
      intro q v
      change _ ≤ _ * ‖fderiv ℝ (Broad.slide S.wideZoom u z t) (S.zoom.read u u z).1 v‖
      rw [(b.slot s).der]
      exact p.spatial u z hn hx hp t ht hg v
    inkCone := fun u z hn hx hp => by
      obtain ⟨h, e, i⟩ := p.inkCone u z hn hx hp
      have mem := subset_closure (p.site _ hx)
      have r := (p.exits u z mem hn).1
      exact ⟨h, b.brief r e, b.ink p.short (p.region _ mem).1.le hn i⟩
  }

public theorem Print.wide {v : X 3} {w : ℝ} (h : Print (S.G .inner) S.zoom d v w) :
    Print (S.wide .inner) S.wideZoom d v w := by
  have b : Broad S := hs
  refine ⟨h.unit, h.cone, h.short, ?_⟩
  have mem := subset_closure (p.site _ (by rw [dist_self]; exact p.radius.le))
  have s := (p.short.good d.time w (by price only [h.short, p.time])
    (X.tail d.site, v) (p.region _ mem).1.le h.unit).1
  rw [b.leaf_eq s]
  exact h.hit

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage
