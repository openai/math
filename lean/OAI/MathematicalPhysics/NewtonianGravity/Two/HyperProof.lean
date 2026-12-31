module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.HyperSpec
import OAI.MathematicalPhysics.NewtonianGravity.Two.OrbitProps
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
import OAI.MathematicalPhysics.NewtonianGravity.NC.Implicit
import OAI.MathematicalPhysics.NewtonianGravity.Turn
import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary
import OAI.MathematicalPhysics.NewtonianGravity.Two.Escape
import OAI.MathematicalPhysics.NewtonianGravity.Slice

/-!
# Making a hyperbolic chart

Given access from a wave port neighborhood to an apocenter cut, with phase
transversality, the two plots

* epoch coordinates and
* hyperbolic labels

have local inverses (both preserving the external parameters). Indeed,

* the access is symplectic at fixed parameters;
* the orbital labels plus the port phase are coordinates already; and at
  fixed center and action (fixed orbital label), varying the port phase
  moves the cut phase with nonzero derivative.

Both implicit solves give NC evaluation. Using the images of a sufficiently
small common domain gives exactly a chart as requested.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Apo
open Triple Symp Final NC Filter
open scoped FastNormed Topology

variable {d : ℕ}

abbrev Point (d : ℕ) := Param × Port d
abbrev Labeled (d : ℕ) := Param × HyperLabel d

structure Plot (d : ℕ) where
  cut : EpochCut
  dir : Side
  epoch : Point d → PC d
  fee : Point d → Pair
  dist : Point d → ℝ

namespace Plot

variable (P : Plot d)

def stamp (x : Point d) : Loc d :=
  (x.1, P.epoch x)

def tag (x : Point d) : Labeled d :=
  (x.1, orbitOfPort P.cut.split x.1.mass x.2, P.dist x)

def yaw (x : Point d) : ℝ := -(P.fee x).2

def setPhase (x : Point d) (t : ℝ) : Point d := (x.1, x.2.1, x.2.2.1, t)

structure Access (H : Harbor) (x : Point d) : Prop where
  safe : H.safe d x.1.mass (-1 / 2) (x.1.1, x.2)
  at_cut : P.cut.At (P.stamp x)
  action : 0 < x.2.2.1
  fit : (P.tag x).2.1.Fit P.cut.split x.1
  epoch_nc : NCAt P.epoch x
  fee_nc : NCAt P.fee x
  dist_nc : NCAt P.dist x
  hop : Hop x.1.mass (-1 / 2)
    (H.shore d P.dir x.1.mass (-1 / 2) (x.1.1, x.2))
    (P.cut.station (P.stamp x)) (P.fee x)
  time : 0 < P.dir.time (P.fee x).1
  escape : Escape P.cut.split x.1.mass (-1 / 2)
    (P.cut.station (P.stamp x)) P.dir
    (P.tag x).2.1.1 ((P.tag x).2.1.rays P.cut.split x.1 (P.yaw x))
  phase : P.dist x = ‖(P.cut.pt (-1 / 2, P.stamp x)).1.1‖
  transverse : deriv (fun t => P.dist (setPhase x t)) x.2.2.2 ≠ 0

def Preserving (x : Point d) : Prop :=
  Preserves (portForm d) (std d) (fderiv ℝ (fun z => P.epoch (x.1, z)) x.2)

structure Good (H : Harbor) (K R : ℝ) (x : Point d) : Prop extends P.Access H x where
  preserving : P.Preserving x
  far : EndRange P.cut.split x.1.mass P.dir K R (P.cut.pt (-1 / 2, P.stamp x))

end Plot
end OAI.MathematicalPhysics.NewtonianGravity.Two.Apo

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Apo.Plot
open Triple Symp Final NC Filter
open scoped FastNormed Topology

variable {d : ℕ} (P : Plot d)

section Inversions

variable {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Coord X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Coord Y]

structure Back (f : X → Y) (g : Y → X) (x : X) : Prop where
  left : g (f x) = x
  right : ∀ᶠ y in 𝓝 (f x), f (g y) = y
  nc : NCAt g (f x)

lemma Back.image {f : X → Y} {g : Y → X} {s : Set X} (hs : IsOpen s)
    (h : ∀ x ∈ s, Back f g x) : IsOpen (f '' s) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨x, hx, rfl⟩
  have b := h x hx
  have t := b.nc.continuousAt.tendsto
  rw [b.left] at t
  have e := (t.eventually (hs.eventually_mem hx)).and b.right
  obtain ⟨u, hu, ho, hx⟩ := mem_nhds_iff.mp e
  exact ⟨u, fun y hy => ⟨g y, hu hy⟩, ho, hx⟩

/-- General inverse lemma, solving for auxiliary unknowns only.
Given a forward map `f` and extra variables `b`, we present equations
`φ(dst,b) = 0` from which `make` constructs the preimage. -/
lemma back_exists
    {W Z : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [Coord W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Coord Z]
    {f : X → Y} {b : X → W} {x : X}
    (hf : ContinuousAt f x) (hb : ContinuousAt b x)
    {make : Y × W → X} (hm : NCAt make (f x, b x))
    {φ : Y × W → Z} (hp : NCAt φ (f x, b x))
    (left : ∀ᶠ a in 𝓝 x, make (f a, b a) = a ∧ φ (f a, b a) = 0)
    (right : ∀ᶠ u in 𝓝 (f x, b x), φ u = 0 → f (make u) = u.1)
    (hi : (fderiv ℝ (fun t => φ (f x, t)) (b x)).IsInvertible) :
    ∃ g, ∀ᶠ a in 𝓝 x, Back f g a := by
  obtain ⟨t, ht, hn, he, hu⟩ := hp.exists_implicit left.self_of_nhds.2 hi
  rw [← ht] at hm right
  let g := fun y => make (y, t y)
  have nc : NCAt g (f x) := (NCAt.id.pair hn).andThen hm
  have hr : ∀ᶠ y in 𝓝 (f x), f (g y) = y := by
    filter_upwards [he, (continuousAt_id.prodMk hn.continuousAt).eventually right]
      with _ a b using b a
  refine ⟨g, ?_⟩
  filter_upwards [left, (hf.prodMk hb).eventually hu, hf.eventually nc.eventually,
    hf.eventually hr.eventually_nhds] with a ha hua n r
  refine ⟨?_, r, n⟩
  have ea : t (f a) = b a := hua.mp ha.2
  unfold g
  rw [ea, ha.1]

end Inversions

variable {P} {H : Harbor} {K R : ℝ} {x : Point d}

namespace Good

variable (hx : P.Good H K R x)
include hx

lemma hd : d = 2 ∨ d = 3 := (H.slice hx.safe .future).hd

lemma valid : x.1.Valid := hx.at_cut.param

lemma speed : 0 < escapeSpeed P.cut.split x.1.mass (-1 / 2) x.2.2.1 := hx.fit.speed

lemma nc_tag : NCAt P.tag x := by
  have h := NCAt.id (x := x)
  have no := ((h.fst.andThen x.1.ncAt_mass).pair h.snd).andThen
    (ncAt_orbitOfPort _ hx.valid.2 hx.hd hx.action hx.speed)
  exact h.fst.pair (no.pair hx.dist_nc)

lemma back_stamp : ∃ g, ∀ᶠ a in 𝓝 x, Back P.stamp g a := by
  let make (u : Loc d × Port d) := (u.1.1, u.2)
  have h := NCAt.id (x := (P.stamp x, x.2))
  have hm : NCAt make (P.stamp x, x.2) := h.fst.fst.pair h.snd
  have cs : ContinuousAt P.stamp x := continuousAt_fst.prodMk hx.epoch_nc.continuousAt
  have φ := (hm.andThen hx.epoch_nc).sub h.fst.snd
  refine back_exists cs continuousAt_snd hm φ ?_ ?_ ?_
  · exact .of_forall fun a => ⟨rfl, sub_self (P.epoch a)⟩
  · exact .of_forall fun u e => Prod.ext rfl (sub_eq_zero.mp e)
  · change (fderiv ℝ (fun z => P.epoch (x.1, z) - P.epoch x) x.2).IsInvertible
    rw [fderiv_sub_const]
    exact Preserves.isInvertible_of_finrank_eq hx.preserving
      (H.slice hx.safe .future).symp
      (pcEquiv hx.hd).toLinearEquiv.finrank_eq.symm

end Good

def make (P : Plot d) (u : Labeled d × ℝ) : Point d :=
  (u.1.1, u.1.2.1.toPort P.cut.split u.1.1.mass u.2)

lemma Good.make_tag (hx : P.Good H K R x) (t : ℝ) :
    P.make (P.tag x, t) = setPhase x t :=
  Prod.ext rfl
    (Prod.ext (unscale_orbitOfPort _ hx.valid.2 hx.action hx.speed)
      (Prod.ext (endAction_escapeSpeed _ hx.valid.2 hx.action hx.speed) rfl))

lemma Good.make_tag_self (hx : P.Good H K R x) :
    P.make (P.tag x, x.2.2.2) = x :=
  hx.make_tag _

lemma scalar {f : ℝ → ℝ} {t : ℝ} (h : deriv f t ≠ 0) :
    (fderiv ℝ f t).IsInvertible := by
  refine isInvertible_of_injective ((injective_iff_map_eq_zero _).mpr ?_) rfl
  intro x hx
  rw [fderiv_eq_smul_deriv, smul_eq_mul] at hx
  exact (mul_eq_zero.mp hx).resolve_right h

/-- Inversion with unknown `b` = port phase. The only equation to solve
is the tag phase (distance). -/
lemma back_tag (hev : ∀ᶠ a in 𝓝 x, P.Good H K R a) :
    ∃ g, ∀ᶠ a in 𝓝 x, Back P.tag g a := by
  have hx := hev.self_of_nhds
  have h := NCAt.id (x := (P.tag x, x.2.2.2))
  have hp := h.fst.fst
  have hm : NCAt P.make (P.tag x, x.2.2.2) :=
    hp.pair (((hp.andThen x.1.ncAt_mass).pair (h.fst.snd.fst.pair h.snd)).andThen
      (OrbitLabel.ncAt_toPort _ hx.valid.2 hx.hd _ _))
  have nd : NCAt P.dist (P.make (P.tag x, x.2.2.2)) := by
    rw [hx.make_tag_self]; exact hx.dist_nc
  have φ := (hm.andThen nd).sub h.fst.snd.snd
  refine back_exists hx.nc_tag.continuousAt continuousAt_snd.snd.snd hm φ ?_ ?_ ?_
  · filter_upwards [hev] with a ha
    rw [ha.make_tag_self]
    exact ⟨rfl, sub_self (P.dist a)⟩
  · filter_upwards [hp.continuousAt.eventually (Param.isOpen_valid.eventually_mem hx.valid),
        h.fst.snd.fst.fst.continuousAt.eventually (lt_mem_nhds hx.fit.speed)]
      with u hv hs he
    exact Prod.ext rfl (Prod.ext (orbitOfPort_toPort _ hv.2 hs.le _) (sub_eq_zero.mp he))
  · simp only [hx.make_tag]
    rw [fderiv_sub_const]
    exact scalar hx.transverse

lemma chart {rule : ℝ → ℝ} (hev : ∀ᶠ a in 𝓝 x, P.Good H K (rule K) a)
    (hs : P.cut.split = H.split) (hK : 1 < K) :
    ∃ C : HyperChart d, C.cut.split = H.split ∧ C.side = P.dir ∧ C.Far rule ∧
      ∀ᶠ a in 𝓝 x, C.Reached H P.epoch P.fee a.1 a.2 := by
  obtain ⟨g, hg⟩ := hev.self_of_nhds.back_stamp
  obtain ⟨h, hh⟩ := back_tag hev
  obtain ⟨s, hs₀, ho, hx⟩ := mem_nhds_iff.mp (hev.and (hg.and hh))
  have G (a) (ha : a ∈ s) := (hs₀ ha).1
  have B (a) (ha : a ∈ s) := (hs₀ ha).2.1
  have D (a) (ha : a ∈ s) := (hs₀ ha).2.2
  let lbl y := (P.tag (g y)).2
  let coord y := P.epoch (h y)
  have l {a} (ha : a ∈ s) : lbl (P.stamp a) = (P.tag a).2 := by
    unfold lbl
    rw [(B a ha).left]
  have r {a} (ha : a ∈ s) : coord (P.tag a) = (P.stamp a).2 := by
    unfold coord
    rw [(D a ha).left]
    rfl
  let C : HyperChart d := {
    cut := P.cut
    side := P.dir
    source := P.stamp '' s
    target := P.tag '' s
    label := lbl
    coord := coord
    yaw := P.yaw ∘ g
    open_source := Back.image ho B
    open_target := Back.image ho D
    to_target := by
      rintro _ ⟨a, ha, rfl⟩
      rw [l ha]
      exact ⟨a, ha, rfl⟩
    to_source := by
      rintro _ ⟨a, ha, rfl⟩
      rw [r ha]
      exact ⟨a, ha, rfl⟩
    left := by
      rintro _ ⟨a, ha, rfl⟩
      rw [l ha]
      exact r ha
    right := by
      rintro _ ⟨a, ha, rfl⟩
      rw [r ha]
      exact l ha
    nc_label := by
      rintro _ ⟨a, ha, rfl⟩
      have t : NCAt P.tag (g (P.stamp a)) := by
        rw [(B a ha).left]
        exact (G a ha).nc_tag
      exact ((B a ha).nc.andThen t).snd
    nc_coord := by
      rintro _ ⟨a, ha, rfl⟩
      refine (D a ha).nc.andThen ?_
      rw [(D a ha).left]
      exact (G a ha).epoch_nc
    nc_yaw := by
      rintro _ ⟨a, ha, rfl⟩
      refine NCAt.comp ?_ (B a ha).nc
      rw [(B a ha).left]
      exact (G a ha).fee_nc.snd.neg
    at_cut := by
      rintro _ ⟨a, ha, rfl⟩
      exact (G a ha).at_cut
    fit := by
      rintro _ ⟨a, ha, rfl⟩
      rw [l ha]
      exact (G a ha).fit
    escape := by
      rintro _ ⟨a, ha, rfl⟩
      rw [l ha, Function.comp_apply, (B a ha).left]
      exact (G a ha).escape
    phase := by
      rintro _ ⟨a, ha, rfl⟩
      rw [l ha]
      exact (G a ha).phase
  }
  refine ⟨C, hs, rfl, ⟨K, hK, ?_⟩, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact (G a ha).far
  · filter_upwards [ho.eventually_mem hx] with a ha
    have pt := G a ha
    refine ⟨pt.valid, pt.safe, ⟨a, ha, rfl⟩, pt.epoch_nc, pt.fee_nc, pt.hop,
      pt.time, ?_, ?_, pt.preserving⟩
    · exact (congrArg P.yaw (B a ha).left :)
    · change (lbl (P.stamp a)).1 = _
      rw [l ha, ← hs]
      rfl

end OAI.MathematicalPhysics.NewtonianGravity.Two.Apo.Plot

/-!
## Hyperbolic end charts from late cuts
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Triple Geographic Final NC Symp Filter
open scoped FastNormed Topology

namespace Apo

variable {d : ℕ} {H : Harbor}

lemma Plot.preserving {P : Plot d} {x : Point d} (api : EpochAPI)
    (ev : ∀ᶠ a in 𝓝 x, P.Access H a) : P.Preserving x := by
  have h := ev.self_of_nhds
  have A := H.slice h.safe P.dir
  have B := ((api.atDim A.hd).slice h.at_cut).slice
  have t : ContinuousAt (fun z => (x.1, z)) x.2 := continuousAt_const.prodMk continuousAt_id
  have cf := h.epoch_nc.continuousAt
  have ce := h.fee_nc.continuousAt
  refine A.preserves (cf.comp t) B (ce.comp t) ?_
  exact (t.eventually ev).mono fun z hz => hz.hop

/-- Passing to a later station (in either direction) with yaw fee δ
subtracts δ from end longitude in the new epoch frame. -/
lemma escape_after {p : Param} {z : Port d} {dir : Side} {y : RPt d} {δ : Pair}
    (wave : H.IsWave) (hp : p.Valid) (safe : H.safe d p.mass (-1 / 2) (p.1, z))
    (hop : Hop p.mass (-1 / 2) (H.shore d dir p.mass (-1 / 2) (p.1, z)) y δ) :
    Escape H.split p.mass (-1 / 2) y dir
      (orbitOfPort H.split p.mass z).1
      ((orbitOfPort H.split p.mass z).rays H.split p (-δ.2)) := by
  have hd := (H.slice safe dir).hd
  apply Escape.of_map _ (isRot_azimuth hd δ.2).norm_map
  rw [OrbitLabel.rays, unscale_orbitOfPort _ hp.2 (wave.action_pos safe) (wave.speed_pos safe),
    mapRays_reduced hd, add_neg_cancel]
  exact (wave.escape safe dir).pass hop.pass

structure Base (H : Harbor) (x : Point d) : Prop where
  valid : x.1.Valid
  safe : H.safe d x.1.mass (-1 / 2) (x.1.1, x.2)
  nonrect : Center.pp d x.2.1 ≠ 0

def pack (x : Point d) : Vars (Port d) := (x.1.mass, -1 / 2, x.1.1, x.2)

lemma nc_pack (x : Point d) : NCAt pack x :=
  (NCAt.id.fst.andThen x.1.ncAt_mass).pair
    (NCAt.pair (by nc) (NCAt.id.fst.fst.pair NCAt.id.snd))

variable {x : Point d} {dir : Side}

lemma Base.hd (b : Base H x) : d = 2 ∨ d = 3 := (H.slice b.safe .future).hd

lemma Base.eventually (b : Base H x) : ∀ᶠ a in 𝓝 x, Base H a := by
  filter_upwards [continuousAt_fst.eventually (Param.isOpen_valid.eventually_mem b.valid),
    (nc_pack x).continuousAt.eventually ((H.isOpen_safe d).eventually_mem b.safe),
    ((Center.pp d).continuous.comp (continuous_snd.fst)).continuousAt.eventually_ne b.nonrect]
    with a p s n using ⟨p, s, n⟩

namespace Late

open EpochCut

variable (L : H.LateCuts d dir) (n : ℕ)

def pt (x : Point d) := L.pt n (pack x)

def elapsed (x : Point d) := L.elapsed n (pack x)

/-- A late apocenter, far enough and readable. -/
structure Clear (K R : ℝ) (x : Point d) : Prop extends Base H x where
  pos : 0 < elapsed L n x
  read : Readable 0 (pt L n x)
  far : EndRange H.split x.1.mass dir K R (pt L n x)

lemma exists_clear (api : EpochAPI) (wave : H.IsWave)
    (b : Base H x) (rule : ℝ → ℝ) :
    ∃ K : ℝ, 1 < K ∧ ∃ n, Clear L n K (rule K) x := by
  have esc := wave.escape b.safe dir
  have ha := Harbor.area_pos b.safe b.valid.1
  have hr := (api.atDim b.hd).eventually_readable esc ha
  obtain ⟨K, hK, hf⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    (esc.eventually_endRange (wave.speed_pos b.safe :)
      (momentum_pos b.hd b.nonrect _ _))).exists
  obtain ⟨n, hp, hn⟩ := ((L.tends b.safe).eventually
    ((eventually_gt_atTop (0 : ℝ)).and (eventually_apoFilter.mp
      (hr.and (hf (rule K)))))).exists
  obtain ⟨r, f⟩ := hn _ (L.apo b.safe n) (L.pass b.safe n)
  exact ⟨K, hK, n, b, hp, r, f⟩

def plot (c : EpochCut) : Plot d where
  cut := c
  dir := dir
  epoch x := coord (pt L n x)
  fee x := (dir.time (elapsed L n x), readLon 0 (pt L n x))
  dist x := ‖(pt L n x).1.1‖

variable {L n} {K R : ℝ}

namespace Clear

variable (h : Clear L n K R x)
include h

lemma nc_pt : NCAt (pt L n) x := (nc_pack x).andThen (L.regular h.safe n).1
lemma nc_elapsed : NCAt (elapsed L n) x := (nc_pack x).andThen (L.regular h.safe n).2.1

variable (api : EpochAPI)
include api

lemma eventually : ∀ᶠ a in 𝓝 x, Clear L n K R a := by
  have t := h.nc_pt.continuousAt
  have m := (nc_pack x).fst.continuousAt
  filter_upwards [h.toBase.eventually, h.nc_elapsed.continuousAt.eventually (lt_mem_nhds h.pos),
    (continuousAt_const.prodMk t).eventually ((api.atDim h.hd).read_open.eventually_mem h.read),
    (m.prodMk t).eventually (h.far.eventually h.valid.2)]
    with a b p r f using ⟨b, p, r, f⟩

lemma nc_read :
    NCAt (fun x => (readLon 0 (pt L n x), coord (pt L n x))) x := by
  have r := (NCAt.zero.pair h.nc_pt).andThen ((api.atDim h.hd).read_nc h.read)
  exact r.fst.pair (r.snd.andThen (ncAt_pcWrite h.hd _))

lemma facts : ReadFacts H.split x.1.mass (-1 / 2) x.1.1 0 (pt L n x) :=
  (api.atDim h.hd).read_facts_pass h.valid h.read (L.apo h.safe n) (L.pass h.safe n)
    (H.slice h.safe dir).regJ_eq

lemma cut : ∃ c : EpochCut, c.split = H.split ∧ ∀ᶠ a in 𝓝 x, c.Covers a.1 (pt L n a) := by
  obtain ⟨c, hs, hc⟩ := (h.facts api).exists_covers h.hd
  refine ⟨c, hs, ?_⟩
  have t := continuousAt_fst.prodMk (h.nc_read api).snd.continuousAt
  filter_upwards [t.eventually (((api.atDim h.hd).open_at c).eventually_mem hc.valid),
      h.nc_pt.fst.snd.continuousAt.norm.eventually (isOpen_Ioo.eventually_mem hc.bracket)]
    with a v r using ⟨v, r⟩

omit h api in
private lemma nc_time (dir : Side) (t : ℝ) : NCAt dir.time t := by
  cases dir
  · exact NCAt.id
  · exact NCAt.id.neg

omit h api in
private lemma pos_time (dir : Side) {t : ℝ} (ht : 0 < t) : 0 < dir.time (dir.time t) := by
  cases dir
  · exact ht
  · simpa only [Side.time_past, neg_neg] using ht

omit h api in
private lemma ne_time (dir : Side) {t : ℝ} (ht : 0 < dir.time t) : t ≠ 0 := by
  cases dir
  · exact ht.ne'
  · exact (neg_pos.mp ht).ne

lemma access (wave : H.IsWave) {c : EpochCut} (hs : c.split = H.split)
    (hc : c.Covers x.1 (pt L n x)) :
    (plot L n c).Access H x ∧
      EndRange c.split x.1.mass dir K R (c.pt (-1 / 2, (plot L n c).stamp x)) := by
  have rot := (isRot_azimuth h.hd (-readLon 0 (pt L n x))).norm_map
  have er : c.pt (-1 / 2, (plot L n c).stamp x) = _ := (h.facts api).pt h.hd hs hc
  have hop := (h.facts api).hop h.hd hs hc (L.pass h.safe n)
  have t := h.nc_elapsed.andThen (nc_time dir _)
  have nr := h.nc_read api
  have e : (plot L n c).cut.split = H.split := hs
  have tag : ((plot L n c).tag x).2.1 = orbitOfPort H.split x.1.mass x.2 :=
    congrArg (fun s => orbitOfPort s x.1.mass x.2) hs
  refine ⟨⟨h.safe, hc.valid, wave.action_pos h.safe, ?_, nr.snd, (t.pair nr.fst :),
    (h.nc_pt.fst.fst.norm (norm_pos_iff.mp h.far.positive) :),
    hop, (pos_time dir h.pos :), ?_, ?_, ?_⟩, ?_⟩
  · rw [tag, e]
    exact wave.fit_orbitOfPort h.valid h.safe h.nonrect
  · rw [tag, e]
    exact (escape_after wave h.valid h.safe hop :)
  · change ‖(pt L n x).1.1‖ = ‖(c.pt (-1 / 2, (plot L n c).stamp x)).1.1‖
    rw [er]
    exact (rot (pt L n x).1.1).symm
  · exact (ne_time dir (L.transverse h.safe n) :)
  · rw [er, hs]
    exact h.far.map rot

lemma good_plot (wave : H.IsWave) :
    ∃ c : EpochCut, c.split = H.split ∧
      ∀ᶠ a in 𝓝 x, (plot L n c).Good H K R a := by
  obtain ⟨c, hs, hc⟩ := h.cut api
  have acc := ((h.eventually api).and hc).mono fun _ ha => ha.1.access api wave hs ha.2
  refine ⟨c, hs, ?_⟩
  filter_upwards [acc, acc.eventually_nhds] with a ha ev
  exact ⟨ha.1, Plot.preserving api (ev.mono fun _ hp => hp.1), ha.2⟩

end Clear
end Late
end Apo

open Apo

public theorem hyper_of_epoch (api : EpochAPI) : HyperAPI where
  access := by
    intro H wave d p hp z safe nonrect dir rule
    have b : Base H (p, z) := ⟨hp, safe, nonrect⟩
    obtain ⟨L⟩ := wave.late d b.hd dir
    obtain ⟨K, hK, n, hn⟩ := Late.exists_clear L api wave b rule
    obtain ⟨c, hs, hev⟩ := hn.good_plot api wave
    obtain ⟨C, sp, side, far, reach⟩ := Plot.chart hev hs hK
    exact ⟨C, sp, side, far, _, _, reach⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two
