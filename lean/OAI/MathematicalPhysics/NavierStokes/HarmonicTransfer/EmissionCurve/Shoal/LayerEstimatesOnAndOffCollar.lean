module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CollarGeometryAndJetTools
public import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GapPlatform
import OAI.Analysis.AsymptoticField.Derivative


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.EmissionCurve.Shoal
open Analysis.AsymptoticField Set Filter LayerPotential FiberEquations
open FiberEquations.Column (reach reach_pos reach_lt_one)
open Gap (label coord)
open scoped Matrix Topology FastCol

/-! ## Real families: sources, outputs, budgets -/

section

variable [Scale]

/-- Time and source coordinates. -/
abbrev Node := (𝓡 × 𝓡) × 𝓡

def band (T : Set 𝓡) : Set Node := (T ×ˢ univ) ×ˢ univ

def here (t : 𝓡) (z : Coord) : Node := ((t, z.1), z.2)

def snap (f : Node → 𝓡) (t : 𝓡) (z : Coord) := f (here t z)

variable [EmissionCurve]

structure Ready (T : Set 𝓡) (f : Node → 𝓡) : Prop where
  reg : RegularOn f (band T)
  per {t} : t ∈ T → Per periods (snap f t)

/-- A time-parametrized jump problem. -/
structure Flot (T : Set 𝓡) where
  isOpen : IsOpen T
  j : Node → 𝓡
  d : Node → 𝓡
  potential : Ready T j
  flux : Ready T d

variable {T : Set 𝓡}

namespace Flot
variable (s : Flot T)

/-- Potential and velocity off the surface. -/
def wet (q : 𝓡 × AsymptoticVector3) : Water 𝓡 :=
  off (snap s.j q.1) (snap s.d q.1) q.2

def dock (q : 𝓡 × AsymptoticVector3) := s.wet (q.1, chart q.2)

/-- One-sided continuation through the collar. -/
def lee (i : Side) (q : 𝓡 × AsymptoticVector3) : Water 𝓡 :=
  bank i (snap s.j q.1) (snap s.d q.1) q.2

end Flot

/-- Invoice for input costs at one time. -/
structure Invoice [Params] (s : Flot T) (t : 𝓡) (U : Set 𝓡) (X A M : ℝ) where
  mem : t ∈ T
  widths : Range U X A
  l : Node → 𝓡
  F : Node → 𝓡
  g : Node → 𝓡
  ready_l : Ready T l
  ready_F : Ready T F
  ready_g : Ready T g
  flux : EqOn s.d (fun n => l n + dirDerivWithin univ ex F n + dirDerivWithin univ ea g n) (band T)
  jet_j (z) : JetBound (box U X A) s.j (here t z) M
  jet_l (z) : JetBound (box U X A) l (here t z) M
  jet_F (z) : JetBound (box U X A) F (here t z) (‖r z.1‖ * M)
  jet_g (z) : JetBound (box U X A) g (here t z) M

omit [EmissionCurve] in
lemma here_mem {t} (ht : t ∈ T) (z) : here t z ∈ band T := ⟨⟨ht, trivial⟩, trivial⟩

omit [EmissionCurve] in
lemma band_open (h : IsOpen T) : IsOpen (band T) :=
  (h.prod isOpen_univ).prod isOpen_univ

namespace Ready
variable {f} (h : Ready T f) {t} (ht : t ∈ T)
include h ht

lemma regular_snap : Regular (snap f t) :=
  h.reg.comp (((RegularOn.const t).prod RegularOn.id.fst).prod RegularOn.id.snd)
    (fun z _ => here_mem ht z)

lemma regAt (ho : IsOpen T) (z) : RegularAt f (here t z) :=
  h.reg.regAt ((band_open ho).mem_nhds (here_mem ht z))

lemma dirDerivWithin_snap (ho : IsOpen T) (z v : Coord) :
    dirDerivWithin univ v (snap f t) z = dirDerivWithin univ (here 0 v) f (here t z) :=
  ((((HasRegularDerivAlongAt.const t).prod HasRegularDerivAlongAt.id.fst).prod
    HasRegularDerivAlongAt.id.snd).after f (h.regAt ht ho z)).eqn

omit ht in
lemma reg_family :
    RegularOn (fun p => snap f p.1.1 p.2) ((T ×ˢ domain) ×ˢ univ) :=
  h.reg.comp ((RegularOn.id.fst.fst.prod RegularOn.id.snd.fst).prod RegularOn.id.snd.snd)
    (fun p hp => here_mem hp.1.1 p.2)

end Ready

variable [Params] [Props]

namespace Flot
variable (s : Flot T)

lemma good {t} (ht : t ∈ T) : Good periods boundary (snap s.j t) (snap s.d t) :=
  ⟨periods_pos, regular_boundary, s.potential.regular_snap ht, s.flux.regular_snap ht, per_boundary,
    s.potential.per ht, s.flux.per ht⟩

lemma reg_wet : RegularOn s.wet (T ×ˢ domain) := by
  have hx : RegularOn (fun p => boundary p.2) ((T ×ˢ domain) ×ˢ univ) :=
    regular_boundary.after RegularOn.id.snd
  exact reg_param hx s.potential.reg_family s.flux.reg_family RegularOn.id.snd
    (fun _ h => h.2) (s.isOpen.prod domain_open) periods

lemma wet_harm {t p} (ht : t ∈ T) (hp : p ∈ domain) :
    HarmonicAt (fun p => p) (fun x => (s.wet (t, x)).1) (fun x => (s.wet (t, x)).2) p :=
  (s.good ht).harmonic hp

lemma still_dock {q : 𝓡 × AsymptoticVector3} (ht : q.1 ∈ T) (hp : chart q.2 ∈ domain) :
    Still (fun x => (s.dock x).1) (fun x => (s.dock x).2) q :=
  (s.wet_harm ht hp).comp .id
    ((s.good ht).reg_potential.regAt (domain_open.mem_nhds hp))
    ((s.good ht).reg_velocity.regAt (domain_open.mem_nhds hp)) (Track.reg.regAt univ_mem)

end Flot

def foot (n : Node) : Coord := (n.1.2, n.2)

def bow (n : Node) := dirDerivWithin univ Xdir boundary (foot n)
def arc (n : Node) := dirDerivWithin univ Adir boundary (foot n)

variable {s : Flot T} {t : 𝓡}
variable {U : Set 𝓡} {X A M : ℝ}

/-- Current from the potential jump. -/
def Flot.back (s : Flot T) (n : Node) :=
  current boundary (snap s.j n.1.1) (foot n)

namespace Invoice
omit [Props]
variable (i : Invoice s t U X A M)

/-- Density after integration by parts on the flux jump's divergence part. -/
def cargo (τ : 𝓡) (z : Coord) :=
  snap s.j τ z • normal boundary z +
  snap i.F τ z • dirDerivWithin univ Xdir boundary z +
  snap i.g τ z • dirDerivWithin univ Adir boundary z

def bundle (n : Node) := i.cargo n.1.1 (foot n)

structure Quiet (n : Node) : Prop where
  j : ∀ᶠ y in 𝓝 n, s.j y = 0
  l : ∀ᶠ y in 𝓝 n, i.l y = 0
  F : ∀ᶠ y in 𝓝 n, i.F y = 0
  g : ∀ᶠ y in 𝓝 n, i.g y = 0

lemma Quiet.bundle {i : Invoice s t U X A M} {n} (h : i.Quiet n) :
    ∀ᶠ y in 𝓝 n, i.bundle y = 0 := by
  filter_upwards [h.j, h.F, h.g] with y hj hf hg
  simp [Invoice.bundle, Invoice.cargo, snap, here, foot, hj, hf, hg]

include i
lemma nonneg : 0 ≤ M := (i.jet_j 0).nonneg
end Invoice

namespace Range
omit [EmissionCurve] [Props]
variable (hw : Range U X A)
include hw

lemma zero_box : 0 ∈ box U X A :=
  ⟨⟨hw.zero, rad_zero hw.xpos.le⟩, rad_zero hw.apos.le⟩

lemma cost_x {f : Node → 𝓡} {n} (h : JetBound (box U X A) f n M) :
    JetBound (box U X A) (dirDerivWithin univ ex f) n (M / X) :=
  h.dirDerivWithin_of_width _ hw.xpos fun c hc => by simp [box, rad, ex, hw.zero, hc, hw.apos.le]

lemma cost_a {f : Node → 𝓡} {n} (h : JetBound (box U X A) f n M) :
    JetBound (box U X A) (dirDerivWithin univ ea f) n (M / A) :=
  h.dirDerivWithin_of_width _ hw.apos fun c hc => by simp [box, rad, ea, hw.zero, hc, hw.xpos.le]

end Range

lemma Range.tangents (hw : Range U X A) (n : Node) :
    JetBound (box U X A) bow n 1 ∧ JetBound (box U X A) arc n ‖r n.1.2‖ := by
  have p : Pose (box U X A) (fun y => coord (foot y) 0) n :=
    Shoal.pose (aff hw.zero_box fun _ hv =>
        ⟨_, fun _ => HasRegularDerivAlongAt.id.fst.snd, le_trans hv.1.2 hw.xlarge⟩)
      (aff hw.zero_box fun _ hv =>
        ⟨_, fun _ => HasRegularDerivAlongAt.id.snd, le_trans hv.2 hw.alarge⟩)
  unfold bow arc
  simp_rw [boundary_x, boundary_a]
  exact ⟨p.X, p.A⟩

namespace Invoice
variable (i : Invoice s t U X A M)
include i

lemma jet_bundle (z : Coord) :
    JetBound (box U X A) i.bundle (here t z) (‖r z.1‖ * M) := by
  obtain ⟨hx, ha⟩ := i.widths.tangents (here t z)
  exact ((((i.jet_j z).smul (ha.cross hx)).add ((i.jet_F z).smul hx)).add
    ((i.jet_g z).smul ha)).mono (by dsimp [here]; trop [i.nonneg])

lemma jet_back (z : Coord) :
    JetBound (box U X A) s.back (here t z) (max (‖r z.1‖ / X) A⁻¹ * M) := by
  obtain ⟨hx, ha⟩ := i.widths.tangents (here t z)
  refine ((((i.widths.cost_x (i.jet_j z)).smul ha).sub
    ((i.widths.cost_a (i.jet_j z)).smul hx)).mono
    (by dsimp [here]; trop [i.nonneg, i.widths.xpos, i.widths.apos])).congr ?_
  filter_upwards [(band_open s.isOpen).mem_nhds (here_mem i.mem z)] with n hn
  rw [Flot.back, current, s.potential.dirDerivWithin_snap hn.1.1 s.isOpen,
    s.potential.dirDerivWithin_snap hn.1.1 s.isOpen]
  rfl

omit [Props] in
lemma jet_d (z : Coord) :
    JetBound (box U X A) s.d (here t z) (max (‖r z.1‖ / X) A⁻¹ * M) :=
  ((((i.jet_l z).add (i.widths.cost_x (i.jet_F z))).add
    (i.widths.cost_a (i.jet_g z))).mono
      (by trop [i.nonneg, i.widths.xpos, i.widths.apos, i.widths.alarge])).congr
    (eventually_of_mem ((band_open s.isOpen).mem_nhds (here_mem i.mem z)) (fun _ h => i.flux h))

end Invoice

end

/-! ## Integrals and the source-divergence trick -/

section

variable [Scale]

variable {T : Set 𝓡} [EmissionCurve] [Params] {s : Flot T} {t : 𝓡}
variable {U : Set 𝓡} {X A M : ℝ}
variable (i : Invoice s t U X A M)

def delta (q : 𝓡 × AsymptoticVector3) (z : Coord) := q.2 - boundary z

section
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

structure Density (T : Set 𝓡) (y : 𝓡 × AsymptoticVector3 → Y)
    (f : 𝓡 × AsymptoticVector3 → Coord → Y) : Prop where
  reg : RegularOn (fun p => f p.1 p.2) ((T ×ˢ domain) ×ˢ univ)
  per {q} : q ∈ T ×ˢ domain → Per periods (f q)
  eqn {q} : q ∈ T ×ˢ domain → y q = mass⁻¹ • tor periods (f q)

variable {y : 𝓡 × AsymptoticVector3 → Y}
  {f : 𝓡 × AsymptoticVector3 → Coord → Y} [Props] [ModelVectorSpace Y Y₀]
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
variable [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]

/-- Estimate with moving target `q` and center `z`, using jet bounds with center weight. -/
lemma Density.jet (h : Density T y f) (ho : IsOpen T)
    {e : E} {D : Set E} {q : E → 𝓡 × AsymptoticVector3} {z : E → Coord}
    (hq : RegularAt q e) (hz : RegularAt z e) (he : q e ∈ T ×ˢ domain)
    (hc : ∀ w ∈ cell periods, ∃ B,
      JetBound D (fun u => f (q u) (z u + w)) e B ∧ ‖w.1‖ * ‖w.2‖ * B ≤ M) :
    JetBound D (fun u => y (q u)) e M := by
  obtain ⟨S, hs, se, hr⟩ := hq.prod hz
  obtain ⟨V, hV, hv, ve⟩ := mem_nhds_iff.mp
    (inter_mem (hs.mem_nhds se)
      (hq.diff.continuousAt.preimage_mem_nhds ((ho.prod domain_open).mem_nhds he)))
  have hk : RegularOn (fun a : E × Coord => f (q a.1) (z a.1 + a.2)) (V ×ˢ univ) := by
    have hh := hr.comp (S := V ×ˢ (@univ Coord)) RegularOn.id.fst (fun _ ha => (hV ha.1).1)
    exact h.reg.comp (hh.fst.prod (hh.snd.add RegularOn.id.snd)) (fun _ ha => ⟨(hV ha.1).2, trivial⟩)
  have hj : JetBound D (fun u => tor periods (fun w => f (q u) (z u + w))) e M :=
    box_jet (F := fun u w => f (q u) (z u + w)) hk hv ve hc
  refine (((JetBound.const mass⁻¹).smul hj).mono (by simp [norm_mass])).congr ?_
  filter_upwards [hv.mem_nhds ve] with u hu
  have hi : Regular (f (q u)) :=
    h.reg.comp ((RegularOn.const _).prod .id) (fun _ _ => ⟨(hV hu).2, trivial⟩)
  rw [h.eqn (hV hu).2, tor_shift hi.ni (h.per (hV hu).2)]

end

def Invoice.gust (q : 𝓡 × AsymptoticVector3) (z : Coord) :=
  snap i.l q.1 z * LayerPotential.P (delta q z) + colForce (delta q z) ⬝ᵥ i.cargo q.1 z

variable [Props]

lemma Flot.wind_density (s : Flot T) : Density T (fun q => (s.wet q).2)
    (fun q => vf boundary (snap s.j q.1) (snap s.d q.1) q.2) where
  reg := (integrands (X := fun _ => boundary) (j := fun t => snap s.j t.1)
    (d := fun t => snap s.d t.1) (p := Prod.snd)
    (regular_boundary.after RegularOn.id.snd) s.potential.reg_family s.flux.reg_family
    RegularOn.id.snd (fun _ h => h.2)).2
  per hq := (s.good hq.1).per_vf
  eqn _ := rfl

namespace Invoice

private lemma reg_gust :
    RegularOn (fun p => i.gust p.1 p.2) ((T ×ˢ domain) ×ˢ univ) := by
  have h : RegularOn (fun p => delta p.1 p.2) ((T ×ˢ domain) ×ˢ univ) :=
    RegularOn.id.fst.snd.sub (regular_boundary.after RegularOn.id.snd)
  have hn (p) (hp : p ∈ (T ×ˢ domain) ×ˢ univ) : delta p.1 p.2 ≠ 0 := sep hp.1.2 _
  have hc : RegularOn (fun p => i.cargo p.1.1 p.2) ((T ×ˢ domain) ×ˢ univ) :=
    ((s.potential.reg_family.smul ((regular_normal regular_boundary).after RegularOn.id.snd)).add
      (i.ready_F.reg_family.smul
        ((regular_boundary.cd uniqueDiffOn_univ _).after RegularOn.id.snd))).add
      (i.ready_g.reg_family.smul ((regular_boundary.cd uniqueDiffOn_univ _).after RegularOn.id.snd))
  exact (i.ready_l.reg_family.mul (reg_P h hn)).add ((reg_colForce h hn).dot hc)

variable {q : 𝓡 × AsymptoticVector3} (hq : q ∈ T ×ˢ domain)
include hq

private lemma per_gust : Per periods (i.gust q) := by
  intro w hw z
  simp only [gust, delta, cargo]
  rw [per_boundary w hw, per_normal per_boundary w hw,
    per_boundary.cd Xdir w hw, per_boundary.cd Adir w hw,
    i.ready_l.per hq.1 w hw, s.potential.per hq.1 w hw,
    i.ready_F.per hq.1 w hw, i.ready_g.per hq.1 w hw]

private lemma sub_int {f} (hf : Ready T f) (v : Coord) :
    IntEq periods (fun z => dirDerivWithin univ v (snap f q.1) z * LayerPotential.P (delta q z) -
      snap f q.1 z * (colForce (delta q z) ⬝ᵥ dirDerivWithin univ v boundary z)) 0 := by
  have hk := IntEq.of_dirDerivWithin ((hf.regular_snap hq.1).mul
    (reg_P ((RegularOn.const q.2).sub regular_boundary) (fun _ _ => sep hq.2 _)))
    (L := periods) (by
      intro w hw z; dsimp only
      rw [hf.per hq.1 w hw, per_boundary w hw]) v
  convert hk using 1
  funext z
  have hr := (hf.regular_snap hq.1).regAt (x := z) univ_mem
  rw [((hr.cdat v).mul (cd_P
    ((HasRegularDerivAlongAt.const q.2).sub ((regular_boundary.regAt univ_mem).cdat v))
      (sep hq.2 _))).eqn]
  simp [delta, sub_eq_add_neg]

omit hq in
lemma gust_density : Density T (fun q => (s.wet q).1) i.gust where
  reg := i.reg_gust
  per := i.per_gust
  eqn {q} hq := by
    have hf := sub_int hq i.ready_F Xdir
    have hg := sub_int hq i.ready_g Adir
    have he := IntEq.self periods ((s.good hq.1).pf_regular hq.2).ni
    have hr : Regular (i.gust q) :=
      i.reg_gust.comp ((RegularOn.const q).prod .id) (fun _ _ => ⟨hq, trivial⟩)
    have ht := ((IntEq.self periods hr.ni).add hf).add hg
    rw [add_zero, add_zero] at ht
    refine congrArg (mass⁻¹ • ·) (he.compare ht fun z => ?_)
    have e : snap s.d q.1 z = snap i.l q.1 z + dirDerivWithin univ Xdir (snap i.F q.1) z +
        dirDerivWithin univ Adir (snap i.g q.1) z := by
      rw [i.ready_F.dirDerivWithin_snap hq.1 s.isOpen, i.ready_g.dirDerivWithin_snap hq.1 s.isOpen]
      exact i.flux (here_mem hq.1 z)
    rw [gust, pf, e]
    simp only [delta, cargo, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring

end Invoice

end

/-! ## General moving-center estimates -/

section

variable [Scale]

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
variable [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {T : Set 𝓡} [EmissionCurve] [Params] {s : Flot T} {t : 𝓡}
variable {U : Set 𝓡} {X A M : ℝ}
variable (i : Invoice s t U X A M)

/-- Moving target and center as functions of a test parameter.
All jet estimates are centered at a single parameter value. -/
structure Probe (t : 𝓡) (U : Set 𝓡) (X A : ℝ)
    (D : Set E) (e : E) (q : E → 𝓡 × AsymptoticVector3) (z : E → Coord) : Prop where
  zero : 0 ∈ D
  target : RegularAt q e
  center : RegularAt z e
  time : (q e).1 = t
  vac : (q e).2 ∈ domain
  maps (w) : PositiveOrderJetBound D (fun u => here (q u).1 (z u + w)) e (box U X A)
  near : ∀ w, ‖(q e).2 - boundary (z e)‖ ≤ ‖(q e).2 - boundary w‖

variable {D : Set E} {e : E} {q : E → 𝓡 × AsymptoticVector3} {z : E → Coord}

namespace Probe

/-- Successful estimate for target minus source. -/
def pays (D : Set E) (e : E) (q : E → 𝓡 × AsymptoticVector3) (z : E → Coord) (w : Coord) :=
  JetBound D (fun u => delta (q u) (z u + w)) e ‖delta (q e) (z e + w)‖

/-- Pays and has distance at least `Y` (or the data vanish). -/
def fares (D : Set E) (e : E) (q : E → 𝓡 × AsymptoticVector3) (z : E → Coord) (Y : ℝ) :=
  ∀ w ∈ cell periods,
    (pays D e q z w ∧ Y ≤ ‖delta (q e) (z e + w)‖) ∨ i.Quiet (here t (z e + w))

variable (p : Probe t U X A D e q z)

omit [Params] in
lemma slip {F : Type} {F₀ : ℕ → Type} [Model F F₀]
    [NormedAddCommGroup F] [NormedSpace 𝓡 F] [ModelVectorSpace F F₀]
    (p : Probe t U X A D e q z) (w : Coord) {f : Node → F} {B}
    (h : JetBound (box U X A) f (here t (z e + w)) B) :
    JetBound D (fun u => f (here (q u).1 (z u + w))) e B :=
  JetBound.comp (by rwa [p.time]) (p.maps w)

variable [Props]
include p

omit [Params] [Props] in
lemma ne (w) : delta (q e) w ≠ 0 := sep p.vac _

lemma weights {w} (hw : w ∈ cell periods) :
    ‖w.1‖ ≤ ‖delta (q e) (z e + w)‖ ∧
    ‖w.2‖ * ‖r (z e).1‖ ≤ ‖delta (q e) (z e + w)‖ ∧
    ‖w.2‖ * ‖r (z e + w).1‖ ≤ ‖delta (q e) (z e + w)‖ := by
  have h := near_clear p.near hw
  simp only [delta, Prod.fst_add]
  exact ⟨by trop [h], by trop [h],
    by trop [h, (cell_small hw).2, radius_shift hw (z e).1]⟩

variable [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]

lemma potential {Y} (hy : 0 ≤ Y) (h : fares i D e q z Y) :
    JetBound D (fun u => (s.wet (q u)).1) e (M * span / max Y span) := by
  refine i.gust_density.jet s.isOpen p.target p.center ⟨p.time.symm ▸ i.mem, p.vac⟩ fun w hw => ?_
  rcases h w hw with ⟨hd, hY⟩ | hq
  · have hn := p.ne (z e + w)
    refine ⟨_, ((p.slip w (i.jet_l _)).mul (jet_P hd hn le_rfl)).add
      ((jetNorm_colForce hd hn le_rfl).dot (p.slip w (i.jet_bundle _))), ?_⟩
    obtain ⟨h1, -, h2⟩ := p.weights hw
    obtain ⟨h3, h4⟩ := cell_small hw
    trop [hn, h1, h2, h3, h4, i.nonneg, hY, hy, one_le_span]
  · have hc := (p.maps w).reg.diff.continuousAt.tendsto
    rw [p.time] at hc
    refine ⟨_, (JetBound.const 0).congr ?_, by trop [hy, i.nonneg]⟩
    filter_upwards [hc.eventually hq.l, hc.eventually hq.bundle] with u hu hv
    change i.cargo (q u).1 (z u + w) = 0 at hv
    simp [Invoice.gust, snap, hu, hv]

include i in
lemma velocity (h : ∀ w ∈ cell periods, pays D e q z w) :
    JetBound D (fun u => (s.wet (q u)).2) e (M / scale X A (z e).1) := by
  refine s.wind_density.jet s.isOpen p.target p.center ⟨p.time.symm ▸ i.mem, p.vac⟩ fun w hw => ?_
  have hn := p.ne (z e + w)
  have hk := jetNorm_colForce (h w hw) hn le_rfl
  refine ⟨_, ((p.slip w (i.jet_d _)).smul hk).add
    (hk.cross (p.slip w (i.jet_back _))), ?_⟩
  obtain ⟨h1, h2, h3⟩ := p.weights hw
  unfold scale
  trop [hn, h1, h2, h3, i.nonneg, i.widths.xpos, i.widths.apos, one_le_r (z e).1]

include i in
lemma both (h : ∀ w ∈ cell periods, pays D e q z w) :
    JetBound D (fun u => (s.wet (q u)).1) e M ∧
    JetBound D (fun u => (s.wet (q u)).2) e (M / scale X A (z e).1) :=
  ⟨(p.potential i (Y := 0) le_rfl (fun w hw => Or.inl ⟨h w hw, norm_nonneg _⟩)).mono
    (by trop [i.nonneg]), p.velocity i h⟩

/-- Pad the parameter by a spatial translation when all active distances are at
least Y. Then the potential estimate supplies a velocity estimate. -/
private def padded (q : E → 𝓡 × AsymptoticVector3) (u : E × AsymptoticVector3) :=
  ((q u.1).1, (q u.1).2 + u.2)

variable {Y : ℝ}

omit [Params] [Props] [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E] in
private lemma pad (hy : 0 < Y) :
    Probe t U X A (D ×ˢ rad Y) (e, 0) (padded q) (fun u => z u.1) where
  zero := ⟨p.zero, rad_zero hy.le⟩
  target :=
    let h := p.target.comp (show RegularAt Prod.fst
      ((e, 0) : E × AsymptoticVector3) from RegularAt.id.fst)
    h.fst.prod (h.snd.add RegularAt.id.snd)
  center := p.center.comp RegularAt.id.fst
  time := p.time
  vac := by simpa [padded] using p.vac
  near := by simpa [padded] using p.near
  maps w := PositiveOrderJetBound.comp_fst
    (p := (e, (0 : AsymptoticVector3))) (p.maps w) (fun _ h => h.1)

omit p [Props] [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E] in
private lemma fares_pad (hy : 0 < Y) (h : fares i D e q z Y) :
    fares i (D ×ˢ rad Y) (e, 0) (padded q) (fun u => z u.1) Y := by
  have hv : JetBound (D ×ˢ rad Y) Prod.snd (e, (0 : AsymptoticVector3)) Y :=
    PositiveOrderJetBound.cjet (positiveOrderJetBound_snd (rad_zero hy.le)
      (fun _ h => h.2)) (by simpa using hy.le)
  intro w hw
  rcases h w hw with ⟨hd, hY⟩ | h
  · left
    simp only [pays, padded, add_zero, Prod.mk.eta]
    refine ⟨?_, hY⟩
    have ht := JetBound.comp_fst (p := (e, (0 : AsymptoticVector3)))
      (R := D ×ˢ rad Y) hd (fun _ h => h.1)
    refine ((ht.add hv).mono (max_le le_rfl hY)).congr ?_
    filter_upwards with u
    exact add_sub_right_comm ..
  · exact Or.inr h

lemma sharper (hy : 0 < Y) (h : fares i D e q z Y) :
    JetBound D (fun u => (s.wet (q u)).2) e (M * span / max Y span / Y) := by
  let F := fun u => (s.wet (padded q u)).1
  have hj : JetBound (D ×ˢ rad Y) F (e, 0) (M * span / max Y span) :=
    (p.pad hy).potential i hy.le (fares_pad i hy h)
  refine JetBound.pi (by trop [hy, hj.nonneg]) fun k => ?_
  let v : AsymptoticVector3 := Pi.single k 1
  have hd := hj.dirDerivWithin_of_width (0, v) hy (fun c hc =>
    ⟨by simpa using p.zero, by simp [rad, norm_smul, hc, v, Pi.norm_single]⟩)
  refine (hd.left (fun _ h => ⟨h, rad_zero hy.le⟩)).congr ?_
  have hm : q e ∈ T ×ˢ domain := ⟨p.time.symm ▸ i.mem, p.vac⟩
  filter_upwards [p.target.diff.continuousAt.tendsto.eventually
      ((s.isOpen.prod domain_open).mem_nhds hm),
    (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually hj.reg.eventually]
    with u hu hr
  change RegularAt F (u, 0) at hr
  rw [← hr.dirDerivWithin_right v]
  let G := fun x => (s.wet ((q u).1, x)).1
  change _ = dirDerivWithin univ v (fun x => G ((q u).2 + x)) 0
  rw [dirDerivWithin_comp_add_left, add_zero]
  simpa [v, dirDerivWithin_id_univ] using ((s.wet_harm hu.1 hu.2).grad v).symm

end Probe

end

/-! ## Exterior and collar applications -/

section

variable [Scale]

variable {T : Set 𝓡} [EmissionCurve] [Params] {s : Flot T} {t : 𝓡}
variable {U : Set 𝓡} {X A M : ℝ}
variable (i : Invoice s t U X A M)
variable [Props]

structure Swell (D : Set (𝓡 × AsymptoticVector3)) (f : 𝓡 × AsymptoticVector3 → Water 𝓡)
    (q : 𝓡 × AsymptoticVector3) (M V : ℝ) : Prop where
  φ : JetBound D (fun u => (f u).1) q M
  v : JetBound D (fun u => (f u).2) q V

namespace Invoice
include i

/-- Two estimates at any exterior point, including decay. -/
lemma exterior {p Y} (hc : Clear p Y) :
    Swell (U ×ˢ rad Y) s.wet (t, p) M (M / min X A) ∧
    Swell (U ×ˢ rad Y) s.wet (t, p) (M * span / Y) (M * span / Y ^ 2) := by
  obtain ⟨z, hz⟩ := nearest p
  have h0 : (0 : 𝓡 × AsymptoticVector3) ∈ U ×ˢ rad Y := ⟨i.widths.zero, rad_zero hc.pos.le⟩
  have h : Probe t U X A (U ×ˢ rad Y) (t, p) id (fun _ => z) := by
    refine ⟨h0, .id, .const z, rfl, hc.mem, fun w => aff h0 fun _ hv => ?_, hz⟩
    exact ⟨_, fun _ => (HasRegularDerivAlongAt.id.fst.prod (.const _)).prod (.const _),
      ⟨hv.1, rad_zero i.widths.xpos.le⟩, rad_zero i.widths.apos.le⟩
  have pays (w) : Probe.pays (U ×ˢ rad Y) (t, p) id (fun _ => z) w := by
    refine PositiveOrderJetBound.cjet (aff h0 fun v hv =>
      ⟨_, fun _ => HasRegularDerivAlongAt.id.snd.sub (.const _), ?_⟩) le_rfl
    rw [sub_zero]
    exact le_trans hv.2 (hc.away _)
  obtain ⟨hj, hv⟩ := h.both i (fun w _ => pays w)
  have fares : Probe.fares i (U ×ˢ rad Y) (t, p) id (fun _ => z) Y :=
    fun w _ => Or.inl ⟨pays w, hc.away _⟩
  exact ⟨⟨hj, hv.mono (by
      unfold scale
      trop [one_le_r z.1, i.nonneg, i.widths.xpos, i.widths.apos])⟩,
    ⟨(h.potential i hc.pos.le fares).mono (by trop [i.nonneg, hc.pos]),
     (h.sharper i hc.pos fares).mono (by trop [i.nonneg, hc.pos])⟩⟩

omit i

def aim (u : 𝓡 × AsymptoticVector3) := (u.1, chart u.2)

lemma regular_aim : Regular aim :=
  RegularOn.id.fst.prod (Track.reg.after RegularOn.id.snd)

variable {y : AsymptoticVector3} (hy : ‖y 2‖ < reach) (hne : y 2 ≠ 0)
include i hy hne

private lemma tangential :
    Swell (rudder U X A 0) s.dock (t, y) M (M / scale X A (y 0)) := by
  have h0 := i.widths.zero_rudder (le_refl 0)
  have h : Probe t U X A (rudder U X A 0) (t, y) aim (fun u => label u.2) := by
    refine ⟨h0, regular_aim.regAt univ_mem,
      (RegularAt.id.snd.apply 0).prod (RegularAt.id.snd.apply 1),
      rfl, chart_domain hy hne, fun w => aff h0 fun _ hv => ?_, chart_nearest hy⟩
    refine ⟨_, fun _ => (HasRegularDerivAlongAt.id.fst.prod
      ((HasRegularDerivAlongAt.id.snd.apply 0).add (.const w.1))).prod
      ((HasRegularDerivAlongAt.id.snd.apply 1).add (.const w.2)), ?_⟩
    rw [add_zero, add_zero]
    exact ⟨⟨hv.1, hv.2.1⟩, hv.2.2.1⟩
  have p := i.widths.pose (q := (t, y)) (hy.le.trans reach_lt_one.le) le_rfl zero_le_one
  obtain ⟨hj, hv⟩ := h.both i (by
    intro w hw
    obtain ⟨wx, wa⟩ := max_le_iff.mp (near_clear (chart_nearest hy) hw)
    refine p.drift (fun u => u.2 0 + w.1) w.2 ?_ ?_ (cell_small hw).1 wx wa
    · exact PositiveOrderJetBound.cjet (aff h0 fun _ hv =>
        ⟨_, fun _ => HasRegularDerivAlongAt.id.snd.apply 2, hv.2.2.2.trans (norm_nonneg _)⟩)
          (height_clear hy _)
    · simp only [add_sub_cancel_left]
      exact .const _)
  exact ⟨hj, hv⟩

/-- In the collar, velocity at inverse scale, including full jets at height width `base`. -/
lemma dock :
    Swell (rudder U X A base) s.dock (t, y) M (M / scale X A (y 0)) := by
  have h := i.tangential hy hne
  have hn : ∀ᶠ u in 𝓝 (t, y), aim u ∈ T ×ˢ domain :=
    (regular_aim.regAt univ_mem).diff.continuousAt.tendsto.eventually
      ((s.isOpen.prod domain_open).mem_nhds ⟨i.mem, chart_domain hy hne⟩)
  obtain ⟨hj, hv⟩ := maxwell i.widths (q := (t, y)) (hy.trans reach_lt_one)
    (hn.mono (fun _ hu => s.still_dock hu.1 hu.2)) h.φ h.v
    (by trop [i.widths.base_scale (y 0), i.nonneg])
  exact ⟨hj, hv⟩

/-- Hole in support. -/
def ShoalGap (x : 𝓡) (Y : ℝ) :=
  ∀ x', ‖x' - x‖ < Y → ∀ a, i.Quiet (here t (x', a))

/-- With an inactivity gap of radius `Y`, get width `Y` and improved bound. -/
lemma dock_inactive {Y} (hY : base ≤ Y) (hs : Y ≤ span) (hg : i.ShoalGap (y 0) Y) :
    Swell (rudder U Y A base) s.dock (t, y) M (M / Y) := by
  have hw : Range U Y A := ⟨i.widths.zero, hY, hs, i.widths.asmall, i.widths.alarge⟩
  have h0 := hw.zero_rudder base_pos.le
  have h : Probe t U X A (rudder U Y A base) (t, y) aim (fun u => (y 0, u.2 1)) := by
    refine ⟨h0, regular_aim.regAt univ_mem, (RegularAt.const _).prod (RegularAt.id.snd.apply 1),
      rfl, chart_domain hy hne, fun w => aff h0 fun _ hv => ?_, chart_nearest hy⟩
    refine ⟨_, fun _ => (HasRegularDerivAlongAt.id.fst.prod (.const (y 0 + w.1))).prod
      ((HasRegularDerivAlongAt.id.snd.apply 1).add (.const w.2)), ?_⟩
    rw [add_zero]
    exact ⟨⟨hv.1, rad_zero i.widths.xpos.le⟩, hv.2.2.1⟩
  have p := hw.pose (q := (t, y)) (hy.le.trans reach_lt_one.le) base_pos.le base_lt.le
  have fares : Probe.fares i (rudder U Y A base) (t, y) aim (fun u => (y 0, u.2 1)) Y := by
    intro w hw
    rcases lt_or_ge ‖w.1‖ Y with hy' | hy'
    · exact Or.inr (hg (y 0 + w.1) (by simpa) _)
    obtain ⟨wx, wa⟩ := max_le_iff.mp (near_clear (chart_nearest hy) hw)
    refine Or.inl ⟨p.drift (fun _ => y 0 + w.1) w.2 ?_ ?_ (cell_small hw).1 wx wa, hy'.trans wx⟩
    · exact PositiveOrderJetBound.cjet (aff h0 fun _ hv =>
        ⟨_, fun _ => HasRegularDerivAlongAt.id.snd.apply 2, hv.2.2.2.trans (hY.trans (hy'.trans wx))⟩)
        (height_clear hy _)
    · refine PositiveOrderJetBound.cjet (aff h0 fun v hv =>
        ⟨_, fun _ => (HasRegularDerivAlongAt.const _).sub
          (HasRegularDerivAlongAt.id.snd.apply 0), ?_⟩) (by simp)
      simpa using hv.2.1.trans hy'
  exact ⟨(h.potential i hw.xpos.le fares).mono (by trop [hw.xpos, i.nonneg]),
    (h.sharper i hw.xpos fares).mono (by trop [hw.xpos, i.nonneg])⟩

end Invoice

end

end HarmonicTransfer.EmissionCurve.Shoal

end

end OAI.MathematicalPhysics.NavierStokes
