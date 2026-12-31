module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalLayer.Definition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Refill
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.Chain
import OAI.Analysis.AsymptoticField.Piola

/-!
# Exterior data for the return to physical space

For use at both the charging layer (slot units) and long closed
layer (terminal units). Combines the filled collar and matched
vacuum traces to get the exterior conditions of the physical
verification problem. In particular obtains the dynamic condition
from the Bernoulli formula at the faces.

Vocabulary:
* `PhysicalLayer.Trial`: layer problem in an unwrapped film slab chart plus
  incident and exterior data.
* `Fit`: slab is mapped into collar by the height graph.
* `Inlay`: `Fit` plus specifying vacuum, refill and incident.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Gap

open Analysis.AsymptoticField Set Filter PhysicalLayer
open scoped Topology Matrix

variable [Scale]

abbrev Rise := Spot → 𝓡

/-- Slab coordinates → collar coordinates. -/
def surface (h : Rise) (s : Spot) : Spot :=
  (s.1, coord (label s.2) (h s))

/-- Cut for refilling: the mid-level of the slab. -/
def inlayCut (M : Slab) (h : Rise) : Height := fun p =>
  h (p.1, coord p.2 (M.top / 2))

def faceLevel (M : Slab) : Side → 𝓡
  | .inner => 0
  | .outer => M.top

/-- Geometry for inlaying the film into a collar. Layer slab and collar use
the same first two label coordinates; height above those labels in the
collar chart is the increasing function `h` of the third slab coordinate. -/
structure Fit (M : Slab) (C : Collar) (h : Rise) : Prop where
  valid : C.Valid
  period : M.period = C.per
  base : M.base = C.base
  top_pos : 0 < M.top
  levels_open : IsOpen M.levels
  levels_interval : M.levels.OrdConnected
  cover : Icc 0 M.top ⊆ M.levels
  reg : RegularOn h M.full
  per : M.Periodic h
  mono (s) : s ∈ M.full → 0 < dirDerivWithin univ (ax 2) h s
  maps : MapsTo (surface h) M.full C.tube
  eqn : EqOn M.Y (C.chart ∘ surface h) M.full

/-- Velocity tends to zero at infinity. -/
def Decays (B : Set Panel) (v : Water) : Prop :=
  ∀ p ∈ B, Tendsto (fun x => (v (p, x)).2) (Bornology.cobounded _) (𝓝 0)

/-- Film fits within a vacuum collar and uses its exterior (after adjusting
the cut), as well as a local harmonic pair giving the incident velocity. -/
structure Inlay (T : Trial) (C : Collar) (h : Rise) (V : Vacuum)
    (vac inc : Water) : Prop extends Fit T.toSlab C h where
  good : C.Good V
  decay : Decays C.base V.1
  refill : C.Refilled V (inlayCut T.toSlab h) vac
  vac_eq : T.bVac = Prod.snd ∘ vac
  inc_reg : RegularOn T.H T.world
  inc_local : ∃ U, IsOpen U ∧ MapsTo T.place T.film U ∧ Fluid Prod.snd U inc ∧
    EqOn T.H (Prod.snd ∘ inc) U

/-- Total trace data on the slab. -/
def bank (M : Slab) (h : Rise) (V : Vacuum) (inc : Water) (i : Side) : Water :=
  fun s => V.2 i (surface h s) + inc (M.place s)

/-- Face identity with the corresponding exterior branch and incident pair;
corrects for the time derivative being taken in slab coordinates. -/
def Bernoulli (T : Trial) (h : Rise) (V : Vacuum) (inc : Water) : Prop :=
  ∀ s ∈ T.faces, ∀ i, s.2 2 = faceLevel T.toSlab i →
    let b := bank T.toSlab h V inc i;
    -T.p s = dirDerivWithin univ dt (Prod.fst ∘ b) s - (b s).2 ⬝ᵥ dirDerivWithin univ dt T.Y s +
      (b s).2 ⬝ᵥ (b s).2 / 2

/-- Exterior inheritance: either the old value survives locally
or we have a branch chart germ for the value. -/
def EitherAt (C : Collar) (V : Vacuum) (vac : Water) (s : Spot) : Prop :=
  (s ∈ C.outside C.center ∧ vac =ᶠ[𝓝 s] V.1) ∨
  ∃ i t, t ∈ C.tube ∧ s = C.move t ∧ vac ∘ C.move =ᶠ[𝓝 t] V.2 i

/-- Value and ambient-cost spatial derivative bound for the velocity. -/
def MildAt (A : ℝ) (chart : Spot → AsymptoticVector3) (w : Water) (s : Spot) : Prop :=
  ‖(w s).2‖ ≤ A ∧
    ∀ d, ‖dirDerivWithin univ d (fun y => (w (s.1, y)).2) s.2‖ ≤
      A * ‖dirDerivWithin univ d (fun y => chart (s.1, y)) s.2‖

theorem mild_phys {A w s} :
    MildAt A Prod.snd w s ↔
      ‖(w s).2‖ ≤ A ∧
      ∀ d, ‖dirDerivWithin univ d (fun y => (w (s.1, y)).2) s.2‖ ≤ A * ‖d‖ := by
  simp only [MildAt, dirDerivWithin_id_univ]

/-!
## Potential flow calculus

Joint spatial versions of the identities for harmonic pairs,
to use in restoration by Taylor translation and in returning
to the physical fields.
-/

section

def phi (w : Water) : Spot → 𝓡 := Prod.fst ∘ w
def vel (w : Water) : Spot → AsymptoticVector3 := Prod.snd ∘ w

/-- Physical harmonic-pair equations: potential gradient is velocity;
symmetric derivative; divergence-free (cyclic identity). -/
structure Still (w : Water) (s : Spot) : Prop where
  grad (a : AsymptoticVector3) : (dirDerivWithin univ (0, a) w s).1 = vel w s ⬝ᵥ a
  symm (a b : AsymptoticVector3) : (dirDerivWithin univ (0, a) w s).2 ⬝ᵥ b =
    (dirDerivWithin univ (0, b) w s).2 ⬝ᵥ a
  cyc (a b c : AsymptoticVector3) :
    (dirDerivWithin univ (0, a) w s).2 ⬝ᵥ b ⨯₃ c +
    (dirDerivWithin univ (0, b) w s).2 ⬝ᵥ c ⨯₃ a +
    (dirDerivWithin univ (0, c) w s).2 ⬝ᵥ a ⨯₃ b = 0

variable {w : Water} {s : Spot}

private theorem still_iff {p x} (h : RegularAt w (p, x)) :
    Still w (p, x) ↔ LayerPotential.HarmonicAt id (slice (phi w) p) (slice (vel w) p) x := by
  have hp (d) : dirDerivWithin univ d (slice (phi w) p) x = (dirDerivWithin univ (0, d) w (p, x)).1 :=
    (h.fst.dirDerivWithin_right d).trans (h.cdr.dirDerivWithin_fst _)
  have hv (d) : dirDerivWithin univ d (slice (vel w) p) x = (dirDerivWithin univ (0, d) w (p, x)).2 :=
    (h.snd.dirDerivWithin_right d).trans (h.cdr.dirDerivWithin_snd _)
  have hi (d : AsymptoticVector3) : dirDerivWithin univ d id x = d := dirDerivWithin_id_univ _
  constructor <;> intro ⟨g, m, c⟩
  · constructor <;> simp only [hp, hv, hi]
    exacts [g, m, c]
  · simp only [hp, hv, hi] at g m c
    exact ⟨g, m, c⟩

theorem fluid_iff {S} (ho : IsOpen S) :
    Fluid Prod.snd S w ↔ RegularOn w S ∧ ∀ s ∈ S, Still w s := by
  constructor
  · rintro ⟨h, f⟩
    exact ⟨h, fun _ hs => (still_iff ⟨_, ho, hs, h⟩).mpr (f hs)⟩
  · rintro ⟨h, f⟩
    exact ⟨h, fun hs => (still_iff ⟨_, ho, hs, h⟩).mp (f _ hs)⟩

theorem harm_div_curl {f : AsymptoticVector3 → 𝓡} {v : AsymptoticVector3 → AsymptoticVector3} {x}
    (h : LayerPotential.HarmonicAt id f v x) :
    cdiv univ v x = 0 ∧ ccurl univ v x = 0 := by
  have hd (d : AsymptoticVector3) : dirDerivWithin univ d id x = d := dirDerivWithin_id_univ _
  constructor
  · have h0 : asymptoticUnitVec 1 ⨯₃ asymptoticUnitVec 2 =
      asymptoticUnitVec 0 := cross_asymptoticUnitVec 0
    have h1 : asymptoticUnitVec 2 ⨯₃ asymptoticUnitVec 0 =
      asymptoticUnitVec 1 := cross_asymptoticUnitVec 1
    have h2 : asymptoticUnitVec 0 ⨯₃ asymptoticUnitVec 1 =
      asymptoticUnitVec 2 := cross_asymptoticUnitVec 2
    have e := h.cyclic (asymptoticUnitVec 0) (asymptoticUnitVec 1) (asymptoticUnitVec 2)
    rw [hd, hd, hd, h0, h1, h2] at e
    rw [cdiv, Fin.sum_univ_three]
    simpa only [asymptoticUnitVec, dotProduct_single, mul_one] using e
  · have g (i j : Fin 3) : dirDerivWithin univ (asymptoticUnitVec i) v x j -
      dirDerivWithin univ (asymptoticUnitVec j) v x i = 0 := by
      have e := h.symm (asymptoticUnitVec i) (asymptoticUnitVec j)
      rw [hd, hd] at e
      simpa only [sub_eq_zero, asymptoticUnitVec, dotProduct_single, mul_one] using e
    rw [ccurl, g, g, g]
    ext i
    fin_cases i <;> rfl

abbrev stepT : Spot := ((1, 0), 0)

/-- Minus vacuum pressure. -/
def bern (w : Water) (s : Spot) : 𝓡 :=
  dirDerivWithin univ stepT (phi w) s + vel w s ⬝ᵥ vel w s / 2

theorem Still.dirDerivWithin_phi (h : Still w s) (r : RegularAt w s) (a) :
    dirDerivWithin univ (0, a) (phi w) s = vel w s ⬝ᵥ a :=
  (r.cdr.dirDerivWithin_fst _).trans (h.grad a)

theorem bern_deriv (r : RegularAt w s) (hs : ∀ᶠ y in 𝓝 s, Still w y) (a) :
    HasRegularDerivAlongAt s (0, a) (bern w)
      (dirDerivWithin univ ((1, 0), vel w s) (vel w) s ⬝ᵥ a) := by
  have h := hs.self_of_nhds
  have rp : RegularAt (phi w) s := r.fst
  have rv : RegularAt (vel w) s := r.snd
  refine (((rp.cd stepT).cdat _).add (((rv.cdat _).dot (rv.cdat _)).div_const _)).of_eq ?_
  have e : dirDerivWithin univ (0, a) (phi w) =ᶠ[𝓝 s] (fun y => vel w y ⬝ᵥ a) :=
    (hs.and r.eventually).mono fun _ hy => hy.1.dirDerivWithin_phi hy.2 a
  rw [rp.dirDerivWithin_comm, dirDerivWithin_congr_near e, ((rv.cdat _).dot (.const a)).eqn]
  rw [dotProduct_zero, add_zero, dotProduct_comm (vel w s),
    add_self_div_two, show ((1, 0), vel w s) = stepT + (0, vel w s) by simp [stepT],
    dirDerivWithin_add_dir, add_dotProduct]
  have ds (d) : dirDerivWithin univ d (vel w) s =
    (dirDerivWithin univ d w s).2 := r.cdr.dirDerivWithin_snd _
  rw [ds (0, a), ds (0, vel w s), h.symm]

end

/-!
## Bounds across a refill
-/

namespace Collar
variable {C : Collar} {V : Vacuum} {l : Height} {v : Water}

theorem Valid.branch_germ (h : C.Valid) (hl : C.Cut l) {i t}
    (hv : C.Refilled V l v) (ht : t ∈ C.half l i) :
    v ∘ C.move =ᶠ[𝓝 t] V.2 i :=
  ((h.open_half hl.toLevel i).isOpen.eventually_mem ht).mono fun _ hs =>
    hv.good.agree hs.1 hs.2

theorem Valid.either (h : C.Valid) (g : C.Good V) (hl : C.Cut l)
    (hv : C.Refilled V l v) (s) (hs : s ∈ C.outside l) :
    EitherAt C V v s := by
  rcases covered h hl hs with hb | (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
  · exact Or.inl ⟨⟨hb.1, fun z => hb.2 z _ left_mem_uIcc⟩,
      ((h.open_beyond h.center hl).isOpen.eventually_mem hb).mono
        fun _ hx => h.eq_beyond g hl hv hx⟩
  · exact Or.inr ⟨_, t, ht.1, rfl, h.branch_germ hl hv ht⟩
  · exact Or.inr ⟨_, t, ht.1, rfl, h.branch_germ hl hv ht⟩

theorem Valid.decay (h : C.Valid) (g : C.Good V) (hl : C.Cut l)
    (hv : C.Refilled V l v) (hd : Decays C.base V.1) :
    Decays C.base v := by
  intro p hp
  refine (hd p hp).congr' ?_
  exact (h.eventually_beyond h.center hl hp).mono fun _ hb =>
    congrArg Prod.snd (h.eq_beyond g hl hv hb).symm

private theorem mild_congr {A chart s w}
    (hm : MildAt A chart w s) (e : v =ᶠ[𝓝 s] w) :
    MildAt A chart v s := by
  refine ⟨by rw [e.self_of_nhds]; exact hm.1, fun d => ?_⟩
  have k : Tendsto (fun y => (s.1, y)) (𝓝 s.2) (𝓝 s) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have j := cds_congr_nhds (S := univ) ((e.fun_comp Prod.snd).comp_tendsto k) [d]
  exact (congrArg norm j).trans_le (hm.2 d)

theorem Valid.mild_pull (h : C.Valid) {t A} (ht : t ∈ C.tube)
    (rv : RegularAt v (C.move t)) (hm : MildAt A C.chart (v ∘ C.move) t) :
    MildAt A Prod.snd v (C.move t) := by
  rw [mild_phys]
  refine ⟨hm.1, fun d => ?_⟩
  have r : RegularAt C.chart t := ⟨_, h.open_tube.isOpen, ht, h.reg⟩
  let g := fun y => C.chart (t.1, y)
  let f := fun y => (v (t.1, y)).2
  have rg : RegularAt g t.2 := r.comp ((RegularAt.const t.1).prod .id)
  have rf : RegularAt f (g t.2) := rv.snd.comp (f := fun y => (t.1, y))
    ((RegularAt.const t.1).prod .id)
  obtain ⟨e, he⟩ := (h.nonsing (p := t.1) (x := t.2) ht).2 d
  have de : dirDerivWithin univ e g t.2 = d := (dirDerivWithin_univ ..).trans he
  change ‖dirDerivWithin univ d f (g t.2)‖ ≤ _
  rw [← de, ← rf.cdr.dirDerivWithin_after rg.cdr]
  exact hm.2 e

theorem Valid.mild (h : C.Valid) (g : C.Good V) (hl : C.Cut l)
    (hv : C.Refilled V l v) {s A} (hs : s ∈ C.outside l)
    (hm : s ∈ C.outside C.center → MildAt A Prod.snd V.1 s)
    (hb : ∀ i t, t ∈ C.tube → s = C.move t → MildAt A C.chart (V.2 i) t) :
    MildAt A Prod.snd v s := by
  rcases h.either g hl hv s hs with ⟨ho, e⟩ | ⟨i, t, ht, rfl, e⟩
  · exact mild_congr (hm ho) e
  · exact h.mild_pull ht ⟨_, (h.open_outside hl).isOpen, hs, hv.good.physical.reg⟩
      (mild_congr (hb _ _ ht rfl) e)

end Collar

/-!
## Fitting a layer within a collar
-/

namespace Fit
variable {M : Slab} {C : Collar} {h : Rise} (f : Fit M C h)
include f

theorem open_base : IsOpen M.base := f.base.symm ▸ f.valid.open_base.isOpen

theorem open_full : IsOpen M.full :=
  f.open_base.prod (f.levels_open.preimage (continuous_apply (2 : Fin 3)))

theorem of_face {s} (hs : s ∈ M.faces) : s ∈ M.film := by
  refine ⟨hs.1, ?_⟩
  change s.2 2 ∈ Icc 0 M.top
  rcases hs.2 with e | e
  · rw [e]; exact left_mem_Icc.mpr f.top_pos.le
  · rw [show s.2 2 = M.top from e]; exact right_mem_Icc.mpr f.top_pos.le

theorem of_film {s} (hs : s ∈ M.film) : s ∈ M.full := ⟨hs.1, f.cover hs.2⟩

theorem surf_reg : RegularOn (surface h) M.full :=
  RegularOn.id.fst.prod (regular_coord.after ((regular_label.after RegularOn.id.snd).prod f.reg))

theorem regular : RegularOn M.Y M.full :=
  (f.valid.reg.comp f.surf_reg f.maps).congr f.eqn

theorem period_pos : 0 < M.period := f.period.symm ▸ f.valid.per_pos

theorem strict {p} (hp : p ∈ M.base) (z) :
    StrictMonoOn (fun a => h (p, coord z a)) M.levels := by
  intro a ha b hb hab
  let g (x) := (p, coord z x)
  have hm : MapsTo g (Icc a b) M.full :=
    fun _ hx => ⟨hp, f.levels_interval.out ha hb hx⟩
  have hn : NearlyInternalOn (h ∘ g) (Icc a b) :=
    f.reg.ni.comp ((NearlyInternalOn.const p).prod
      (regular_coord.ni.after ((NearlyInternalOn.const z).prod .id))) hm
  refine hn.lt_of_deriv_pos hab fun x hx => ?_
  have dg : HasRegularDerivAlongAt x 1 g (ax 2) := by
    refine (HasRegularDerivAlongAt.const p).prod
      (HasRegularDerivAlongAt.pi (f := fun i t => coord z t i) ?_)
    intro i
    fin_cases i
    exacts [.const _, .const _, .id]
  have hi := hm (Ioo_subset_Icc_self hx)
  have d := dg.after h ⟨_, f.open_full, hi, f.reg⟩
  exact ⟨_, hasDerivAt_dirDerivWithin d.reg.diff, d.eqn.symm ▸ f.mono _ hi⟩

omit f in
private theorem step0 (M : Slab) (p : Panel) (x θ q) :
    (p, coord (x, θ) q) + M.dx = (p, coord (x + M.period, θ) q) := by
  refine Prod.ext (add_zero p) (funext fun i => ?_)
  rw [Prod.snd_add, Pi.add_apply]
  fin_cases i <;> simp [Slab.dx, asymptoticUnitVec, coord]

omit f in
private theorem step1 (p : Panel) (x θ q) :
    (p, coord (x, θ) q) + Slab.da = (p, coord (x, θ + 2 * cpi) q) := by
  refine Prod.ext (add_zero p) (funext fun i => ?_)
  rw [Prod.snd_add, Pi.add_apply]
  fin_cases i <;> simp [Slab.da, asymptoticUnitVec, coord]

private theorem per_h {p} (hp : p ∈ M.base) {z w q} (hq : q ∈ M.levels)
    (hw : Like C.per z w) :
    h (p, coord z q) = h (p, coord w q) := by
  have hn : NearlyInternal (fun a => h (p, coord a q)) :=
    f.reg.ni.comp ((NearlyInternalOn.const p).prod
      (regular_coord.ni.after (NearlyInternalOn.id.prod (.const q))))
      fun _ _ => ⟨hp, hq⟩
  rw [← f.period] at hw
  refine hw.eq f.period_pos hn ?_ ?_
  · intro x θ
    simpa only [step0] using f.per.meridian (p, coord (x, θ) q) ⟨hp, hq⟩
  · intro x θ
    simpa only [step1] using f.per.angle (p, coord (x, θ) q) ⟨hp, hq⟩

private theorem chart_eq_iff {p} (hp : p ∈ M.base) {z w a b}
    (ha : a ∈ M.levels) (hb : b ∈ M.levels) :
    (M.Y (p, coord z a) = M.Y (p, coord w b)) ↔
      (Like M.period z w ∧ a = b) := by
  have hx : (p, coord z a) ∈ M.full := ⟨hp, ha⟩
  have hy : (p, coord w b) ∈ M.full := ⟨hp, hb⟩
  rw [f.eqn hx, f.eqn hy, f.period]
  refine (f.valid.chart_eq_iff (p := p) (x := coord z (h _)) (y := coord w (h _))
    (f.maps hx) (f.maps hy)).trans ?_
  constructor
  · rintro ⟨hw, e⟩
    exact ⟨hw, (f.strict hp w).injOn ha hb ((f.per_h hp ha hw).symm.trans e)⟩
  · rintro ⟨hw, rfl⟩
    exact ⟨hw, f.per_h hp ha hw⟩

omit f in
private theorem split (x : AsymptoticVector3) : ∃ y θ a, x = coord (y, θ) a :=
  ⟨_, _, _, (coord_label x).symm⟩

theorem atlas (hj : ∀ s ∈ M.full, M.J s ≠ 0) : Atlas M where
  top_pos := f.top_pos
  period_pos := f.period_pos
  levels_open := f.levels_open
  cover := f.cover
  base_open := f.open_base
  regular := f.regular
  nonsingular := hj
  periodic := by
    constructor
    · rintro ⟨p, x⟩ hx
      obtain ⟨y, θ, a, rfl⟩ := split x
      rw [step0]
      exact (f.chart_eq_iff hx.1 hx.2 hx.2).mpr ⟨Like.meridian f.period_pos y θ, rfl⟩
    · rintro ⟨p, x⟩ hx
      obtain ⟨y, θ, a, rfl⟩ := split x
      rw [step1]
      exact (f.chart_eq_iff hx.1 hx.2 hx.2).mpr ⟨Like.turn _ y θ, rfl⟩
  embedded := by
    intro p x y hx hy e
    obtain ⟨z, θ, a, rfl⟩ := split x
    obtain ⟨w, φ, b, rfl⟩ := split y
    obtain ⟨hw, he⟩ := (f.chart_eq_iff hx.1 hx.2 hy.2).mp e
    exact ⟨hw.1, hw.2, sub_eq_zero.mpr he⟩

theorem mid : M.top / 2 ∈ Ioo 0 M.top :=
  ⟨half_pos f.top_pos, half_lt_self f.top_pos⟩

theorem mid_level : M.top / 2 ∈ M.levels :=
  f.cover (Ioo_subset_Icc_self f.mid)

theorem cut : C.Cut (inlayCut M h) where
  ni := by
    rw [← f.base]
    exact f.reg.ni.comp (NearlyInternalOn.id.fst.prod
      (regular_coord.ni.after (NearlyInternalOn.id.snd.prod (.const _))))
      fun _ hx => ⟨hx.1, f.mid_level⟩
  per hp hw := f.per_h (f.base.symm ▸ hp) f.mid_level hw
  near {p} hp z := (f.maps (show (p, coord z (M.top / 2)) ∈ M.full from
    ⟨f.base.symm ▸ hp, f.mid_level⟩)).2

theorem vacuum_sub : M.vacuum ⊆ C.outside (inlayCut M h) := by
  intro s hs
  refine ⟨f.base ▸ hs.1.1, fun z e => hs.2 ⟨(s.1, coord z (M.top / 2)),
    ⟨hs.1.1, f.mid⟩, Prod.ext rfl ?_⟩⟩
  exact (f.eqn (show (s.1, coord z (M.top / 2)) ∈ M.full from
    ⟨hs.1.1, f.mid_level⟩)).trans e

theorem face_side {i s} (hs : s ∈ M.faces) (e : s.2 2 = faceLevel M i) :
    onSide i (inlayCut M h (s.1, label s.2)) (h s) := by
  rcases s with ⟨p, x⟩
  obtain ⟨y, θ, a, rfl⟩ := split x
  change a = _ at e
  subst a
  have hm := f.strict hs.1 (y, θ)
  have hf := f.of_film (f.of_face hs)
  cases i
  · exact hm hf.2 f.mid_level f.mid.1
  · exact hm f.mid_level hf.2 f.mid.2

end Fit
end HarmonicTransfer.Gap

end

/-!
## Exterior conditions through the bank faces
-/

noncomputable section
namespace HarmonicTransfer.Gap

open Analysis.AsymptoticField Set PhysicalLayer Filter
open scoped Topology Matrix

public theorem face_some [Scale] {M : Slab} {s} (hs : s ∈ M.faces) :
    ∃ i, s.2 2 = faceLevel M i := by
  rcases hs.2 with e | e
  · exact ⟨.inner, e⟩
  · exact ⟨.outer, e⟩

namespace Inlay
variable [Scale] {T : Trial} {C : Collar} {h : Rise} {V : Vacuum} {vac inc : Water}
variable (f : Inlay T C h V vac inc)
include f

public theorem scene (hi : Interior T) : Scene T where
  toInterior := hi
  incidentReg := f.inc_reg
  incident s hs := by
    obtain ⟨_, ho, hm, hq, eq⟩ := f.inc_local
    have hc := hq.congr (w := fun t => ((inc t).1, T.H t)) ho fun _ hx => Prod.ext rfl (eq hx)
    exact harm_div_curl (hc.harm (hm hs))
  vacuumReg := by
    rw [f.vac_eq]
    exact ⟨_, (f.valid.open_outside f.cut).isOpen, f.vacuum_sub, f.refill.good.physical.reg.snd⟩
  vacuum s hs := by
    rw [f.vac_eq]
    exact harm_div_curl (f.refill.good.physical.harm (f.vacuum_sub hs))
  decay := by
    rw [f.vac_eq, f.base]
    exact f.valid.decay f.good f.cut f.refill f.decay

variable {s : Spot}

def total (T : Trial) (vac inc : Water) : Water :=
  fun s => ((vac s).1 + (inc s).1, T.Vvac s)

theorem face_good (hs : s ∈ T.faces) {i} (e : s.2 2 = faceLevel T.toSlab i) :
    RegularAt T.Y s ∧ RegularAt (total T vac inc) (T.place s) ∧
    (∀ᶠ t in 𝓝 (T.place s), Still (total T vac inc) t) ∧
    total T vac inc ∘ T.place =ᶠ[𝓝 s] bank T.toSlab h V inc i := by
  have hs' := f.of_film (f.of_face hs)
  have ry : RegularAt T.Y s := ⟨_, f.open_full, hs', f.regular⟩
  have eq {t} (ht : t ∈ T.full) : T.place t = C.move (surface h t) :=
    Prod.ext rfl (f.eqn ht)
  have hh : surface h s ∈ C.half (inlayCut T.toSlab h) i :=
    ⟨f.maps hs', f.face_side hs e⟩
  have ne : h s ≠ inlayCut T.toSlab h (s.1, label s.2) := by
    cases i
    · exact ne_of_lt hh.2
    · exact ne_of_gt hh.2
  let X := C.outside (inlayCut T.toSlab h)
  have ox := (f.valid.open_outside f.cut).isOpen
  have hx : T.place s ∈ X := eq hs' ▸ (f.valid.move_outside_iff f.cut hh.1).mpr ne

  obtain ⟨U, ou, pm, fi, inc_eq⟩ := f.inc_local
  have hu := pm (f.of_face hs)

  have merge {t} (ht : t ∈ U) : total T vac inc t = vac t + inc t := by
    refine Prod.ext rfl ?_
    change T.bVac t + _ = _
    rw [f.vac_eq, inc_eq ht]; rfl
  have oo : IsOpen (X ∩ U) := ox.inter ou
  have fw : Fluid Prod.snd (X ∩ U) (total T vac inc) := by
    exact ((f.refill.good.physical.mono inter_subset_left).add
      (fi.mono inter_subset_right) oo).congr oo fun _ ht => merge ht.2
  refine ⟨ry, ⟨_, oo, ⟨hx, hu⟩, fw.reg⟩,
    (oo.eventually_mem ⟨hx, hu⟩).mono ((fluid_iff oo).mp fw).2, ?_⟩
  have cp : ContinuousAt T.place s := continuousAt_fst.prodMk ry.diff.continuousAt
  have cs := f.surf_reg.diff.differentiableAt (f.open_full.mem_nhds hs')
  filter_upwards [cp.eventually (ou.eventually_mem hu), f.open_full.eventually_mem hs',
    cs.continuousAt.eventually (f.valid.branch_germ f.cut f.refill hh)] with t hu' ht he
  change total T vac inc _ = _ + _
  exact (merge hu').trans (congrArg (· + _) ((congrArg vac (eq ht)).trans he))

public theorem trace (s) (hs : s ∈ T.faces) (i) (e : s.2 2 = faceLevel T.toSlab i) :
    T.Vvac (T.place s) = (bank T.toSlab h V inc i s).2 :=
  congrArg Prod.snd (f.face_good hs e).2.2.2.self_of_nhds

theorem pressure (hb : Bernoulli T h V inc) (hs : s ∈ T.faces) :
    bern (total T vac inc) (T.place s) + T.p s = 0 := by
  obtain ⟨i, e⟩ := face_some hs
  obtain ⟨ry, rw, sw, he⟩ := f.face_good hs e
  let w := total T vac inc
  let b := bank T.toSlab h V inc i
  have de : phi w ∘ T.place =ᶠ[𝓝 s] phi b := he.fun_comp Prod.fst
  have ve : vel w (T.place s) = vel b s := congrArg Prod.snd he.self_of_nhds
  have dc : dirDerivWithin univ dt (phi b) s =
      dirDerivWithin univ (dt.1, dirDerivWithin univ dt T.Y s) (phi w) (T.place s) := by
    refine Eq.trans (dirDerivWithin_congr_near de.symm _)
      ((HasRegularDerivAlongAt.id.fst.prod (ry.cdat dt)).after (phi w) rw.fst).eqn
  rw [show (dt.1, dirDerivWithin univ dt T.Y s) = stepT +
    (0, dirDerivWithin univ dt T.Y s) by simp [stepT, dt],
    dirDerivWithin_add_dir, sw.self_of_nhds.dirDerivWithin_phi rw] at dc
  have hp := hb s hs i e

  change -T.p s = dirDerivWithin univ dt (phi b) s - vel b s ⬝ᵥ _ + vel b s ⬝ᵥ vel b s / 2 at hp
  rw [dc, ← ve, add_sub_cancel_right] at hp
  exact eq_neg_iff_add_eq_zero.mp hp.symm

omit f in
private theorem tangent {g : Spot → 𝓡} {i d} (hd : HasRegularDerivAlongAt s (ax i) g d)
    (hs : s ∈ T.faces) (hi : i ≠ 2) (hz : ∀ t ∈ T.faces, g t = 0) : d = 0 := by
  let line (t : 𝓡) := s + t • ax i
  have e : (fun t => g (line t)) = (fun _ => 0) := by
    funext t
    refine hz _ ⟨by simpa [line, ax] using hs.1, ?_⟩
    change (line t).2 2 ∈ ({0, T.top} : Set 𝓡)
    rw [show (line t).2 2 = s.2 2 by simp [line, ax, asymptoticUnitVec, hi.symm]]
    exact hs.2
  have v : deriv (fun t => g (line t)) 0 = d :=
    (hasDerivAt_dirDerivWithin_line hd.reg.diff (ax i)).deriv.trans hd.eqn
  simpa [e] using v.symm

public theorem dynamic (rp : RegularOn T.p T.full) (hb : Bernoulli T h V inc)
    (s) (hs : s ∈ T.faces) (i) (hi : i ≠ 2) :
    dirDerivWithin univ ((1, 0), T.Vvac (T.place s)) T.Vvac
      (T.place s) ⬝ᵥ dirDerivWithin univ (ax i) T.Y s +
      dirDerivWithin univ (ax i) T.p s = 0 := by
  obtain ⟨_, e⟩ := face_some hs
  obtain ⟨ry, rw, sw, -⟩ := f.face_good hs e
  have dp : RegularAt T.p s := ⟨_, f.open_full, f.of_film (f.of_face hs), rp⟩
  have dy : HasRegularDerivAlongAt s (ax i) T.place (0, dirDerivWithin univ (ax i) T.Y s) :=
    HasRegularDerivAlongAt.id.fst.prod (ry.cdat _)
  exact tangent (((bern_deriv rw sw _).comp dy).add (dp.cdat _)) hs hi
    (fun _ => f.pressure hb)

end Inlay

end HarmonicTransfer.Gap

end

end OAI.MathematicalPhysics.NavierStokes
