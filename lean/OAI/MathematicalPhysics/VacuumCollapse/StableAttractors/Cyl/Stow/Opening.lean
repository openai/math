module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowControl
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow.Inner
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSeam
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalInducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Low
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntCompose
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntEmbedding
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntPatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomains
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSeamAPI

/-!
# Interior launch and tracking machinery

- Goal at this stage: the sequence of interior blocks with the
  right input pair and exponential error rate. See `Seam.dom` (data
  to reduced pair), `InReady.march` (period iteration). `Seam.initial`
  gives the constraint conditions and data agreement, for later use
  after gluing.
- `Pace` is for quantitative bookkeeping: the bound at index j
  is size O(α θ^j), with θ standard and α infinitesimal.
- The second half of this file is common calculus for estimates on
  the half-infinite domains (both runs to the naked singularity).
  `March` is the input to gluing: seam conditions, low jet control
  and full-order fixed-time estimates. `Trail` combines the higher
  estimates (jets, spacetime) for a field. Also here are some final
  steps on tracking: scale change, unit-slab estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped Price

open Set ER E5

open Filter Topology Wave

/-! ## Geometric data to reduced seam pair

We perturb spatial components leaving other components of
the displacement unchanged. Velocity is determined by the
second form and passing the gauge constraint.
-/

abbrev seam := X.cons (d := 3) 0

abbrev disk := ball 1

lemma disk_compact : IsCompact disk := ball_compact _

def inducedPair (g : TenF) (l : ScalF) :=
  induced seam (tensor (physical l g))

section

variable {x : X 3} {g : TenF} {l : ScalF} {k : ℕ∞}

lemma disk_geom : ∃ L, HGeom disk L := unit_cylDomain.lip.hGeom disk_compact.isBounded

lemma seam_reg : CAt k seam x := CAt.Rules.xcons (.const _) contDiffAt_id

lemma pair_reg (hg : CAt (k + 1) g (seam x)) (hl : CAt (k + 1) l (seam x))
    (ht : Temporal (tensor g (seam x))) :
    CAt (k + 1) (inducedPair g l).1 x ∧ CAt k (inducedPair g l).2 x := by
  have hp : Temporal (tensor (physical l g) (seam x)) := physical_temporal ht
  refine induced_reg seam_reg (physical_metricAt hg ht.lorentz.det hl) hp
    continuousAt_const ?_
  rw [seam, pullMetric_cons]
  exact hp.slice_posDef

lemma pair_h : (inducedPair g l).1 x =
    Real.exp (2 * l (seam x)) • (tensor g (seam x)).slice := by
  change pullMetric _ _ _ = _
  rw [seam, pullMetric_cons]; rfl

lemma pair_form (hg : CAt 1 g (seam x)) (hl : CAt 1 l (seam x))
    (ht : Temporal (tensor g (seam x))) :
    ((inducedPair g l).1 x).Symm ∧ ((inducedPair g l).2 x).Symm := by
  rw [pair_h]
  exact ⟨ht.slice_posDef.symm.smul _,
    induced_symm _ seam_reg (physical_metricAt hg ht.lorentz.det hl)⟩

end

/-- Spatial perturbation only (zero time row). -/
def pad : Mat 3 →L[ℝ] Ten ℝ :=
  packCLM.comp (.pi (Fin.cons 0 fun i =>
    .pi (Fin.cons 0 fun j => (ContinuousLinearMap.proj j : X 3 →L[ℝ] ℝ).comp
      (.proj i : Mat 3 →L[ℝ] X 3))))

lemma slice_pad {m : Mat 3} (h : m.Symm) : Mat.slice (unpack (pad m)) = m := by
  funext i j
  change half * (m i j + m j i) = _
  rw [h j i, mul_add, ← add_mul, half_add_half, one_mul]

abbrev DiskData := CData (X 3)

abbrev Pair4 := YData (Ten ℝ)

def factor (l : ScalF) (c : ℝ) (x : X 3) := Real.exp (c * l (seam x))

def seamSpace (g₀ : TenF) (l : ScalF) (d : DiskData) (x : X 3) :=
  g₀ (seam x) + factor l (-2) x • pad (d.1 x - (inducedPair g₀ l).1 x)

def seamSecond (l : ScalF) (d : DiskData) (x : X 3) :=
  factor l (-1) x • d.2 x

def complete (s : Frozen) (g₀ : TenF) (l : ScalF) (d : DiskData) : Pair4 :=
  let h := seamSpace g₀ l d
  (h, sliceVelocity h (seamSecond l d) (s.a ∘ seam))

structure Seam (J : ℕ) (s : Frozen) (g₀ : TenF) (l : ScalF) : Prop where
  order : 16 ≤ J
  field : ∀ x ∈ disk, CAt (J + 1) g₀ (seam x)
  scale : ∀ x ∈ disk, CAt ⊤ l (seam x)
  aux : ∀ x ∈ disk, CAt ⊤ s.a (seam x)
  z : ∀ x ∈ disk, Raw.z (s.a (seam x)) = grad4 l (seam x)
  temporal : ∀ x ∈ disk, Temporal (tensor g₀ (seam x))
  gauge : ∀ x ∈ disk, s.C g₀ (seam x) = 0

section

variable {J : ℕ} {s : Frozen} {g₀ : TenF} {l : ScalF}
  (h : Seam J s g₀ l) {x : X 3}

local notation "D" => (inducedPair g₀ l)
local notation "u" => (seamSpace g₀ l)

lemma undo_factor (c : ℝ) (w : Mat 3) :
    Real.exp (c * l (seam x)) • factor l (-c) x • w = w := by
  rw [smul_smul, factor, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul]

lemma undo_second {d : DiskData} : Real.exp (l (seam x)) • seamSecond l d x = d.2 x := by
  simpa only [one_mul, seamSecond] using undo_factor (x := x) (l := l) 1 (d.2 x)

lemma space_id : u D = g₀ ∘ seam := by
  have hz : pad 0 = 0 := map_zero pad
  funext x; simp [seamSpace, hz]

namespace Seam
include h

lemma low (hx : x ∈ disk) : CAt 1 g₀ (seam x) :=
  (h.field x hx).lower le_add_self

lemma space {d : DiskData} (hx : x ∈ disk) (hd : (d.1 x).Symm) :
    Real.exp (2 * l (seam x)) • Mat.slice (unpack (u d x)) = d.1 x := by
  have hf := pair_form (h.low hx) ((h.scale _ hx).lower le_top) (h.temporal _ hx)
  let p := pad (d.1 x - D.1 x)
  change (_ : ℝ) • ((tensor g₀ (seam x)).slice + factor l (-2) x • Mat.slice (unpack p)) = _
  rw [smul_add, undo_factor, ← pair_h, slice_pad (hd.sub hf.1), add_sub_cancel]

lemma complete_ref : PairOn disk (complete s g₀ l D) (ydata g₀ 0) := by
  refine ⟨fun _ _ => congrFun space_id _, ?_⟩
  intro x hx
  have hs := (h.scale x hx).lower (show 1 ≤ _ from le_top)
  have ht := h.temporal x hx
  have hv := pair_form (h.low hx) hs ht
  change sliceVelocity (u D) (seamSecond l D) _ x = _
  rw [space_id]
  apply Eq.symm
  exact (sliceVelocity_iff (g₀ := g₀ ∘ seam) (k := seamSecond l D) (a₀ := s.a ∘ seam)
    (h.low hx) hs (h.z x hx) ht (hv.2.smul _)
    (Eventually.of_forall fun _ => rfl) rfl).mpr ⟨undo_second.symm, h.gauge _ hx⟩

lemma data_reg : COn J D.1 disk ∧ COn J D.2 disk := by
  have hr x hx := pair_reg (h.field x hx) ((h.scale x hx).lower le_top) (h.temporal x hx)
  exact ⟨fun x hx => (hr x hx).1.lower le_self_add, fun x hx => (hr x hx).2⟩

lemma factor_reg (c : ℝ) {r : ℕ∞} : COn r (factor l c) disk :=
  fun x hx => (contDiffAt_const.mul (((h.scale x hx).lower le_top).chain seam_reg)).exp

lemma space_low {d : DiskData} {Λ : ℝ} (hd : Eligible d J Λ) : COn 1 (u d) disk := by
  intro x hx
  have hJ := h.order
  have hv : CAt 1 (d.1 - D.1) x :=
    ((hd.h x hx).cAt (k := 1) (by omega)).sub ((h.data_reg.1 x hx).lower (by norm_cast; omega))
  exact ((h.low hx).chain seam_reg).add ((h.factor_reg _ _ hx).smul (hv.clm pad))

end Seam

private abbrev Arg := Ten ℝ × (Fin 3 → Ten ℝ) × Mat 3 × Aux ℝ

private def arg (s : Frozen) (g₀ : TenF) (l : ScalF) (d : DiskData) (x : X 3) : Arg :=
  let w := seamSpace g₀ l d
  (w x, (fun i => pd i w x), seamSecond l d x, s.a (seam x))

private def vel (p : Arg) := velocity p.1 p.2.1 p.2.2.1 p.2.2.2

private lemma vel_reg {r : ℕ∞} {p : Arg} (hp : Temporal (unpack p.1)) : CAt r vel p :=
  velocity_cAt contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd.fst contDiffAt_snd.snd.snd hp

namespace Seam

include h
local notation "m" => (J - 1 : ℕ)

private lemma arg_ref : COn J (arg s g₀ l D) disk := by
  intro x hx
  have hu : CAt (J + 1) (u D) x := by
    rw [space_id]; exact (h.field x hx).chain seam_reg
  have hk : CAt J (seamSecond l D) x := (h.factor_reg _ x hx).smul (h.data_reg.2 x hx)
  exact (hu.lower le_self_add).prodMk ((CAt.pi_iff.mpr fun i => hu.pd i le_rfl).prodMk
    (hk.prodMk (((h.aux x hx).lower le_top).chain seam_reg)))

variable {β Λ : ℋ ℝ} {d : ℋ DiskData} (hd : Ev (Eligible d J Λ))
  (hb : Ev (dataSize J (d - inducedPair g₀ l) < β))

include hd hb

private lemma rescaled :
    HDom J (u d - u D) disk β ∧ HDom m (seamSecond l d - seamSecond l D) disk β := by
  have hJ := h.order
  obtain ⟨L, hg⟩ := disk_geom
  have hv : YDom J (d - D) disk β := by
    apply YDom.of_bd
    evt [hd, hb]
    refine ⟨⟨?_, ?_⟩, hb.le⟩
    · exact (hOn_of_hAt disk_compact hd.h).sub (h.data_reg.1.hOn disk_compact)
    · exact (hOn_of_hAt disk_compact hd.k).sub
        ((h.data_reg.2.hOn disk_compact).of_le (by omega))
  have factor_dom (n : ℕ) (hn : 2 ≤ n) (c : ℝ) {E : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {w : ℋ (X 3 → E)} (hw : HDom n w disk β) :
      HDom n (fun x => factor l c x • w x) disk β := by
    have hr : HOn n (factor l c) disk := (h.factor_reg c).hOn disk_compact
    simpa only [one_mul] using (RDom.hConst hr).hSmul_field hw hg (by omega)
  constructor
  · apply (factor_dom _ (by omega) (-2) (hv.fst.hClm pad)).hEq
    rw [space_id]
    exact Ev.all fun _ => (add_sub_cancel_left (g₀ (seam _)) _).symm
  · exact (factor_dom _ (by omega) (-1) hv.snd).hEq
      (Ev.all fun _ => smul_sub (factor l _ _) (d.2 _) (D.2 _))

/-- Seam completion preserves a Sobolev error rate β at the top order. -/
theorem dom (ht : Tiny β) :
    YDom J (complete s g₀ l d - ydata g₀ 0) disk β := by
  have hJ := h.order
  obtain ⟨L, hg⟩ := disk_geom
  obtain ⟨hu, hk⟩ := h.rescaled hd hb
  have hp (i : Fin 3) : HDom m (pd i (u d) - pd i (u D)) disk β := by
    have hr : COn 1 (u D) disk := by
      rw [space_id]; exact fun x hx => (h.low hx).chain seam_reg
    refine ((hu.hLower (show m + 1 ≤ J by omega)).hPd ?_ i).hEq ?_
    · evt [hd]; exact fun x hx => (h.space_low hd x hx).sub (hr x hx)
    · evt [hd]; exact fun x hx => pd_sub i (h.space_low hd x hx).diff1 (hr x hx).diff1
  have ha : HDom m (s.a ∘ seam - s.a ∘ seam) disk β := by
    rw [sub_self]; exact RDom.zero
  have hw : HDom m (arg s g₀ l d - arg s g₀ l D) disk β :=
    (hu.hLower (by omega)).hPair ((RDom.hPi hp).hPair (hk.hPair ha))
  have hb₀ := (h.arg_ref.hOn disk_compact).of_le (show m ≤ J by omega)
  have hy : YDom J (complete s g₀ l d - complete s g₀ l D) disk β := by
    refine ⟨hu, hw.hPost_sub (q := vel) ht.cv hb₀ disk_compact hg (by omega) ?_⟩
    intro x hx
    apply vel_reg
    change Temporal (unpack (u D x))
    rw [space_id]
    exact h.temporal x hx
  exact hy.eq (Ev.all ⟨fun x hx => congrArg (_ - ·) (h.complete_ref.1 hx),
    fun x hx => congrArg (_ - ·) (h.complete_ref.2 hx)⟩)

end Seam
end

theorem Seam.initial {J : ℕ} {s₀ s : Frozen} {g₀ g : TenF} {l₀ l : ScalF}
    {Λ : ℝ} {d : DiskData} {U : Set (X 4)}
    (h : Seam J s₀ g₀ l₀) (hd : Eligible d J Λ)
    (hs : Solve s l Λ g U) (hm : MapsTo seam disk U)
    (hz : Raw.z ∘ s.a = grad4 l)
    (he : ∀ x ∈ disk, l (seam x) = l₀ (seam x))
    (ha : ∀ x ∈ disk, s.a (seam x) = s₀.a (seam x))
    (hf : ∀ x ∈ disk, s.f (seam x) = 0)
    (hy : PairOn disk (ydata g 0) (complete s₀ g₀ l₀ d)) :
    EqOn (inducedPair g l).eval d.eval disk ∧
    ∀ x ∈ interior disk, s.C g (seam x) = 0 ∧ pd 0 (s.C g) (seam x) = 0 := by
  let u := seamSpace g₀ l₀ d
  let k := seamSecond l₀ d
  let c := inducedPair g l
  have hu (x) (hx : x ∈ disk) : g (seam x) = u x := hy.1 hx
  have hg {x} (hx : x ∈ disk) := hs.low _ (hm hx)
  have hl {x} (hx : x ∈ disk) := hs.scale _ (hm hx)
  have ht {x} (hx : x ∈ disk) := hs.temporal _ (hm hx)
  have one (x) (hx : x ∈ disk) : c.1 x = d.1 x := by
    rw [pair_h, tensor, he _ hx, hu _ hx]
    exact h.space hx (hd.form x hx).self_of_nhds.1.symm
  have near {x} (hx : x ∈ interior disk) : ∀ᶠ z in 𝓝 x, z ∈ disk :=
    mem_interior_iff_mem_nhds.mp hx
  have two (x) (hi : x ∈ interior disk) : c.2 x = d.2 x ∧ s.C g (seam x) = 0 := by
    have hx := interior_subset hi
    have tu : Temporal (unpack (u x)) := by rw [← hu x hx]; exact ht hx
    have hk : (k x).Symm := (hd.form x hx).self_of_nhds.2.smul _
    have ea : s.a (seam x) = (s₀.a ∘ seam) x := ha x hx
    obtain ⟨e, hc⟩ := (sliceVelocity_iff (a₀ := s₀.a ∘ seam) ((hg hx).lower (by decide))
      ((hl hx).lower le_top) (hs.z (hm hx)) tu hk ((near hi).mono hu) ea).mp (hy.2 hx)
    rw [he x hx] at e
    exact ⟨e.trans undo_second, hc⟩
  have all (x) (hx : x ∈ disk) : c.2 x = d.2 x := by
    have hr : CAt 0 c.2 x := (pair_reg ((hg hx).lower (by decide))
      ((hl hx).lower le_top) (ht hx)).2
    have hv := (hd.k x hx).cAt (k := 0) (by have := h.order; omega)
    exact tendsto_nhds_unique_of_frequently_eq hr.continuousAt hv.continuousAt
      ((mem_closure_iff_frequently.mp (ball_thick hx)).mono fun _ hi => (two _ hi).1)
  refine ⟨fun x hx => Prod.ext (one x hx) (all x hx), ?_⟩
  intro x hi
  refine ⟨(two x hi).2, ?_⟩
  have hx := interior_subset hi
  exact Frozen.pd_C_zero ((hg hx).lower (by decide)) (ht hx) ((hl hx).lower le_top)
    ((hs.a _ (hm hx)).lower le_top) (Eventually.of_forall (congrFun hz))
    (hs.match_lam _ (hm hx)) (hf _ hx)
    ((hd.constraints _ hx).congr ((near hi).mono one) ((near hi).mono all))
    ((isOpen_interior.eventually_mem hi).mono fun _ hz => (two _ hz).2) (hs.solves _ (hm hx))

/-! ## The accumulated scale -/

/-- Additive scale correction produced on one block. -/
def lap (s : Settings) (g₀ g : TenF) :=
  response s.scale g - response s.scale g₀

def tip (s : Settings) (g₀ : TenF) (L : ℝ) (g : TenF) :=
  lap s g₀ g (X.cons L 0)

section

variable {s : Settings} {L : ℝ} {g₀ : TenF} {l : ScalF} {J : ℕ}
  (h : InReady s g₀ l L J)

namespace InReady

include h

lemma lap_reg (g) : ContDiff ℝ (⊤ : ℕ∞) (lap s g₀ g) := by
  obtain ⟨_, _, hc⟩ := h.channels
  exact (hc.scale_on.cd g).sub (hc.scale_on.cd g₀)

lemma period_pos : 0 < L := h.cycle.period

lemma ends : s.ScaleEnds 0 L := by simpa using h.cycle.ends

omit h in
lemma lap_eq {x y : X 4} (he : ∀ c ∈ s.scale, c.act x = c.act y) (g) :
    lap s g₀ g x = lap s g₀ g y := by
  have ex (u) : response s.scale u x = response s.scale u y := by
    simp only [response_sum, Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he _ (List.get_mem s.scale i)]
  exact congrArg₂ (· - ·) (ex _) (ex _)

lemma lap_time (g) : TimeOnly (lap s g₀ g) :=
  fun x y e => lap_eq (fun c hc => h.time c hc x y e) g

lemma lap_zero {x : X 4} (hx : x 0 ≤ 0) (g) : lap s g₀ g x = 0 := by
  have ex (u) : response s.scale u x = 0 := by
    simp only [response_sum, Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨_, hp, hz, _⟩ := h.ends _ (List.get_mem s.scale i)
    rw [hz x (by linarith), smul_zero]
  simp [lap, ex]

lemma lap_tip {x : X 4} (hx : L ≤ x 0) (g) : lap s g₀ g x = tip s g₀ L g := by
  apply lap_eq
  intro c hc
  obtain ⟨_, hp, _, _, hz⟩ := h.ends _ hc
  have late : _ ≤ L := sub_le_self _ hp.le
  rw [hz x (late.trans hx), hz _ (by simpa using late)]

lemma field_reg (k : ℕ∞) (hk : k ≤ (3 * J : ℕ)) : COn k g₀ (cell 0 L) :=
  fun _ hx => (h.cycle.field _ (box_subset hx)).lower hk

lemma lap_dom {g : ℋ TenF} {a : ℋ ℝ} {k : ℕ∞}
    (hg : JetDom k (g - g₀) (cell 0 L) a) :
    JetDom ⊤ (lap s g₀ g) (cell 0 L) a := by
  have h₀ := h.field_reg _ (zero_le)
  obtain ⟨_, _, hc⟩ := h.cycle.channels
  refine response_bound hc.scale_on box_compact interior_subset ?_
    (Ev.all h₀.continuousOn) (fun x hx => (hg x hx).val)
  exact ((hg.lower (show (↑(0 : ℕ) : ℕ∞) ≤ k from zero_le)).reg_of_sub (Ev.all h₀)).mono
    (fun hr => hr.continuousOn)

lemma tip_dom {g : ℋ TenF} {a : ℋ ℝ} {k : ℕ∞}
    (hg : JetDom k (g - g₀) (cell 0 L) a) : ordinary.Dom (tip s g₀ L g) a := by
  have hx : X.cons L 0 ∈ cell 0 L := cons_cyl.mpr
    ⟨⟨h.period_pos.le, by simp⟩, show len _ ≤ 1 by simp⟩
  exact (h.lap_dom hg _ (Ev.all hx)).val

end InReady

def tally (s : Settings) (g₀ : TenF) (L : ℝ) (f : ℕ → TenF) (j : ℕ) :=
  ∑ i ∈ Finset.range j, tip s g₀ L (f i)

/-- Corrections are zero before production and constant after,
so this sum has locally only finitely many terms. -/
def drift (s : Settings) (g₀ : TenF) (L : ℝ) (f : ℕ → TenF) (x : X 4) :=
  ∑' i : ℕ, shift (-(i * L)) (lap s g₀ (f i)) x

namespace InReady

include h

variable {f : ℕ → TenF} {x : X 4}

local notation "d" => (drift s g₀ L f)
local notation "w" => (fun i : ℕ => (shift (-(i * L)) (lap s g₀ (f i))))

lemma drift_time : TimeOnly d := by
  intro x y e
  refine tsum_congr fun i => h.lap_time _ _ _ ?_
  simp [e]

lemma drift_sum {n : ℕ} (hx : x 0 ≤ n * L) :
    d x = ∑ i ∈ Finset.range n, w i x := by
  apply tsum_eq_sum
  intro i hi
  simp only [Finset.mem_range, not_lt] at hi
  have hb := hx.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hi) h.period_pos.le)
  exact h.lap_zero (by rw [tick_time]; price only [hb]) _

lemma drift_zero (hx : x 0 ≤ 0) : d x = 0 := by
  rw [h.drift_sum (n := 0) (by simpa)]
  simp

lemma drift_reg : CAt ⊤ d x := by
  obtain ⟨n, hn⟩ := exists_nat_gt (x 0 / L)
  rw [div_lt_iff₀ h.period_pos] at hn
  have hr : CAt ⊤ (fun y => ∑ i ∈ Finset.range n, w i y) x :=
    ContDiffAt.sum fun _ _ => (h.lap_reg _).contDiffAt.comp x
      (contDiffAt_id.add contDiffAt_const)
  exact hr.congr (((continuous_apply 0).continuousAt.eventually
    (gt_mem_nhds hn)).mono fun _ hy => h.drift_sum hy.le)

lemma drift_bin (j : ℕ) (hx : x ∈ cell 0 L) :
    shift (j * L) d x = tally s g₀ L f j + lap s g₀ (f j) x := by
  obtain ⟨ha, hb⟩ := hx.1
  rw [shift, h.drift_sum (n := j + 1) (by rw [tick_time]; push_cast; linarith),
    Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => h.lap_tip ?_ _
    have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast Finset.mem_range.mp hi
    rw [tick_time, tick_time]
    linarith only [ha, mul_le_mul_of_nonneg_right hij h.period_pos.le]
  · dsimp only
    rw [shift, tick_neg, add_neg_cancel_right]

end InReady

end

/-! ## Bookkeeping for both grids -/

structure Grid where
  side : Side
  L : ℝ

namespace Grid

def inner (L : ℝ) : Grid := ⟨.inner, L⟩

def outer (L : ℝ) : Grid := ⟨.outer, L⟩

variable (w : Grid)

def a : ℝ :=
  match w.side with
  | .inner => 0
  | .outer => start w.L

abbrev b := w.a + w.L

abbrev bin := cell w.a w.L

def offset (j : ℕ) : ℝ :=
  match w.side with
  | .inner => j * w.L
  | .outer => -(j * w.L)

abbrev sh {E : Type} (j : ℕ) (u : X 4 → E) :=
  shift (w.offset j) u

def Meets (f : ℕ → TenF) : Prop :=
  match w.side with
  | .inner => ∀ j, PairOn disk (ydata (f j) w.b) (ydata (f (j + 1)) w.a)
  | .outer => Joins disk w.a w.L f

def ScaleShift (l : ScalF) (P : ℝ) : Prop :=
  ∀ (j : ℕ) x, w.sh j l x = l x - j * P

end Grid

/-- Rate α times a geometric factor. -/
structure Pace where
  α : ℋ ℝ
  θ : ℝ
  tiny : Tiny α
  pos : 0 < θ
  lt_one : θ < 1

namespace Pace

variable (p : Pace)

abbrev size [Cur] (j : ℕ) := p.α * p.θ ^ j

lemma size_pos (j : ℋ ℕ) : Ev (0 < p.size j) :=
  p.tiny.pos.mono (fun h => mul_pos h (pow_pos p.pos _))

lemma size_zero [Cur] : p.size 0 = p.α := by simp [size]

lemma mono {i j : ℋ ℕ} (h : Ev (i ≤ j)) : ordinary.Dom (p.size j) (p.size i) := by
  apply dom_of_le
  evt [h, p.tiny.pos, p.size_pos j] with h ha hj
  rw [abs_of_pos hj]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one p.pos.le p.lt_one.le h) ha.le

lemma next (j : ℋ ℕ) : ordinary.Dom (p.size (j + 1)) (p.size j) :=
  p.mono (Ev.all (Nat.le_succ _))

lemma dom (j : ℋ ℕ) : ordinary.Dom (p.size j) p.α := by
  simpa only [size_zero] using p.mono (Ev.all (Nat.zero_le j))

lemma small (j : ℋ ℕ) : Tiny (p.size j) :=
  p.tiny.of_dom (p.size_pos j) (p.dom j)

structure Charges (P : ℝ) (Λ D : ℋ ℝ) : Prop where
  ge : Real.exp (-P) ≤ p.θ
  cosm : ordinary.Dom Λ p.α
  height : ordinary.Dom D p.α

end Pace

def amplitude (Λ k : ℝ) := Λ * Real.exp (2 * k)

lemma amplitude_add (Λ a b : ℝ) :
    amplitude Λ (a + b) = amplitude (amplitude Λ b) a := by
  unfold amplitude
  rw [add_comm a, mul_add, Real.exp_add, mul_assoc]

def reset (s : Settings) (l : ScalF) (c : ℝ) : Settings :=
  {s with ell := l, Lambda := c}

/-- Solves the single-block equation, with actual scale given to
within an additive constant (also absorbed into parameter). -/
def Fires (s : Settings) (l : ScalF) (Λ : ℝ) (g : TenF) (U : Set (X 4)) : Prop :=
  ∃ (e : ScalF) (k : ℝ),
    let q := reset s e (amplitude Λ k)
    COn ⊤ e U ∧ (∀ x ∈ U, l x = q.actual g x + k) ∧ ∀ x ∈ U, q.law.F g x = 0

structure Slip (w : Grid) (p : Pace) (D : ℋ ℝ) (d : ℋ ScalF) : Prop where
  reg : Ev (COn ⊤ d (tube 1))
  error (j : ℋ ℕ) : JetDom ⊤ (fun x => w.sh j d x - D) w.bin (p.size j)

structure March (w : Grid) (J : ℕ) (s : Settings) (g₀ : TenF) (l₀ : ScalF)
    (p : Pace) (Λ : ℋ ℝ) (d : ℋ ScalF) (f : ℋ (ℕ → TenF)) : Prop where
  solves : Ev (∀ j, Fires s (w.sh j (l₀ + d)) Λ (f j) w.bin)
  meets : Ev (w.Meets f)
  error (j : ℋ ℕ) : JetDom 2 (f j - g₀) w.bin (p.size j)
  slice (j : ℋ ℕ) : SliceDom J (f j - g₀) disk w.a w.b (p.size j)

/-! ## Interior nonlinear period iteration

The single-block update takes a pair error and a cosmological
parameter. The latter is updated multiplicatively. Near zero
its update contracts. Use the endpoint theorem, with `SeamEst`,
to obtain the exponential bound.
-/

abbrev withCosm (s : Settings) (c : ℝ) := reset s s.ell c

section
variable {E : Type} {U : Set (X 3)} {u v w : YData E}

lemma pair_trans (h : PairOn U u v) (h' : PairOn U v w) : PairOn U u w :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

lemma pair_refl : PairOn U u u := ⟨eqOn_refl .., eqOn_refl ..⟩

lemma pair_symm (h : PairOn U u v) : PairOn U v u := ⟨h.1.symm, h.2.symm⟩

variable [NormedAddCommGroup E]

lemma pair_cancel (h : PairOn U (u - w) (v - w)) : PairOn U u v :=
  ⟨fun _ hx => sub_left_inj.mp (h.1 hx), fun _ hx => sub_left_inj.mp (h.2 hx)⟩

variable [NormedSpace ℝ E] {f g : X 4 → E} {a b t : ℝ}

lemma ydata_sub (hf : COn 1 f (cyl U a b)) (hg : COn 1 g (cyl U a b)) (ht : t ∈ Icc a b) :
    PairOn U (ydata (f - g) t) (ydata f t - ydata g t) := by
  refine ⟨fun _ _ => rfl, fun x hx => ?_⟩
  have h := cons_cyl.mpr ⟨ht, hx⟩
  exact pd_sub 0 (hf _ h).diff1 (hg _ h).diff1

end

private structure Beat (s : Settings) (g₀ : TenF) (L : ℝ) (J : ℕ)
    (g : ℋ TenF) (y : ℋ Pair4) (v ε : ℋ ℝ) : Prop where
  entry : Ev (PairOn disk (ydata (g - g₀) 0) y)
  solves : Ev (∀ x ∈ cell 0 L, (withCosm s v).law.F g x = 0)
  jet : JetDom 2 (g - g₀) (cell 0 L) ε
  slice : SliceDom J (g - g₀) disk 0 (0 + L) ε

namespace InReady

variable {s : Settings} {g₀ : TenF} {L : ℝ} {J : ℕ} {l : ScalF}
  (h : InReady s g₀ l L J) {P : ℝ} {α β Λ : ℋ ℝ}

include h

private lemma beats (hJ : 300 ≤ J) (hP : 0 < P) (ht : TwoTiny α β) (hb : Ev (|Λ| ≤ β))
    {u : ℋ Pair4} (hu : YDom J u disk β) :
    ∃ (p : Pace) (f : ℋ (ℕ → TenF)) (y : ℋ (ℕ → Pair4)) (v : ℋ (ℕ → ℝ)),
      Real.exp (-P) ≤ p.θ ∧ ordinary.Dom Λ p.α ∧ Ev (y 0 = u ∧ v 0 = Λ ∧
        ∀ j, y (j + 1) = ydata (f j - g₀) (0 + L) ∧
          v (j + 1) = amplitude (v j) (tip s g₀ L (f j) - P)) ∧
      ∀ j : ℋ ℕ, Beat s g₀ L J (f j) (y j) (v j) (p.size j) := by
  obtain ⟨step, n, hn, hs, hblock⟩ := interior_step J hJ
    (cycle_lower h.cycle (by norm_cast; omega)) h.stable h.decay
  let next (p : Pair4 × ℝ) :=
    let g := step p.1 p.2
    (ydata (g - g₀) (0 + L), amplitude p.2 (tip s g₀ L g - P))
  let seq : ℋ (ℕ → Pair4 × ℝ) := Nat.rec (u, Λ) (fun _ => next)
  let y : ℋ (ℕ → Pair4) := fun j => (seq j).1
  let v : ℋ (ℕ → ℝ) := fun j => (seq j).2
  let f : ℋ (ℕ → TenF) := fun j => step (y j) (v j)
  let ok : ℋ (ℕ → Prop) := fun j => YOn J disk (y j)
  let a : ℋ (ℕ → ℝ) := fun j => yn J disk (y j)
  have apos [Cur] (j) : 0 ≤ a j := yn_pos ..
  have one (j : ℋ ℕ) (ε : ℋ ℝ) (he : Tiny ε) (ho : Ev (ok j))
      (ha : ordinary.Dom (a j) ε) (hv : ordinary.Dom (v j) ε) :
      Beat s g₀ L J (f j) (y j) (v j) ε := by
    obtain ⟨C, -, hc⟩ := hs (y j) (v j) ε he ho ha hv
    exact ⟨hc.mono fun z => z.1, hc.mono fun z => z.2.1,
      (JetDom.of_const (hc.mono fun z => z.2.2.1)).lower (by norm_cast; omega),
      SliceDom.of_const (hc.mono fun z => z.2.2.2)⟩
  have hq : Real.exp (-P) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hP)
  have est : SeamEst ok a v (Real.exp (-P)) n := by
    refine ⟨hn, hq, ?_, ?_⟩
    · intro j ε he ho ha hv
      have hg := one j ε he ho ha hv
      have hz := hg.slice _ (Ev.all (right_mem_Icc.mpr (by simpa using h.period_pos.le)))
      refine ⟨hz.has, hz.norm, ?_⟩
      have hc := (h.tip_dom hg.jet).cv_zero he.cv
      refine (hc.eventually (gt_mem_nhds (half_pos hP))).mono ?_
      intro _ hx
      change tip _ _ _ _ < P / 2 at hx
      change |amplitude _ _| ≤ _
      rw [amplitude, abs_mul, Real.abs_exp]
      gcongr
      linarith only [hx]
    · intro j ε δ he hstart
      have hb' := hblock (fun k => y (j + k)) (fun k => v (j + k)) ε δ he (fun k hk =>
        (hstart k hk).mono fun x => ⟨x.1, (le_abs_self _).trans x.2.1, x.2.2, rfl⟩)
      evt [hb']
      rw [abs_of_nonneg (apos _)]
      exact hb'
  obtain ⟨θ, hθ⟩ := SeamRate.exists hq n
  have it := est.iterate hθ ht hu.has hu.norm hb
  let p : Pace := ⟨α, θ, ht.outer, hθ.pos, hθ.lt_one⟩
  refine ⟨p, f, y, v, hθ.ge, (dom_of_le hb).trans ht.dom,
    Ev.all ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩, ?_⟩
  intro j
  have hi := Ev.forall_iff.mp it j
  exact one _ _ (p.small j) (hi.mono fun x => x.1)
    (dom_of_le (hi.mono fun x => x.2.1))
    ((dom_of_le (hi.mono fun x => x.2.2)).trans (hθ.tiny ht j).dom)

local notation "w" => (Grid.inner L)

omit h in
lemma tally_next (s : Settings) (g₀ : TenF) (L : ℝ) (f : ℕ → TenF) (j : ℕ) :
    tally s g₀ L f (j + 1) = tally s g₀ L f j + tip s g₀ L (f j) :=
  Finset.sum_range_succ _ _

private lemma fires_drift (hl : (w).ScaleShift l P) {c : ℝ}
    {f : ℕ → TenF} {v : ℕ → ℝ} (hz : v 0 = c)
    (hn : ∀ j, v (j + 1) = amplitude (v j) (tip s g₀ L (f j) - P))
    (j : ℕ) (hg : ∀ x ∈ cell 0 L, (withCosm s (v j)).law.F (f j) x = 0) :
    Fires s ((w).sh j (l + drift s g₀ L f)) c (f j) (w).bin := by
  have hv (i) : v i = amplitude c (tally s g₀ L f i - i * P) := by
    induction i with
    | zero => simp [amplitude, tally, hz]
    | succ i ih =>
      rw [hn, ih, tally_next, ← amplitude_add]
      exact congrArg _ (by price only)
  refine ⟨s.ell, tally s g₀ L f j - j * P,
    fun _ hx => (h.reg.ell _ (box_subset hx)).lower (by simp),
    ?_, (hv j) ▸ hg⟩
  intro x hx
  change (w).sh j l x + shift (j * L) (drift s g₀ L f) x = s.actual (f j) x + _
  rw [hl, h.drift_bin j hx, h.log hx]
  simp only [lap, Settings.actual, Pi.add_apply, Pi.sub_apply]
  price only

private lemma slip_drift {p : Pace} {f : ℋ (ℕ → TenF)}
    (hf : ∀ j : ℋ ℕ, JetDom 2 (f j - g₀) (cell 0 L) (p.size j)) :
    ∃ D : ℋ ℝ, ordinary.Dom D p.α ∧ Slip w p D (drift s g₀ L f) := by
  obtain ⟨D, hD⟩ := sum_decay (ε := p.α) (a := tally s g₀ L f)
    p.pos.le p.lt_one (fun j => by
      simp only [tally_next, add_sub_cancel_left]
      exact h.tip_dom (hf j))
  refine ⟨D, ?_, Ev.all (fun _ _ => h.drift_reg), ?_⟩
  · simpa [tally] using (hD 0).neg
  intro j
  refine ((JetDom.const (hD j)).add (h.lap_dom (hf j))).replace
    (Ev.all (fun hx => box_thick h.period_pos hx)) ?_ ?_
  · exact Ev.all fun _ _ =>
      (h.drift_reg.chain (contDiffAt_id.add contDiffAt_const)).sub contDiffAt_const
  · exact Ev.all fun hx => (sub_add_eq_add_sub _ _ _).trans
      (congrArg (· - D) (h.drift_bin (f := f) j hx).symm)

theorem march (hJ : 300 ≤ J) (hP : 0 < P) (hl : (w).ScaleShift l P)
    (ht : TwoTiny α β) (hb : Ev (|Λ| ≤ β))
    {u : ℋ Pair4} (hu : YDom J (u - ydata g₀ 0) disk β) :
    ∃ (p : Pace) (D : ℋ ℝ) (f : ℋ (ℕ → TenF)),
      p.Charges P Λ D ∧ Slip w p D (drift s g₀ L f) ∧
      March w J s g₀ l p Λ (drift s g₀ L f) f ∧ Ev (PairOn disk (ydata (f 0) 0) u) := by
  obtain ⟨p, f, y, v, hq, hΛ, hi, hf⟩ := h.beats hJ hP ht hb hu
  obtain ⟨D, hd, hsl⟩ := h.slip_drift (fun j => (hf j).jet)
  have hr : COn 1 g₀ (cell 0 L) := h.field_reg _ (by norm_cast; omega)
  have reg (j : ℋ ℕ) : Ev (COn 1 (f j) (cell 0 L)) :=
    ((hf j).jet.lower (show (↑(1 : ℕ) : ℕ∞) ≤ 2 by decide)).reg_of_sub (Ev.all hr)
  have hL : 0 ≤ 0 + L := by simpa using h.period_pos.le
  have entry (j : ℋ ℕ) : Ev (PairOn disk (ydata (f j) 0 - ydata g₀ 0) (y j)) := by
    evt [reg j, (hf j).entry] with r e
    exact pair_trans (pair_symm (ydata_sub r hr ⟨le_rfl, hL⟩)) e
  refine ⟨p, D, f, ⟨hq, hΛ, hd⟩, hsl, ⟨?_, ?_, fun j => (hf j).jet, fun j => (hf j).slice⟩, ?_⟩
  · exact Ev.forall_iff.mpr fun j => (hi.and (hf j).solves).mono fun e =>
      h.fires_drift hl e.1.2.1 (fun i => (e.1.2.2 i).2) _ e.2
  · have e₀ : ydata g₀ (0 + L) = ydata g₀ 0 := by
      rw [← ydata_shift, show shift L g₀ = g₀ from funext h.cycle.periodic_g]
    change Ev (∀ j, PairOn disk (ydata (f j) (0 + L)) (ydata (f (j + 1)) 0))
    refine Ev.forall_iff.mpr fun j => ?_
    evt [hi, reg j, entry (j + 1)] with hi r e
    rw [(hi.2.2 j).1, ← e₀] at e
    exact pair_symm (pair_cancel (pair_trans e (ydata_sub r hr ⟨hL, le_rfl⟩)))
  · evt [hi, entry 0] with hi e
    rw [hi.1] at e
    exact pair_cancel e

end InReady

/-!
## Grid calculus

The half-infinite grid is indexed by natural numbers **on both sides**.
Depth runs from 0 to infinity; thus in the exterior, backwards. Analytic
estimates are on fixed bins or double bins after shifting back.
-/

namespace Grid

variable {E : Type} {k : ℕ∞} (w : Grid) {x : X 4} {t : ℝ}

def times : Set ℝ :=
  match w.side with
  | .inner => Ici 0
  | .outer => Iic finish

abbrev domain := slab w.times

def depth (t : ℝ) : ℝ :=
  match w.side with
  | .inner => t
  | .outer => finish - t

def lo : ℝ :=
  match w.side with
  | .inner => 0
  | .outer => finish - 2 * w.L

abbrev hi := w.lo + 2 * w.L

abbrev wide := cell w.lo (2 * w.L)

def tick (j : ℕ) := X.cons (w.offset j) (0 : X 3)

lemma continuous_depth : Continuous w.depth := by
  rcases w with ⟨_|_, L⟩
  · exact continuous_id
  · exact continuous_const.sub continuous_id

lemma times_mem : t ∈ w.times ↔ 0 ≤ w.depth t := by
  rcases w with ⟨_|_, L⟩ <;> simp [times, depth]

lemma bin_time : t ∈ Icc w.a w.b ↔ w.depth t ∈ Icc 0 w.L := by
  rcases w with ⟨_|_, L⟩ <;> simp [depth, a, b, start, mem_Icc]
  constructor <;> intro h <;> constructor <;> price

lemma wide_time : t ∈ Icc w.lo w.hi ↔ w.depth t ∈ Icc 0 (2 * w.L) :=
  Grid.bin_time ⟨w.side, 2 * w.L⟩

lemma domain_mem : x ∈ w.domain ↔ x ∈ tube 1 ∧ 0 ≤ w.depth (x 0) := by
  rw [← times_mem]; rfl

lemma bin_mem : x ∈ w.bin ↔ w.depth (x 0) ∈ Icc 0 w.L ∧ x ∈ tube 1 := by
  rw [← bin_time]; rfl

lemma wide_mem : x ∈ w.wide ↔ w.depth (x 0) ∈ Icc 0 (2 * w.L) ∧ x ∈ tube 1 := by
  rw [← wide_time]; rfl

lemma times_closed : IsClosed w.times := by
  rcases w with ⟨_|_, L⟩
  · exact isClosed_Ici
  · exact isClosed_Iic

lemma times_lip : LipDomain w.times := by
  rcases w with ⟨_|_, L⟩
  · exact early_lip .inner
  · change LipDomain (Iic finish)
    exact .of_convex (convex_Iic _) (by rw [interior_Iic]; exact nonempty_Iio)

lemma early_sub : early w.side ⊆ w.times := by
  rcases w with ⟨_|_, L⟩
  · exact fun _ hx => hx
  · exact Iic_subset_Iic.mpr (by norm_num [finish])

lemma slab_sub : slab (early w.side) ⊆ w.domain := fun _ hx => ⟨hx.1, w.early_sub hx.2⟩

lemma closed : IsClosed w.domain := slab_closed w.times_closed

lemma thick : w.domain ⊆ closure (interior w.domain) := by
  rw [(slab_lip w.times_lip).closure_interior]
  exact subset_closure

lemma tube_sub : w.domain ⊆ tube 1 := fun _ hx => hx.1

lemma depth_add (t : ℝ) (j : ℕ) :
    w.depth (t + w.offset j) = w.depth t + j * w.L := by
  rcases w with ⟨_|_, L⟩ <;> simp [depth, offset]
  ring

lemma depth_sub (t : ℝ) (j : ℕ) :
    w.depth (t - w.offset j) = w.depth t - j * w.L := by
  rw [eq_sub_iff_add_eq, ← depth_add, sub_add_cancel]

lemma offset_zero : w.offset 0 = 0 := by cases w; unfold offset; split <;> simp

lemma offset_add (i j : ℕ) : w.offset (i + j) = w.offset i + w.offset j := by
  rcases w with ⟨_|_, L⟩ <;> simp [offset, add_mul]
  ring

lemma offset_int (j : ℕ) : ∃ i : ℤ, w.offset j = i * w.L := by
  rcases w with ⟨_|_, L⟩
  · exact ⟨j, by simp [offset]⟩
  · exact ⟨-j, by simp [offset]⟩

lemma tick_echo (j : ℕ) (x : X 4) :
    x + w.tick j = echo w.side (j * w.L) x := by rcases w with ⟨_|_, L⟩ <;> rfl

lemma sh_periodic {f : X 4 → E} (hp : Periodic f w.L) (j : ℕ) : w.sh j f = f := by
  obtain ⟨i, hi⟩ := w.offset_int j
  rw [sh, hi]; exact funext (hp.int_mul i)

lemma sh_zero (f : X 4 → E) : w.sh 0 f = f := by rw [sh, offset_zero, shift_zero]

lemma sh_add (i j : ℕ) (f : X 4 → E) : w.sh i (w.sh j f) = w.sh (i + j) f := by
  unfold sh; rw [shift_shift, offset_add]

lemma scale_shift {l : LogField} {c : ℝ} (h : GoodScale k w.L c l) :
    w.ScaleShift (l w.side) (c * w.L) := by
  intro j x
  have hj := (h.int_mul j).shift w.side x
  push_cast at hj
  change l w.side (x + w.tick j) = _
  rw [tick_echo, hj]; ring

variable (h : 0 < w.L)
include h

lemma a_lt : w.a < w.b := lt_add_of_pos_right _ h

lemma lo_lt : w.lo < w.hi := lt_add_of_pos_right _ (by positivity)

omit h in
lemma bin_wide : w.bin ⊆ w.wide := by
  intro x hx
  obtain ⟨⟨ha, hb⟩, ht⟩ := w.bin_mem.mp hx
  exact w.wide_mem.mpr ⟨⟨ha, by price⟩, ht⟩

lemma wide_geom : ∃ L, HGeom w.wide L := by
  have he : w.wide = slab (Icc w.lo w.hi) := by ext; exact and_comm
  have hr : LipDomain w.wide := by
    rw [he]; exact slab_lip (lipDomain_Icc (w.lo_lt h))
  exact hr.hGeom box_compact.isBounded

lemma maps_wide (j : ℕ) : MapsTo (· + w.tick j) w.wide w.domain := by
  intro x hx
  obtain ⟨⟨ha, _⟩, ht⟩ := w.wide_mem.mp hx
  refine w.domain_mem.mpr ⟨tick_tube.mpr ht, ?_⟩
  dsimp only
  rw [tick, tick_time, depth_add]
  positivity

lemma maps_bin (j : ℕ) : MapsTo (· + w.tick j) w.bin w.domain :=
  (w.maps_wide h j).mono_left w.bin_wide

lemma cover (hx : x ∈ w.domain) : ∃ j, ∃ y ∈ w.bin, x = y + w.tick j := by
  obtain ⟨ht, hx⟩ := w.domain_mem.mp hx
  obtain ⟨j, ha, hb⟩ := block_index h hx
  refine ⟨j, x - w.tick j, w.bin_mem.mpr ⟨?_, tick_back.mpr ht⟩, (sub_add_cancel ..).symm⟩
  rw [Pi.sub_apply, tick, X.cons_zero, depth_sub]
  constructor <;> price

lemma cover_near (hx : x ∈ w.domain) :
    ∃ j, ∀ᶠ y in 𝓝[w.domain] x, y - w.tick j ∈ w.wide := by
  obtain ⟨_, hd⟩ := w.domain_mem.mp hx
  have hc := (w.continuous_depth.comp (continuous_apply 0)).continuousAt (x := x)
  have hw {y} (hy : y ∈ w.domain) (j : ℕ) (ha : j * w.L ≤ w.depth (y 0))
      (hb : w.depth (y 0) < j * w.L + 2 * w.L) : y - w.tick j ∈ w.wide := by
    refine w.wide_mem.mpr ⟨?_, tick_back.mpr hy.1⟩
    rw [Pi.sub_apply, tick, X.cons_zero, depth_sub]
    constructor <;> price
  rcases lt_or_ge (w.depth (x 0)) w.L with hr|hr
  · have hb : w.depth (x 0) < (0 : ℕ) * w.L + 2 * w.L := by price
    refine ⟨0, eventually_nhdsWithin_iff.mpr
      ((hc.eventually (gt_mem_nhds hb)).mono fun y hy hz => hw hz 0 ?_ hy)⟩
    simpa using (w.domain_mem.mp hz).2
  · obtain ⟨j, ha, hb⟩ := block_index h (sub_nonneg.mpr hr)
    have ha' : j * w.L < w.depth (x 0) := by price
    have hb' : w.depth (x 0) < j * w.L + 2 * w.L := by price
    exact ⟨j, eventually_nhdsWithin_iff.mpr
      ((hc.eventually (Ioo_mem_nhds ha' hb')).mono fun _ hy hz => hw hz j hy.1.le hy.2)⟩

omit h
lemma depth_abs (t : ℝ) (ht : t ∈ w.times) : |t| ≤ w.depth t + 1 := by
  rw [times_mem] at ht
  rcases w with ⟨_|_, L⟩ <;> simp only [depth, finish] at * <;> price

lemma depth_min (t : ℝ) :
    ∃ r ∈ Icc t (t + 1), ∀ s ∈ Icc t (t + 1), w.depth s ∈ Icc (w.depth r) (w.depth r + 1) := by
  rcases w with ⟨_|_, L⟩
  · exact ⟨t, ⟨le_rfl, by price⟩, fun _ hs => hs⟩
  · refine ⟨t + 1, ⟨by price, le_rfl⟩, ?_⟩
    simp only [depth]
    rintro s ⟨ha, hb⟩
    constructor <;> price

lemma cover_unit (hl : 2 ≤ w.L) (ht : Icc t (t + 1) ⊆ early w.side) :
    ∃ j : ℕ, |t| ≤ (j + 2 : ℝ) * w.L ∧
      MapsTo (· - w.tick j) (slab (Icc t (t + 1))) w.wide := by
  obtain ⟨r, hr, hmin⟩ := w.depth_min t
  have hu := ht.trans w.early_sub
  obtain ⟨j, ha, hb⟩ := block_index (L := w.L) (by price) (w.times_mem.mp (hu hr))
  have hlt : t ∈ Icc t (t + 1) := ⟨le_rfl, by price⟩
  refine ⟨j, ?_, ?_⟩
  · price [(hmin t hlt).2, w.depth_abs _ (hu hlt)]
  intro x hx
  dsimp only
  obtain ⟨hc, hd⟩ := hmin _ hx.2
  refine w.wide_mem.mpr ⟨?_, tick_back.mpr hx.1⟩
  rw [Pi.sub_apply, tick, X.cons_zero, depth_sub]
  constructor <;> linarith only [ha, hb, hc, hd, hl]

lemma split_time (ht : t ∈ Icc w.lo w.hi) :
    t ∈ Icc w.a w.b ∨ t - w.offset 1 ∈ Icc w.a w.b := by
  obtain ⟨ha, hb⟩ := w.wide_time.mp ht
  rw [bin_time, bin_time, depth_sub]
  rcases le_or_gt (w.depth t) w.L with hh|hh
  · exact Or.inl ⟨ha, hh⟩
  · right; constructor <;> price

lemma split_wide (hx : x ∈ w.wide) : x ∈ w.bin ∨ x - w.tick 1 ∈ w.bin := by
  rcases w.split_time hx.1 with ht|ht
  · exact Or.inl ⟨ht, hx.2⟩
  · exact Or.inr ⟨ht, tick_back.mpr hx.2⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {g : X 4 → E}

include h

lemma sh_reg (hg : COn k g w.domain) (j : ℕ) : COn k (w.sh j g) w.wide :=
  fun _ hx => (shift_cAt_iff ..).mpr (hg _ (w.maps_wide h j hx))

lemma extend [FiniteDimensional ℝ E] {n : ℕ} (hn : 4 < 2 * n)
    (hg : ∀ j, HOn n (w.sh j g) w.wide) :
    ∃ f, (∀ x, HAt n f x) ∧ EqOn f g w.domain := by
  obtain ⟨L, hL⟩ := w.wide_geom h
  refine extend_HNear (hNear_iff.mpr ?_) w.closed hn
  intro x hx
  obtain ⟨j, hj⟩ := w.cover_near h hx
  let u := hExt w.wide L (w.sh j g)
  have hu : HOn n (fun y => u (y - w.tick j)) univ := by
    have hu : HOn n u univ := (hg j).mem.extend_high hL hn
    simpa only [one_smul, sub_eq_add_neg] using
      hu.affine (s := univ) (b := -w.tick j) one_ne_zero (fun _ _ => trivial)
  refine ⟨_, hu.hAt univ_mem, hj.mono fun y hy => ?_⟩
  apply Eq.symm
  exact ((hg j).eq_extend hL hn hy).trans (congrArg g (sub_add_cancel ..))

end Grid

/-! ### Compactness modulo periods -/

section

variable {L : ℝ} {x : ℋ (X 4)} {y : X 4}

/-- Limit after shifting by some number of periods. -/
def Center (L : ℝ) (x : ℋ (X 4)) (y : X 4) :=
  ∃ n : ℋ ℤ, Cv (x - X.cons (n * L) 0) y

lemma Center.tail (h : Center L x y) : Cv (X.tail x) y.tail := by
  obtain ⟨n, h⟩ := h
  simpa only [X.tail_sub, X.tail_cons, sub_zero] using h.post X.continuous_tail.continuousAt

lemma Center.rad_cv (h : Center L x y) : Cv (rad x) (rad y) :=
  h.tail.post continuous_len.continuousAt

lemma center_tube (hl : 0 < L) (hx : Ev (x ∈ tube 1)) :
    ∃ y ∈ tube 1, Center L x y := by
  have h : Ev (∃ n : ℤ, x - X.cons (n * L) 0 ∈ cell 0 L) :=
    hx.mono fun hx => by
      obtain ⟨n, y, hy, e⟩ := cover_int hl 0 hx
      exact ⟨n, by simpa only [e, add_sub_cancel_right]⟩
  obtain ⟨n, hn⟩ := Ev.exists_iff.mp h
  obtain ⟨y, hy, cv⟩ := exists_cv_mem box_compact hn
  exact ⟨y, hy.2, n, cv⟩

lemma center_cons {t : ℋ ℝ} {t₀ : ℝ} {z : ℋ (X 3)} {z₀ : X 3} {n : ℋ ℤ}
    (ht : Cv (t - n * L) t₀) (hz : Cv z z₀) :
    Center L (X.cons t z) (X.cons t₀ z₀) :=
  ⟨n, by simpa only [← X.cons_sub, sub_zero] using
    Cv.post (ht.prodMk_nhds hz) X.continuous_cons.continuousAt⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞} {f : X 4 → E}

lemma Center.jet (h : Center L x y) (hp : Periodic f L) (hr : CAt k f y) :
    CvJet k f x f y := by
  obtain ⟨n, cv⟩ := h
  apply (CvJet.translate_iff (Ev.all (sub_add_cancel _ (X.cons (n * L) 0)))).mp
  exact (CvJet.fixed hr cv).congr (Ev.all (.of_forall (hp.int_mul n))) .rfl

end

/-! ### Jet and Sobolev bounds on grids -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞} {n : ℕ} {a t : ℋ ℝ} {x : ℋ (X 4)}
    {U V : ℋ (Set (X 4))} {f g : ℋ (X 4 → E)}

lemma JetDom.shift (h : JetDom k f U a)
    (hm : Ev (MapsTo (· + X.cons t 0) V U)) : JetDom k (ER.shift t f) V a :=
  fun _ hx => Flat.translate (h _ ((hm.and hx).mono fun z => z.1 z.2))

lemma flat_unshift (h : Flat k (shift t f) (x - X.cons t 0) a) : Flat k f x a := by
  have h' : Flat k (shift (-t) (shift t f)) x a :=
    Flat.translate (by simpa only [tick_neg, ← sub_eq_add_neg])
  simpa only [shift_neg_cancel] using h'

namespace Grid

variable (w : Grid) {p : Pace} {j : ℋ ℕ}

lemma jet_wide (h : ∀ j : ℋ ℕ, JetDom k (w.sh j f) w.bin (p.size j)) :
    JetDom k (w.sh j f) w.wide (p.size j) := by
  intro x hx
  rcases Ev.or_iff.mp (hx.mono w.split_wide) with hx|hx
  · exact h j x hx
  have hv : JetDom k (w.sh 1 (w.sh j f)) w.bin (p.size j) := by
    simp only [w.sh_add, add_comm (1 : ℕ)]
    exact (h _).trans (p.next _)
  exact flat_unshift (hv _ hx)

lemma slice_wide [FiniteDimensional ℝ E]
    (h : ∀ j : ℋ ℕ, SliceDom n (w.sh j f) disk w.a w.b (p.size j)) :
    SliceDom n (w.sh j f) disk w.lo w.hi (p.size j) := by
  intro t ht
  rcases Ev.or_iff.mp (ht.mono w.split_time) with ht|ht
  · exact h j t ht
  have hv : SliceDom n (w.sh 1 (w.sh j f)) disk w.a w.b (p.size j) := by
    simp only [w.sh_add, add_comm (1 : ℕ)]
    exact (h _).trans (p.next _)
  simpa only [show ∀ g, w.sh 1 g = shift (w.offset 1) (g : X 4 → E) from fun _ => rfl,
    ydata_shift, sub_add_cancel] using hv _ ht

lemma cover_ev (hl : 0 < w.L) (hx : Ev (x ∈ w.domain)) :
    ∃ j : ℋ ℕ, Ev (x - w.tick j ∈ w.bin) := by
  refine Ev.exists_iff.mp (show Ev (∃ j, x - w.tick j ∈ w.bin) from ?_)
  evt [hx]
  obtain ⟨j, y, hy, he⟩ := w.cover hl hx
  exact ⟨j, by simpa only [he, add_sub_cancel_right]⟩

lemma jet_global (hl : 0 < w.L)
    (h : ∀ j : ℋ ℕ, JetDom k (w.sh j f) w.bin a) :
    JetDom k f w.domain a := by
  intro x hx
  obtain ⟨j, hj⟩ := w.cover_ev hl hx
  exact flat_unshift (h j _ hj)

lemma jet_uniform (hl : 0 < w.L)
    (h : ∀ j : ℋ ℕ, JetDom k (w.sh j f) w.bin (p.size j)) :
    JetDom k f w.domain p.α :=
  w.jet_global hl fun j => (h j).trans (p.dom j)

end Grid

lemma periodic_jet {f : X 4 → E} {L : ℝ}
    (hl : 0 < L) (hp : Periodic f L) (hr : COn k f (tube 1)) :
    JetDom k f (tube 1) 1 := by
  intro x hx
  obtain ⟨y, hy, c⟩ := center_tube hl hx
  exact (c.jet hp (hr y hy)).sym

lemma near_jets {D : Set (X 4)}
    (ha : Tiny a) (h : JetDom n (f - g) D a) (hr : Ev (COn n g D))
    {ε : ℝ} (he : 0 < ε) :
    Ev (∀ x ∈ D, ∀ w : List (Fin 4), w.length ≤ n →
      ‖pds w f x - pds w g x‖ ≤ ε) := by
  refine Ev.forall_imp.mpr fun x hx => Ev.forall_words fun w hw => ?_
  have hn : (w.length : ℕ∞) ≤ n := by exact_mod_cast hw
  have cv := ((h x hx).bound' hn).cv_zero ha.cv
  have hv : Ev (‖pds w (f - g) x‖ ≤ ε) := cv.norm.eventually (ge_mem_nhds (by rwa [norm_zero]))
  evt [hv, hx, hr, h.reg_of_sub hr] with hv hx hg hf
  rw [← pds_sub w ((hf x hx).lower hn) ((hg x hx).lower hn)]
  exact hv

end

section

variable {w : Grid} {p : Pace} {P : ℝ} {Λ D : ℋ ℝ}
  {d : ℋ ScalF} {j : ℋ ℕ}

namespace Slip

lemma wide (h : Slip w p D d) (j : ℋ ℕ) :
    JetDom ⊤ (fun x => w.sh j d x - D) w.wide (p.size j) :=
  w.jet_wide (f := fun x => d x - D) h.error

lemma uniform (h : Slip w p D d) (hl : 0 < w.L) (hc : p.Charges P Λ D) :
    JetDom ⊤ d w.domain p.α :=
  (JetDom.const hc.height).of_sub (w.jet_uniform hl h.error)

end Slip

namespace Pace.Charges

lemma small_height (hc : p.Charges P Λ D) : Cv D 0 := hc.height.cv_zero p.tiny.cv

lemma exp_dom (hc : p.Charges P Λ D) (j : ℋ ℕ) :
    ordinary.Dom (amplitude Λ (D - j * P)) (p.size j) := by
  have hq : ordinary.Dom (Real.exp (-P) ^ j) (p.θ^j) := by
    apply dom_of_le
    exact Ev.all (by
      intro
      rw [abs_of_pos (by positivity : 0 < Real.exp (-P) ^ j)]
      exact pow_le_pow_left₀ (by positivity) hc.ge _)
  have hq' : ordinary.Dom (Real.exp (-P) ^ j) 1 := by
    apply hq.trans
    apply dom_of_le
    exact Ev.all (by
      intro
      rw [abs_of_pos (pow_pos p.pos j)]
      exact pow_le_one₀ p.pos.le p.lt_one.le)
  have he : ordinary.Dom (Real.exp (2 * D)) 1 := Cv.dom (hc.small_height.const_mul 2).rexp
  have h := hc.cosm.mul_real (he.mul_real (hq.mul_real hq'))
  simp only [mul_one, one_mul] at h
  apply h.congr
  evt []
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  unfold amplitude; ring_nf

end Pace.Charges
end

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Full tracking norm: Sobolev and classical error. -/
structure Trail (w : Grid) (p : Pace) (n : ℕ) (f : ℋ (X 4 → E)) : Prop where
  jets (j : ℋ ℕ) : JetDom (n - 3 : ℕ) (w.sh j f) w.wide (p.size j)
  sob (j : ℋ ℕ) : HDom n (w.sh j f) w.wide (p.size j)

variable {n : ℕ} {w : Grid} {p : Pace} {f : ℋ (X 4 → E)}

namespace Trail

lemma clm (hf : Trail w p n f) (A : E →L[ℝ] F) : Trail w p n (A ∘ f) :=
  ⟨fun j => (hf.jets j).clm A, fun j => (hf.sob j).hClm A⟩

lemma uniform (h : Trail w p n f) (hl : 0 < w.L) :
    JetDom (n - 3 : ℕ) f w.domain p.α :=
  w.jet_uniform hl fun j => (h.jets j).mono (Ev.all (fun hx => w.bin_wide hx))

end Trail

abbrev coat (d : ScalF) (f : X 4 → E) (x : X 4) := Real.exp (2 * d x) • f x

lemma coat_jet {d e : ℋ ScalF} {g : ℋ (X 4 → E)} {U : Set (X 4)} {k : ℕ∞} {a : ℋ ℝ}
    (hd : JetDom k (d - e) U a) (hf : JetDom k (f - g) U a) (ha : Tiny a)
    (he : JetDom k e U 1) (hg : JetDom k g U 1) :
    JetDom k (coat d f - coat e g) U a :=
  JetDom.smooth_sub (f := fun x => (d x, f x)) (g := fun x => (e x, g x))
    (q := fun z => Real.exp (2 * z.1) • z.2)
    (hd.prod hf) (he.prod hg) ha
    (fun _ => (contDiffAt_const.mul contDiffAt_fst).exp.smul contDiffAt_snd)

lemma coat_sob {d e : ℋ ScalF} {g : ℋ (X 4 → E)} {U : Set (X 4)} {a : ℋ ℝ}
    {L : ℝ} (hl : HGeom U L) (hc : IsCompact U) (hn : 3 ≤ n)
    (hd : JetDom n (d - e) U a) (hf : HDom n (f - g) U a) (ha : Tiny a)
    (he : JetDom n e U 1) (hg : HDom n g U 1) :
    HDom n (coat d f - coat e g) U a := by
  let q (x : ℝ) := Real.exp (2 * x)
  have hq {k : ℕ∞} (x) : CAt k q x := (contDiffAt_const.mul contDiffAt_id).exp
  have herr := (hd.smooth_sub he ha hq).hDom hc
  have hfac := ((he.of_sub (hd.trans ha.cv.dom)).smooth hq).hDom hc
  have h₁ := hfac.hSmul_field hf hl (by omega)
  have h₂ := herr.hSmul_field hg hl (by omega)
  simp only [one_mul, mul_one] at h₁ h₂
  refine (h₁.add h₂).hEq ?_
  evt []
  intro x _
  dsimp [coat, q]
  rw [smul_sub, sub_smul]
  abel

namespace Trail

variable {d : ℋ ScalF} {g : X 4 → E} {P : ℝ} {Λ D : ℋ ℝ}
  (hf : Trail w p n (f - g)) (hl : 0 < w.L) (hp : Periodic g w.L) (hg : COn n g (tube 1))
  (hc : p.Charges P Λ D) (hd : Slip w p D d)

include hf hl hp hg hc hd

lemma coat_uniform : JetDom (n - 3 : ℕ) (coat d f - g) w.domain p.α := by
  have h₀ : JetDom (n - 3 : ℕ) g w.domain 1 :=
    ((periodic_jet hl hp hg).mono (Ev.all fun hx => hx.1)).lower (by norm_cast; omega)
  have he : JetDom (n - 3 : ℕ) (d - 0) w.domain p.α := by
    simp only [sub_zero]; exact (hd.uniform hl hc).lower le_top
  have eq : coat 0 g = g := by ext; simp [coat]
  simpa only [eq] using coat_jet he (hf.uniform hl) p.tiny .zero h₀

lemma coated (hn : 3 ≤ n) :
    Trail w p n (coat d f - Real.exp (2 * D) • g) := by
  have base (j : ℋ ℕ) : JetDom n (w.sh j g) w.wide 1 :=
    (periodic_jet hl hp hg).shift (Ev.all fun hx => tick_tube.mpr hx.2)
  have hei := hc.small_height.dom
  obtain ⟨L, hL⟩ := w.wide_geom hl
  constructor
  · intro j
    exact coat_jet (d := w.sh j d) (e := fun _ => D) (f := w.sh j f) (g := w.sh j g)
      ((hd.wide j).lower le_top) (hf.jets j) (p.small j)
      (.const hei) ((base j).lower (by norm_cast; omega))
  · intro j
    exact coat_sob (d := w.sh j d) (e := fun _ => D) (f := w.sh j f) (g := w.sh j g)
      hL box_compact hn ((hd.wide j).lower le_top) (hf.sob j) (p.small j) (.const hei)
      ((base j).hDom box_compact)

end Trail
end

namespace Pace

variable (p : Pace)

def rate (L : ℝ) := -(Real.log p.θ)/L

lemma rate_pos {L : ℝ} (hl : 0 < L) : 0 < p.rate L :=
  div_pos (neg_pos.mpr (Real.log_neg p.pos p.lt_one)) hl

lemma rate_pow {L : ℝ} (hl : 0 < L) (j : ℕ) :
    Real.exp (-p.rate L * (j * L)) = p.θ ^ j := by
  rw [rate, show -(-(Real.log p.θ)/L) * (j * L) = j * Real.log p.θ by field_simp,
    Real.exp_nat_mul, Real.exp_log p.pos]

end Pace

/-- The required unit-slab convergence estimate, even with constant one
(for infinitesimal launches). -/
lemma Trail.unit {w : Grid} {p : Pace} {J : ℕ} {f : ℋ GField} (h : Trail w p J f)
    (hl : 2 ≤ w.L) :
    Ev (∀ t : ℝ, Icc t (t + 1) ⊆ early w.side →
      Cyl.Bound J f (slab (Icc t (t + 1))) (1 * Real.exp (-p.rate w.L * |t|))) := by
  refine Ev.forall_imp.mpr fun t ht => ?_
  obtain ⟨j, hj⟩ := Ev.exists_iff.mp (ht.mono (w.cover_unit hl))
  let U : ℋ (Set (X 4)) := slab (Icc t (t + 1))
  have hm : Ev (MapsTo (· + X.cons (-w.offset j) 0) U w.wide) := by
    simp only [tick_neg, ← sub_eq_add_neg]; exact hj.mono fun z => z.2
  have h₁ : HDom J f U (p.size j) := by
    have hs : HDom J (shift (-w.offset j) (shift (w.offset j) f)) U (p.size j) :=
      (h.sob j).hTranslate hm
    simpa only [shift_neg_cancel] using hs
  have h₂ : JetDom (J - 3 : ℕ) f U (p.size j) := by
    simpa only [Grid.sh, shift_neg_cancel] using (h.jets j).shift hm
  have hex : ∃ C : ℝ, 1 ≤ C ∧ Ev (hNorm J f U ≤ C * p.size j ∧
      JetsBd (J - 3 : ℕ) f U (C * p.size j)) := by
    apply of_huge
    intro c hc
    exact ((hc.bound h₁.hNormDom (p.size_pos j)).mono fun h => (le_abs_self _).trans h).and
      (h₂.bd hc (p.size_pos j))
  obtain ⟨C, -, hc⟩ := hex
  have cv : Cv (C * p.α) 0 := by simpa using p.tiny.cv.const_mul C
  have hp : Ev (C * p.α ≤ p.θ ^ 2) := cv.eventually (ge_mem_nhds (pow_pos p.pos _))
  have hl' : 0 < w.L := by price
  evt [hj, hc, hp, h₁.hHas] with hj hc hp hr
  have he : C * p.size j ≤ 1 * Real.exp (-p.rate w.L * |t|) := calc
    _ ≤ p.θ ^ (j + 2) := by
      rw [Pace.size, ← mul_assoc, pow_add, mul_comm (p.θ ^ j)]
      exact mul_le_mul_of_nonneg_right hp (pow_pos p.pos j).le
    _ ≤ _ := by
      rw [← p.rate_pow hl', one_mul, Real.exp_le_exp]
      price only [hj.1, p.rate_pos hl']
  exact ⟨hr, hc.1.trans he, fun x hx v hv =>
    (hc.2.bound _ (by exact_mod_cast hv) x hx).trans he⟩

lemma Trail.to_past {L : ℝ} {p : Pace} {J : ℕ} {f : ℋ GField} {g : GField}
    (h : Trail (Grid.outer L) p J (f - g))
    (hl : 2 ≤ L) (hJ : 4 ≤ J) (hg : COn 1 g (tube 1)) :
    Ev (∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ x ∈ tube 1, x 0 ≤ T →
      ∀ w : List (Fin 4), w.length ≤ 1 → ‖pds w f x - pds w g x‖ ≤ ε) := by
  have hl' : 0 < L := by price
  have hr : Ev (COn (↑(1 : ℕ)) f (Grid.outer L).domain) :=
    ((h.uniform hl').lower (by norm_cast; omega)).reg_of_sub (Ev.all fun x hx => hg x hx.1)
  evt [hr, h.unit hl] with hr hu
  intro ε he
  refine ⟨min (-2) (Real.log ε / p.rate L), ?_⟩
  intro x hx ht w hw
  obtain ⟨ht, ht'⟩ := le_min_iff.mp ht
  have hd : x ∈ (Grid.outer L).domain := ⟨hx, show x 0 ≤ finish by unfold finish; price⟩
  have hbox := hu (x 0) (fun z hz => show z ≤ 0.49 by price only [hz.2, ht])
  have hmem : x ∈ slab (Icc (x 0) (x 0 + 1)) := ⟨hx, ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩⟩
  have hw' : (w.length : ℕ∞) ≤ 1 := by exact_mod_cast hw
  rw [← pds_sub w ((hr x hd).lower hw') ((hg x hx).lower hw')]
  refine (hbox.partials x hmem w (by omega)).trans ?_
  rw [one_mul, ← Real.exp_log he, Real.exp_le_exp]
  change -p.rate L * |x 0| ≤ _
  rw [le_div_iff₀ (p.rate_pos hl')] at ht'
  rw [abs_of_nonpos (by price : x 0 ≤ 0), neg_mul_neg, mul_comm]
  exact ht'

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow
