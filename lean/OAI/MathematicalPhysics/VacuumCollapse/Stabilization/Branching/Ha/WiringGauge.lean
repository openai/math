module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBox
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeRegularity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Wire gauges

Basic properties of the gauges for channel profiles and signals.

* Time-periodic `Profile` is bounded in the isotropic gauge.
* `Score`, `Setup.iso`, box estimates and componentwise unpacking.
* `Setup.Approx`, locus/support lemmas.
* Signal gauges (`Wiring.level`, `Wiring.slotsOn`) and box decomposition.

For instance synthesis on `Sheet` use
`set_option synthInstance.maxSize 2048`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching

open _root_.Filter _root_.Set SmoothBranching.Ultra SmoothBranching.Micro
open SmoothBranching.Ground (Iso)
open scoped Topology ENat Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

set_option synthInstance.maxSize 2048

variable {E : Type*} {k k' : ℕ} {P r : ℝ}

private theorem move_sp (z : V 4) (t : ℝ) (x : V 3) :
    sp (z + tx t x) = sp z + x := by
  change sp z + sp (tx t x) = _
  rw [sp_tx]

theorem Profile.iso [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Ground E}
    (h : Profile k f) (hp : Function.Periodic f P) (hP : 0 < P) :
    (Iso k univ).mem f := by
  let j (z : V 4) (i : Fin (k+1)) := iteratedFDeriv ℝ i f.uncurry z
  have hj : Continuous j :=
    continuous_pi fun i => h.cd.continuous_iteratedFDeriv
      (by exact_mod_cast Nat.le_of_lt_succ i.isLt)
  let K := (fun p => tx p.1 p.2) '' (Icc 0 (0+P) ×ˢ cube)
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_cube).image (continuous_fst.tx continuous_snd)
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hj.continuousOn
  refine ⟨max 0 C, ?_⟩
  change Gauge.ofNorm.cube k {z : V 4 | z 0 ∈ univ} f.uncurry _
  rw [show {z : V 4 | z 0 ∈ univ} = univ from rfl, Gauge.cube_ofNorm_iff,
    axBound_iff_of_contDiffOn zero_lt_one zero_lt_one convex_univ
      (.inl isOpen_univ) h.cd.contDiffOn]
  refine ⟨le_max_left .., ?_⟩
  intro i hi z _
  rw [iteratedFDerivWithin_univ, one_pow, div_one]
  obtain ⟨m,hm⟩ := (existsUnique_add_zsmul_mem_Ico hP (z 0) 0).exists
  obtain ⟨n,hn⟩ := cube_shift (sp z)
  let a := tx (m • P) (grid n)
  have hz : z + a ∈ K := by
    refine ⟨((z+a) 0, sp (z+a)), ⟨?_,?_⟩, tx_sp (z+a)⟩
    · simpa only [a, Pi.add_apply, tx_zero] using Ico_subset_Icc_self hm
    · simpa only [a, move_sp] using hn
  have e : (fun w => f.uncurry (w+a)) = f.uncurry := by
    funext w
    dsimp only [a]
    rw [Ground.uncurry, Pi.add_apply, move_sp, tx_zero, hp.zsmul, h.per]
    rfl
  rw [← e, iteratedFDeriv_comp_add_right]
  exact (norm_le_pi_norm (j (z+a)) ⟨i,Nat.lt_succ_of_le hi⟩).trans
    ((hC _ hz).trans (le_max_right ..))

theorem Setup.iso_valid : (Setup.iso k).Valid :=
  Gauge.pi_valid fun _ => Ground.Iso_valid

theorem Setup.iso_of_le {w : ℕ → Ground Setup.Wire}
    (h : Setup.iso k w r) (hle : k' ≤ k) : Setup.iso k' w r :=
  ⟨h.1,fun i => Ground.Iso_of_le (h.2 i) hle⟩

theorem slotsGauge_valid [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    (slotsGauge (E := E)).Valid :=
  Gauge.pi_valid fun _ => Gauge.pi_valid fun _ => Gauge.ofNorm_valid

theorem Score_valid : (Score k).Valid :=
  Setup.iso_valid.prod (Ground.Iso_valid.prod
    ((Gauge.pi_valid fun _ => Gauge.ofNorm_valid).prod slotsGauge_valid))

theorem score_of_le {w : Sheet} (h : Score k w r) (hle : k' ≤ k) : Score k' w r :=
  ⟨Setup.iso_of_le h.1 hle,Ground.Iso_of_le h.2.1 hle,h.2.2⟩

private theorem mem_prod {F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {p : Gauge E} {q : Gauge F} {x : E × F}
    (hp : p.Valid) (hq : q.Valid) (h : p.mem x.1) (h' : q.mem x.2) :
    (p.prod q).mem x :=
  let ⟨_,h⟩ := h
  let ⟨_,h'⟩ := h'
  ⟨_,hp.mono h (le_max_left ..),hq.mono h' (le_max_right ..)⟩

section
variable [AddCommGroup E] [Module ℝ E] {p : Gauge E}

private theorem mem_pi {ι : Type*} {f : ι → E} {s : Set ι}
    (hp : p.Valid) (h : ∀ i, p.mem (f i))
    (hs : s.Finite) (he : ∀ i, ∃ j ∈ s, f j = f i) :
    (Gauge.pi fun _ => p).mem f := by
  obtain ⟨C,hC⟩ := (hs.image (p.norm ∘ f)).exists_le
  refine ⟨max 0 C, le_max_left .., ?_⟩
  intro i
  obtain ⟨j,hj,hji⟩ := he i
  exact hp.mono (hp.self (h i)) ((hC _ ⟨j,hj,congrArg p.norm hji⟩).trans (le_max_right ..))

private theorem mem_pi_tail {f : ℕ → E} (hp : p.Valid) (h : ∀ i, p.mem (f i))
    (a : ℕ) (he : ∀ i, a ≤ i → f i = f a) : (Gauge.pi fun _ => p).mem f :=
  mem_pi hp h (finite_Iic a) fun i => (le_total i a).elim
    (fun h => ⟨i,h,rfl⟩) (fun h => ⟨a,mem_Iic.mpr le_rfl,(he i h).symm⟩)

private theorem mem_pi_periodic {f : ℤ → E} (hp : p.Valid) (h : ∀ i, p.mem (f i))
    {a : ℤ} (ha : 0 < a) (he : Function.Periodic f a) :
    (Gauge.pi fun _ => p).mem f := by
  apply mem_pi hp h (finite_Ico 0 (0+a))
  intro i
  obtain ⟨m,hm⟩ := (existsUnique_add_zsmul_mem_Ico ha i 0).exists
  exact ⟨_,hm,he.zsmul m i⟩

end

theorem Setup.Valid.mem_slots [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Setup} {w : Slots E} (h : s.Valid P w) (hp : s.Periodic P) :
    slotsGauge.mem w :=
  mem_pi_periodic (Gauge.pi_valid fun _ => Gauge.ofNorm_valid)
    (fun n => mem_pi_tail Gauge.ofNorm_valid (fun _ => ⟨_,le_rfl⟩) s.na
      fun i hi => (h.2 n i hi).trans (h.2 n _ le_rfl).symm)
    (Int.natCast_pos.mpr hp.reps_pos) h.1

theorem Setup.Smooth.iso {s : Setup} (h : s.Smooth k) (hp : s.Periodic P)
    {pad : ℝ} (ht : s.Timed pad) : (Setup.iso k).mem s.wires := by
  let n := s.nx+s.nc+s.na
  refine mem_pi_tail Ground.Iso_valid
    (fun i => (h.wires i).iso (hp.wires i) hp.pos) n ?_
  intro i hi
  have tail j (hj : n ≤ j) : s.wires j = fun t x => (s.localS t x,0) := by
    obtain ⟨a,b⟩ := ht.zeroX j (by omega)
    obtain ⟨c,d⟩ := ht.zeroC j (by omega)
    obtain ⟨e,f⟩ := ht.zeroA j (by omega)
    unfold Setup.wires
    rw [a,b,c,d,e,f]
    rfl
  rw [tail i hi, tail n le_rfl]

theorem Setup.RightI.iso {s : Setup} (h : s.RightI k P) : (Setup.iso k).mem s.wires :=
  let ⟨_,_,ht⟩ := h.timed
  h.smooth.iso h.periodic ht

theorem Setup.RightE.iso {s : Setup} (h : s.RightE k P) : (Setup.iso k).mem s.wires :=
  let ⟨_,_,ht⟩ := h.timed
  h.smooth.iso h.periodic ht

theorem Shape.score {s : Scene} (h : Shape k s) (hp : s.Periodic P) :
    (Score k).mem s.sheet := by
  obtain ⟨_,_,ht⟩ := h.timed
  have hp' := hp.setup
  have h₁ := (Gauge.pi_valid (ι := ℤ) fun _ => Gauge.ofNorm_valid (E := ℝ))
  have h₂ := h₁.prod (slotsGauge_valid (E := ℝ))
  refine mem_prod Setup.iso_valid (Ground.Iso_valid.prod h₂)
    (h.smooth.setup.iso hp' ht.setup) ?_
  refine mem_prod Ground.Iso_valid h₂ (h.smooth.paint.wires.iso hp.wires hp'.pos) ?_
  exact mem_prod h₁ slotsGauge_valid
    (mem_pi_periodic Gauge.ofNorm_valid (fun _ => ⟨_,le_rfl⟩)
      (Int.natCast_pos.mpr hp'.reps_pos) hp.bias)
    (hp.xi.mem_slots hp')

/-! ### Supports -/

variable {z : V 4}

theorem footprint_periodic [Zero E] {f : Ground E} (hp : Function.Periodic f P) (m : ℤ) :
    z + tx (m * P) 0 ∈ footprint f ↔ z ∈ footprint f := by
  let H : V 4 ≃ₜ V 4 := Homeomorph.addRight (tx (m * P) 0)
  set S := Function.support f.uncurry
  have he : H ⁻¹' S = S := by
    ext y
    change f.uncurry (y + tx (m*P) 0) ≠ 0 ↔ f.uncurry y ≠ 0
    rw [Ground.uncurry, Pi.add_apply, move_sp, tx_zero, ← zsmul_eq_mul, hp.zsmul m (y 0), add_zero]
    rfl
  change z ∈ H ⁻¹' closure S ∧ sp (z + tx (m*P) 0) ∈ cube ↔ _
  rw [H.preimage_closure, he, move_sp, add_zero]
  rfl

namespace Setup

variable {s t : Setup} {ε : ℝ}

theorem sensors_eq (s : Setup) : s.sensors = s.Xsensors ∪ s.Csensors ∪ s.Asensors := by
  rw [sensors, iUnion_union_distrib, iUnion_union_distrib]
  rfl

theorem senders_eq (s : Setup) : s.senders = s.Xsenders ∪ s.Csenders ∪ s.Asenders := by
  rw [senders, iUnion_union_distrib, iUnion_union_distrib]
  rfl

theorem Periodic.sensors (h : s.Periodic P) (m : ℤ) :
    z + tx (m * P) 0 ∈ s.sensors ↔ z ∈ s.sensors := by
  simp only [Setup.sensors, mem_iUnion, mem_union]
  refine exists_congr fun i => or_congr (or_congr ?_ ?_) ?_
  · exact footprint_periodic (h.recvX i) m
  · exact footprint_periodic (h.recvC i) m
  · exact footprint_periodic (h.recvA i) m

theorem Periodic.senders (h : s.Periodic P) (m : ℤ) :
    z + tx (m * P) 0 ∈ s.senders ↔ z ∈ s.senders := by
  simp only [Setup.senders, mem_iUnion, mem_union]
  refine exists_congr fun i => or_congr (or_congr ?_ ?_) ?_
  · exact footprint_periodic (h.sendX i) m
  · exact footprint_periodic (h.sendC i) m
  · exact footprint_periodic (h.sendA i) m

theorem Periodic.locus (h : s.Periodic P) (m : ℤ) :
    z + tx (m * P) 0 ∈ s.locus ↔ z ∈ s.locus :=
  or_congr (h.sensors m) (h.senders m)

theorem Upper.sensors (h : s.Upper t ε) : t.sensors ⊆ Metric.thickening ε s.sensors := by
  rw [sensors_eq, sensors_eq, Metric.thickening_union, Metric.thickening_union]
  exact union_subset_union (union_subset_union h.recvX h.recvC) h.recvA

theorem Upper.senders (h : s.Upper t ε) : t.senders ⊆ Metric.thickening ε s.senders := by
  rw [senders_eq, senders_eq, Metric.thickening_union, Metric.thickening_union]
  exact union_subset_union (union_subset_union h.sendX h.sendC) h.sendA

theorem Upper.locus (h : s.Upper t ε) : t.locus ⊆ Metric.thickening ε s.locus := by
  rw [Setup.locus, Setup.locus, Metric.thickening_union]
  exact union_subset_union h.sensors h.senders

theorem Upper.refl (he : 0 < ε) : s.Upper s ε := by
  constructor <;> exact Metric.self_subset_thickening he _

end Setup

namespace Wiring

variable {B : Budget} {b : Hy Box} {k k' : Hy ℕ} {r : Hy ℝ}
  {R : Hy ℝ → Hy ℝ → Prop}

theorem iso_ev : EvValid (Setup.iso k) :=
  Ev.of_forall Setup.iso_valid

theorem score_ev : EvValid (Score k) :=
  Ev.of_forall Score_valid

theorem slots_ev [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    EvValid (slotsGauge (E := E)) :=
  Ev.of_forall slotsGauge_valid

theorem iso_box_of_le {w : HC (ℕ → Ground Setup.Wire)}
    (h : GBound R ((Setup.iso k).box b) w r) (he : Ev (k' ≤ k)) :
    GBound R ((Setup.iso k').box b) w r :=
  h.map (he.mono fun hi _ h f hf => Setup.iso_of_le (h f hf) hi)

theorem score_box_of_le {w : HC Sheet}
    (h : GBound R ((Score k).box b) w r) (he : Ev (k' ≤ k)) :
    GBound R ((Score k').box b) w r :=
  h.map (he.mono fun hi _ h f hf => score_of_le (h f hf) hi)

variable [GRel R B]
include B

theorem score_box_iff {w : HC Sheet} :
    GBound R ((Score k).box b) w r ↔
    GBound R ((Setup.iso k).box b) w.1 r ∧
    GBound R ((Iso k univ).box b) w.2.1 r ∧
    GBound R ((Gauge.pi fun _ => .ofNorm).box b) w.2.2.1 r ∧
    GBound R (slotsGauge.box b) w.2.2.2 r := by
  unfold Score
  rw [EvValid.box_prod_iff, EvValid.box_prod_iff, EvValid.box_prod_iff]
  all_goals
    apply Ev.of_forall
    intro
    repeat' first
      | apply Gauge.Valid.prod | exact Setup.iso_valid
      | exact slotsGauge_valid | exact Ground.Iso_valid
      | exact Gauge.pi_valid fun _ => Gauge.ofNorm_valid

private theorem field_prod {F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : HC (Ground (E × F))} :
    GBound R ((Iso k univ).box b) w r ↔
    GBound R ((Iso k univ).box b) (fun t x => (w t x).1) r ∧
    GBound R ((Iso k univ).box b) (fun t x => (w t x).2) r := by
  let L : Ground (E × F) →ₗ[ℝ] Ground E × Ground F :=
    { toFun u := (fun t x => (u t x).1, fun t x => (u t x).2)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have e i : Iso i univ = ((Iso i univ).prod (Iso i univ)).pull L := by
    have prod : (Gauge.ofNorm : Gauge (E × F)) = Gauge.ofNorm.prod Gauge.ofNorm := by
      refine Gauge.ext fun x r => ?_
      change ‖x‖ ≤ r ↔ _
      rw [Prod.norm_def]
      exact max_le_iff
    unfold Iso
    rw [prod]
    exact Gauge.ext fun u r => Gauge.cube_prod_iff (f := u.uncurry)
  simp only [e]
  rw [gbound_box_pull_iff L]
  exact EvValid.box_prod_iff (Ev.of_forall Ground.Iso_valid) (Ev.of_forall Ground.Iso_valid)

/-- The seven channels in a setup. Applies to the setup wires themselves or e.g.
their differences. The first component for the actual `s.wires` is always `s.localS`
(take `i = 0` if needed). -/
theorem iso_box_iff {w : HC (ℕ → Ground Setup.Wire)} :
    GBound R ((Setup.iso k).box b) w r ↔ ∀ i : Hy ℕ,
    GBound R ((Iso k univ).box b) (fun t x => (w i t x).1) r ∧
    GBound R ((Iso k univ).box b) (fun t x => (w i t x).2.1) r ∧
    GBound R ((Iso k univ).box b) (fun t x => (w i t x).2.2.1) r ∧
    GBound R ((Iso k univ).box b) (fun t x => (w i t x).2.2.2.1) r ∧
    GBound R ((Iso k univ).box b) (fun t x => (w i t x).2.2.2.2.1) r ∧
    GBound R ((Iso k univ).box b) (fun t x => (w i t x).2.2.2.2.2.1) r ∧
    GBound R ((Iso k univ).box b) (fun t x => (w i t x).2.2.2.2.2.2) r := by
  unfold Setup.iso
  rw [gbound_box_pi_iff (Ev.of_forall fun _ => Ground.Iso_valid)]
  apply forall_congr'
  intro i
  iterate 5 refine field_prod.trans (and_congr_right' ?_)
  exact field_prod

theorem paint_box_iff {w : HC (Ground Paint.Wire)} :
    GBound R ((Iso k univ).box b) w r ↔
    GBound R ((Iso k univ).box b) (fun t x => (w t x).1) r ∧
    GBound R ((Iso k univ).box b) (fun t x => (w t x).2.1) r ∧
    GBound R ((Iso k univ).box b) (fun t x => (w t x).2.2.1) r ∧
    GBound R ((Iso k univ).box b) (fun t x => (w t x).2.2.2) r := by
  iterate 2 refine field_prod.trans (and_congr_right' ?_)
  exact field_prod

end Wiring

namespace Setup.Approx

open Wiring
variable {s : Setup} {t : Hy Setup}

theorem refl : Approx k s s where
  keys := Ev.of_forall (Keys.refl s)
  wires := iso_ev.zero.congr (.of_forall (sub_self _).symm)
  upper _ he := Ev.of_forall (Upper.refl he)

theorem of_le (h : Approx k s t) (hle : k' ≤ k) : Approx k' s t :=
  ⟨h.keys, h.wires.map (.of_forall fun _ h' => iso_of_le h' hle), h.upper⟩

theorem localS (h : Approx k s t) :
    t.localS - s.localS ≺₀g[Iso k univ] 1 :=
  (iso_box_iff.mp (h.wires.const_box iso_ev (.unit ∅)) 0).1.of_const_box

end Setup.Approx

/-! ### Signal gauges -/

namespace Wiring

/-- Test at short slab numbers for which the entire reading window belongs to `T`. -/
def onFirst (span : ℝ) (T : Set ℝ) (p : Gauge E) : Gauge (ℤ → E) :=
  Gauge.all fun n : {n // first span n ⊆ T} => p.pull (· n)

abbrev seqOn (span : ℝ) (T : Set ℝ) : Gauge (ℤ → ℝ) :=
  onFirst span T .ofNorm

abbrev slotsOn (span : ℝ) (T : Set ℝ) : Gauge (Slots ℝ) :=
  onFirst span T (.pi fun _ => .ofNorm)

/-- Signal sup gauge (on windows contained in the given time set). -/
def level (span : ℝ) (T : Set ℝ) : Gauge (Signals ℝ) :=
  (slotsOn span T).prod ((slotsOn span T).prod ((slotsOn span T).prod (seqOn span T)))

variable {span : ℝ} {T : Set ℝ} {p : Gauge E}

theorem onFirst_valid [AddCommGroup E] [Module ℝ E] (hp : p.Valid) :
    (onFirst span T p).Valid :=
  Gauge.all_valid fun _ => hp.pull (fun _ _ => rfl) (fun _ _ => rfl)

theorem seqOn_valid : (seqOn span T).Valid :=
  onFirst_valid Gauge.ofNorm_valid

theorem slotsOn_valid : (slotsOn span T).Valid :=
  onFirst_valid (Gauge.pi_valid fun _ => Gauge.ofNorm_valid)

theorem level_valid : (level span T).Valid :=
  slotsOn_valid.prod (slotsOn_valid.prod (slotsOn_valid.prod seqOn_valid))

theorem onFirst_iff {w : ℤ → E} :
    onFirst span T p w r ↔ 0 ≤ r ∧ ∀ n, first span n ⊆ T → p (w n) r :=
  and_congr_right' Subtype.forall

theorem onFirst_univ : onFirst span univ p = (Gauge.pi fun _ => p) :=
  Gauge.ext fun _ _ => onFirst_iff.trans
    (and_congr_right' ⟨fun h n => h n (subset_univ _), fun h n _ => h n⟩)

theorem seqOn_univ : seqOn span univ = (Gauge.pi fun _ => Gauge.ofNorm) :=
  onFirst_univ

theorem slotsOn_univ : slotsOn span univ = slotsGauge :=
  onFirst_univ

theorem onFirst_of_pi {w : ℤ → E} (h : (Gauge.pi fun _ => p) w r) :
    onFirst span T p w r :=
  ⟨h.1,fun n => h.2 n.val⟩

theorem slotsOn_of_slots {w : Slots ℝ} (h : slotsGauge w r) :
    slotsOn span T w r :=
  onFirst_of_pi h

theorem onFirst_box [AddCommGroup E] [Module ℝ E] {b : Box} {w : Cu (ℤ → E)} :
    (onFirst span T p).box b w r ↔ 0 ≤ r ∧
      ∀ n, first span n ⊆ T → p.box b (w n) r := by
  rw [onFirst, Gauge.box_all]
  refine and_congr_right' (Subtype.forall.trans (forall_congr' fun n => forall_congr' fun _ =>
    Gauge.box_pull_iff (q := p) (x := w) (LinearMap.proj n)))

variable {b : Hy Box} {span : Hy ℝ} {T : Hy (Set ℝ)} {r : Hy ℝ} {R : Hy ℝ → Hy ℝ → Prop}

theorem seqOn_ev : EvValid (seqOn span T) :=
  Ev.of_forall seqOn_valid

theorem slotsOn_ev : EvValid (slotsOn span T) :=
  Ev.of_forall slotsOn_valid

theorem level_ev : EvValid (level span T) :=
  Ev.of_forall level_valid

theorem slotsOn_box_of_slots {w : HC (Slots ℝ)} (h : GBound R (slotsGauge.box b) w r) :
    GBound R ((slotsOn span T).box b) w r :=
  h.map (.of_forall fun _ h f hf => slotsOn_of_slots (h f hf))

variable {B : Budget} [GRel R B]
include B

theorem onFirst_box_iff [AddCommGroup E] [Module ℝ E] (hp : p.Valid) {w : HC (ℤ → E)} :
    GBound R ((onFirst span T p).box b) w r ↔
    ∀ n : Hy ℤ, Ev (first span n ⊆ T) → GBound R (p.box b) (w n) r := by
  constructor
  · exact fun h n hn => h.map (hn.mono fun hn _ h => (onFirst_box.mp h).2 n hn)
  · intro h
    have hv : EvValid (p.box b) := Ev.of_forall (hp.box b)
    obtain ⟨t,ht,ht₀,h⟩ := hv.uniform_const (fun n => first span n ⊆ T)
      (fun n => w n) r h
    exact ⟨t, (ht₀.and h).mono fun h => onFirst_box.mpr h, ht⟩

theorem slotsOn_box_iff {w : HC (Slots ℝ)} :
    GBound R ((slotsOn span T).box b) w r ↔
    ∀ n : Hy ℤ, Ev (first span n ⊆ T) → ∀ i : Hy ℕ, GBound R (Gauge.ofNorm.box b) (w n i) r :=
  (onFirst_box_iff (Gauge.pi_valid fun _ => Gauge.ofNorm_valid)).trans
    (forall_congr' fun _ => forall_congr' fun _ =>
      gbound_box_pi_iff (Ev.of_forall fun _ => Gauge.ofNorm_valid))

theorem seqOn_box_iff {w : HC (ℤ → ℝ)} :
    GBound R ((seqOn span T).box b) w r ↔
    ∀ n : Hy ℤ, Ev (first span n ⊆ T) → GBound R (Gauge.ofNorm.box b) (w n) r :=
  onFirst_box_iff Gauge.ofNorm_valid

theorem level_box_iff {m : HC (Signals ℝ)} :
    GBound R ((level span T).box b) m r ↔
    GBound R ((slotsOn span T).box b) m.x r ∧
    GBound R ((slotsOn span T).box b) m.c r ∧
    GBound R ((slotsOn span T).box b) m.a r ∧
    GBound R ((seqOn span T).box b) m.scale r := by
  unfold level
  rw [slotsOn_ev.box_prod_iff, slotsOn_ev.box_prod_iff,
    slotsOn_ev.box_prod_iff seqOn_ev]
  · exact Ev.of_forall (slotsOn_valid.prod seqOn_valid)
  · exact Ev.of_forall (slotsOn_valid.prod (slotsOn_valid.prod seqOn_valid))

end Wiring

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
