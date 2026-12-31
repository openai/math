module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Packet.JointWrapping
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Differentiation and algebraic operations on high packets

We differentiate rolled fields in polar coordinates, keeping long
fields on fixed staves and short fields on fixed patches.

Also `z` division: this changes no packet parameters. When the
dividend vanishes on the wall, its wall profile vanishes at radius
zero. In the short variable we can divide smoothly there; away from
it we use reciprocal multipliers.

This completes the packet API for the high pulse step.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

set_option autoImplicit false

-- Shared ambient assumptions within this installment of the packet lemmas.

set_option linter.unusedSectionVars false

public section
noncomputable section

section
open ZoomCalc Wave Echo Wave.Lab Channel
open Echo.Rays (Dir)
open scoped FastAdd

namespace Packet

variable [Request] [Design] [Block] [Loom]
variable [ArcTheory] [ElemTheory] [IntegrationTheory] [Channel.Theory]
variable [KmanTheory] [GenericTheory] [TorusAPI.SpaceTheory] [TimeTheory] [TimeTestTheory]
variable [Neck.ExpansionTheory] [Neck.FamilyTheory] [Neck.NeckTheory]
  [ParcelAPI.StaveCalculus] [ParcelAPI.Staves]
variable [GlyphTheory] [ParcelAPI.LongCalculus]
  [ParcelAPI.ShortFields] [ParcelAPI.ShortCalculus] [ParcelAPI.Batches]

variable {S : Stage} {T : BandSpec} {σ : Dir} {d : Dock} {x y : K}
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

/-! ## Spatial multipliers -/

lemma neck_cool (hs : S.OK) (ht : T.OK) {g : Channel.Field A}
    (hg : Cool S.P σ T.r g) (θ n) :
    Neck.Both T.gap (fun X => g θ (T.toAngle .center (T.b*X)) n) := by
  have b {t} (h : t ∈ delta) : angle (t/T.N) ∈ kBall T.r 0 := by
    change High T.r (_-0)
    zprice [val_angle (t/T.N),show High _ _ from h,T.N_exact]
  refine ((Neck.Both.id ht.gap_ok).const_smul T.b).arc_comp
    (f:=fun t => g θ (angle (t/T.N)) n) (fun _ h => ht.belt_high h) ?_ ?_
  · have a : Arc (fun t => t/T.N) := by
      simp only [div_eq_mul_inv]; exact Arc.id.mul (.const _)
    have ar := hol_angle 0 a (fun _ h => by
      change High _ (_/T.N-0); zprice [show High _ _ from h,T.N_exact,ht.high])
    exact box_hol hg (wide hs ht) θ track_zero n
      (.pair (.const θ) (ar.pair (.const n))) fun _ h => ⟨mem_kBall,b h,mem_kBall⟩
  · obtain ⟨_,p⟩ := hg.bounded (wide hs ht)
    exact ⟨_,fun _ h => p _ _ (track_stay track_zero (b h)) _⟩

include R in
open ZoomCalc.LiftsOn in
lemma brush_cool (hs : S.OK) (ht : T.OK) {g : Channel.Field A}
    (hg : Cool S.P σ T.r g) (θ d) :
    Brush S T d (fun x => g θ (T.toAngle d (cap x))) := by
  refine mk_brush hs ht ?_ ?_ ?_
  · refine hg.lifts.comp ((const θ).pair
      (((lift_to T d).comp (id.fst.min (const _)) (fun _ _ => trivial)).pair id.snd))
      fun z h => ?_
    obtain ⟨a,b⟩ := cap_ok hs ht h.1
    exact track_of hs (from_reach hs ht a b)
  · intro z p
    refine (peek_cool hg hs ht (wide hs ht) le_rfl θ z (fits ht p)).congr fun _ h => ?_
    rw [cap_eq ht (by zprice [show High _ _ from z.near h,p,ht.β_pos])]
  · rintro rfl n
    refine (neck_cool hs ht hg θ n).congr fun _ h => ?_
    beta_reduce
    rw [cap_eq ht (by zprice [ht.belt_high h,ht.β_pos])]

lemma close_cool (hs : S.OK) (ht : T.OK) {g : Channel.Field K}
    (hg : Cool S.P σ T.r g) {u : Slip A} (hu : Close S T d u) (θ) :
    Close S T d (fun q x n => g θ (T.toAngle d x) n • u q x n) := by
  refine (hu.smul (brush_cool hs ht hg θ d) hs ht).congr hs ht (fun q x hx n => ?_)
  by_cases p : Price (-T.β) x
  · rw [cap_eq ht p]
  rw [off_short hu hx p,smul_zero,smul_zero]

variable {o : Option Dir} {f : TField A}

@[expose] def coat (m : K → KS2 → K) (f : TField A) : TField A :=
  fun θ p => m (angleAt p) (dirAt p) • f θ p

lemma static (hs : S.OK) (ht : T.OK) (hf : Batch S T o f)
    (m : K → KS2 → K)
    (l : ∀ σ (u : Rail A), Long S T σ u →
      Long S T σ (fun q θ x n => m x n • u q θ x n))
    (c : ∀ d (v : Slip A), Close S T d v →
      Close S T d (fun q x n => m (T.toAngle d x) n • v q x n)) :
    Batch S T o (coat m f) := by
  refine generate hf (P:=fun g => Batch S T o (coat m g)) ?_ ?_ ?_ ?_
  · exact fun _ _ h e => h.congr (fun θ _ hp => by rw [coat,coat,e θ hp])
  · exact fun _ _ h k => (batch_add h k hs ht).congr
      fun _ _ _ => (smul_add _ _ _).symm
  · exact fun σ u h hu => for_long (l σ u hu) hs ht h
  · rintro d v rfl hv
    refine (parcel_close (c d v hv) hs ht).batch.congr fun θ p h => ?_
    change m (T.toAngle d (T.short d (angleAt p))) (dirAt p) • pit S T d v θ p = _
    rw [as_cancel _ _ (afloat hs ht (voyage_of hs ht h)).sector]
    rfl

lemma coating (hs : S.OK) (ht : T.OK) (hf : Batch S T o f)
    {m} (h : ∀ σ, Cool S.P σ T.r (fun _ => m)) : Batch S T o (coat m f) :=
  static hs ht hf m (fun σ _ hu => hu.smul (h σ) hs ht)
    fun _ _ hv => close_cool hs ht (h .plus) hv 0

lemma lamp_opposite (hs : S.OK) (ht : T.OK) (σ) {e : Dock} (ne : d ≠ e) :
    ∃ g, Cool S.P σ T.r g ∧ (∀ θ n, g θ e.home n = (0 : K)) ∧
      ∀ x ∈ T.reach S.w d, Fits x →
        T.toAngle d x ≠ e.home ∧ ∀ n, g 0 (T.toAngle d x) n = 1 := by
  refine ⟨_,rise_cool hs ht σ e half_low,
    fun _ _ => rise_zero half_pos (by rw [home]; norm_num),fun x hx f => ?_⟩
  have a := from_reach hs ht hx f
  have k : 1 ≤ T.short e (T.toAngle d x) :=
    le_of_not_gt fun h => ne (distinct ht (afloat hs ht a).sector
      (by rwa [sa_cancel]) (fits_lt hs (reach hs ht e a) h))
  exact ⟨fun z => by rw [z,home] at k; exact not_le.mpr zero_lt_one k,
    fun _ => rise_one half_pos (by simpa)⟩

lemma cos_center (hs : S.OK) (ht : T.OK) {u : Slip A} (hu : Close S T .center u) :
    Close S T .center
      (fun q x n => (K.cos (T.toAngle .center x))⁻¹ • u q x n) := by
  obtain ⟨_,g,z,h⟩ := lamp_opposite hs ht .plus (by decide : Dock.center ≠ .wall)
  refine (close_cool hs ht (g.peelCos (wide hs ht).broad (fun _ => z)) hu 0).congr hs ht
    fun q x hx n => ?_
  by_cases p : Price (-T.β) x
  · obtain ⟨b,i⟩ := h x hx (fits ht p)
    rw [peelCos,ite_eq_right (show _ ≠ K.pi/2 from b),i,smul_eq_mul,mul_one]
  rw [off_short hu hx p,smul_zero,smul_zero]

lemma rho_dock (hs : S.OK) (ht : T.OK) {u : Slip A} (hu : Close S T d u) :
    Close S T d (fun q x n => (rho (T.toAngle d x))⁻¹ • u q x n) := by
  cases d
  · refine ((hu.smul (Brush.inv_center hs ht) hs ht).const_smul hs ht T.N).congr hs ht
      fun _ _ _ _ => ?_
    rw [smul_smul,BandSpec.toAngle,rho_angle,inv_div,div_eq_mul_inv]
  obtain ⟨_,g,z,h⟩ := lamp_opposite hs ht .plus (by decide : Dock.wall ≠ .center)
  have k := g.peelSin (wide hs ht).broad (fun _ => z)
  have r := (wide hs ht).ready
  refine (close_cool hs ht
    ((((Color.const _ r 1).add (Color.cos _ r) r).mul
      (Color.const _ r ((2 : K)⁻¹)) r).mul k r) hu 0).congr hs ht fun q x hx n => ?_
  by_cases p : Price (-T.β) x
  · obtain ⟨b,i⟩ := h x hx (fits ht p)
    have a := (afloat hs ht (from_reach hs ht hx (fits ht p))).sector
    rw [peelSin,ite_eq_right (show T.toAngle .wall x ≠ 0 from b),i,smul_eq_mul,mul_one,sin_eq a,
      div_eq_mul_inv,mul_inv_rev,
      mul_inv_cancel_left₀ (mul_ne_zero (one_add_cos_pos a).ne' (by norm_num))]
  rw [off_short hu hx p,smul_zero,smul_zero]

lemma rho_back (hs : S.OK) (ht : T.OK) (hf : Batch S T o f) :
    Batch S T o (fun θ p => (rhoAt p)⁻¹ • f θ p) := by
  simp only [← rho_angleAt]
  exact static hs ht hf (fun x _ => (rho x)⁻¹)
    (fun _ _ h => h.rho_inv hs ht) fun _ _ h => rho_dock hs ht h

/-! ## Division at the wall -/

lemma z_eq (hs : S.OK) (ht : T.OK) {p} (hp : p ∈ sea S.w T.r) :
    kZ p = K.cos (angleAt p) := by
  simpa only [pt_at] using kZ_pt (p 0) (dirAt p)
    (afloat hs ht (voyage_of hs ht hp)).sector

lemma wall_voy (T : BandSpec) : wallAngle ∈ voyage S.w T.r :=
  ⟨.inl gate_lt.le,.inl le_rfl⟩

lemma wall_short (T : BandSpec) : T.short .wall wallAngle = 0 := home T .wall

lemma z_at_wall : K.cos wallAngle = 0 := K.cos_pi_div_two

lemma at_wall (hx : x ∈ sector) (z : K.cos x = 0) : x = wallAngle := by
  have v := sector_val_cos hx
  rw [z] at v
  have : depth x = 0 := by zprice [v]
  exact (sub_eq_zero.mp this).symm

lemma wall_shell (t n) : pt t wallAngle n ∈ shell 1 1 := by
  change krad _ ∈ Set.Icc _ _
  rw [krad_pt _ _ sector_wall wallAngle_pos,rho_wall]
  norm_num

lemma z_shell (hs : S.OK) (ht : T.OK) {p} (hp : p ∈ sea S.w T.r) (z : kZ p = 0) :
    p ∈ shell 1 1 := by
  rw [z_eq hs ht hp] at z
  rw [← pt_at p,at_wall (afloat hs ht (voyage_of hs ht hp)).sector z]
  exact wall_shell ..

@[expose] def unzipZ (f : TField A) : TField A :=
  fun θ p => (kZ p)⁻¹ • f θ p

lemma z_inv (hs : S.OK) (ht : T.OK) (hf : Loaf S T σ f) : Loaf S T σ (unzipZ f) := by
  obtain ⟨_,hu,e⟩ := hf
  exact ⟨_,hu.cos_inv hs ht,fun θ _ h => by rw [unzipZ,e θ h,z_eq hs ht h]; rfl⟩

@[expose] def Repair (S : Stage) (T : BandSpec) (f : TField A) : Prop :=
  ∃ g, Parcel S T g ∧ ∀ θ, ∀ p ∈ sea S.w T.r, kZ p ≠ 0 → g θ p = unzipZ f θ p

lemma Repair.add (hs : S.OK) (ht : T.OK) (h : Repair S T f)
    {g} (k : Repair S T g) : Repair S T (f+g) :=
  let ⟨_,hu,e⟩ := h
  let ⟨_,hv,i⟩ := k
  ⟨_,batch_add hu.batch hv.batch hs ht,fun θ p a b => by
    simp [e θ p a b,i θ p a b,unzipZ]⟩

lemma repair_long (hs : S.OK) (ht : T.OK) {u : Rail A} (hu : Long S T σ u) :
    Repair S T (lay S T σ u) :=
  ⟨_,batch_parcel (z_inv hs ht hu.loaf) hs ht,fun _ _ _ _ => rfl⟩

lemma repair_center (hs : S.OK) (ht : T.OK) {u : Slip A} (hu : Close S T .center u) :
    Repair S T (pit S T .center u) := by
  refine ⟨_,parcel_close (cos_center hs ht hu) hs ht,fun θ p h _ => ?_⟩
  rw [unzipZ,z_eq hs ht h]
  simp only [pit,reel,unstamp,as_cancel _ _ (afloat hs ht (voyage_of hs ht h)).sector]

lemma repair_wall (hs : S.OK) (ht : T.OK) {u : Slip A} (hu : Close S T .wall u)
    (z : ∀ q n, u q 0 n = 0) :
    Repair S T (pit S T .wall u) := by
  have w := wide hs ht
  have c : Cool S.P .plus T.r (fun _ x _ => T.short .wall x) :=
    (Color.const _ w.ready T.N).mul
      ((Color.const _ w.ready wallAngle).sub (Color.radius _ w.ready) w.ready) w.ready
  have k := c.peelCos w.broad (fun _ _ _ => wall_short T)
  refine ⟨_,parcel_close (close_cool hs ht k (hu.peel hs ht z) 0) hs ht,
    fun θ p h nz => ?_⟩
  rw [unzipZ,z_eq hs ht h]
  rw [z_eq hs ht h] at nz
  have ne : angleAt p ≠ K.pi/2 := fun e => nz (e.symm ▸ z_at_wall)
  have n : T.short .wall (angleAt p) ≠ 0 := mul_ne_zero T.N_ne (sub_ne_zero.mpr (Ne.symm ne))
  simp only [pit,reel,unstamp,as_cancel _ _ (afloat hs ht (voyage_of hs ht h)).sector,
    peelCos,Slip.peel,ite_eq_right ne,ite_eq_right n,smul_eq_mul,smul_smul,mul_inv_cancel_right₀ n]

lemma repair (hs : S.OK) (ht : T.OK) (hf : Parcel S T f)
    (z : ∀ θ, ∀ p ∈ shell 1 1, f θ p = 0) : Repair S T f := by
  obtain ⟨u,v,hu,hv,e⟩ := hf
  have a (q n) : v .wall q 0 n = 0 := by
    by_contra nz
    have h : 0 ∈ T.reach S.w .wall := .inl le_rfl
    have p := fits ht (((hv .wall).string 0 h n).support q nz)
    let t := S.event .wall n + q/T.N
    have qe : T.N*(t-S.event .wall n) = q := by
      unfold t; rw [add_sub_cancel_left,mul_div_cancel₀ _ T.N_ne]
    have b : S.on f 0 t wallAngle n = 0 := z _ _ (wall_shell ..)
    have y := wall_voy (S:=S) T
    rw [Equal.on' e hs ht 0 t y,dispatch_end hs ht hu hv y
      (d:=.wall) (by rw [wall_short]; exact zero_lt_one),
      (rolls_pit (hv _) hs ht).at_zero 0 t y
        (within (by_event hs ht (n:=n) (by rwa [qe]))),
      dockStroke,qe,wall_short] at b
    exact nz b
  have r σ := repair_long hs ht (hu σ)
  have c := repair_center hs ht (hv .center)
  have w := repair_wall hs ht (hv .wall) a
  obtain ⟨_,k,i⟩ : Repair S T (dispatch S T u v) :=
    (((r _).add hs ht (r _)).add hs ht c).add hs ht w
  exact ⟨_,k,fun θ p hp ne => by rw [i θ p hp ne,unzipZ,unzipZ,e θ hp]⟩

lemma unz (hs : S.OK) (ht : T.OK) (hf : Batch S T o f)
    (z : ∀ θ, ∀ p ∈ shell 1 1, f θ p = 0) :
    ∃ g, Batch S T o g ∧ ∀ θ, ∀ p ∈ sea S.w T.r, kZ p • g θ p = f θ p := by
  obtain ⟨g,h,e⟩ : ∃ g, Batch S T o g ∧
      ∀ θ, ∀ p ∈ sea S.w T.r, kZ p ≠ 0 → g θ p = unzipZ f θ p := by
    cases o
    · exact repair hs ht hf z
    · exact ⟨_,z_inv hs ht hf,fun _ _ _ _ => rfl⟩
  refine ⟨g,h,fun θ p a => ?_⟩
  by_cases b : kZ p = 0
  · rw [b,zero_smul,z θ p (z_shell hs ht a b)]
  rw [e θ p a b,unzipZ,smul_inv_smul₀ b]

lemma cheap_radius (hs : S.OK) (ht : T.OK) {p} (h : p ∈ sea S.w T.r) :
    ∃ a, T.r ≤ a ∧ Low (a-S.w) (rhoAt p) := by
  have nz : rhoAt p ≠ 0 := by
    rw [← rho_angleAt]
    exact (afloat hs ht (voyage_of hs ht h)).rho_pos.ne'
  obtain ⟨b,e⟩ := exists_exact nz
  exact ⟨max T.r (b+S.w),le_max_left ..,by zprice [e,le_max_right T.r (b+S.w)]⟩

lemma at_lab (hs : S.OK) (ht : T.OK) (hf : Batch S T o f) (θ)
    {p} (h : p ∈ sea S.w T.r) : HolAt (f θ) p := by
  obtain ⟨a,l,m⟩ := cheap_radius hs ht h
  exact ⟨a,fun _ g k =>
    hol_lab (batch_parcel hf hs ht) hs ht h l m ((Arc.const θ).pair g)
      fun _ i => mem_kBall_prod.mpr ⟨mem_kBall,k i⟩⟩

lemma at_stamp (hs : S.OK) (ht : T.OK) (hf : Batch S T o f) (θ)
    {p} (h : p ∈ sea S.w T.r) : HolAt (stamp S.ν f θ) p := by
  obtain ⟨a,l,m⟩ := cheap_radius hs ht h
  exact ⟨a,fun _ g k =>
    hol_stamp (batch_parcel hf hs ht) hs ht h l m ((Arc.const θ).pair g)
      fun _ i => mem_kBall_prod.mpr ⟨mem_kBall,k i⟩⟩

lemma shell_z {p} (h : p ∈ shell 1 1) : kZ p = 0 := by
  have k : krad (space p) = 1 := le_antisymm h.2 h.1
  have a : angleAt p = wallAngle := by rw [angleAt,rhoAt,k,mul_one,angle_two]
  rw [← pt_at p,a,kZ_pt _ _ sector_wall,z_at_wall]

lemma wall_diff {m : KV 4 → A} {t n} (h : HolAt m (pt t wallAngle n)) :
    HasDifZ (fun x => K.cos x • m (pt t x n)) wallAngle 1 (-m (pt t wallAngle n)) := by
  have g : HolAt (fun x => pt t x n) wallAngle :=
    ⟨0,fun _ a b => hol_pt (.pair (.const t) (a.pair (.const n)))
      (fun _ i => ⟨trivial,sector_stay sector_wall (b i),trivial⟩)⟩
  have k := (hasDifZ_cos wallAngle 1).smul ((h.comp (f:=fun x => pt t x n) g).hasDifZ 1)
  rw [z_at_wall,show K.sin wallAngle = 1 from K.sin_pi_div_two] at k
  simpa using k

lemma sea_pt (hs : S.OK) (ht : T.OK) (hx : x ∈ voyage S.w T.r) (t n) :
    pt t x n ∈ sea S.w T.r :=
  pt_mem_sea hs.good.w0 (by price [ht.high]) hx t n

lemma strip_z (hs : S.OK) (ht : T.OK)
    (hf : Batch S T o (fun θ p => kZ p • f θ p))
    (a : ∀ θ, ∀ p ∈ shell 1 1, HolAt (f θ) p) : Batch S T o f := by
  obtain ⟨g,h,e⟩ := unz hs ht hf (fun _ _ b => by rw [shell_z b,zero_smul])
  refine h.congr fun θ p b => ?_
  by_cases nz : kZ p ≠ 0
  · exact smul_right_injective _ nz (e θ p b)
  have m (t n) : g θ (pt t wallAngle n) = f θ (pt t wallAngle n) := by
    have v := wall_voy (S:=S) T
    apply neg_inj.mp
    rw [← (wall_diff (a θ _ (wall_shell t n))).difZ]
    refine (HasDifZ.difZ ((wall_diff
      (at_lab hs ht h θ (sea_pt hs ht v t n))).congr ?_)).symm
    exact ⟨_,fun x i => by
      have k := voyage_stay v i
      simp only [Set.mem_ofPred_eq]
      rw [← kZ_pt t n (afloat hs ht k).sector]
      exact e θ _ (sea_pt hs ht k t n)⟩
  rw [z_eq hs ht b] at nz
  rw [← pt_at p,at_wall (afloat hs ht (voyage_of hs ht b)).sector (not_ne_iff.mp nz)]
  exact m ..

/-! ## Motion along a coordinate

Proofs below work one differentiation at a time. We have four kinds
of moves, each given by a path in polar, stamped coordinates. We show
closure of batches under all four moves by
* differentiating each kind of stroke,
* turning the clock,
* adding.

The one-variable path setup also works for the phase directions
(infinite product).
-/

inductive Move
  | tick
  | phase (v : Phase)
  | radius
  | rot (i : Fin 3)

namespace Move

@[expose] def time (m : Move) (t s : K) :=
  match m with | tick => t+s | _ => t

@[expose] def angle (m : Move) (x s : K) :=
  match m with | radius => x+s | _ => x

@[expose] def sheet (m : Move) (θ : Phase) (s : K) :=
  match m with | phase v => θ + s • v | _ => θ

@[expose] def dir (m : Move) (n : KS2) (s : K) :=
  match m with | rot i => KSph.toSph (n.1 + s • kRframe i n) | _ => n

@[simp] lemma time_zero (m : Move) (t) : m.time t 0 = t := by
  cases m <;> simp [time]

@[simp] lemma angle_zero (m : Move) (x) : m.angle x 0 = x := by
  cases m <;> simp [angle]

@[simp] lemma sheet_zero (m : Move) (θ) : m.sheet θ 0 = θ := by
  cases m <;> simp [sheet]

@[simp] lemma dir_zero (m : Move) (n) : m.dir n 0 = n := by
  cases m <;> simp [dir, KSph.toSph_val_self]

end Move

open Filter

section
variable {E F : Type} [Arcs E] [Arcs F]

structure Aims (z : K → E) (U : Set E) : Prop where
  hol : HolAt z 0
  near : ∀ᶠ s in nhdsZ 0, z s ∈ U

variable {z : K → E} {w : K → F} {U : Set E} {V : Set F}

lemma Aims.pair (a : Aims z U) (b : Aims w V) :
    Aims (fun s => (z s,w s)) (U ×ˢ V) :=
  ⟨a.hol.pair b.hol,a.near.and b.near⟩

lemma Aims.const {c} (h : c ∈ U) : Aims (fun _ => c) U :=
  ⟨.const _,Eventually.of_forall fun _ => h⟩

lemma Aims.core (a : Aims z U) : ∃ p : ℝ,
    Hol z (kBall p 0) ∧ Set.MapsTo z (kBall p 0) U :=
  let ⟨p,h⟩ := a.hol
  let ⟨r,k⟩ := a.near
  ⟨max p r,h.mono (kBall_anti (le_max_left ..)),fun _ i =>
    k (kBall_anti (le_max_right ..) i)⟩

lemma Aims.mono (a : Aims z U) {U'} (h : U ⊆ U') : Aims z U' :=
  ⟨a.hol,a.near.mono fun _ i => h i⟩

lemma Aims.through (a : Aims z U) {g : E → F} (h : Hol g U) :
    HolAt (fun s => g (z s)) 0 :=
  let ⟨_,b,d⟩ := a.core
  ⟨_,h.comp b d⟩

lemma Aims.strip (a : Aims z U) {g : K × E → F} {q p}
    (h : Hol g (kBall p q ×ˢ U)) :
    HolAt (fun v => g (v.1,z v.2)) (q,0) := by
  obtain ⟨r,b,d⟩ := a.core
  refine ⟨max p r,fun _ i j => ?_⟩
  have k := fun t (l : t ∈ delta) => kBall_anti (le_max_right p r)
    (mem_kBall_prod.mp (j l)).2
  exact h (i.fst.pair (b i.snd (fun t => k t)))
    (fun t l => ⟨kBall_anti (le_max_left ..) (mem_kBall_prod.mp (j l)).1,d (k t l)⟩)

end

lemma aimed {z : K → A} (h : HolAt z 0) {c} (e : z 0 = c) (p) : Aims z (disc p c) := by
  subst c
  exact ⟨h,h.contAtZ p⟩

variable (m : Move)

lemma aim_angle (x p) : Aims (m.angle x) (kBall p x) := by
  refine aimed ?_ (m.angle_zero _) p
  cases m
  all_goals first | exact .const _ | exact (HolAt.const _).add .id

lemma aim_time (t p) : Aims (m.time t) (kBall p t) := by
  refine aimed ?_ (m.time_zero _) p
  cases m
  all_goals first | exact .const _ | exact (HolAt.const _).add .id

lemma aim_phase (θ p) : Aims (m.sheet θ) (kBall p θ) := by
  cases m
  case phase v =>
    obtain ⟨b,h⟩ := exists_price v
    refine ⟨⟨0,fun _ i _ => Phase.arc_iff.mpr fun j =>
      (Arc.const (θ.val j)).add (i.smul (.const (v.val j)))⟩,p-b,fun s l => ?_⟩
    change High p (θ + s • v - θ)
    rw [add_sub_cancel_left]
    zprice [show High _ _ from l,h]
  all_goals exact .const mem_kBall

lemma aim_dir (n p) : Aims (m.dir n) (kBall p n) := by
  cases m
  case rot i =>
    let r := max p 0
    have a : Aims (fun s => n.1 + s • kRframe i n) (kBall r n.1) :=
      aimed ((HolAt.const _).add (HolAt.id.smul (.const _))) (by simp) _
    have b : 0 ≤ r := le_max_right ..
    have k := tightZ_toSph 2
    have l := exactPrice_ksph_val n
    refine ⟨a.through (k.hol.mono (fun _ h => ⟨_,l,kBall_anti b h⟩)),
      a.near.mono fun s h => ?_⟩
    simpa only [Move.dir, KSph.toSph_val_self] using
      kBall_anti (le_max_left ..) (k.mapsTo b _ l h)
  all_goals exact .const mem_kBall

@[expose] def Move.trace (f : Stroke A) (θ t x n) (s : K) :=
  f (m.sheet θ s) (m.time t s) (m.angle x s) (m.dir n s)

/-- Stroke derivative along a move. -/
@[expose] def Runs (S : Stage) (T : BandSpec) (m : Move) (f g : Stroke A) :=
  ∀ θ t, ∀ x ∈ voyage S.w T.r, ∀ n,
    HasDifZ (m.trace f θ t x n) 0 1 (g θ t x n)

lemma move_voyage (hx : x ∈ voyage S.w T.r) : ∀ᶠ s in nhdsZ 0, m.angle x s ∈ voyage S.w T.r :=
  ((aim_angle m x _).mono (voyage_stay hx)).near

lemma sheet_turn (S : Stage) (θ j s) :
    m.sheet (S.turnPhase θ j) s = S.turnPhase (m.sheet θ s) j := by
  cases m <;> simp only [Move.sheet,Stage.turnPhase]
  abel

lemma time_turn (t d s) : m.time (t-d) s = m.time t s - d := by
  cases m <;> simp only [Move.time]
  abel

lemma rolled {g : TField A} {u v : Stroke A} {r}
    (hf : Rolls S T f r u) (hg : Rolls S T g r v)
    (stable : ∀ x, ∀ᶠ s in nhdsZ 0, High 0 (r (m.angle x s)-r x))
    (h : Runs S T m u v) : Runs S T m (S.on f) (S.on g) := by
  intro θ t x hx n
  rw [hg θ t x hx n _ (chosen _)]
  refine (h _ _ x hx n).congr ?_
  filter_upwards [stable x, (aim_time m t 0).near, move_voyage m hx] with s i k a
  rw [Move.trace,Move.trace,sheet_turn,time_turn]
  exact (hf _ _ _ a _ _ (turn_move (by
    rw [sub_sub_sub_comm]; zprice [i,show High _ _ from k]))).symm

/-- Differentiating a profile with a moving clock q(s). -/
lemma ride {g : K × K → A} {q : K → K} {q₀ b} (h : q 0 = q₀)
    (d : HasDifZ q 0 1 b) (a : HolAt g (q₀,0)) :
    HasDifZ (fun s => g (q s,s)) 0 1
      (b • difZ (fun r => g (r,0)) q₀ 1 + difZ (fun s => g (q₀,s)) 0 1) := by
  subst q₀
  have l := (((HasDifZ.id (v:=(1:K)) (x:=q 0)).pair (.const (0:K))).comp a).difZ
  have r := (((HasDifZ.const (q 0)).pair (.id (v:=(1:K)) (x:=0))).comp a).difZ
  refine ((d.pair .id).comp a).congr_value ?_
  rw [show (b, (1:K)) = b • ((1:K),(0:K)) + (0,1) by simp,
    a.difZ_dir_add,a.difZ_dir_smul,l,r]

@[expose] def Move.seconds : Move → K
  | .tick => 1
  | _ => 0

lemma step_time (t) : HasDifZ (m.time t) 0 1 m.seconds := by
  cases m
  case tick =>
    exact ((HasDifZ.const t).add .id).congr_value (zero_add _)
  all_goals exact .const _

@[expose] def Move.spacePath (θ x n) (s : K) :=
  (m.sheet θ s,m.angle x s,m.dir n s)

lemma aim_path (θ x n p q r) :
    Aims (m.spacePath θ x n) (kBall p θ ×ˢ kBall q x ×ˢ kBall r n) :=
  (aim_phase m θ p).pair ((aim_angle m x q).pair (aim_dir m n r))

@[simp] lemma path_zero (θ x n) : m.spacePath θ x n 0 = (θ,x,n) := by
  simp [Move.spacePath]

@[expose] def Move.step (g : Channel.Field A) : Channel.Field A :=
  match m with
  | .tick => fun _ _ _ => 0
  | .phase v => fun θ x n => difZ (fun φ => g φ x n) θ v
  | .radius => fun θ x n => difZ (fun y => g θ y n) x 1
  | .rot i => fun θ x => kRderiv i (g θ x)

lemma difZ_inc (g : K → A) (x) : difZ (fun s => g (x+s)) 0 1 = difZ g x 1 := by
  rw [← difZ_line (f:=g) (x:=x)]
  simp

lemma difZ_spin (g : KS2 → A) (n i) :
    difZ (fun s => g ((Move.rot i).dir n s)) 0 1 = kRderiv i g n :=
  difZ_line (f:=fun y => g (KSph.toSph y))

lemma step_path (g : Channel.Field A) (θ x n) :
    difZ (fun s => g.flat (m.spacePath θ x n s)) 0 1 = m.step g θ x n := by
  cases m
  · change difZ (fun _ : K => g θ x n) _ _ = 0; exact difZ_const ..
  · exact difZ_line (f:=fun φ => g φ x n)
  · exact difZ_inc (fun y => g θ y n) x
  · rename_i i; exact difZ_spin (g θ x) n i

lemma long_step (hs : S.OK) (ht : T.OK) {u : Rail A} (hu : Long S T σ u) :
    Long S T σ (fun q => m.step (u q)) := by
  cases m
  · exact Long.zero hs ht
  · rename_i v; exact hu.phase hs ht v
  · exact hu.dx hs ht
  · rename_i i; exact hu.rot hs ht i

lemma cool_step {g : Channel.Field A} (hg : Cool S.P σ T.r g) (hs : S.OK) (ht : T.OK) :
    Cool S.P σ T.r (m.step g) := by
  have w := wide hs ht
  have b := hg.bounded w
  cases m
  · exact Color.const _ w.ready _
  · rename_i v; exact hg.phaseDeriv w.ready b v
  · exact hg.radialDeriv w.broad b
  · rename_i i; exact hg.kRderiv w.ready b i

lemma cool_rate (hs : S.OK) (ht : T.OK) {g : Channel.Field A} (hg : Cool S.P σ T.r g)
    (hx : x ∈ track T.r) (θ n) :
    HasDifZ (fun s => g.flat (m.spacePath θ x n s)) 0 1 (m.step g θ x n) :=
  ((((aim_path m θ x n _ _ _).through (box_hol hg (wide hs ht) θ hx n)).hasDifZ 1)).congr_value
    (step_path ..)

@[expose] def course (T : BandSpec) (g : Channel.Field K) (u : Rail A) : Stroke A :=
  fun θ t x n => u (T.N*(t-g θ x n)) θ x n

@[expose] def speed (T : BandSpec) (m : Move) (g : Channel.Field K) : Channel.Field K :=
  fun θ x n => T.N*(m.seconds-m.step g θ x n)

lemma speed_cool (hs : S.OK) (ht : T.OK) {g} (hg : Cool S.P σ T.r g) :
    Cool S.P σ T.r (speed T m g) :=
  let r := (wide hs ht).ready
  (Color.const _ r _).mul ((Color.const _ r _).sub (cool_step m hg hs ht) r) r

lemma journey (hs : S.OK) (ht : T.OK) {g} (hg : Cool S.P σ T.r g) {u v : Rail A}
    (a : ∀ q θ, ∀ x ∈ voyage S.w T.r, ∀ n,
      HolAt (fun z => u.eval (z.1,m.spacePath θ x n z.2)) (q,0))
    (e : ∀ q θ, ∀ x ∈ voyage S.w T.r, ∀ n,
      speed T m g θ x n • u.dq q θ x n + m.step (u q) θ x n = v q θ x n) :
    Runs S T m (course T g u) (course T g v) := by
  intro θ t x hx n
  have b : HasDifZ
      (fun s => T.N*(m.time t s - g.flat (m.spacePath θ x n s))) 0 1 (speed T m g θ x n) :=
    ((step_time m t).sub (cool_rate m hs ht hg (track_of hs hx) θ n)).const_smul _
  let q := T.N*(t-g θ x n)
  refine (ride ?_ b (a q θ x hx n)).congr_value ?_
  · simp only [Move.time_zero,path_zero]; rfl
  · simp only [path_zero]
    rw [course, ← e q θ x hx n,← step_path]; rfl

lemma journey_long (hs : S.OK) (ht : T.OK) {u : Rail A} (hu : Long S T σ u) :
    ∃ v : Rail A, Long S T σ v ∧ Runs S T m (faceStroke S T σ u) (faceStroke S T σ v) := by
  have g := (hs.cool σ).weaken (by price [ht.high] : _ ≤ T.r)
  refine ⟨_, ((hu.dq hs ht).smul (speed_cool m hs ht g) hs ht).add (long_step m hs ht hu) hs ht,
    journey m hs ht g ?_ (fun _ _ _ _ _ => rfl)⟩
  exact fun q θ x hx n => (aim_path m θ x n _ _ _).strip
    (hu.toStave.hol hs ht q θ x (track_of hs hx) n)

lemma slip_hol (hs : S.OK) (ht : T.OK) {u : Slip A} (hu : Close S T d u)
    (hx : x ∈ voyage S.w T.r) (q n) :
    ∃ a b, Hol u.eval
      (kBall (T.h-T.r) q ×ˢ kBall a (T.short d x) ×ˢ kBall b n) := by
  have h := reach hs ht d hx
  cases d
  case wall => exact ⟨_,_,hu.hol_wall hs ht q _ h n⟩
  obtain ⟨r,e⟩ := exists_exact
    (show T.short .center x ≠ 0 from mul_ne_zero T.N_ne (afloat hs ht hx).rho_pos.ne')
  have g := hu.hol_center hs ht q _ h n
  rw [shortBall,relBall_eq_kBall _ e] at g
  refine ⟨max 0 (S.w+r),S.w,fun z a b => ?_⟩
  refine (g (a.fst.pair (a.snd.fst.pair ((Arc.const 0).pair a.snd.snd)))
    (fun _ i => ⟨(b i).1, ⟨kBall_anti (le_max_left ..) (b i).2.1,
      kBall_anti (le_max_right ..) (b i).2.1⟩,mem_kBall,(b i).2.2⟩)).congr fun _ _ => ?_
  simp only [Yaw.zero hs.good.ortho, Slip.eval]

lemma aim_short (hx : x ∈ sector) (T : BandSpec) (d p) :
    Aims (fun s => T.short d (m.angle x s)) (kBall p (T.short d x)) := by
  refine aimed ?_ (by simp) p
  cases d
  · exact (HolAt.const _).mul (((aim_angle m x 0).mono (sector_stay hx)).through hol_rho)
  · exact (HolAt.const _).mul ((HolAt.const _).sub (aim_angle m x 0).hol)

lemma short_cool (hs : S.OK) (ht : T.OK) (d) :
    Cool S.P .plus T.r (fun _ x _ => T.short d x) := by
  have r := (wide hs ht).ready
  cases d
  · exact (Color.const _ r T.N).mul (cool_rho hs ht _) r
  · exact (Color.const _ r T.N).mul ((Color.const _ r _).sub (Color.radius _ r) r) r

@[expose] def launch (T : BandSpec) (d : Dock) (u : Slip A) : Rail A :=
  fun q _ x n => u q (T.short d x) n

lemma step_radius (hs : S.OK) (ht : T.OK) {u : Slip A} (hu : Close S T d u)
    (hx : x ∈ voyage S.w T.r) (q θ n) :
    Move.radius.step (launch T d u q) θ x n =
      difZ (T.short d) x 1 • u.ds q (T.short d x) n := by
  have h : HolAt (T.short d) x := by
    have k := hol_rho.mono (sector_stay (afloat hs ht hx).sector)
    cases d
    · exact (HolAt.const _).mul ⟨_,k⟩
    · exact (HolAt.const _).mul ((HolAt.const _).sub .id)
  obtain ⟨a,_,k⟩ := slip_hol hs ht hu hx q n
  have p : HolAt (fun y => u q y n) (T.short d x) :=
    ⟨a,fun _ i j => k ((Arc.const q).pair (i.pair (.const n)))
      fun _ l => ⟨mem_kBall,j l,mem_kBall⟩⟩
  exact ((h.hasDifZ 1).comp p).difZ.trans (p.difZ_eq_smul _)

lemma close_step (hs : S.OK) (ht : T.OK) {u : Slip A} (hu : Close S T d u) :
    ∃ v, Close S T d v ∧ ∀ q θ, ∀ x ∈ voyage S.w T.r, ∀ n,
      m.step (launch T d u q) θ x n = v q (T.short d x) n := by
  cases m
  · exact ⟨_,Close.zero hs ht,fun _ _ _ _ _ => rfl⟩
  · refine ⟨_,Close.zero hs ht,fun q θ x _ n => ?_⟩
    change difZ (fun _ => u q (T.short d x) n) θ _ = 0
    exact difZ_const ..
  · have k := cool_step .radius (short_cool hs ht d) hs ht
    refine ⟨_,close_cool hs ht k (hu.ds hs ht) 0,fun q θ x hx n => ?_⟩
    rw [as_cancel _ _ (afloat hs ht hx).sector]
    exact step_radius hs ht hu hx q θ n
  · rename_i i; exact ⟨_,hu.rot hs ht i,fun _ _ _ _ _ => rfl⟩

lemma event_cool (hs : S.OK) (ht : T.OK) (d) :
    Cool S.P .plus T.r (fun _ _ => S.event d) := by
  refine Color.of_angle _ (wide hs ht).ready (event_lifts hs d) (fun n => ?_)
  rw [show S.event d = S.G.face .plus 0 d.home from funext (event_face hs d 0)]
  exact (hs.cool _).angle _ (track_home d) (home_not hs d) 0 n

lemma speed_event (T : BandSpec) (S : Stage) (d θ x n) :
    speed T m (fun _ _ => S.event d) θ x n = speed T m (fun _ _ => S.event d) 0 x n := by
  cases m <;> simp [speed,Move.step,difZ_const]

lemma journey_close (hs : S.OK) (ht : T.OK) {u : Slip A} (hu : Close S T d u) :
    ∃ v, Close S T d v ∧ Runs S T m (dockStroke S T d u) (dockStroke S T d v) := by
  have g := event_cool hs ht d
  obtain ⟨w,c,e⟩ := close_step m hs ht hu
  let v : Slip A := fun q x n =>
    speed T m (fun _ _ => S.event d) 0 (T.toAngle d x) n • u.dq q x n + w q x n
  refine ⟨v,(close_cool hs ht (speed_cool m hs ht g) (hu.dq hs ht) 0).add c hs ht,
    journey m hs ht g (u:=launch T d u) (v:=launch T d v) ?_ ?_⟩
  · intro q θ x hx n
    obtain ⟨a,b,k⟩ := slip_hol hs ht hu hx q n
    exact ((aim_short m (afloat hs ht hx).sector T d a).pair (aim_dir m n b)).strip k
  · intro q θ x hx n
    rw [e q θ x hx,speed_event]
    unfold launch v
    rw [as_cancel _ _ (afloat hs ht hx).sector]
    rfl

lemma navigate (hs : S.OK) (ht : T.OK) (hf : Batch S T o f) :
    ∃ g, Batch S T o g ∧ Runs S T m (S.on f) (S.on g) := by
  apply generate hf
  · rintro _ _ ⟨_,h,k⟩ e
    exact ⟨_,h,fun θ t x hx n => (k θ t x hx n).congr ((move_voyage m hx).mono
      fun _ i => (e.on' hs ht _ _ i _).symm)⟩
  · rintro _ _ ⟨_,h,i⟩ ⟨_,k,j⟩
    exact ⟨_,batch_add h k hs ht,fun θ t x hx n =>
      (i θ t x hx n).add (j θ t x hx n)⟩
  · intro σ _ a h
    obtain ⟨_,k,r⟩ := journey_long m hs ht h
    refine ⟨_,for_long k hs ht a,rolled m (rolls_lay h hs ht) (rolls_lay k hs ht) ?_ r⟩
    exact fun x => (aim_angle m x 0).near.mono fun _ i => by
      rw [← mul_sub]; zprice [show High _ _ from i,val_dir σ]
  · rintro _ _ rfl h
    obtain ⟨_,k,r⟩ := journey_close m hs ht h
    exact ⟨_,parcel_close k hs ht,rolled m (rolls_pit h hs ht) (rolls_pit k hs ht)
      (fun _ => Eventually.of_forall fun _ => by simp) r⟩

lemma phase (hs : S.OK) (ht : T.OK) (hf : Batch S T o f) (v) :
    Batch S T o (dPhase v f) := by
  obtain ⟨_,b,r⟩ := navigate (.phase v) hs ht hf
  refine b.congr (eq_on hs ht fun θ t x hx n => (r θ t x hx n).difZ.symm.trans ?_)
  unfold Move.trace
  simp only [Move.sheet,Move.angle,Move.time,Move.dir,Stage.on,stamp,
    dPhase,pt_time]
  simp only [add_right_comm θ _ (t • S.ν)]
  exact difZ_line (f:=fun φ => f φ (pt t x n))

variable {p : KV 4}

/-! ### Back to Cartesian coordinates -/

lemma point_rate (hs : S.OK) (ht : T.OK) {g}
    (r : Runs S T m (S.on f) (S.on g)) (θ) (h : p ∈ sea S.w T.r) :
    difZ (m.trace (S.on f) θ (p 0) (angleAt p) (dirAt p)) 0 1 =
      stamp S.ν g θ p := by
  rw [(r θ (p 0) _ (voyage_of hs ht h) (dirAt p)).difZ,Stage.on,pt_at]

lemma time_line (p : KV 4) (s : K) :
    p + s • Pi.single (0 : Fin 4) (1 : K) = pt (p 0+s) (angleAt p) (dirAt p) := by
  rw [pt_at_time]
  funext i
  cases i using Fin.cases with
  | zero => simp [ktx]
  | succ j => simp [ktx,space]

lemma via_stamp (ν : Phase) {g : TField A}
    (h : ∀ θ, ∀ p ∈ sea S.w T.r, stamp ν f θ p = stamp ν g θ p) :
    Equal S T f g := by
  intro θ p a
  simpa only [stamp,sub_add_cancel] using h (θ-p 0 • ν) p a

lemma tick (hs : S.OK) (ht : T.OK) (hf : Batch S T o f) :
    Batch S T o (D S.ν 0 f) := by
  obtain ⟨_,b,r⟩ := navigate .tick hs ht hf
  refine b.congr (via_stamp S.ν fun θ p h => ?_)
  rw [D,stamp_stamped,kDderiv,← difZ_line, ← point_rate .tick hs ht r θ h]
  simp only [time_line]
  rfl

lemma polar_hol {g : KV 4 → A} (h : HolAt g p) (k : angleAt p ∈ sector) :
    ∃ r, Hol (fun z => g (pt (p 0) z.1 z.2)) (kBall r (angleAt p,dirAt p)) := by
  let c (z : K × KV 3) := ktx (p 0) ((rho z.1/2) • z.2)
  have a : HolAt c (angleAt p,(dirAt p).1) := by
    refine ⟨0,fun _ i j => ?_⟩
    unfold c
    simp only [div_eq_mul_inv]
    exact (Arc.const _).ktx
      (((hol_rho i.fst (fun _ l => sector_stay k (mem_kBall_prod.mp (j l)).1)).mul
      (.const _)).smul i.snd)
  obtain ⟨r,b⟩ := HolAt.comp (g:=g) (by change HolAt _ (pt _ _ _); rwa [pt_at]) a
  exact ⟨r,fun _ i j => b (i.fst.pair i.snd.ksph_val) (fun _ l => j l)⟩

lemma spatial_rate (hs : S.OK) (ht : T.OK) (hf : Batch S T o f)
    {g : TField A} {k : Fin 3 → TField A}
    (hg : Runs S T .radius (S.on f) (S.on g))
    (hk : ∀ i, Runs S T (.rot i) (S.on f) (S.on (k i))) (θ)
    (h : p ∈ sea S.w T.r) {v : KV 4} (z : v 0 = 0) :
    difZ (stamp S.ν f θ) p v =
      ((1 + K.cos (angleAt p))*((dirAt p).1 ⬝ᵥ space v)) • stamp S.ν g θ p +
      (2 : K) • (rhoAt p)⁻¹ • ∑ i, cross3 (dirAt p).1 (space v) i • stamp S.ν (k i) θ p := by
  have a := afloat hs ht (voyage_of hs ht h)
  have nz : space p ≠ 0 := fun e => a.rho_pos.ne'
    (by rw [rho_angleAt,rhoAt,e,krad_zero,mul_zero])
  let F := S.on f θ (p 0)
  obtain ⟨r,w⟩ := polar_hol (at_stamp hs ht hf θ h) a.sector
  have radial : difZ (fun x => F x (dirAt p)) (angleAt p) 1 = stamp S.ν g θ p :=
    (difZ_inc _ _).symm.trans (point_rate .radius hs ht hg θ h)
  have spin (i) : kRderiv i (F (angleAt p)) (dirAt p) = stamp S.ν (k i) θ p :=
    (difZ_spin _ _ _).symm.trans (point_rate (.rot i) hs ht (hk i) θ h)
  have same :
      difZ (stamp S.ν f θ) p v = difZ (fun z => F (angleAt z) (dirAt z)) p v := by
    rw [← difZ_line,← difZ_line (f:=fun z => F (angleAt z) (dirAt z))]
    congr 1
    funext s
    have i := pt_at (p+s • v)
    rw [show (p+s • v) 0 = p 0 by simp [z]] at i
    exact congrArg _ i.symm
  have c := factor_pt (p 0) (dirAt p) a.sector
  rw [pt_at,KSph.factor] at c
  rw [same,(hasDifZ_polar nz (f:=F) w v).difZ,radial,krad_sq,c,
    smul_smul (2:K),rhoAt,mul_inv,mul_inv_cancel_left₀ (by norm_num : (2:K) ≠ 0)]
  simp only [spin]

lemma angular_cool (hs : S.OK) (ht : T.OK) (σ) :
    Cool S.P σ T.r (fun _ _ n => n.1) :=
  let k := tightZ_ksph_val 2
  Color.of_angle σ (wide hs ht).ready (k.lifts.mono subset_kThick)
    fun _ => k.hol.mono fun _ _ => subset_kThick trivial

lemma dot_cool (hs : S.OK) (ht : T.OK) (σ) (v : KV 3) :
    Cool S.P σ T.r (fun _ x n => (1+K.cos x) * (n.1 ⬝ᵥ v)) := by
  let r := (wide hs ht).ready
  let L : KV 3 →ₗ[K] K :=
    ⟨⟨fun z => z ⬝ᵥ v, fun _ _ => add_dotProduct ..⟩,fun x z => smul_dotProduct x z v⟩
  exact ((Color.const _ r 1).add (Color.cos _ r) r).mul
    ((angular_cool hs ht σ).linear r L) r

lemma cross_cool (hs : S.OK) (ht : T.OK) (σ) (v : KV 3) (i) :
    Cool S.P σ T.r (fun _ _ n => cross3 n.1 v i) := by
  let r := (wide hs ht).ready
  have h (j k : Fin 3) : Cool S.P σ T.r (fun _ _ n => n.1 j * v k - n.1 k * v j) :=
    let a (j k) := ((angular_cool hs ht σ).linear r (LinearMap.proj j)).mul
      (Color.const _ r (v k)) r
    (a j k).sub (a k j) r
  fin_cases i
  · exact h 1 2
  · exact h 2 0
  · exact h 0 1

lemma derivative (hs : S.OK) (ht : T.OK) (hf : Batch S T o f) (i) :
    Batch S T o (D S.ν i f) := by
  by_cases h : i = 0
  · exact h.symm ▸ tick hs ht hf
  let v : KV 4 := Pi.single i (1:K)
  have z : v 0 = 0 := Pi.single_eq_of_ne (Ne.symm h) _
  obtain ⟨g,b,r⟩ := navigate .radius hs ht hf
  choose k c t using fun j => navigate (.rot j) hs ht hf
  have a : Batch S T o (fun θ p => ∑ j, cross3 (dirAt p).1 (space v) j • k j θ p) :=
    Batch.sum hs ht (fun j _ =>
      coating hs ht (c j) (fun σ => cross_cool hs ht σ (space v) j))
  refine (batch_add (coating hs ht b (fun σ => dot_cool hs ht σ (space v)))
    ((rho_back hs ht a).const_smul hs ht 2) hs ht).congr (via_stamp S.ν fun θ p hp => ?_)
  rw [D,stamp_stamped]
  exact (spatial_rate hs ht hf r t θ hp z).symm

/-! ## Conclusion -/

theorem operators : ParcelAPI.Operators where
  D hf hs ht := derivative hs ht hf
  dPhase hf hs ht := phase hs ht hf
  loosen := batch_loosen
  cut hf hs ht d _ a b :=
    coating hs ht hf (fun σ => cool_rise hs ht σ d a b)
  mul_rho hf hs ht := by
    simp only [← rho_angleAt]
    exact coating hs ht hf (cool_rho hs ht)
  mul_rho_inv hf hs ht := rho_back hs ht hf
  mul_sin hf hs ht := coating hs ht hf fun σ => Color.sin σ (wide hs ht).ready
  mul_z hf hs ht :=
    (coating hs ht hf (fun σ => Color.cos σ (wide hs ht).ready)).congr
      fun _ _ h => by rw [coat,z_eq hs ht h]
  z_div hf hs ht := unz hs ht hf
  of_z hf hs ht := strip_z hs ht hf
  z_inv hf hs ht := z_inv hs ht hf

end Packet

open ParcelAPI

theorem parcelTheory
    [Request] [Design] [Block] [Loom]
    [Charts] [Staves] [StaveCalculus] [LongCalculus] [ShortFields] [ShortCalculus]
    [Clocks] [Batches] [Qualities] [Operators] [Multipliers] [Project] [Decode]
    [Splitting] [Receipt] : ParcelTheory := by
  constructor <;> assumption

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Screen.Pulse.Packet.operators
  SmoothBranching.ADS.Screen.Pulse.parcelTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse
