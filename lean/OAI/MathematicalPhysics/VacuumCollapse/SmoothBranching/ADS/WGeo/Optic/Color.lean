module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Optic.Face
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Sensor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Channel.Transfer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.PaletteAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.RaysPhaseAPI

/-!
# Constructing the normalized cones

ADS return observation. Filling in the scheme in `Face`. The
palette hypotheses on the metric ensure preservation of `Cool`
during iteration. This gives polar regularity and, importantly,
cuts and vertex independent of phase.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Optic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open Set Matrix ZoomCalc Wave Wave.Lab Screen
open Echo hiding band
open Screen.Channel (Cool Color)
open Echo.Rays (Dir)
open Glass (band)

-- We work internally with the full toolbox as indicated throughout.

set_option linter.unusedSectionVars false
variable [Request] [Design] [Block] [Loom]
variable [ArcTheory] [GenericTheory] [IntegrationTheory] [KmanTheory] [KBridgeTheory]
variable [Channel.Theory] [Channel.Transfer]

/-- Palette and smallness hypotheses. Enough for the construction,
whether normalized by the mean or by the vertex. -/
structure Radiant (P : Plan) (k b : ℝ) (ν : Phase) (g : LabTen) : Prop where
  valid : P.Valid k
  good : Channel.Good P
  width : 2*k ≤ fee
  high : threshold ≤ b
  rate : Price 0 ν
  bulk : P.Bulk k g
  small (θ q) : q ∈ kTube → Price b (g θ q - kBg q)
  sym (θ q) : q ∈ kTube → (g θ q).IsSymm

variable {P : Plan} {k b : ℝ} {ν : Phase} {g : LabTen}
variable {d : Dir} {θ : Phase} {x : K} {n : KS2}

namespace Radiant

variable (r : Radiant P k b ν g)
include r

theorem broad : Channel.Wide P fee := r.good.wide r.valid r.width

theorem positive : 0 < b := by price [r.high]

theorem regular : RegularZ fee (Function.uncurry g) (univ ×ˢ kTube) :=
  r.bulk.regularZ.weaken r.width

end Radiant

theorem regular_stamp {A R : Type} [Reps A R] [Arcs A] {f : TField A}
    (h : RegularZ fee (Function.uncurry f) (univ ×ˢ kTube))
    (v : Price 0 ν) (θ : Phase) :
    RegularZ fee (stamp ν f θ) kTube := by
  have r : RegularZ fee (fun q => θ + q 0 • ν) kTube := {
    lifts := (LiftsOn.const θ).add ((LiftsOn.id.apply 0).smul (.const _))
    hol := fun _ _ _ a _ i => (Arc.const (θ i)).add ((a 0).smul (.const _))
  }
  refine h.comp (r.pair RegularZ.id') (fun _ h => ⟨trivial, h⟩) ?_
  intro q _ p hp
  refine mem_kBall_prod.mpr ⟨?_, hp⟩
  have e : High fee (p - q) := hp
  change High fee ((θ + _) - (θ + _))
  rw [add_sub_add_left_eq_sub, ← sub_smul]
  simpa only [Pi.sub_apply, add_zero] using (e.apply 0).smul_price v

theorem Radiant.light (r : Radiant P k b ν g) (θ : Phase) :
    Light b (stamp ν g θ) where
  high := r.high
  hol := (regular_stamp r.regular r.rate θ).hol
  small _ h := r.small _ _ h
  sym _ h := r.sym _ _ h

/-! ## Vacuum factors -/

variable [ElemTheory]

theorem exact_scale_wide (hx : x ∈ wide) : ExactPrice 0 (scale x) := by
  obtain ⟨y, hy, dif⟩ := hx
  obtain ⟨p, hp, d⟩ := show High fee (x-y) from dif
  have e : Price p (scale x - scale y) := by
    simpa only [scale, add_sub_add_left_eq_sub] using d.cos_sub
  zprice [exact_scale hy, hp, e]

theorem cool_scale (h : Channel.Wide P fee) (d : Dir) :
    Cool P d fee (fun _ x _ => scale x) :=
  (Channel.Color.const d h.ready 1).add (Channel.Color.cos d h.ready) h.ready

theorem cool_inv_scale (h : Channel.Wide P fee) (d : Dir) :
    Cool P d fee (fun _ x _ => (scale x)⁻¹) := by
  refine Channel.Color.of_radius h.ready
    (((LiftsOn.const 1).add LiftsOn.id.cos).inv
      (fun _ hx => (exact_scale_wide hx).ne_zero)) ?_
  intro x hx
  let a := Channel.band P d (Channel.halo P fee) x
  have m {t} (ht : t ∈ delta) : x + a*t ∈ (Channel.halo P fee).dom :=
    h.ready.window_band d hx ⟨_,ht,rfl⟩
  exact ((Arc.const 1).add (((Arc.const x).add ((Arc.const a).mul Arc.id)).cos
    (fun _ ht => (h.ready.price (m ht)).sub (h.ready.price (m zero_mem_delta))))).inv
      (fun _ ht => (exact_scale_wide (m ht)).price)
      (exact_scale_wide (m zero_mem_delta)).low

theorem cool_diag {s : K → K} (h : Channel.Wide P fee)
    (c : Cool P d fee (fun _ x _ => s x)) :
    Cool P d fee (fun _ x _ => (diagonal fun i => if i = 0 then -1 else s x ^ 2 : Mat)) := by
  apply Channel.Color.matrix
  intro i j
  rcases eq_or_ne i j with rfl|e
  · simp only [diagonal_apply_eq]
    split
    · exact Channel.Color.const _ h.ready _
    · simp only [sq]; exact c.mul c h.ready
  · simp only [diagonal_apply_ne _ e]
    exact Channel.Color.const _ h.ready _

theorem cool_vac (h : Channel.Wide P fee) (d : Dir) :
    Cool P d fee (fun _ x _ => vacuum x) :=
  cool_diag h (cool_scale h d)

theorem cool_inv_vac (h : Channel.Wide P fee) (d : Dir) :
    Cool P d fee (fun _ x _ => (vacuum x)⁻¹) := by
  refine (cool_diag h (cool_inv_scale h d)).congr h.ready (fun _ x hx _ => ?_)
  symm
  apply inv_eq_left_inv
  rw [vacuum, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  split
  · simp
  · rw [← mul_pow, inv_mul_cancel₀ (exact_scale_wide hx).ne_zero, one_pow]

/-- The near-vacuum raising operation preserves color, by
a Neumann iteration. -/
theorem cool_raised {M : Channel.Field Mat} {v : Channel.Field (KV 4)}
    (h : Channel.Wide P fee) (m : Cool P d fee M) (a : Cool P d fee v)
    (sm : Channel.Cost 1 band (fun θ x n => M θ x n - vacuum x)) :
    Cool P d fee (fun θ x n => raised (M θ x n) (v θ x n)) := by
  obtain ⟨p, hp⟩ := a.bounded h
  have cut := m.sub (cool_vac h d) h.ready
  have c := Channel.Cool.cost cut h sm
  have vac {x} (hx : x ∈ wide) := safe_vac (exact_scale_wide hx)
  have safe (θ) {x} (hx : x ∈ wide) (n) : Safe (M θ x n) :=
    (vac hx).sub ((c θ x hx n).high zero_lt_one)
  let V θ x n := raised (M θ x n) (v θ x n)
  have u (i : ℕ) : ∃ w, Cool P d fee w ∧
      Channel.Cost (p+i) wide (fun θ x n => w θ x n - V θ x n) := by
    induction i with
    | zero =>
      rw [Nat.cast_zero, add_zero]
      exact ⟨_, Channel.Color.const d h.ready 0, fun θ x hx n =>
        Price.zero.sub ((safe θ hx n).raised (hp θ x hx n))⟩
    | succ i ih =>
      obtain ⟨w, cw, iw⟩ := ih
      refine ⟨_, (cool_inv_vac h d).bilinear
        (a.sub (cut.bilinear cw h.ready (mulVecBilin K K)) h.ready) h.ready
        (mulVecBilin K K), fun θ x hx n => ?_⟩
      apply (vac hx).reflect
      change Price _ ((vacuum x) *ᵥ
        (raised (vacuum x) (v θ x n - (M θ x n - vacuum x) *ᵥ w θ x n) - V θ x n))
      rw [mulVec_sub, (vac hx).lower, sub_right_comm,
        show v θ x n = M θ x n *ᵥ V θ x n from ((safe θ hx n).lower _).symm,
        ← sub_mulVec, ← mulVec_sub]
      exact ((c θ x hx n).mulVec (iw θ x hx n).sub_symm).mono (by price [])
  apply Channel.Color.closed h.ready
  intro q
  obtain ⟨i, hi⟩ := exists_nat_gt (q-p)
  obtain ⟨w,cw,iw⟩ := u i
  exact ⟨w,cw,fun θ x hx n => (iw θ x hx n).mono (by price [hi])⟩

variable {A : Phase → Face}

theorem cool_smooth (h : Channel.Wide P fee) (a : Cool P d fee A) (θ : Phase) :
    Smooth (A θ) :=
  (a.closed_regularZ h).right fun _ hm => hm.1

theorem cool_slope (h : Channel.Wide P fee) (a : Cool P d fee A) :
    Cool P d fee (fun θ => slope (A θ)) :=
  a.radialDeriv h.broad (a.bounded h)

theorem cool_ang (h : Channel.Wide P fee) (a : Cool P d fee A)
    (t : ∀ θ, Round (A θ)) (i : Fin 3) :
    Cool P d fee (fun θ => ang (A θ) i) :=
  (a.kRderiv h.ready (a.bounded h) i).peelSin h.broad
    (fun _ θ n => (t θ).rd i n)

theorem cool_ξ (h : Channel.Wide P fee) (a : Cool P d fee A)
    (t : ∀ θ, Round (A θ)) :
    Cool P d fee (fun θ => ξ (A θ)) := by
  have c := cool_scale h d
  have u := Channel.Color.dir d h.ready
  have l : Cool P d fee (fun θ x n i => ang (A θ) i x n) :=
    Color.pi (cool_ang h a t)
  have v : Cool P d fee (fun θ => normal (A θ)) :=
    ((c.mul (cool_slope h a) h.ready).smul u h.ready).add
      (c.smul (l.bilinear u h.ready cross) h.ready) h.ready
  apply Color.pi
  intro i
  cases i using Fin.cases with
  | zero => exact Channel.Color.const d h.ready (-1)
  | succ i => simpa only [ξ, ktx_succ] using v.apply i

namespace Radiant

variable (r : Radiant P k b ν g)
include r

theorem cool_metric (a : Cool P d fee A)
    (t : ∀ θ, Fresh b d (A θ)) :
    Cool P d fee (fun θ x n => stamp ν g θ (loc (A θ) x n)) :=
  Channel.Transfer.restrict r.bulk r.valid r.good r.rate a r.width
    (show 2*k < b by price [r.width, r.high]) (fun θ => (t θ).cost)

theorem cool_rhs (a : Cool P d fee A)
    (t : ∀ θ, Fresh b d (A θ)) :
    Cool P d fee (fun θ => rhs d (stamp ν g θ) (A θ)) := by
  have h := r.broad
  have u := cool_ξ h a (fun θ => (t θ).toRound)
  have v := cool_raised h (r.cool_metric a t) u (fun θ x hx n =>
    ((r.light θ).small_at (A θ) hx n).mono (by price [r.high]))
  exact (cool_slope h a).sub ((Channel.Color.const d h.ready (d.val/2)).mul
    (u.bilinear v h.ready (dotProductBilin K K)) h.ready) h.ready

end Radiant

theorem cool_wall (a : Cool P d fee A) (θ φ : Phase) (n : KS2) :
    A θ endpt n = A φ endpt n :=
  a.neutral _ Channel.wall_halo (Channel.edge_wall P).not_middle θ φ n

theorem cool_center (a : Cool P d fee A) (θ φ : Phase) (n : KS2) :
    A θ 0 n = A φ 0 n :=
  a.neutral _ Channel.zero_halo (Channel.center_zero P).not_middle θ φ n

/-! ## Picard regularity and convergence -/

structure Stage (P : Plan) (b : ℝ) (F : Phase → Pair) : Prop where
  new (θ : Phase) : New b (F θ)
  cool (d : Dir) : Cool P d fee (fun θ => F θ d)

theorem stage_bare (h : Channel.Wide P fee) (b : ℝ) :
    Stage P b (fun _ => bare) where
  new _ d := fresh_bare b d
  cool d := (Channel.Color.const d h.ready d.val).mul (Channel.Color.radius d h.ready) h.ready

namespace Radiant

variable (r : Radiant P k b ν g) {F : Phase → Pair}
include r

theorem advance_cool (s : Stage P b F) (c₀ : Option K) (d : Dir) :
    Cool P d fee (fun θ => advance c₀ (stamp ν g θ) (F θ) d) := by
  let U θ i := prim (rhs i (stamp ν g θ) (F θ i))
  have m (i) : Cool P i fee (fun θ => U θ i) :=
    (r.cool_rhs (s.cool i) (fun θ => s.new θ i)).prim_zero r.broad
  have e (θ) : launch c₀ (U 0) = launch c₀ (U θ) := by
    rw [launch, launch, mean, mean,
      show U 0 .plus endpt = U θ .plus endpt from funext (cool_wall (m .plus) 0 θ)]
  have h := r.broad.ready
  exact ((Channel.Color.const d h (launch c₀ (U 0))).add (m d) h).congr h
    fun θ _ _ _ => congrArg (· + _) (e θ)

theorem ready (s : Stage P b F) (c₀ : Option K) (θ : Phase) :
    Ready c₀ (stamp ν g θ) (F θ) where
  input d := cool_smooth r.broad (r.cool_rhs (s.cool d) (fun φ => s.new φ d)) θ
  next d := cool_smooth r.broad (r.advance_cool s c₀ d) θ

variable {c₀ : Option K} (a : Allow b c₀)
include a

theorem next (s : Stage P b F) :
    Stage P b (fun θ => advance c₀ (stamp ν g θ) (F θ)) where
  new θ := (r.ready s c₀ θ).fresh (s.new θ) a (r.light θ)
  cool := r.advance_cool s c₀

theorem stage (i : ℕ) :
    Stage P b (fun θ => iter c₀ (stamp ν g θ) i) := by
  induction i with
  | zero => exact stage_bare r.broad b
  | succ i ih => exact r.next a ih

theorem picard (θ : Phase) : Picard b c₀ (stamp ν g θ) :=
  ⟨r.light θ, a, fun i => r.ready (r.stage a i) c₀ θ⟩

theorem final_cool (d : Dir) : Cool P d fee (fun θ => final c₀ (stamp ν g θ) d) := by
  apply Channel.Color.closed r.broad.ready
  intro q
  obtain ⟨i,hi⟩ := exists_nat_gt (q-b)
  exact ⟨_, (r.stage a i).cool d, fun θ _ hx n =>
    ((r.picard a θ).approx i d hx n).sub_symm.mono (by price [hi])⟩

theorem final_stage : Stage P b (fun θ => final c₀ (stamp ν g θ)) where
  new θ := (r.picard a θ).fresh_final (fun d => cool_smooth r.broad (r.final_cool a d) θ)
  cool := r.final_cool a

theorem solves (θ : Phase) :
    Solves b (stamp ν g θ) (final c₀ (stamp ν g θ))
      (vertex c₀ (stamp ν g θ) (final c₀ (stamp ν g θ))) :=
  (r.picard a θ).solves ((r.final_stage a).new θ) (r.ready (r.final_stage a) c₀ θ)

omit a in
theorem solves_at {v : K} (p : Price b v) (θ : Phase) :
    Solves b (stamp ν g θ) (final (some v) (stamp ν g θ)) v :=
  r.solves (c₀ := some v) p θ

omit a in
theorem normalized (θ : Phase) :
    mean (final none (stamp ν g θ) .plus) = endpt :=
  have p : Allow b none := Price.zero
  (r.picard p θ).normalized ((r.final_stage p).new θ) (r.ready (r.final_stage p) none θ) rfl

end Radiant

/-! ## Verifying the radiance hypotheses for the sensor -/

open Sensor
variable {σ : Speed}

theorem reg_space : RegularZ 0 space kTube :=
  RegularZ.pi fun _ => RegularZ.id'.apply _

theorem reg_co (σ : Speed) : RegularZ 0 (co σ) kTube := by
  have e := (reg_space.linear (cross σ.Ω)).neg
  apply RegularZ.matrix
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [co, Collar.tilt, Collar.block_zero, Collar.block_succ,
      Collar.put_zero, Collar.put_succ]
  all_goals first | exact .const _ | exact e.apply _

theorem reg_bg (σ : Speed) :
    RegularZ 0 (Collar.shift σ.d0 σ.Ω) kTube := by
  have h := reg_co σ
  have t : RegularZ 0 (fun q => (co σ q)ᵀ) kTube :=
    RegularZ.matrix fun _ _ => h.entry _ _
  exact (t.mul (tightZ_kBg.regularZ le_rfl)).mul h

theorem price_bg (q : KV 4) : Price 0 (kBg q) := by
  intro i j
  have h := price_kZ q
  unfold kZ at h
  rw [kBg, diagonal_apply]
  split
  · split
    · exact Price.one.neg
    · zprice [h]
  · exact .zero

theorem price_co {q : KV 4} (m : q ∈ kTube) (v : Price b σ) :
    Price b (co σ q - 1) := by
  intro i j
  rw [Matrix.sub_apply, one_apply]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [co, Collar.tilt, Collar.block_succ, Collar.put_succ, one_apply]
  · exact v.1
  · rw [ite_eq_right (Ne.symm (Fin.succ_ne_zero _))]
    exact .zero
  · exact ((price_cross v.2.1 (price_kTube m)).apply _).mono (add_zero b).ge

theorem matrix_one : Price 0 (1 : Mat) := by
  intro i j
  rw [one_apply]
  split
  · exact .one
  · exact .zero

theorem pull_close {H M : Mat} (h : Price 0 H) (u : Price b (M - 1)) (p : 0 ≤ b) :
    Price b (Mᵀ * H * M - H) := by
  have t : Price b (Mᵀ - 1) := by
    rw [← transpose_one, ← transpose_sub]
    exact fun _ _ => u.entry _ _
  have m := (u.mono p).add matrix_one
  rw [sub_add_cancel] at m
  have c := (t.matMul h).matMul m
  rw [sub_mul, one_mul, sub_mul, add_zero, add_zero] at c
  exact c.sub_trans (by simpa only [mul_sub, mul_one, zero_add] using h.matMul u)

theorem tube_shell : kTube ⊆ shell 0 1 :=
  fun q h => ⟨krad_nonneg _, le_of_sq_le_sq (by rw [krad_sq, one_pow]; exact h) zero_le_one⟩

variable [PhasePaletteTheory] [PaletteTheory]

theorem bulk_bg (v : P.Valid k) (σ : Speed) : P.Bulk k (bgT σ) :=
  PaletteTheory.unit_bulk v ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩ (reg_bg σ)

/-- Price used to characterize the glass. -/
abbrev strength : ℝ := (s 600 : ℝ)/2 - c 155

theorem size_ok : strength ≤ Sensor.size := by price []

theorem radiant (h : Chord P k σ g) :
    Radiant P k strength σ.ν g where
  valid := h.valid
  good := ⟨⟨k,h.valid⟩, h.present, h.center⟩
  width := by price [h.upper]
  high := by price []
  rate := h.speed.2.2.mono (by price [])
  bulk := by
    rw [← sub_add_cancel g (bgT σ)]
    exact h.metric.bulk.add (bulk_bg h.valid σ)
  small θ q m := (((show Price Sensor.size (g θ q - bgT σ θ q)
    from h.metric.price θ q m).sub_trans
      (pull_close (price_bg q) (price_co m h.speed) (by price []))).mono size_ok)
  sym θ q m := h.metric.ready.symm θ q (tube_shell m)

/-! ## Identification and properties of the glass -/

def delay : Dir → K
  | .plus => 0
  | .minus => K.pi

variable {G : Glass}

theorem cut (h : G.Close) (d : Dir) (θ : Phase) (n : KS2) :
    G.cut d n = G.face d θ endpt n + delay d := by
  cases d
  · rw [delay, h.plus, add_zero]
  · rw [delay, h.minus, sub_add_cancel]

theorem fresh (h : G.Close) (d : Dir) (θ : Phase) : Fresh strength d (G.face d θ) where
  smooth := h.regular d θ
  center n m := (h.start d θ n).trans (h.start d θ m).symm
  cost x hx n := h.price d θ x n hx

theorem solves (h : G.Adjusted ν g) (θ : Phase) :
    Solves strength (stamp ν g θ) (fun d => G.face d θ) G.vertex where
  fresh d := fresh h.toClose d θ
  start d := h.start d θ
  eqn d x hx hne n := by
    rw [← defect hne]
    exact h.eikonal d θ x n hx hne

theorem normalized (h : G.Adjusted ν g) (θ : Phase) :
    mean (G.face .plus θ) = endpt := by
  rw [mean, funext (h.plus θ)]
  exact h.mean

theorem no_center : Allow strength none := Price.zero

theorem adjusted (h : Sensor.Good σ g) : (glass σ.ν g).Adjusted σ.ν g := by
  apply Classical.epsilon_spec (p := fun G : Glass => G.Adjusted σ.ν g)
  obtain ⟨P,k,h⟩ := h
  let r := radiant h
  let F d θ := final none (stamp σ.ν g θ) d
  have s := r.solves no_center
  refine ⟨⟨vertex none (stamp σ.ν g 0) (final none (stamp σ.ν g 0)),
    fun d n => F d 0 endpt n + delay d, F⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun d θ n => (cool_center (r.final_cool no_center d) θ 0 n).trans
      ((s 0).start d n)
  · intro θ n
    change _ = F _ _ _ _ + 0
    rw [add_zero]
    exact cool_wall (r.final_cool no_center .plus) θ 0 n
  · intro θ n
    change _ = F _ _ _ _ + K.pi - K.pi
    rw [add_sub_cancel_right]
    exact cool_wall (r.final_cool no_center .minus) θ 0 n
  · exact fun d θ => ((s θ).fresh d).smooth
  · exact fun d θ x n hx => ((s θ).fresh d).cost x hx n
  · intro d θ x n hx hne
    rw [Glass.residual, defect hne]
    exact (s θ).eqn d x hx hne n
  · change integralZ kProb2 (fun n => F .plus 0 endpt n + 0) = _
    simp only [add_zero]
    exact r.normalized 0

theorem light (h : Sensor.Good σ g) (θ : Phase) : Light strength (stamp σ.ν g θ) :=
  let ⟨_,_,v⟩ := h
  (radiant v).light θ

theorem identifies (h : Sensor.Good σ g) (d : Dir) (θ : Phase) (hx : x ∈ wide) (n : KS2) :
    final none (stamp σ.ν g θ) d x n = (glass σ.ν g).face d θ x n :=
  have s := adjusted h
  let ⟨_,_,v⟩ := h
  let r := radiant v
  uniqueness (r.light θ) (r.light θ) (r.solves no_center θ) (solves s θ)
    (.inr ((r.normalized θ).trans (normalized s θ).symm)) (fun _ _ => rfl) d hx n

theorem glass_cool (h : Chord P k σ g) (d : Dir) :
    Cool P d fee ((glass σ.ν g).face d) :=
  ((radiant h).final_cool no_center d).congr (radiant h).broad.ready
    (fun θ _ hx => identifies h.good d θ hx)

theorem glass_even (h : Chord P k σ g) (d : Dir) (θ : Phase) (hx : x ∈ wide) (n : KS2) :
    (glass σ.ν g).face d θ x (-n) = (glass σ.ν g).face d θ x n :=
  even (light h.good θ) (solves (adjusted h.good) θ)
    (fun t y hy => h.metric.ready.invt _ t y (tube_shell hy)) d hx n

theorem fee_le : fee ≤ c 160 := by price []

theorem tube_sub : Sensor.tube ⊆ wide :=
  kThick_anti fee_le

theorem nice (h : Chord P k σ g) : Nice P (glass σ.ν g) := by
  have s := (adjusted h.good).toClose
  refine ⟨s, fun d => (glass_cool h d).weaken fee_le,
    fun d θ _ n hx => glass_even h d θ (tube_sub hx) n, fun d => ?_, ?_⟩
  · rw [funext (cut s d 0)]
    refine RegularZ.add ⟨?_, ?_⟩ (.const _)
    · rw [kThick_univ]
      exact ((fresh s d 0).smooth.angular finish).liftsOn
    · exact fun n _ => (glass_cool h d).angle _ Channel.wall_halo
        (Channel.edge_wall P).not_middle 0 n
  · intro d n
    rw [cut s d 0, cut s d 0 n, glass_even h d 0 (sub_wide finish)]

/-! ## Stability -/

def pole : KS2 := KSph.toSph 0

theorem at_zero (h : G.Close) (θ : Phase) : G.vertex = G.face .plus θ 0 pole :=
  (h.start ..).symm

variable {σ' : Speed} {g' : LabTen} {θ' : Phase} {w : ℝ}

theorem orb (h : Sensor.Good σ g) (h' : Sensor.Good σ' g')
    (δ : ∀ q ∈ kTube, stamp σ.ν g θ q = stamp σ'.ν g' θ' q) :
    (glass σ.ν g).vertex = (glass σ'.ν g').vertex ∧
    (glass σ.ν g).cut = (glass σ'.ν g').cut ∧
    ∀ d x n, x ∈ Sensor.tube →
      (glass σ.ν g).face d θ x n = (glass σ'.ν g').face d θ' x n := by
  have s := adjusted h
  have t := adjusted h'
  have e {x} := uniqueness (x := x) (light h θ) (light h' θ')
    (solves s θ) (solves t θ')
    (.inr ((normalized s θ).trans (normalized t θ').symm)) (fun q => δ q)
  refine ⟨?_, ?_, fun d _ n hx => e d (tube_sub hx) n⟩
  · rw [at_zero s.toClose θ, at_zero t.toClose θ']
    exact e .plus (sub_wide start) pole
  · funext d n
    rw [cut s.toClose d θ, cut t.toClose d θ']
    exact congrArg (· + _) (e d (sub_wide finish) n)

theorem Radiant.phase_diff (r : Radiant P k b ν g)
    (d : Price w (θ - θ')) {q : KV 4} (m : q ∈ kTube) :
    Price (b+w-fee) (g θ q - g θ' q) := by
  rw [← sub_sub_sub_cancel_right _ _ (kBg q)]
  rcases le_or_gt w fee with lo|hi
  · exact ((r.small _ _ m).sub (r.small _ _ m)).mono (by price [lo])
  let v := (mon w)⁻¹ • (θ - θ')
  have pv : Price 0 v := by unfold v; zprice [d]
  let L (t : K) := θ' + t • v
  have a : Hol (fun t => g (L t) q - kBg q) (disc fee 0) := by
    have h : Hol (fun φ => g φ q) (kBall fee θ') :=
      (r.regular.left (s := univ) fun _ _ => ⟨trivial,m⟩).hol θ' trivial
    refine (h.comp (f := L) (fun _ a _ i =>
      (Arc.const (θ' i)).add (a.smul (.const _))) ?_).sub (.const _)
    intro t ht
    rw [mem_disc, sub_zero] at ht
    change High fee (θ' + _ - θ')
    rw [add_sub_cancel_left]
    simpa only [add_zero] using ht.smul_price pv
  have cw : Price w (mon w - 0) := by zprice []
  simpa only [L, v, smul_smul, mul_inv_cancel₀ (show mon w ≠ 0 by zprice []), zero_mul, one_smul, zero_smul,
    add_sub_cancel, add_zero] using
    a.price_sub_disc (fun _ _ => r.small _ _ m) (cw.high hi) mem_kBall cw

theorem lip (h : Sensor.Good σ g) (h' : Sensor.Good σ' g')
    (v : Price w (σ - σ')) (δ : PriceT w (g - g')) :
    Near (w - c 160) (glass σ.ν g) (glass σ'.ν g') := by
  have s := adjusted h
  have t := adjusted h'
  have e θ := stability (p := w) (light h θ) (light h' θ) (solves s θ) (solves t θ)
    (.inr ((normalized s θ).trans (normalized t θ).symm)) (fun q m pq => by
      obtain ⟨_,_,a⟩ := h
      have d : Price w ((θ + q 0 • σ.ν) - (θ + q 0 • σ'.ν)) := by
        rw [add_sub_add_left_eq_sub, ← smul_sub]
        exact (pq.smul v.2.2).mono (by price [])
      exact (((radiant a).phase_diff d m).mono (by price [])).sub_trans (δ _ _ m))
  have l : w - c 160 ≤ w := by price []
  constructor
  · rw [at_zero s.toClose 0, at_zero t.toClose 0]
    exact (e 0 .plus 0 start pole).mono l
  · intro d n
    rw [cut s.toClose d 0, cut t.toClose d 0, add_sub_add_right_eq_sub]
    exact (e 0 d endpt finish n).mono l
  · intro d θ x n hx
    exact ((e θ d).through
      ((fresh s.toClose d θ).smooth.sub (fresh t.toClose d θ).smooth)
      (tube_sub hx) n).mono l

/-! ## Splicing -/

theorem pi_three : (3 : K) < K.pi := by
  have h := Real.sin_lt (show 0 < Real.pi/6 by positivity)
  rw [Real.sin_pi_div_six] at h
  simpa only [K.pi, map_ofNat] using K.real_strictMono (show 3 < Real.pi by linarith)

theorem eventually_lt {x y : K} (h : x < y) : ∀ᶠ t in nhdsZ x, t < y := by
  obtain ⟨p,hp⟩ := exists_exact (sub_ne_zero.mpr h.ne')
  filter_upwards [eventually_high_nhdsZ p] with t ht
  by_contra! e
  obtain ⟨q,l,t⟩ := ht
  exact hp.low ⟨q,l,t.of_le (sub_nonneg.mpr h.le) (sub_le_sub_right e x)⟩

def taper (x : K) := K.smoothTransition (5 * (x - 1))

theorem taper_left (h : x ≤ 1) : taper x = 0 :=
  K.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr h))

theorem taper_right : taper endpt = 1 :=
  K.smoothTransition.one_of_one_le (by unfold endpt; linarith [pi_three])

variable {t : KS2 → K}

theorem splice_face :
    (splice G t).face d θ x n =
      G.face d θ x n + taper x * (t n - G.cut d n) := rfl

theorem splice_left (h : x ≤ 1) :
    (splice G t).face d θ x = G.face d θ x :=
  funext fun _ => by rw [splice_face, taper_left h, zero_mul, add_zero]

theorem exact_near (s : G.Adjusted ν g) (h : x ∈ Ioo 0 1) (n : KS2) :
    (splice G t).residual ν g d θ x n = 0 := by
  have m : x ∈ band := ⟨h.1.le, h.2.le.trans (by linarith [pi_three])⟩
  have e : slope ((splice G t).face d θ) x n = slope (G.face d θ) x n :=
    difZ_congr ((eventually_lt h.2).mono fun _ ht => congrFun (splice_left ht.le) n) _
  rw [← s.eikonal d θ x n m h.1.ne', Glass.residual, Glass.residual,
    defect h.1.ne', defect h.1.ne', ξ, ξ,
    normal_eq h.1.ne', normal_eq h.1.ne', e, loc, splice_left h.2.le]
  rfl

abbrev patch : ℝ := 20 * (SmoothBranching.ADS.s 800 : ℝ)

theorem cool_taper (h : Channel.Wide P fee) (d : Dir) :
    Cool P d fee (fun _ x _ => taper x) := by
  refine Color.of_radius h.ready
    ((LiftsOn.const 5).mul (LiftsOn.id.sub (.const _))).smoothTransition ?_
  intro x hx
  let a := Channel.band P d (Channel.halo P fee) x
  refine ((Arc.const 5).mul (((Arc.const x).add ((Arc.const a).mul Arc.id)).sub
    (.const _))).smoothTransition ?_
  intro t ht
  have pa : Price 0 a := h.ready.band_price d hx
  zprice [pa, (mem_delta.mp ht), h.ready.price hx]

theorem patch_cost (p : ∀ d n, Price patch (G.cut d n - t n)) (d : Dir) (θ : Phase) :
    Cost patch ((splice G t).face d θ - G.face d θ) := by
  intro x _ n
  rw [Pi.sub_apply, Pi.sub_apply, splice_face, add_sub_cancel_left]
  exact ((Price.smoothTransition _).mul (p d n).sub_symm).mono (by price [])

theorem patch_resid (p : ∀ d n, Price patch (G.cut d n - t n))
    (s : G.Adjusted ν g) (f : (splice G t).Close) (l : Light strength (stamp ν g θ))
    (hx : x ∈ band) (hne : x ≠ 0) :
    Price (10 * (SmoothBranching.ADS.s 800 : ℝ)) ((splice G t).residual ν g d θ x n) := by
  have a := fresh f d θ
  have b := fresh s.toClose d θ
  have c := patch_cost p d θ
  rw [← sub_zero ((splice G t).residual ..), ← s.eikonal d θ x n hx hne,
    Glass.residual, Glass.residual, defect hne, defect hne,
    quad_diff (l.safe _ hx n) (l.safe _ hx n) (l.sym _ (loc_mem _ hx n))]
  have u := l.velocity_cost a hx n
  have v := l.velocity_cost b hx n
  exact (((c.diff a.toRound b.toRound hx n).kdot (u.add v)).mono (by price [])).sub
    ((u.kdot ((l.time_diff hx (c x hx n)).mulVec v)).mono (by price []))

theorem cool_angle (h : Channel.Wide P fee) (d : Dir) {u : KS2 → K}
    (v : RegularZ P.p u univ) : Cool P d fee (fun _ _ => u) :=
  Color.of_angle d h.ready v.liftsOn (fun n => v.hol n trivial)

theorem mended (h : Chord P k σ g)
    (l : Lifts t) (v : ∀ n, Hol t (kBall P.p n))
    (even : ∀ n, t (-n) = t n)
    (p : ∀ d n, Price patch ((glass σ.ν g).cut d n - t n)) :
    Mended P σ.ν g (splice (glass σ.ν g) t) := by
  have j : RegularZ P.p t univ := ⟨l.mono (subset_univ _), fun n _ => v n⟩
  have u := nice h
  have b := (radiant h).broad
  have c d : Cool P d fee ((splice (glass σ.ν g) t).face d) :=
    (glass_cool h d).add ((cool_taper b d).mul
      (cool_angle b d (j.sub (u.cut d))) b.ready) b.ready
  have f : (splice (glass σ.ν g) t).Close := by
    constructor
    · intro d θ n
      rw [splice_left zero_le_one]
      exact u.start d θ n
    · intro θ n
      rw [splice_face, u.plus, taper_right, one_mul, add_sub_cancel]
      rfl
    · intro θ n
      rw [splice_face, u.minus, taper_right, one_mul,
        add_comm, ← add_sub_assoc, sub_add_cancel]
      rfl
    · exact fun d θ => cool_smooth b (c d) θ
    · intro d θ x n hx
      exact ((patch_cost p d θ x hx n).mono (show strength ≤ patch by price [])).sub_trans
        (u.price d θ x n hx)
  refine ⟨⟨f, fun d => (c d).weaken fee_le, ?_, fun _ => j, fun _ => even⟩,
    fun _ θ _ _ => patch_resid p (adjusted h.good) f (light h.good θ),
    fun _ _ _ n m => exact_near (adjusted h.good) m n⟩
  intro d θ x n hx
  rw [splice_face, splice_face, u.even _ _ _ _ hx, even, u.cut_even]

end

/-! ## Joint lifting on families

ADS return observation. Joint lifting is preserved in the Picard
iteration. We use joint lifts only on closed polar segments during
the iteration; through-regularity prolongs the lifts.
-/

open Set Matrix ZoomCalc Wave Wave.Lab Screen
open Echo hiding band
open Screen.Channel (Cool Color)
open Echo.Rays (Dir)
open Glass (band)

-- We work internally with the full toolbox as indicated throughout.

set_option linter.unusedSectionVars false
variable [Request] [Design] [Block] [Loom]
variable [ArcTheory] [GenericTheory] [IntegrationTheory] [KmanTheory] [KBridgeTheory]
variable [Channel.Theory] [Channel.Transfer]
variable [ElemTheory] [PhasePaletteTheory] [PaletteTheory]

variable {X R : Type} [Reps X R] {U : Set X}

theorem lift_ktx {a : X → K} {v : X → KV 3} (p : LiftsOn a U) (q : LiftsOn v U) :
    LiftsOn (fun x => ktx (a x) (v x)) U := by
  apply LiftsOn.pi
  intro i
  cases i using Fin.cases
  · exact p
  · simpa only [ktx_succ] using q.apply _

theorem lift_dot {v w : X → KV 4} (p : LiftsOn v U) (q : LiftsOn w U) :
    LiftsOn (fun x => v x ⬝ᵥ w x) U :=
  LiftsOn.sum (fun _ _ => (p.apply _).mul (q.apply _))

theorem lift_cross {v w : X → KV 3} (p : LiftsOn v U) (q : LiftsOn w U) :
    LiftsOn (fun x => cross3 (v x) (w x)) U := by
  apply LiftsOn.pi
  intro i
  unfold cross3 arr3
  split_ifs <;> exact ((p.apply _).mul (q.apply _)).sub ((p.apply _).mul (q.apply _))

theorem lift_det {M : X → Mat} (m : LiftsOn M U) : LiftsOn (fun x => (M x).det) U := by
  simp only [Matrix.det_apply', Fin.prod_univ_four]
  exact LiftsOn.sum fun _ _ => (LiftsOn.const _).mul
    ((((m.entry _ _).mul (m.entry _ _)).mul (m.entry _ _)).mul (m.entry _ _))

theorem lift_inv {M : X → Mat} (m : LiftsOn M U) (s : ∀ x ∈ U, Safe (M x)) :
    LiftsOn (fun x => (M x)⁻¹) U := by
  apply LiftsOn.matrix
  intro i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, Matrix.adjugate_apply]
  refine ((lift_det m).inv fun _ hx => (s _ hx).det).smul
    (lift_det (LiftsOn.matrix (fun k l => ?_)))
  rcases eq_or_ne k j with rfl|e
  · simp only [Matrix.updateRow_self]
    exact .const _
  · simp only [Matrix.updateRow_ne e]
    exact m.entry k l

theorem lift_quad {M : X → Mat} (m : LiftsOn M U) {v : X → KV 4} (p : LiftsOn v U)
    (s : ∀ x ∈ U, Safe (M x)) :
    LiftsOn (fun x => quad (M x) (v x)) U :=
  lift_dot p <| LiftsOn.pi fun _ => lift_dot
    (LiftsOn.pi fun _ => (lift_inv m s).entry _ _) p

def Lift (U : Set X) (S : Set K) (A : X → Face) :=
  LiftsOn (fun p => A p.1 p.2.1 p.2.2) (U ×ˢ S ×ˢ univ)

variable {A : X → Face} {b : ℝ}

theorem Lift.eval {Y T : Type} [Reps Y T] {V : Set Y} {a : Y → X} {d : Y → K}
    {n : Y → KS2} {S : Set K} (p : Lift U S A)
    (l : LiftsOn a V) (r : LiftsOn d V) (q : LiftsOn n V)
    (m : ∀ x ∈ V, a x ∈ U ∧ d x ∈ S) :
    LiftsOn (fun x => A (a x) (d x) (n x)) V :=
  LiftsOn.comp p (l.pair (r.pair q)) fun _ h => ⟨(m _ h).1, (m _ h).2, trivial⟩

theorem Lift.rd (p : Lift U band A) (s : ∀ x ∈ U, Smooth (A x)) (i : Fin 3) :
    Lift U band (fun x y => kRderiv i (A x y)) := by
  have t := LiftOp.liftsOn (X := KS2) (B := K) (A := X × K) (D := kRderiv i) (s := (U ×ˢ band) ×ˢ univ)
    (f := fun p => A p.1 p.2) fee0 (fun _ _ h _ _ => ⟨h.1,trivial⟩)
    (fun _ _ h => (s _ h.1.1).pol h.1.2 _)
    (p.eval (V := (U ×ˢ band) ×ˢ univ)
      (a := fun p => p.1.1) (d := fun p => p.1.2) (n := Prod.snd)
      LiftsOn.id.fst.fst LiftsOn.id.fst.snd LiftsOn.id.snd (fun _ h => h.1))
  exact t.comp (A := X × K × KS2) (f := fun p => ((p.1,p.2.1),p.2.2))
    ((LiftsOn.id.fst.pair LiftsOn.id.snd.fst).pair LiftsOn.id.snd.snd)
    (fun _ h => ⟨⟨h.1,h.2.1⟩,trivial⟩)

abbrev outer := band \ {0}

theorem Lift.positive (s : ∀ x ∈ U, Smooth (A x))
    (p : Lift U outer A) (v : ∀ x ∈ U, Cost 0 (A x)) : Lift U band A := by
  apply LiftsOn.limit
  intro q
  let w := max q 1 + fee
  let t := mon w
  have hw : fee < w := by unfold w; price []
  have ht : t ∈ outer := by
    have e : 0 < t := mon_pos w
    have l : t < endpt := by unfold t; zprice +sign [hw, K.pi_pos]
    exact ⟨⟨e.le,l.le⟩,e.ne'⟩
  have m {y} (h : y ∈ band) : max y t ∈ outer :=
    ⟨⟨h.1.trans (le_max_left ..), max_le h.2 ht.1.2⟩,
      ((mon_pos _).trans_le (le_max_right ..)).ne'⟩
  refine ⟨fun a => A a.1 (max a.2.1 t) a.2.2, p.eval LiftsOn.id.fst
    (LiftsOn.id.snd.fst.max (.const t)) LiftsOn.id.snd.snd (fun _ h => ⟨h.1,m h.2.1⟩), ?_⟩
  rintro ⟨x,y,n⟩ ⟨hx,hy,_⟩
  have e : Price w (max y t - y) :=
    (show Price w t by unfold t; zprice []).of_le
      (sub_nonneg.mpr (le_max_left ..))
      (sub_le_iff_le_add.mpr (max_le (le_add_of_nonneg_left ht.1.1) (le_add_of_nonneg_right hy.1)))
  exact (((s x hx).rad hy n).price_sub_disc
    (fun _ hz => (v x hx).through (s x hx) ⟨_,hy,hz⟩ n) (e.high hw) mem_kBall e).mono
      (by unfold w; price [])

theorem Lift.ξ (p : Lift U band A) (s : ∀ x ∈ U, Smooth (A x))
    (l : Lift U band (fun x => slope (A x))) :
    LiftsOn (fun z => ξ (A z.1) z.2.1 z.2.2) (U ×ˢ outer ×ˢ univ) := by
  have m : U ×ˢ outer ×ˢ (univ : Set KS2) ⊆ U ×ˢ band ×ˢ univ :=
    fun _ h => ⟨h.1,h.2.1.1,trivial⟩
  let V := U ×ˢ outer ×ˢ (univ : Set KS2)
  have n : LiftsOn (fun z => z.2.2.1) V :=
    (tightZ_ksph_val 2).lifts_univ.comp LiftsOn.id.snd.snd fun _ _ => trivial
  have c : LiftsOn (fun z => scale z.2.1) V := (LiftsOn.const 1).add LiftsOn.id.snd.fst.cos
  have a (i) : LiftsOn (fun z => ang (A z.1) i z.2.1 z.2.2) V := by
    refine ((LiftsOn.id.snd.fst.sin.inv ?_).smul (LiftsOn.mono (p.rd s i) m)).congr ?_
    · exact fun _ h => (K.sin_pos_of_pos_of_lt_pi
        (h.2.1.1.1.lt_of_ne (Ne.symm h.2.1.2)) (lt_pi h.2.1.1)).ne'
    · intro z h; simp only [ang, ite_eq_right (show z.2.1 ≠ 0 from h.2.1.2)]
  exact lift_ktx (.const _) (((c.mul (LiftsOn.mono l m)).smul n).add
    (c.smul (lift_cross (LiftsOn.pi a) n)))

theorem Lift.loc (p : Lift U band A) :
    LiftsOn (fun z => loc (A z.1) z.2.1 z.2.2) (U ×ˢ band ×ˢ univ) :=
  lift_ktx p ((LiftsOn.id.snd.fst.sin.div ((LiftsOn.const 1).add LiftsOn.id.snd.fst.cos)
    (fun _ h => (exact_scale h.2.1).ne_zero)).smul
      ((tightZ_ksph_val 2).lifts_univ.comp LiftsOn.id.snd.snd fun _ _ => trivial))

variable {g : X → Form}

theorem rhs_lift {d : Dir} (p : Lift U band A)
    (l : Lift U band (fun x => slope (A x)))
    (r : LiftsOn (Function.uncurry g) (U ×ˢ kTube))
    (h : ∀ x ∈ U, Light b (g x))
    (a : ∀ x ∈ U, Fresh b d (A x))
    (s : ∀ x ∈ U, Smooth (rhs d (g x) (A x))) :
    Lift U band (fun x => rhs d (g x) (A x)) := by
  have m : U ×ˢ outer ×ˢ (univ : Set KS2) ⊆ U ×ˢ band ×ˢ univ :=
    fun _ hz => ⟨hz.1,hz.2.1.1,trivial⟩
  have t := r.comp (LiftsOn.id.fst.pair (p.loc.mono m)) (fun _ hz =>
    ⟨hz.1, loc_mem _ hz.2.1.1 _⟩)
  refine Lift.positive s
    ((LiftsOn.mono l m).sub ((LiftsOn.const _).mul (lift_quad t
      (p.ξ (fun x hx => (a x hx).smooth) l)
      (fun z hz => (h _ hz.1).safe _ hz.2.1.1 _)))) ?_
  intro x hx y hy n
  rw [← sub_add_cancel (rhs _ _ _ _ _) d.val]
  exact (((h x hx).rhs_cost (a x hx) hy n).mono (by price [(h x hx).high])).add (d_price d)

theorem Lift.mean (p : Lift U band A) : LiftsOn (fun x => mean (A x)) U :=
  LiftsOn.integralZ_finite (f := fun x => A x endpt)
    (p.eval LiftsOn.id.fst (.const _) LiftsOn.id.snd fun _ h => ⟨h.1,finish⟩)

theorem Lift.prim (p : Lift U band A) : Lift U band (fun x => prim (A x)) := by
  refine liftsOn_boxZ (f := fun z t => A z.1 t z.2.2) (.const 0) LiftsOn.id.snd.fst
    (p.eval LiftsOn.id.fst.fst LiftsOn.id.snd LiftsOn.id.fst.snd.snd ?_)
  rintro z ⟨⟨hx,hy,_⟩,ht⟩
  exact ⟨hx, Icc_subset_Icc_right hy.2 (by rw [← uIcc_of_le hy.1, ← boxZ_set_k]; exact ht)⟩

theorem iter_lift (a : ∀ x ∈ U, Picard b none (g x))
    (r : LiftsOn (Function.uncurry g) (U ×ˢ kTube)) (i : ℕ) :
    ∀ d, Lift U band (fun x => iter none (g x) i d) ∧
      Lift U band (fun x => slope (iter none (g x) i d)) := by
  induction i with
  | zero =>
    exact fun d => ⟨(LiftsOn.const d.val).mul LiftsOn.id.snd.fst,
      (LiftsOn.const d.val).congr (fun _ _ => (slope_bare ..).symm)⟩
  | succ i ih =>
    have t d := rhs_lift (ih d).1 (ih d).2 r (fun x hx => (a x hx).light)
      (fun x hx => (a x hx).new i d) (fun x hx => ((a x hx).step i).input d)
    have v := (LiftsOn.const endpt).sub (t .plus).prim.mean
    exact fun d => ⟨(v.comp LiftsOn.id.fst (fun _ h => h.1)).add (t d).prim,
      LiftsOn.congr (t d) (fun z h =>
        (((a _ h.1).step i).slope_eq d h.2.1 _).symm)⟩

theorem Lift.through (p : Lift U band A) (s : ∀ x ∈ U, Smooth (A x)) :
    Lift U wide A := by
  have h := through_band.liftsOn_param_of (A := X × KS2) (B := K) (w := U ×ˢ (univ : Set KS2))
    (f := fun p => A p.1.1 p.2 p.1.2)
    (p.eval LiftsOn.id.fst.fst LiftsOn.id.snd LiftsOn.id.fst.snd
      (fun _ hz => ⟨hz.1.1,hz.2⟩))
    (fun z hz _ hx => (s z.1 hz.1).rad hx z.2)
  exact h.comp (A := X × K × KS2)
    ((LiftsOn.id.fst.pair LiftsOn.id.snd.snd).pair LiftsOn.id.snd.fst)
    fun _ hz => ⟨⟨hz.1,trivial⟩,hz.2.1⟩

theorem final_lift (a : ∀ x ∈ U, Picard b none (g x))
    (r : LiftsOn (Function.uncurry g) (U ×ˢ kTube)) (d : Dir) :
    Lift U wide (fun x => final none (g x) d) := by
  apply LiftsOn.limit
  intro p
  obtain ⟨i,hi⟩ := exists_nat_gt (p-b)
  exact ⟨_, (iter_lift a r i d).1.through (fun x hx => ((a x hx).new i d).smooth),
    fun z h => ((a _ h.1).approx i d h.2.1 _).sub_symm.mono (by price [hi])⟩

theorem lift_ν {σ : X → Speed} (l : LiftsOn σ U) :
    LiftsOn (fun x => (σ x).ν) U :=
  ⟨fun y => (l.model y).2.2, fun _ hx _ hy => (l.models hx hy).2.2⟩

theorem picard {σ : Speed} {m : LabTen} (a : Sensor.Good σ m) (θ : Phase) :
    Picard strength none (stamp σ.ν m θ) :=
  let ⟨_,_,h⟩ := a
  (radiant h).picard no_center θ

theorem lift_face {σ : X → Speed} {m : X → LabTen}
    (a : ∀ x ∈ U, Sensor.Good (σ x) (m x))
    (l : LiftsOn σ U) (t : JointT m U kTube) (d : Dir) :
    Lift (U ×ˢ univ) wide (fun z => (glass (σ z.1).ν (m z.1)).face d z.2) := by
  let M (z : X × Phase) := stamp (σ z.1).ν (m z.1) z.2
  have r : LiftsOn (Function.uncurry M) ((U ×ˢ univ) ×ˢ kTube) :=
    LiftsOn.comp (p := fun p => m p.1 p.2.1 p.2.2) (B := X × Phase × KV 4) t
      (LiftsOn.id.fst.fst.pair ((LiftsOn.id.fst.snd.add
        ((LiftsOn.id.snd.apply 0).smul ((lift_ν l).comp LiftsOn.id.fst.fst
          fun _ h => h.1.1))).pair LiftsOn.id.snd))
      fun _ h => ⟨h.1.1,trivial,h.2⟩
  exact LiftsOn.congr
    (final_lift (fun z h => picard (a z.1 h.1) _) r d)
    (fun z h => identifies (a z.1.1 h.1.1) _ _ h.2.1 _)

theorem joint {σ : X → Speed} {m : X → LabTen}
    (a : ∀ x ∈ U, Sensor.Good (σ x) (m x))
    (l : LiftsOn σ U) (t : JointT m U kTube) :
    Sensor.Joint (fun x => glass (σ x).ν (m x)) U := by
  have f := lift_face a l t
  have s (x) (h : x ∈ U) := (adjusted (a x h)).toClose
  constructor
  · exact ((f .plus).eval (V := U) (LiftsOn.id.pair (.const 0)) (.const 0) (.const pole)
      (fun _ h => ⟨⟨h,trivial⟩,sub_wide start⟩)).congr
        fun _ h => (at_zero (s _ h) 0).symm
  · intro d
    exact (((f d).eval (V := U ×ˢ univ) (LiftsOn.id.fst.pair (.const 0)) (.const endpt)
      LiftsOn.id.snd (fun _ h => ⟨⟨h.1,trivial⟩,sub_wide finish⟩)).add (.const (delay d))).congr
        fun _ h => (cut (s _ h.1) d 0 _).symm
  · exact fun d => (f d).eval (LiftsOn.id.fst.pair LiftsOn.id.snd.fst)
      LiftsOn.id.snd.snd.fst LiftsOn.id.snd.snd.snd fun _ h => ⟨⟨h.1,trivial⟩,tube_sub h.2.2.1⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Optic
