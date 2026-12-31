module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Cellar.Rack
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Variation of a cell

Reflecting proof, ADS hcell.

* Automatic differentiation of the quantities from Rack.
  The first differentials inherit all regularity in extra parameters.
* Linearized Ward identities at a solution.
* Infinitesimal phase identities.
* Computation of the linearized equation at a vacant frequency.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Cellar

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc SingleTheory Mem
open scoped Matrix

variable [Request] [Design] [Block] [Loom] [FitTheory] [SingleTheory]
variable [Through] [ThroughTheory] [KmanTheory]
variable [Degree.PairTheory] [ArcTheory] [ElemTheory]

-- Internal development at a fixed base of theory assumptions.

set_option linter.unusedSectionVars false

variable {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Gauze E]
variable {A R : Type} [Reps A R] {U : Set A}
variable {C : Canopy} {e : Bool} {p q r : ℝ} {x y z : Bud}

/-! ## Differentiation -/

theorem House.priced (h : House C e p) (hx : x.Fits C e p) : h.wallet.Has x :=
  have ⟨_,g⟩ := h.solid.priced hx
  ⟨_,hx,g⟩

theorem House.in_ball (h : House C e p) (hx : x.Fits C e p) :
    ∃ q ≤ 0, x ∈ h.wallet.ball q 0 :=
  have ⟨q,hq⟩ := h.solid.priced hx
  ⟨_, min_le_right q _, h.ball.mpr ⟨hx,hq.mono (min_le_left ..)⟩⟩

namespace Method
variable {h : House C e p} {V : Wallet E} {f : Bud → E}
variable (hf : Method h V f)
include hf

theorem has (hx : x.Fits C e p) (hy : y.Fits C e p) : HasDifZ f x y (difZ f x y) :=
  have ⟨_,hq,b⟩ := h.in_ball hx
  (hf.on hq).hasDifZ b (h.priced hy)

theorem priced (hx : x.Fits C e p) (hy : y.Fits C e p) : V.Has (difZ f x y) :=
  have ⟨_,hq,b⟩ := h.in_ball hx
  have ⟨_,py⟩ := h.priced hy
  ((hf.on hq).derivative b py).has

theorem add (hx : x.Fits C e p) (hy : y.Fits C e p) (hz : z.Fits C e p) :
    difZ f x (y+z) = difZ f x y + difZ f x z :=
  have ⟨_,hq,b⟩ := h.in_ball hx
  (hf.on hq).difZ_add b (h.priced hy) (h.priced hz)

theorem smul (hx : x.Fits C e p) (hy : y.Fits C e p) (a : K) :
    difZ f x (a • y) = a • difZ f x y :=
  ((hf.has hx hy).dir_smul a).difZ

/-- Ready price. -/
theorem price (hx : x.Fits C e p) (hy : y.Fits C e p)
    (px : Price (-c 24) x) (py : Price q y) :
    Price (q - 2*c 25) (difZ f x y) :=
  ((hf.on (by price [])).derivative (h.ball.mpr ⟨hx,px⟩) ⟨hy,py⟩).price.mono (by price [])

theorem price_move (hx : x.Fits C e p) (hz : z.Fits C e p) (hy : y.Fits C e p)
    (px : Price (-c 24) x) (pz : Price (-c 24) z) (py : Price q y)
    (d : Price r (x-z)) :
    Price (q+r - 2*c 25) (difZ f x y - difZ f z y) :=
  have m := (hf.on (by price [])).derivative_map (p := q) ⟨hy,py⟩ (a := -c 24)
  (m.lip (h.ball.mpr ⟨hx,px⟩) (h.ball.mpr ⟨hz,pz⟩)
    ⟨hx.sub hz,d⟩).price.mono (by price [])

end Method

/-! ## Joint lifts via uniform error on secants -/

def step (q r : ℝ) := mon (max 1 (r - (10*q-c 25)))

theorem Method.error {h : House C e p} {V : Wallet E} {f : Bud → E}
    (hf : Method h V f)
    (hx : x.Fits C e p) (hy : y.Fits C e p)
    (hq : q ≤ 0) (px : Price q x) (py : Price q y) (r : ℝ) :
    Price r ((step q r)⁻¹ • (f (x + step q r • y) - f x) - difZ f x y) := by
  let a := max 1 (r - (10*q-c 25))
  have ax : 0 < a := lt_max_of_lt_left zero_lt_one
  have ay : r-(10*q-c 25) ≤ a := le_max_right ..
  have l := (hf.on hq).line (h.ball.mpr ⟨hx,px⟩) ⟨hy,py⟩
  have d := (Price.mon (-a)).smul (l.2.2 ax (.mon a)).2.price
  rw [smul_sub, mon_neg, inv_smul_smul₀ (mon_pos a).ne'] at d
  exact d.mono (by price [ay])

/-- In some common Fit space at a uniform price. -/
structure Couple (q : ℝ) (x y : Bud) : Prop where
  nonpos : q ≤ 0
  px : Price q x
  py : Price q y
  common : ∃ C e p, House C e p ∧ x.Fits C e p ∧ y.Fits C e p

theorem Couple.clear (h : Couple q x y) : Clear x :=
  have ⟨_,_,_,g,w,_⟩ := h.common
  g.clear w

theorem Couple.line (h : Couple q x y) (t : K) : Clear (x + t • y) :=
  have ⟨_,_,_,g,w,z⟩ := h.common
  g.clear (w.add (z.smul t))

theorem Couple.error {f : Bud → E} (h : Couple q x y)
    (hf : ∀ {C e p} (g : House C e p), ∃ V, Method g V f) (r : ℝ) :
    Price r ((step q r)⁻¹ • (f (x + step q r • y) - f x) - difZ f x y) :=
  have ⟨_,_,_,g,w,z⟩ := h.common
  have ⟨_,m⟩ := hf g
  m.error w z h.nonpos h.px h.py r

structure Lifting (x y : A → Bud) (U : Set A) : Prop where
  pair : ∃ q, ∀ a ∈ U, Couple q (x a) (y a)
  lx : Bud.Joint x U
  ly : Bud.Joint y U

namespace Lifting
variable {x y : A → Bud}
variable (l : Lifting x y U)
include l

private theorem center : Joint x U :=
  have ⟨_,hc⟩ := l.pair
  joint (fun a h => (hc a h).clear) l.lx

private theorem line (t : K) : Joint (fun a => x a + t • y a) U :=
  have ⟨_,hc⟩ := l.pair
  joint (fun a h => (hc a h).line t) (l.lx.add (l.ly.smul (.const _)))

theorem dG : Sheaf.Joint (fun a => difZ Bud.G (x a) (y a)) U :=
  have ⟨q,hc⟩ := l.pair
  LiftsOn.limit fun r =>
    let t := step q r
    ⟨_, ((l.line t).G.subJ l.center.G).smulJ (.const t⁻¹),
      fun z h => (hc _ h.1).error (fun g => ⟨_,g.mG⟩) r z.2.1 z.2.2⟩

theorem dρ :
    LiftsOn (fun z : A × KS2 => difZ Bud.ρ (x z.1) (y z.1) z.2) {z | z.1 ∈ U} :=
  have ⟨q,hc⟩ := l.pair
  LiftsOn.limit fun r =>
    let t := step q r
    ⟨_, (LiftsOn.const t⁻¹).smul ((l.line t).fields.fst.sub l.center.fields.fst),
      fun z h => (hc _ h).error (fun g => ⟨_,g.mρ⟩) r z.2⟩

theorem dσ : LiftsOn (fun a => difZ Bud.σ (x a) (y a)) U :=
  have ⟨q,hc⟩ := l.pair
  LiftsOn.limit fun r =>
    let t := step q r
    ⟨_, (LiftsOn.const t⁻¹).smul ((l.line t).mass.sub l.center.mass),
      fun a h => (hc a h).error (fun g => ⟨_,g.mσ⟩) r⟩

theorem dStress : LiftsOn (fun a => difZ Bud.stress (x a) (y a)) U :=
  have ⟨q,hc⟩ := l.pair
  LiftsOn.limit fun r =>
    let t := step q r
    ⟨_, (LiftsOn.const t⁻¹).smul ((l.line t).stress.sub l.center.stress),
      fun a h => (hc a h).error (fun g => ⟨_,g.mStress⟩) r⟩

end Lifting

/-! ## Along arcs -/

structure Trail (C : Canopy) (e : Bool) (p : ℝ) (x : K → Bud) : Prop where
  fits : ∀ t ∈ delta, (x t).Fits C e p
  arc : Arc x
  priced : ∃ q, ∀ t ∈ delta, Price q (x t)

theorem Trail.wallet {x} (hx : Trail C e p x) (h : House C e p) :
    ∃ q ≤ 0, ∀ t ∈ delta, h.wallet q (x t) :=
  have ⟨q,px⟩ := hx.priced
  ⟨_, min_le_right q _, fun t ht => ⟨hx.fits t ht,(px t ht).mono (min_le_left ..)⟩⟩

namespace Method
variable {h : House C e p} {V : Wallet E} {f : Bud → E}
variable (hf : Method h V f)
include hf

theorem arc {x} (hx : Trail C e p x) : Arc (fun t => f (x t)) :=
  have ⟨_,hq,w⟩ := hx.wallet h
  (hf.on hq).hol hx.arc fun _ ht => h.ball.mpr (w _ ht)

theorem arc_diff {x y} (hx : Trail C e p x) (hy : Trail C e p y) :
    Arc (fun t => difZ f (x t) (y t)) :=
  have ⟨_,hq,w⟩ := hx.wallet h
  have ⟨_,_,v⟩ := hy.wallet h
  (hf.on hq).arc_difZ hx.arc hy.arc (fun _ ht => h.ball.mpr (w _ ht)) v

theorem path {x} (hx : Trail C e p x) :
    HasDifZ (fun t => f (x t)) 0 1 (difZ f (x 0) (difZ x 0 1)) :=
  have ⟨_,hq,w⟩ := hx.wallet h
  (hf.on hq).path hx.arc fun _ ht => h.ball.mpr (w _ ht)

theorem line {x y} (hx : Bud.Fits C e p x) (hy : Bud.Fits C e p y) :
    HasDifZ (fun t : K => f (x + t • y)) 0 1 (difZ f x y) :=
  hasDifZ_line_iff.mpr (hf.has hx hy)

end Method

theorem House.trail (h : House C e p) (hx : x.Fits C e p) (hy : y.Fits C e p) :
    Trail C e p (fun t => x + t • y) where
  fits t _ := hx.add (hy.smul t)
  arc := .gline ..
  priced :=
    have ⟨q,g⟩ := h.priced hx
    have ⟨r,f⟩ := h.priced hy
    ⟨min q r, fun _ ht => ((g.mono (min_le_left ..)).add
      ((f.mono (min_le_right ..)).smul0 (mem_delta.mp ht).price)).price⟩

/-! ## Conservation and covariance -/

theorem Clear.mass (hx : Clear x) : x.σ = integralZ kProb2 x.ρ :=
  moments.mass_eq _ hx.plain

theorem total_pair (Y : Trio) : (Trio.scalar 1).pair Y = integralZ kProb2 Y.first := by
  simp only [Trio.scalar_pair, Pi.one_apply, one_mul]

theorem House.mass (h : House C e p) (hx : x.Fits C e p) (hy : y.Fits C e p) :
    difZ Bud.σ x y = integralZ kProb2 (difZ Bud.ρ x y) := by
  have a := h.mFields
  have first : (difZ fields x y).first = difZ Bud.ρ x y :=
    funext fun n => ((a.has hx hy).apply n).fst.uniq ((h.mρ.has hx hy).apply n)
  have d := trios.pair_dif h.pos (fun _ _ => Trio.good_scalar (.const 1))
    (fun t _ => h.good (hx.add (hy.smul t))) (.const _) (a.arc (h.trail hx hy))
  rw [(HasDifZ.const _).difZ, Trio.zero_pair, zero_add, (a.line hx hy).difZ] at d
  change HasDifZ (fun t => (Trio.scalar 1).pair _) 0 1 ((Trio.scalar 1).pair _) at d
  simp only [total_pair, first] at d
  exact (h.mσ.line hx hy).uniq (d.congr (.of_forall fun t => (h.clear (hx.add (hy.smul t))).mass.symm))

theorem Method.invariant {h : House C e p} {f : Bud → E} {V}
    (hf : Method h V f) (hx : x.Fits C e p) (hy : y.Fits C e p) {r α}
    (inv : ∀ {z}, Clear z → f (z.act r α) = f z) :
    difZ f (x.act r α) (y.act r α) = difZ f x y := by
  refine ((hf.has hx hy).congr_line (.of_forall fun t => ?_)).difZ
  rw [← Bud.act_smul, ← Bud.act_add, inv (h.clear (hx.add (hy.smul t)))]

namespace House
variable (h : House C e p) (hx : x.Fits C e p) (hy : y.Fits C e p)
include h hx hy

theorem act_dG (r α) :
    difZ Bud.G (x.act r α) (y.act r α) = (difZ Bud.G x y).act r α := by
  refine (((Sheaf.actEye r α).hasDifZ (h.mG.has hx hy)).congr_line (.of_forall fun t => ?_)).difZ
  rw [← Bud.act_smul, ← Bud.act_add]
  exact ((h.clear (hx.add (hy.smul t))).act_G ..).symm

theorem act_dσ (r α) :
    difZ Bud.σ (x.act r α) (y.act r α) = difZ Bud.σ x y :=
  h.mσ.invariant hx hy fun hz => hz.act_σ ..

theorem act_dρ (r α n) :
    difZ Bud.ρ (x.act r α) (y.act r α) (KS2.rotate r n) = difZ Bud.ρ x y n := by
  have d := ((show House _ _ _ from h.rotate r).mρ.has (h.act hx r α) (h.act hy r α))
  refine (d.apply _).uniq (((h.mρ.has hx hy).apply n).congr_line (.of_forall fun t => ?_))
  have k := KS2.rotate_inverse r⁻¹ n
  rw [inv_inv] at k
  rw [← Bud.act_smul, ← Bud.act_add, (h.clear (hx.add (hy.smul t))).act_ρ, Function.comp_apply, k]

theorem dStress_az (θ : K) (α) :
    difZ Bud.stress (x.act (KS3.az θ) α) (y.act (KS3.az θ) α) = difZ Bud.stress x y :=
  h.mStress.invariant hx hy fun hz => hz.az_stress ..

end House

/-! ## Linearized Ward identities

The gradient vanishes at the base point. Thus only its variation
contributes to the linearized test, even accounting for variation
of weights in the pairing.
-/

private theorem freeze {f : K × K → K} (hf : Hol f (delta ×ˢ delta))
    (h : ∀ t, f (0,t) = 0) :
    difZ (fun t => f (t,t)) 0 1 = difZ (fun t => f (t,0)) 0 1 := by
  have g : HolAt f 0 := by
    refine Hol.at_disc (r := 0) (hf.mono ?_) mem_disc_self
    intro z hz
    have q := mem_disc.mp hz
    rw [sub_zero] at q
    exact ⟨q.fst, q.snd⟩
  have d := g.difZ_dir_add (1,0) (0,1)
  conv at d =>
    lhs; rw [← difZ_line]
  conv at d =>
    rhs; lhs; rw [← difZ_line]
  conv at d =>
    rhs; rhs; rw [← difZ_line]
  simpa only [zero_add, Prod.mk_add_mk, add_zero, Prod.smul_mk, smul_eq_mul,
    mul_one, mul_zero, h, (HasDifZ.const _).difZ] using d

private def test : Option Clr → K → Sheaf → Sheaf → K
  | none => budPair
  | some i => fun a X Y => phaseTap a X Y i

private theorem test_zero (k a Y) : test k a 0 Y = 0 := by
  cases k
  · exact budPair_bilinear.zero_left Y
  exact phaseTap_bilinear.zero_left Y

private theorem test_dif (k) {lam : K → K} (hl : Arc lam)
    {X Y : K → Sheaf} (hx : ∀ t ∈ delta, (X t).Plain) (hy : ∀ t ∈ delta, (Y t).Plain)
    (ax : Arc X) (ay : Arc Y) (zero : X 0 = 0) :
    difZ (fun t => test k (lam t) (X t) (Y t)) 0 1 =
      test k (lam 0) (difZ X 0 1) (Y 0) := by
  let f (z : K × K) := test k (lam z.2) (X z.1) (Y z.2)
  have h : Hol f (delta ×ˢ delta) := by
    intro z az hz
    have x t ht := hx _ (hz (x := t) ht).1
    have y t ht := hy _ (hz (x := t) ht).2
    have a := ax.gcomp az.fst fun _ ht => (hz ht).1
    have b := ay.gcomp az.snd fun _ ht => (hz ht).2
    have c := hl.comp az.snd fun _ ht => (hz ht).2
    cases k
    · exact arc_budPair x y a b c
    · rename_i i
      exact arc_phaseTap x y a b c i
  have d : HasDifZ (fun t => f (t,0)) 0 1
      (test k (lam 0) (difZ X 0 1) (Y 0) +
        test k (lam 0) (X 0) (difZ (fun _ : K => Y 0) 0 1)) := by
    cases k
    · exact hasDifZ_budPair hx (fun _ _ => hy _ zero_mem_delta) ax (.const _) (lam 0) zero_mem_delta
    · rename_i i
      exact hasDifZ_phaseTap hx (fun _ _ => hy _ zero_mem_delta) ax (.const _) (lam 0) i zero_mem_delta
  rw [zero, test_zero, add_zero] at d
  exact (freeze h (fun t => by simp only [f, zero, test_zero])).trans d.difZ

theorem House.echo (h : House C e p) (hx : x.Fits C e p) (hy : y.Fits C e p) (sol : x.G = 0) :
    (∀ i, phaseTap x.lam (difZ Bud.G x y) x.X i = 0) ∧
    budPair x.lam (difZ Bud.G x y) (x.X.rTime 0) = 0 ∧
    budPair x.lam (difZ Bud.G x y) x.X.rDil = difZ Bud.virial x y := by
  let z (t : K) := x + t • y
  have z₀ : z 0 = x := by simp only [z, zero_smul, add_zero]
  have g t : Clear (z t) := h.clear (hx.add (hy.smul t))
  have l := h.trail hx hy
  obtain ⟨a,_,_,_,_,b⟩ := Bud.arc_iff.mp l.arc
  have use (k) (F : Sheaf → Sheaf) (p : ∀ t, (F (z t).X).Plain)
      (f : Arc (fun t => F (z t).X)) :
      test k x.lam (difZ Bud.G x y) (F x.X) =
        difZ (fun t => test k (z t).lam (z t).G (F (z t).X)) 0 1 := by
    have zero : (z 0).G = 0 := z₀.symm ▸ sol
    rw [test_dif k a (fun t _ => (g t).plain_G) (fun t _ => p t) (h.mG.arc l) f zero]
    change _ = test k (z 0).lam _ _
    rw [z₀]
    exact congrArg (test k x.lam · (F x.X)) (h.mG.line hx hy).difZ.symm
  refine ⟨fun i => (use (some i) id (fun t => (g t).plain) b).trans ?_,
    (use none (Sheaf.rTime 0) (fun t => (g t).plain.retain.time 0)
      ((Sheaf.arc_actions b (fun t _ => (g t).plain)).time (.const 0))).trans ?_,
    (use none Sheaf.rDil (fun t => moves.rDil.plain (g t).plain)
      (moves.rDil_arc (fun t _ => (g t).plain) b)).trans ?_⟩
  · exact ((HasDifZ.const 0).congr (.of_forall fun t => ((g t).ward.phase i).symm)).difZ
  · exact ((HasDifZ.const 0).congr (.of_forall fun t => (g t).ward.time.symm)).difZ
  · exact ((h.mVirial.line hx hy).congr (.of_forall fun t => (g t).ward.dil.symm)).difZ

/-! ## Infinitesimal phase -/

def stemlet (X : Sheaf) : Bud := { (0 : Bud) with X }

def packetEye : Eye Sheaf Bud where
  view := stemlet
  add _ _ := Bud.ext (zero_add _).symm (zero_add _).symm (zero_add _).symm
    (zero_add _).symm (zero_add _).symm rfl
  smul _ _ := Bud.ext (smul_zero _).symm (smul_zero _).symm (smul_zero _).symm
    (smul_zero _).symm (smul_zero _).symm rfl
  price h := ⟨.zero,.zero,.zero,.zero,.zero,h⟩
  arc h := Bud.arc_iff.mpr ⟨.const _,.const _,.const _,.const _,.const _,h⟩

theorem stemlet_fit {P} (hp : Sheaf.Fits C e p P) : (stemlet P).Fits C e p :=
  ⟨.zero,.zero,hp⟩

theorem comp_one (f : KS2 → K) : f ∘ KS2.rotate 1⁻¹ = f :=
  congrArg Trio.first (trios.act_one (Trio.scalar f))

theorem phase_eq (x : Bud) (α) : x.act 1 α = { x with X := x.X.act 1 α } := by
  refine Bud.ext rfl rfl ?_ (comp_one _) rfl rfl
  simp only [Bud.act, KS3.rotate_one, Matrix.one_mulVec]

private theorem dphase_X {X : Sheaf} (hx : X.Plain) (α) :
    HasDifZ (fun t : K => X.act 1 (t • α)) 0 1 (X.rPhase α) := by
  have a := hx.rotation.hasDifZ_exp 0
  simp only [smul_zero, KS3.exp_zero] at a
  have f : X.rPhase 0 = 0 := funext fun i => by rw [Sheaf.rPhase_eval, zero_dotProduct, zero_smul]; rfl
  have g := a 0
  simp only [smul_zero, Sheaf.act_id, f, add_zero] at g
  specialize a α
  rwa [g.uniq (.const _), zero_add] at a

private theorem dphase (hx : Clear x) (α) :
    HasDifZ (fun t : K => x.act 1 (t • α)) 0 1 (stemlet (x.X.rPhase α)) := by
  let y := {x with X := 0}
  have g := (packetEye.hasDifZ (dphase_X hx.plain α)).add (.const y)
  rw [add_zero] at g
  refine g.congr (.of_forall fun _ => ?_)
  beta_reduce
  rw [phase_eq]
  exact Bud.ext (zero_add _) (zero_add _) (zero_add _) (zero_add _) (zero_add _) (add_zero _)

theorem phase_arc (hx : Clear x) {α} (ha : Price 0 α) :
    Arc (fun t : K => x.act 1 (t • α)) := by
  simp only [phase_eq]
  refine Bud.arc_iff.mpr ⟨.const _,.const _,.const _,.const _,.const _, ?_⟩
  refine (Sheaf.arc_actions (.const _) (fun _ _ => hx.plain)).motion (.const _)
    (.smul .id (.const _)) (fun _ _ => by rw [sub_self]; exact .zero) (fun t ht => ?_)
  rw [zero_smul, sub_zero]
  simpa only [zero_add] using (mem_delta.mp ht).smul_price ha

theorem Method.phase {h : House C e p} {V : Wallet E} {f : Bud → E}
    (hf : Method h V f) (hx : x.Fits C e p) (α) :
    HasDifZ (fun t : K => f (x.act 1 (t • α))) 0 1 (difZ f x (stemlet (x.X.rPhase α))) := by
  obtain ⟨_,hq,hb⟩ := h.in_ball hx
  obtain ⟨a,ha⟩ := exists_price α
  have pa : Price 0 (mon (-a) • α) := by simpa only [neg_add_cancel] using (Price.mon (-a)).smul ha
  have g := (hf.on hq).chain_line (g := fun t : K => x.act 1 (t • α)) (x := 0) (v := 1)
    (mon_pos (-a)).ne'
  rw [(dphase (h.clear hx) α).difZ] at g
  simp only [smul_eq_mul, mul_one, zero_add, mul_smul, zero_smul, Bud.act_id] at g
  refine g (phase_arc (h.clear hx) pa) (fun t _ => ?_)
  refine h.ball.mpr ⟨?_,Bud.price_act (h.ball.mp hb).2 _ _⟩
  rw [phase_eq]
  exact ⟨hx.lam,hx.W,(hx.X.retain h.buffered).near (by rw [sub_self]; exact .zero) _⟩

theorem House.phase_dG (h : House C e p) (hx : x.Fits C e p) (α) :
    difZ Bud.G x (stemlet (x.X.rPhase α)) = x.G.rPhase α := by
  have g := h.mG.phase hx α
  simp only [(h.clear hx).act_G] at g
  exact g.uniq (dphase_X (h.clear hx).plain_G α)

theorem House.phase_dρ (h : House C e p) (hx : x.Fits C e p) (α) :
    difZ Bud.ρ x (stemlet (x.X.rPhase α)) = 0 := by
  have g := h.mρ.phase hx α
  simp only [(h.clear hx).act_ρ, comp_one] at g
  exact g.uniq (.const _)

/-! ## The vacant component

If one frequency isn't occupied at the base point,
only the potential itself (not its variation) is relevant there.
-/

theorem divide_out {f s : K → E} {d : E} (hd : HasDifZ f 0 1 d)
    (hs : Arc s) (a : E) (he : ∀ t, f t = a + t • s t) :
    d = s 0 := by
  apply Gauze.ext
  intro j
  have h := (HasDifZ.const (j a)).add (HasDifZ.id.smul ((j.arc hs).hasDifZ zero_mem_delta 1))
  rw [zero_smul, one_smul, add_zero, zero_add] at h
  exact (j.hasDifZ hd).uniq (h.congr (.of_forall fun _ => by simp only [he, j.add, j.smul]))

def mix (lam : K) (X P : Sheaf) :=
  afTri 0 lam X X P + afTri 0 lam X P X + afTri 0 lam P X X

theorem af_cubic (lam : K) (X P : Sheaf) (t : K) :
    afG lam (X + t • P) =
      afG lam X + t • (mix lam X P + t • (mix lam P X + t • afG lam P)) := by
  simp only [afG, ← afTri_diag, afTri_add_fst, afTri_add_snd, afTri_add_thd,
    afTri_smul_fst, afTri_smul_snd, afTri_smul_thd, mix, smul_add]
  abel

theorem mix_eq (lam : K) (X P : Sheaf) :
    mix lam X P =
      (1/2 : K) • (afG lam (X+P) - afG lam (X-P)) - afG lam P := by
  have a := af_cubic lam X P 1
  have b := af_cubic lam X P (-1)
  simp only [one_smul] at a
  simp only [neg_one_smul] at b
  have d : afG lam (X+P) - afG lam (X-P) = (2:K) • (mix lam X P + afG lam P) := by
    rw [sub_eq_add_neg X, a, b, two_smul]
    abel
  rw [d, one_div, inv_smul_smul₀ (by norm_num : (2:K) ≠ 0), add_sub_cancel_right]

theorem bend_loc {v} {X Y : Sheaf} (hv : X v = Y v) (B : Trio) :
    B.bend X v = B.bend Y v := by
  unfold Trio.bend; rw [hv]

theorem tune_loc {v} {X Y : Sheaf} (hv : X v = Y v) (a b) :
    X.detune a b v = Y.detune a b v := by
  unfold Sheaf.detune; rw [hv]

theorem House.vacant (h : House C e p) (hx : x.Fits C e p)
    {P} (hp : Sheaf.Fits C e p P) {v} (hv : x.X v = 0) :
    difZ Bud.G x (stemlet P) v =
      mix x.lam x.X P v + (Trio.scalar x.pot).bend P v - P.detune x.w x.nu v := by
  let z (t : K) := x + t • stemlet P
  let s (t : K) :=
    mix x.lam x.X P + t • (mix x.lam P x.X + t • afG x.lam P) +
      (Trio.scalar (z t).pot).bend P - P.detune x.w x.nu
  have s₀ : s 0 = mix x.lam x.X P + (Trio.scalar x.pot).bend P - P.detune x.w x.nu := by
    simp only [s, z, zero_smul, add_zero]
  have g t : (Trio.scalar (z t).pot).Good p :=
    Trio.good_scalar (h.pot (hx.add ((stemlet_fit hp).smul t)))
  have b := (hp.cased h).plain
  have a : Arc s := by
    refine Arc.gsub (Arc.gadd ?_ ?_) (.const _)
    · exact .gadd (.const _) (.gsmul .id (.gadd (.const _) (.gsmul .id (.const _))))
    · exact bends.arc (fun t _ => g t) (fun _ _ => b)
        (scalar_arc (h.mPot.arc (h.trail hx (stemlet_fit hp)))) (.const _)
  refine (divide_out ((h.mG.line hx (stemlet_fit hp)).apply v) (a v)
      (afG x.lam x.X v) ?_).trans (congrFun s₀ v)
  intro t
  have w : (z t).X v = (t • P) v := by
    change x.X v + (t • P) v = _
    rw [hv, zero_add]
  have fix {F} [AddCommGroup F] [Module K F] (f : F) : f + t • (0:F) = f := by
    rw [smul_zero, add_zero]
  change (z t).G v = _
  rw [G_eq, Pi.sub_apply, Pi.add_apply, bend_loc w, tune_loc w,
    show (z t).lam = x.lam from fix _,
    show (z t).w = x.w from fix _,
    show (z t).nu = x.nu from fix _,
    bends.smul_right _ (g _) b, (tunes.maneuver _ _).smul _ b,
    show (z t).X = x.X + t • P from rfl, af_cubic]
  simp only [s, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
  rw [smul_sub, smul_add t (_ + _) _, add_assoc, add_sub_assoc]

/-! ## At ready stems -/

structure Bench (s : Stem) (pr e : Bool) (p : ℝ) : Prop extends Stem.Ready s pr p where
  permit : e ≤ pr

variable {s t : Stem} {pr : Bool}

namespace Bench

variable (b : Bench s pr e p)
include b

theorem house : House s.can e p := b.deck.housed b.permit

theorem fit : s.toBud.Fits s.can e p := b.fits.extend (by cases e <;> decide)

theorem tag : Price (-c 24) s.toBud := b.price.1

theorem clear : Clear s.toBud := b.house.clear b.fit

theorem echoes (sol : s.G = 0) : s.Echoes e p where
  phase hy := (b.house.echo b.fit hy sol).1
  time hy := (b.house.echo b.fit hy sol).2.1
  dil hy := (b.house.echo b.fit hy sol).2.2

theorem nodal : s.Variations e p where
  dG hy :=
    have ⟨_,w⟩ := b.house.mG.priced b.fit hy
    w.1
  dρ hy :=
    have ⟨_,w⟩ := b.house.mρ.priced b.fit hy
    w.1
  dσ hy := b.house.mass b.fit hy
  price {_ q} hy py := by
    refine Price.mono (p := q - 2*c 25) ?_ (by price [])
    exact ⟨b.house.mG.price b.fit hy b.tag py, b.house.mρ.price b.fit hy b.tag py,
      b.house.mσ.price b.fit hy b.tag py⟩
  dG_add hy := b.house.mG.add b.fit hy
  dG_smul hy := b.house.mG.smul b.fit hy
  dρ_add hy := b.house.mρ.add b.fit hy
  dρ_smul hy := b.house.mρ.smul b.fit hy
  dσ_add hy := b.house.mσ.add b.fit hy
  dσ_smul hy := b.house.mσ.smul b.fit hy
  dG_act hy := b.house.act_dG b.fit hy
  dρ_act hy := b.house.act_dρ b.fit hy
  dσ_act hy := b.house.act_dσ b.fit hy
  dG_phase := b.house.phase_dG b.fit
  dρ_phase := b.house.phase_dρ b.fit
  dG_vacant hp hv := by
    refine (b.house.vacant b.fit hp hv).trans ?_
    rw [mix_eq, b.lam, bends.scalar, Sheaf.detune, sub_add_eq_sub_sub]
    rfl

end Bench

/-- For price comparisons; close enough to use exactly the same Fit space. -/
structure Twins (s t : Stem) (pr e : Bool) (p r : ℝ) : Prop where
  left : Bench s pr e p
  right : Bench t pr e p
  min : (c 30 : ℝ) ≤ r
  d : Price r (s.chart - t.chart)

namespace Twins

variable (w : Twins s t pr e p r)
include w

theorem symm : Twins t s pr e p r := ⟨w.right,w.left,w.min,w.d.sub_symm⟩

theorem matched : s.can.Matched t.can :=
  w.left.matched w.right.toReady (w.d.mono (by price [w.min]))

theorem pass (hx : x.Fits s.can e p) : x.Fits t.can e p :=
  hx.transport w.left.house.buffered w.right.house.buffered w.matched

theorem bud_diff : Price r (s.toBud - t.toBud) := w.d.1

theorem diff {V : Wallet E} {f : Bud → E} (hf : Method w.left.house V f) :
    Price (r - 2*c 25) (f s.toBud - f t.toBud) :=
  (method_lip hf w.left.fit (w.symm.pass w.right.fit) (by price [])
    w.left.tag w.right.tag w.bud_diff).mono (by price [])

theorem diff_d {V : Wallet E} {f : Bud → E} (hf : Method w.left.house V f)
    (hy : y.Fits s.can e p) (py : Price q y) :
    Price (q+r - 2*c 25) (difZ f s.toBud y - difZ f t.toBud y) :=
  hf.price_move w.left.fit (w.symm.pass w.right.fit) hy w.left.tag w.right.tag py w.bud_diff

end Twins

/-- A moving stem with controlled increment. -/
structure Tram (s : K → Stem) (pr e : Bool) (p : ℝ) : Prop where
  bench : ∀ t ∈ delta, Bench (s t) pr e p
  arc : Arc s
  inc : ∀ t ∈ delta, Price (c 30) ((s t).chart - (s 0).chart)

namespace Tram
variable {s : K → Stem} (g : Tram s pr e p)
include g

theorem root : Bench (s 0) pr e p := g.bench _ zero_mem_delta

theorem twins {t} (ht : t ∈ delta) : Twins (s t) (s 0) pr e p (c 30) :=
  ⟨g.bench _ ht,g.root,le_rfl,g.inc t ht⟩

theorem trail {y : K → Bud} (hy : ∀ t ∈ delta, (y t).Fits (s t).can e p)
    (ay : Arc y) (py : ∀ t ∈ delta, Price q (y t)) :
    Trail (s 0).can e p y :=
  ⟨fun _ ht => (g.twins ht).pass (hy _ ht), ay, _, py⟩

theorem self : Trail (s 0).can e p (fun t => (s t).toBud) :=
  g.trail (fun t h => (g.bench t h).fit) g.arc.1 (fun t h => (g.bench t h).tag)

end Tram

theorem lifting_of {s : A → Stem} {y : A → Bud}
    (h : ∀ a ∈ U, ∃ pr p, (s a).Ready pr p ∧ (y a).Fits (s a).can pr p)
    (ls : Stem.Joint s U) (ly : Bud.Joint y U) (py : ∀ a ∈ U, Price q (y a)) :
    Lifting (fun a => (s a).toBud) y U := by
  refine ⟨⟨min (-c 24) q, fun a ha => ?_⟩,ls.bud,ly⟩
  obtain ⟨k,m,f,z⟩ := h a ha
  have b : Bench (s a) k k m := ⟨f,le_rfl⟩
  exact ⟨min_le_of_left_le (by price []), b.tag.mono (min_le_left ..),
    (py a ha).mono (min_le_right ..), _,_,_,b.house,b.fit,z⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Cellar
