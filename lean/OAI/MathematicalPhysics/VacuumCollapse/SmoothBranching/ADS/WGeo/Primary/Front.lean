module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary.Sector
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTruncSingle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeBeamAPI

/-!
# Primary optical feedback

Reflecting proof, ADS §H. Properties of the compensator and velocity as
maps on the primary packet sector, using the flat-optics and through
estimates. With the chamber balances of `Balance`, this finishes the
inputs for `Compensation`.

Also develop the linearizations for use in the inverse problem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open ZoomCalc Wave Wave.Mem Pack

-- Shared assumptions throughout these internal lemmas.

set_option linter.unusedSectionVars false

/-! ## Calculus

A wrapper around wallet calculus (`Engine`) for derivatives on a solid
subspace. Inputs: arcs and a cost function.
-/
section

open Wave.Engine Filter

variable [Zoom] {E F : Type}
variable [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Gauze E]
  [AddCommGroup F] [Module K F] [Prices F] [Arcs F] [Gauze F]

structure Rule (P : E → Prop) (cost : ℝ → ℝ) (f : E → F) : Prop where
  solid : Solid P
  price {x p} : P x → Price p x → Price (cost p) (f x)
  arc {x : K → E} {p} : (∀ t ∈ delta, P (x t)) → (∀ t ∈ delta, Price p (x t)) →
    Arc x → Arc (fun t => f (x t))

lemma ball_zero {P : E → Prop} (s : Solid P) {x p} :
    x ∈ s.wallet.ball p 0 ↔ P x ∧ Price p x := by
  rw [Wallet.mem_ball, sub_zero]; rfl

namespace Rule

variable {P : E → Prop} {cost : ℝ → ℝ} {f : E → F}
    (h : Rule P cost f)
include h

lemma ball (p) : OnBall h.solid.wallet (Wallet.cash F) p (cost p) f 0 :=
  .of_bound (fun _ ha hm => h.arc (fun _ ht => ((ball_zero h.solid).mp (hm ht)).1)
      (fun _ ht => ((ball_zero h.solid).mp (hm ht)).2) ha)
    (fun _ hx => let ⟨h₁, h₂⟩ := (ball_zero h.solid).mp hx; h.price h₁ h₂)

variable [ArcTheory] {x v w : E} (hx : P x)
include hx

lemma point : ∃ p, x ∈ h.solid.wallet.ball p 0 :=
  let ⟨_, hp⟩ := h.solid.priced hx; ⟨_, (ball_zero h.solid).mpr ⟨hx, hp⟩⟩

lemma dif (hv : P v) : HasDifZ f x v (difZ f x v) :=
  let ⟨p, hp⟩ := h.point hx
  (h.ball p).hasDifZ hp (h.solid.wallet_has.mpr hv)

lemma add (hv : P v) (hw : P w) : difZ f x (v+w) = difZ f x v + difZ f x w :=
  let ⟨p, hp⟩ := h.point hx
  (h.ball p).difZ_add hp (h.solid.wallet_has.mpr hv) (h.solid.wallet_has.mpr hw)

lemma smul (hv : P v) (a : K) : difZ f x (a • v) = a • difZ f x v :=
  ((h.dif hx hv).dir_smul a).difZ

lemma derivative (hv : P v) {p q} (hp : Price p x) (hq : Price q v) :
    Price (cost p + (q-p)) (difZ f x v) :=
  (h.ball p).derivative ((ball_zero h.solid).mpr ⟨hx, hp⟩) ⟨hv, hq⟩

omit hx in
lemma path {z : K → E} {p}
    (hz : ∀ t ∈ delta, P (z t)) (hp : ∀ t ∈ delta, Price p (z t)) (ha : Arc z) :
    HasDifZ (fun t => f (z t)) 0 1 (difZ f (z 0) (difZ z 0 1)) :=
  (h.ball p).path ha (fun t ht => (ball_zero h.solid).mpr ⟨hz t ht, hp t ht⟩)

end Rule

lemma closed_dif {P : F → Prop} (s : Solid P) {f : E → F} {x v y}
    (h : HasDifZ f x v y) (hp : ∀ t : K, P (f (x+t • v))) : P y := by
  have hz : P (f x) := by simpa using hp 0
  refine s.closed fun q => ?_
  obtain ⟨t, ht⟩ := (h.limZ q).exists
  exact ⟨_, s.smul (s.sub (hp t) hz) _, ht.sub_symm⟩

end

/-! ## Sky feedback -/
variable [Request] [Design] [Book] [Block] [Loom] [Through]
  [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [KmanTheory] [KBridgeTheory]
  [KIPTheory] [FitTheory] [PoseTheory]
  [UniformPair] [Preset] [PresetOK] [WeatherTheory]
variable [ThroughTheory] [SingleTheory]
open Wave.SingleTheory WeatherTheory Pose
variable {p : Pose} {w : ℝ} {x y : Sheaf}

abbrev charge (q : ℝ) := 2*q - c 29

namespace Test

variable (hx : Test p w x)
include hx

lemma rho : EvenZ w (budρ 0 x) :=
  (moments.tight (hx.here.canopy.firm hx.here.width.tier le_top) 0 hx.tight).first

lemma rho_price {q} (hq : Price q x) : Price (2*q-Single.fee) (budρ 0 x) := by
  have h := moments.price hx.plain le_rfl (lam := 0) .zero hq
  rw [mul_zero, zero_add] at h
  exact fun n => (h n).1

lemma rho_axial (ha : x.Axial wind) : KS2.Axial (budρ 0 x) := by
  intro θ n
  let r := KS3.az θ
  have e : (budTrio 0 x).act r = budTrio 0 x :=
    (moments.act r (θ • wind) 0 hx.plain).symm.trans (congrArg (budTrio 0) (ha θ))
  have k := trios.act_mul r⁻¹ r (budTrio 0 x)
  rw [e, inv_mul_cancel, trios.act_one, Trio.act] at k
  rw [inv_inv] at k
  exact congrArg Prod.fst (congrFun k.symm n)

lemma even : EvenZ w (compensator x) :=
  ((Through.smooth_val.good 0).evenZ hx.here.width.pos.le hx.rho.reg).sub (air_even hx)

lemma cap (ha : x.Axial wind) : Cap w (compensator x) :=
  ⟨hx.even, ((Through.smooth_val.good 0).axial hx.rho.reg.smoothZ (hx.rho_axial ha)).sub
    (air_axial hx ha)⟩

lemma phase_comp (α) : compensator (x.act 1 α) = compensator x := by
  have h := moments.act 1 α 0 hx.plain
  rw [trios.act_one] at h
  unfold compensator
  rw [show budρ 0 _ = budρ 0 x from congrArg Trio.first h, (phase hx α).1]

end Test

lemma Here.gamma (h : Here p w) : Rule (Test p w) charge compensator where
  solid := h.solid
  price hx hq :=
    let s := Through.smooth_val.price h.width.pos.le 0 hx.rho.reg (hx.rho_price hq)
    (s.mono (by unfold charge Single.fee; price [h.width.tier.2])).sub (cost hx hq).1
  arc hx hq ha :=
    let r := moments.arc (fun t ht => (hx t ht).plain) (.const 0) ha
    (Through.smooth_val.arc h.width.pos.le (.const 0) (by simp)
      (ρ := fun t => budρ 0 _) (fun n => (r.apply n).fst)
      (fun t ht => (hx t ht).rho.reg) (fun t ht => (hx t ht).rho_price (hq t ht))).gsub
      (arc hx hq ha).1

lemma Here.velocity (h : Here p w) : Rule (Test p w) charge afWind where
  solid := h.solid
  price hx hq := (cost hx hq).2
  arc hx hq ha := (arc hx hq ha).2

lemma Nice.arc (hx : Nice p w x) (hy : Nice p w y) :
    Arc (fun t => compensator (x + t • y)) :=
  hx.here.gamma.arc (fun _ ht => (hx.line hy ht).toTest) (fun _ ht => (hx.line hy ht).price) (.gline x y)

lemma Nice.air_raw (hx : Nice p base x) : RawSky (air x) :=
  ⟨air_even hx.toTest, air_axial hx.toTest hx.axial, (fine hx).1, (fine hx).2.1⟩

theorem front : FrontTheory where
  raw_zero := raw_zero
  complete := raw_complete
  raw hx := ⟨hx.even, (hx.cap hx.axial).axial, (fine hx).2.2.1, (fine hx).2.2.2.1⟩
  lip := cancel_lip (fun _ _ => Nice.arc)
  joint {x} hx lj := by
    obtain ⟨a, b⟩ := joint (fun p hp => (hx p hp).toTest) (fun p hp => (hx p hp).price) .id lj
    have l := moments.joint (fun p hp => (hx p hp).plain) (.const 0) lj
    have g := Through.smooth_val.lifts (ρ := fun p => budρ 0 (x p))
      (s := valid) (.const 0) (fun p hp => (hx p hp).rho.reg) (l.fst.mono (fun _ h => h.1))
    exact ⟨(g.mono (fun _ h => ⟨h, trivial⟩)).sub a,
      lift_slope (fun p hp => wind_reg (hx p hp).toTest) b⟩
  level := raw_level
  field hx := raw_neg hx.air_raw

/-! ## Linearization of the compensation -/

abbrev feedback (x : Sheaf) := difZ compensator x

lemma Test.feedback (hx : Test p w x) (hy : Test p w y)
    (ax : x.Axial wind) (ay : y.Axial wind) :
    Cap w (feedback x y) :=
  closed_dif (solid_cap w) (hx.here.gamma.dif hx hy)
    (fun _ => (hx.add (hy.smul _)).cap (axial_add ax (axial_smul ay _)))

lemma Nice.gain (hx : Nice p w x) (hy : Nice p w y)
    (h : ∀ v, mixed (x v) (y v) = 0) :
    Price 0.7 (feedback x y) :=
  cancel_dif hx hy h (hx.arc hy) (hx.arc hy.neg) (hx.here.gamma.dif hx.toTest hy.toTest)

/-- Potential field, including level. -/
def field : Eye Bud Sky where
  view b n := b.W n - b.b
  add b z := by funext; exact add_sub_add_comm ..
  smul a b := by funext n; exact (smul_sub a (b.W n) b.b).symm
  price h n := (h.2.2.2.1 n).sub h.2.1
  arc h n := (h.2.2.2.1 n).sub h.2.1

lemma miss_eq {b : Bud} (hb : b.lam = 0) : miss b = field b - compensator b.X := by
  funext
  simp only [miss, field, compensator, Pi.add_apply, Pi.sub_apply, Bud.pot, Bud.ρ, hb]
  abel

lemma dmiss_eq {b z : Bud} (hb : b.lam = 0) (hz : z.lam = 0)
    (hx : Test p w b.X) (hy : Test p w z.X) :
    difZ miss b z = field z - feedback b.X z.X := by
  have a : HasDifZ field.view b z (field z) := field.hasDifZ .id
  have c : HasDifZ (fun v : Bud => compensator v.X) b z (feedback b.X z.X) :=
    (hx.here.gamma.dif hx hy).congr_line (.of_forall fun _ => rfl)
  exact ((a.sub c).congr_line (g := miss) (y := b) (w := z) (.of_forall fun t =>
    (miss_eq (by simp [hb, hz])).symm)).difZ

/-! ## Velocity -/

open Matrix Filter

abbrev Flow := KS2 → Fin 3 → K

structure Stream (v : Flow) : Prop where
  reg : RegularZ base v Set.univ
  odd (n) : v (-n) = -v n
  axial (θ n) : v (KS2.rotate (KS3.az θ) n) = (KS3.az θ).rotate *ᵥ v n

def radial : Eye Flow Sky where
  view v n := v n ⬝ᵥ n.val
  add _ _ := funext fun _ => add_dotProduct ..
  smul a v := funext fun n => smul_dotProduct a (v n) n.val
  price {q _} h n := Price.sum (fun i _ =>
    add_zero q ▸ (h n i).mul ((exactPrice_ksph_val n).price i))
  arc h n := Arc.sum (fun i _ => (h n i).mul (.const _))

lemma radial_apply (v : Flow) (n) : radial v n = v n ⬝ᵥ n.val := rfl

namespace Stream
variable {u v : Flow}

lemma cap (h : Stream u) : Cap base (radial u) := by
  refine ⟨⟨fun n => ?_, ?_⟩, fun θ n => ?_⟩
  · rw [radial_apply, radial_apply, h.odd];change -u n ⬝ᵥ -n.val = _;simp
  · exact RegularZ.sum (t := Finset.univ) (fun i _ => (h.reg.apply i).mul
      (((tightZ_ksph_val 2).regularZ positive_base.le).apply i))
  · rw [radial_apply, radial_apply, h.axial]
    exact KS3.rotate_dot ..

lemma zero : Stream 0 := ⟨.const 0, by simp, by simp⟩

lemma add (h : Stream u) (g : Stream v) : Stream (u+v) :=
  ⟨h.reg.add g.reg,
    by simp [h.odd, g.odd, add_comm],
    by simp [h.axial, g.axial, mulVec_add]⟩

lemma smul (h : Stream u) (a : K) : Stream (a • u) :=
  ⟨(RegularZ.const a).smul h.reg, by simp [h.odd], by simp [h.axial, mulVec_smul]⟩

lemma limit {s} (h : Convs s u) (g : ∀ᶠ n in atTop, Stream (s n)) : Stream u where
  reg := .limit fun q =>
    let ⟨_, hs, hq⟩ := (g.and (h q)).exists
    ⟨_, hs.reg, fun n _ => hq n⟩
  odd n := ((h.limZ.apply (-n)).congr (g.mono fun _ hs => hs.odd n)).uniq (h.limZ.apply n).neg
  axial θ n := by
    funext i

    refine (((h.limZ.apply _).apply i).congr
      (g.mono fun _ hs => congrFun (hs.axial θ n) i)).uniq ?_
    exact LimZ.sum (s := Finset.univ) (fun j _ =>
      (LimZ.const ((KS3.az θ).rotate i j)).mul ((h.limZ.apply n).apply j))

end Stream

lemma radial_limit {s : ℕ → Flow} {u} (h : Convs s u) :
    Convs (fun n => radial (s n)) (radial u) :=
  fun q => (h q).mono fun _ hn => by rw [←radial.sub]; exact radial.price hn

/-- Size plus Lipschitz-size in radial component. -/
def flux : Wallet Flow where
  val q u := Stream u ∧ Price q u ∧ cash q (radial u)
  law := {
    zero := ⟨.zero, .zero, radial.zero ▸ Wallet.val.zero⟩
    add hx hy := ⟨hx.1.add hy.1, hx.2.1.add hy.2.1, by rw [radial.add]; exact hx.2.2.add hy.2.2⟩
    smul ha hx := ⟨hx.1.smul _, ha.smul hx.2.1, by rw [radial.smul]; exact hx.2.2.smul ha⟩
    mono hx h := ⟨hx.1, hx.2.1.mono h, hx.2.2.mono h⟩
    close g := ⟨(g _ (sub_one_lt _)).1, .close fun _ h => (g _ h).2.1, .close fun _ h => (g _ h).2.2⟩
    bound hx := hx.2.1
    limit h g := ⟨.limit h (g.mono fun _ => And.left), h.price (g.mono fun _ hs => hs.2.1),
      .limit (radial_limit h) (g.mono fun _ hs => hs.2.2)⟩
  }

lemma Nice.flux_bound (hx : Nice p base x) : flux 0 (afWind x) :=
  let s : Stream (afWind x) :=
    ⟨wind_reg hx.toTest, wind_odd hx.toTest, wind_spin hx.toTest hx.axial⟩
  let ⟨q, g⟩ := (fine hx).2.2.2.2
  ⟨s, q, s.cap, radial.price q, g⟩

lemma flux_dif {v : K → Flow} {d}
    (ha : Arc v) (h : ∀ t ∈ delta, flux 0 (v t)) (hd : HasDifZ v 0 1 d) :
    flux 0 d :=
  let s : Engine.ArcBall flux 0 v := ⟨ha, h⟩
  hd.difZ ▸ s.deriv.bound _ zero_mem_delta

lemma Nice.flux_change (hx : Nice p base x) (hy : Nice p base y) :
    flux 0 (difZ afWind x y) := by
  have g := hx.here.velocity
  exact flux_dif (g.arc (fun _ ht => (hx.line hy ht).toTest) (fun _ ht => (hx.line hy ht).price)
    (.gline x y)) (fun _ ht => (hx.line hy ht).flux_bound)
    (hasDifZ_line_iff.mpr (g.dif hx.toTest hy.toTest))

section
open scoped KArith
variable [FrontTheory]

def breeze (p : Pose) := afWind (cell p).X

lemma breeze_dif (hp : Inside p) {v : Pose} {q} (hv : Price q v) :
    HasDifZ breeze p v (difZ breeze p v) ∧ flux (q-0.01) (difZ breeze p v) := by
  have s : Price 0.01 (mon (-(q-0.01)) • v) :=
    ((Price.mon _).smul hv).mono (by karith)
  have b : Engine.ArcBall flux 0 (fun t => breeze (p + t • mon (-(q-0.01)) • v)) :=
    ⟨(motion hp s).2.1, fun _ ht => (nice (hp.move (by norm_num) s ht)).flux_bound⟩
  have d := (hasDifZ_line_iff.mp (b.hasDifZ zero_mem_delta)).dir_smul (mon (q-0.01))
  rw [show ∀ r, mon r • mon (-r) • v = v from fun _ => by
    rw [mon_neg, smul_inv_smul₀ (mon_pos _).ne']] at d
  rw [d.difZ]
  exact ⟨d, by simpa only [add_zero] using (b.deriv.bound _ zero_mem_delta).smul (.mon (q-0.01))⟩

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Primary.front

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary
