module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.KCoreFock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveTreeAPICoreProject
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.MetricAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.WaveWBaseWardKTile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBEEZoom

/-!
# Transfer of the real metric calculation

## Canonical metric representatives in K

Here we construct the linear and quadratic canonical metric coefficients
of a regular/free arc from its oscillator data. We work on representatives
(`RapLift`) and use just the ordinary real-world coefficients from the
Ward calculation. These are *full derivatives*.

* The real-world tame estimates give a price loss at zero derivatives
  proportional to the incoming packet bandwidth. With more derivatives
  we still get a loss linear in derivative index; this gives analyticity
  in space-time.
* The price loss estimate also applied to differences of representatives
  gives independence. Together with interpolation it lets us track
  analyticity in a phase parameter.
* We also need the cubic metric coefficient and secular slope; here we
  do not need joint analyticity or representative independence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped RealArith

section
open ZoomCalc Filter
open Ext FG WAction
open Collar (V4 M4 z put tail)
open scoped Matrix
open Ultra Pack
open scoped Matrix.Norms.Elementwise ContDiff

namespace Canon

variable [Zoom] {p q : ℝ} {x y : WallOsc} {a b : Hy GravOsc}

structure Rep (x : WallOsc) (a : Hy GravOsc) : Prop extends RapLift x a where
  state : Ev (Grav.State a)

def sample (x : WallOsc) : Hy GravOsc := fun [_] => Grav.proj (rapRep x)

lemma rep_proj [FockTheory] (hx : Pos x) (h : RapLift x a) : Rep x (Grav.proj a) :=
  let h' := rapLift_proj hx h
  ⟨h', h'.rapid.mono fun h => ⟨h, Grav.chiral_proj _⟩⟩

lemma Rep.sub (hx : Rep x a) (hy : Rep y b) : Rep (x-y) (a-b) :=
  ⟨hx.toRapLift.sub hy.toRapLift, (hx.state.and hy.state).mono fun h => h.1.sub h.2⟩

lemma Rep.smul (hx : Rep x a) {z : K} {c : Hy ℝ} (hz : Reads z c) :
    Rep (z • x) (c • a) :=
  ⟨hx.toRapLift.smul hz, hx.state.mono fun h => h.smul _⟩

structure Input (p : ℝ) (x : WallOsc) : Prop where
  nonneg : 0 ≤ p
  pos : Pos x
  band : Band p x
  price : Price (-p) x

lemma exists_input [BridgeTheory] (hx : Pos x) : ∃ p, Input p x := by
  obtain ⟨q, hq⟩ := hx.1.rapLift.exists_price
  obtain ⟨p, hp⟩ := hx.1
  have e := le_max_left (max p 0) (-q)
  exact ⟨_, (le_max_right ..).trans e, hx,
    hp.mono ((le_max_left ..).trans e) ((le_max_left ..).trans e),
    hq.mono (neg_le.mp (le_max_right ..))⟩

lemma rep_sample [BridgeTheory] [FockTheory] (hx : Pos x) : Rep x (sample x) :=
  rep_proj hx hx.1.rapLift

/-! ### Quotient for linear operations -/

abbrev across := (Set.univ : Set (KV 4))

def glaze (f : Hy RDisk) : Disk K K :=
  shadowZ _ _ f

lemma models_glaze [TransferTheory] {f : Hy RDisk} (h : RateZ f across q p) :
    ModelsOn (glaze f) f across :=
  h.tame.models_shadowZ

lemma bill_glaze [TransferTheory] {f : Hy RDisk} (h : RateZ f across q p) :
    Bill p q (glaze f) Set.univ :=
  ⟨⟨⟨_, (models_glaze h).mono (Set.subset_univ _)⟩,
      fun _ _ => (h.mono (Set.subset_univ _)).hol_shadowZ⟩,
    fun _ _ => h.price_shadowZ (Set.mem_univ _)⟩

def gap (p : ℝ) := 10^32*p
def cost (p : ℝ) := p + gap p
omit [Zoom] in
lemma le_cost (hp : 0 ≤ p) : p ≤ cost p :=
  le_add_of_nonneg_right (by unfold gap; positivity)

abbrev Op := Hy (GravOsc → RDisk)

structure Sends (p : ℝ) (F : Op) : Prop where
  linear : Ev (∀ (a b : GravOsc) (r : ℝ), Grav.State a → Grav.State b →
    F (a - r • b) = F a - r • F b)
  peak {x : WallOsc} {a : Hy GravOsc} {q : ℝ} : Rep x a → Band p x → Price q x →
    RateZ (F a) across (q - gap p) (cost p)

variable {F : Op}

lemma Sends.rate (h : Sends p F) (i : Input p x) (r : Rep x a) :
    RateZ (F a) across (-cost p) (cost p) := by
  rw [show -cost p = -p - gap p by unfold cost; ring]
  exact h.peak r i.band i.price

namespace Sends

def Rel (p : ℝ) (F : Op) (x : WallOsc) (u : Disk K K) : Prop :=
  Band p x ∧ ∃ a : Hy GravOsc, Rep x a ∧ ModelsOn u (F a) across

variable {u v : Disk K K}

lemma combine (h : Sends p F) (hx : Rel p F x u) (hy : Rel p F y v) (z : K) :
    Rel p F (x-z • y) (u-z • v) := by
  obtain ⟨bx, a, ra, ma⟩ := hx; obtain ⟨by', b, rb, mb⟩ := hy
  obtain ⟨c, hc⟩ := exists_reads z
  refine ⟨bx.sub (by'.const_smul z), _, ra.sub (rb.smul hc), fun _ h₁ _ h₂ => ?_⟩
  exact ((ma h₁ h₂).sub (hc.smul (mb h₁ h₂))).congr
    (((ra.state.and rb.state).and h.linear).mono fun ⟨⟨A, B⟩, L⟩ => congrFun (L _ _ c A B).symm _)

lemma combo {ι : Type} {y : ι → WallOsc} {v : ι → Disk K K}
    (h : Sends p F) (hx : Rel p F x u) (hy : ∀ i, Rel p F (y i) (v i))
    (s : Finset ι) (c : ι → K) :
    Rel p F (x - ∑ i ∈ s, c i • y i) (u - ∑ i ∈ s, c i • v i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hx
  | @insert i _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, sub_add_eq_sub_sub_swap,
      sub_add_eq_sub_sub_swap u]
    exact h.combine ih (hy i) _

lemma bound (h : Sends p F) (hx : Rel p F x u) (pr : Price (q + gap p) x) :
    Price q u := by
  obtain ⟨bx, a, ra, ma⟩ := hx
  have g := h.peak ra bx pr
  rw [add_sub_cancel_right] at g
  intro z
  exact (ma (Set.mem_univ z) (.rep z)).price_norm_iff.mpr (g.value (Set.mem_univ _) (.rep z))

lemma unique (h : Sends p F) (hx : Rel p F x u) (hy : Rel p F x v) : u = v := by
  have w := h.combine hx hy 1
  rw [one_smul, one_smul, sub_self] at w
  exact eq_of_price (fun _ => h.bound w .zero)

lemma arc [ArcTheory] {x : K → WallOsc} {g : K → Disk K K}
    (h : Sends p F) (a : Arc x)
    (i : ∀ t ∈ delta, Input p (x t))
    (r : ∀ t ∈ delta, Rel p F (x t) (g t)) (z) :
    Arc (fun t => g t z) := by
  apply arc_of_linear (fun j => a.apply j) (fun t ht => ⟨_, (i t ht).price⟩)
  intro q
  refine ⟨q + gap p, fun n t u c ht hu _ e => ?_⟩
  simpa only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply] using
    (h.bound (q := q) (h.combo (r t ht) (fun j => r _ (hu j)) Finset.univ c)
      (fun j => by simpa only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply] using e j) z)

variable [TransferTheory]
lemma rel (h : Sends p F) (i : Input p x) (r : Rep x a) :
    Rel p F x (glaze (F a)) :=
  ⟨i.band, _, r, models_glaze (h.rate i r)⟩

lemma unique' (h : Sends p F) (i : Input p x) (r : Rep x a) (s : Rep x b) :
    glaze (F a) = glaze (F b) :=
  h.unique (h.rel i r) (h.rel i s)

end Sends

/-! ### Estimates -/

def Tick (p : ℝ) (u : Hy ℝ) : Prop := u ≲[thin] stepR p

namespace Tick
variable {u v : Hy ℝ}
lemma mul (h : Tick p u) (g : Tick q v) : Tick (p+q) (u*v) := by
  simp only [Tick, stepR_add]
  exact Budget.Bound.mul h g

lemma mul_left (h : Tick p u) (c : ℝ) : Tick p (c*u) := by
  unfold Tick at *
  simpa only [one_mul] using (Budget.Bound.const c).mul h

lemma mono (h : Tick p u) (le : q ≤ p) : Tick q u :=
  Budget.Bound.trans h (stepR_thin_iff.mpr le)

lemma of_le (h : Tick p u) (h' : ∀ [UIdx], 0 ≤ v) (hv : Ev (v ≤ u)) : Tick p v :=
  (Budget.Bound.of_le (.of_forall h') hv).trans h

end Tick

omit [Zoom] in
private lemma nat_le_infty {n : ℕ} : (n : ℕ∞ω) ≤ ∞ := by
  rw [← WithTop.coe_natCast, WithTop.coe_le_coe]
  exact le_top

lemma rateDisk {f : Hy RDisk} (hf : Ev (ContDiff ℝ ∞ f))
    (h : ∀ (n : ℕ) (x : Hy (V 4)), Tick (q-n*p) (jnorm n f x)) :
    RateZ f across q p :=
  fun _ _ x _ n => ⟨hf.mono fun h => (h.of_le nat_le_infty).contDiffAt,
    (h n x).of_le (norm_nonneg _) (.of_forall (iteratedFDeriv_le_jnorm le_rfl))⟩

open RSec

section
open scoped Extensions.Matrix
sb_fix_matrix

def realMat : M4 ℂ →L[ℝ] M4 ℝ :=
  Complex.reLm.mapMatrix.toContinuousLinearMap

lemma rateRe {f : Hy TDisk} (hf : Ev (Exact f))
    (h : ∀ (n : ℕ) (x : Hy (V 4)), Tick (q-n*p) (jnorm n f x)) :
    RateZ (ReT f) across q p := by
  refine rateDisk (hf.mono fun h => realMat.contDiff.comp h.smooth) fun n x => ?_
  exact ((h n x).mul_left ‖realMat‖).of_le (jnorm_nonneg ..)
    (hf.mono fun h => jnorm_clm_comp realMat (h.smooth.of_le nat_le_infty).contDiffAt)

end

lemma power_loss [BridgeTheory] (r : Rep x a) (hp : 0 ≤ p) (band : Band p x)
    (price : Price q x) (n : ℕ) :
    Tick (q-loss n*(p+p)) (power (loss n) (apo a)) := by
  have h := r.toRapLift.spn_of_band band hp hp price (loss n)
  refine Budget.Bound.add h (Tick.of_le h (spn_nonneg ..) ?_)
  exact r.rapid.mono fun h => (h.spn_conj _).le

omit [Zoom] in
lemma state_apo {a} (h : Grav.State a) : (apo a).State :=
  ⟨h, by simpa [apo]⟩

lemma Rep.statePair (r : Rep x a) : Ev ((apo a).State) :=
  r.state.mono state_apo

omit [Zoom] in
lemma lin_apo {T : GravPair → TDisk}
    (add : ∀ {a b : GravPair}, a.State → b.State → T (a+b) = T a + T b)
    (smul : ∀ z : ℂ, ∀ {a : GravPair}, a.State → T (z • a) = z • T a)
    {a b} (ha : Grav.State a) (hb : Grav.State b) (r : ℝ) :
    ReT (T (apo (a - r • b))) = ReT (T (apo a)) - r • ReT (T (apo b)) := by
  have ap : apo (-r • b) = Complex.ofReal (-r) • apo b := by
    rw [Complex.coe_smul, apo, star_smul, star_trivial]
    rfl
  rw [sub_eq_add_neg, ← neg_smul,
    show apo (a + -r • b) = apo a + apo (-r • b) from Prod.ext rfl (star_add ..),
    add (state_apo ha) (state_apo (hb.smul _)), ap, smul _ (state_apo hb),
    Complex.coe_smul, neg_smul, ← sub_eq_add_neg]
  funext x
  exact (realMat.map_sub ..).trans (congrArg _ (realMat.map_smul _ _))

variable [SecMetric]

def rlCross (a b : GravOsc) : RDisk :=
  ReT (med2 (apo a) (apo b))

variable [BridgeTheory] [SecNorm] [MetricTheory]
open MetricTheory

lemma sendsOne (hp : 0 ≤ p) : Sends p rl1 where
  linear := .of_forall fun _ _ _ ha hb => lin_apo add1 smul1 ha hb _
  peak r band price := by
    apply rateRe (r.statePair.mono exact1)
    intro n z
    obtain ⟨c, _, e⟩ := estimate1 n
    refine (((power_loss r hp band price n).mul_left c).of_le (jnorm_nonneg ..)
      (r.statePair.mono fun h => e h z)).mono ?_
    rw [loss_spec]; unfold cost gap; rarith [hp, mul_nonneg hp (Nat.cast_nonneg n)]

lemma sendsTwo (i : Input p y) (s : Rep y b) : Sends p (fun a => rlCross a b) where
  linear := s.statePair.mono fun g _ _ _ ha hb => lin_apo
    (T := fun a => med2 a (apo b)) (fun x y => add2 x y g)
    (fun z {_} x => smul2 z x g) ha hb _
  peak r band price := by
    have both := r.statePair.and s.statePair
    apply rateRe (both.mono fun h => exact2 h.1 h.2)
    intro n z
    obtain ⟨c, _, e⟩ := estimate2 n
    have hp := i.nonneg
    refine ((((power_loss r hp band price n).mul_left c).mul
      (power_loss s hp i.band i.price n)).of_le (jnorm_nonneg ..)
        (both.mono fun h => e h.1 h.2 z)).mono ?_
    rw [loss_spec]; unfold cost gap; rarith [hp, mul_nonneg hp (Nat.cast_nonneg n)]

omit [SecMetric] [SecNorm] [MetricTheory] in
lemma tick3 (i : Input p x) (r : Rep x a) (n : ℕ) (c : ℝ) :
    Tick (-cost p - n*cost p) (c * power (loss n) (apo a) * power (loss n) (apo a)
      * power (loss n) (apo a)) := by
  have hp := i.nonneg
  have h := power_loss r hp i.band i.price n
  refine (((h.mul_left c).mul h).mul h).mono ?_
  rw [loss_spec]; unfold cost gap; rarith [hp, mul_nonneg hp (Nat.cast_nonneg n)]

lemma rate3 (i : Input p x) (r : Rep x a) :
    RateZ (rl3 a) across (-cost p) (cost p) := by
  apply rateRe (r.statePair.mono fun h => exact3 h h h)
  intro n z
  obtain ⟨c, _, e⟩ := estimate3 n
  exact (tick3 i r n c).of_le (jnorm_nonneg ..) (r.statePair.mono fun h => e h h h z)

variable [FockTheory]

omit [SecMetric] [SecNorm] [MetricTheory] in
lemma exists_pos (ha : Ev (Grav.State a)) (h : ∀ n : ℕ, Tick (q-n*p) (spn n a)) :
    ∃ x, Pos x ∧ Rep x a := by
  have t : TameRap a := ⟨ha.mono Grav.State.rapid, fun n => Moderate.of_thin (h n)⟩
  let x : WallOsc := shadowZ _ _ a
  have r : RapLift x a := t.rapLift_shadow
  exact ⟨x, pos_of_state (r.band_of_spn h).softZ r ha, r, ha⟩

lemma pos4 (i : Input p x) (r : Rep x a) : ∃ z, Pos z ∧ Rep z (rl4 a) := by
  refine exists_pos (p := cost p) (q := -cost p)
    (r.state.mono fun h => (real_cubic h).state) fun n => ?_
  obtain ⟨c, _, e⟩ := estimate4 n
  exact (tick3 i r n c).of_le (spn_nonneg ..)
    (r.statePair.mono fun h => (le_add_of_nonneg_right (spn_nonneg ..)).trans (e h h h))

/-! ### Coefficients -/

def h (x : WallOsc) : Disk K K := glaze (rl1 (sample x))
def cross (x y : WallOsc) : Disk K K := glaze (rlCross (sample x) (sample y))
def j (x : WallOsc) : Disk K K := cross x x

variable [TransferTheory]

lemma h_eq (i : Input p x) (r : Rep x a) : h x = glaze (rl1 a) :=
  (sendsOne i.nonneg).unique' i (rep_sample i.pos) r

omit [FockTheory] in
lemma glaze_swap (i : Input p x) (k : Input p y) (r : Rep x a) (s : Rep y b) :
    glaze (rlCross a b) = glaze (rlCross b a) := by
  apply funext; intro z
  apply (models_glaze ((sendsTwo k s).rate i r) (Set.mem_univ _) (.rep z)).uniq
  exact (models_glaze ((sendsTwo i r).rate k s) (Set.mem_univ _) (.rep z)).congr
    ((r.statePair.and s.statePair).mono fun h =>
      congrFun (congrArg ReT (swap2 h.2 h.1)) _)

lemma cross_swap (i : Input p x) (k : Input p y) : cross x y = cross y x :=
  glaze_swap i k (rep_sample i.pos) (rep_sample k.pos)

lemma j_eq (i : Input p x) (r : Rep x a) : j x = glaze (rl2 a) :=
  let s := rep_sample i.pos
  ((sendsTwo i s).unique' i s r).trans
    ((glaze_swap i i r s).trans ((sendsTwo i r).unique' i s r))

lemma bill_h (i : Input p x) : Bill (cost p) (-cost p) (h x) Set.univ :=
  bill_glaze ((sendsOne i.nonneg).rate i (rep_sample i.pos))

lemma bill_cross (i : Input p x) (k : Input p y) :
    Bill (cost p) (-cost p) (cross x y) Set.univ :=
  bill_glaze ((sendsTwo k (rep_sample k.pos)).rate i (rep_sample i.pos))

lemma models_h (i : Input p x) (r : Rep x a) : ModelsOn (h x) (rl1 a) across := by
  rw [h_eq i r]
  exact models_glaze ((sendsOne i.nonneg).rate i r)

lemma models_j (i : Input p x) (r : Rep x a) : ModelsOn (j x) (rl2 a) across := by
  rw [j_eq i r]
  exact models_glaze ((sendsTwo i r).rate i r)

lemma medPair (i : Input p x) (le : cost p ≤ q) : MedPairK q x (h x) (j x) where
  reg1 := (bill_h i).reg.weaken le
  reg2 := (bill_cross i i).reg.weaken le
  price1 z := ((bill_h i).price z trivial).mono (neg_le_neg le)
  price2 z := ((bill_cross i i).price z trivial).mono (neg_le_neg le)
  models1 r s := models_h i ⟨r, s⟩
  models2 r s := models_j i ⟨r, s⟩

/-! ### Phase parameter -/

variable [ArcTheory]

lemma arc_h {x : K → WallOsc} (a : Arc x) (i : ∀ t ∈ delta, Input p (x t)) (z) :
    Arc (fun t => h (x t) z) :=
  let s := sendsOne (i 0 zero_mem_delta).nonneg
  s.arc a i (fun t ht => s.rel (i t ht) (rep_sample (i t ht).pos)) z

lemma arc_cross {x : K → WallOsc} (a : Arc x) (i : ∀ t ∈ delta, Input p (x t))
    (k : Input p y) (z) :
    Arc (fun t => cross (x t) y z) :=
  let s := sendsTwo k (rep_sample k.pos)
  s.arc a i (fun t ht => s.rel (i t ht) (rep_sample (i t ht).pos)) z

lemma arc_j {x : K → WallOsc} (a : Arc x) (i : ∀ t ∈ delta, Input p (x t)) (z) :
    Arc (fun t => j (x t) z) :=
  arc_diag (fun t u => cross (x t) (x u) z)
    (fun t ht => (arc_cross a i (i t ht) z).congr fun u hu =>
      congrFun (cross_swap (i u hu) (i t ht)) z)
    (fun u hu => arc_cross a i (i u hu) z)

variable {A R : Type} [Reps A R] [Arcs A] [KClose A]

structure Family (p : ℝ) (x : A → WallOsc) : Prop where
  ok (t) : Input p (x t)
  lifts : Lifts (Function.uncurry x)
  hol (t) : Hol x (kBall p t)

variable {x : A → WallOsc}

omit [SecMetric] [SecNorm] [MetricTheory] [TransferTheory] in
lemma Family.joint (f : Family p x) (H : WallOsc → Disk K K) (F : GravOsc → RDisk)
    (models : ∀ {y} {a : Hy GravOsc}, Input p y → Rep y a → ModelsOn (H y) (F a) across)
    (bill : ∀ {y}, Input p y → Bill (cost p) (-cost p) (H y) Set.univ)
    (arc : ∀ {y : K → WallOsc}, Arc y → (∀ t ∈ delta, Input p (y t)) →
      ∀ z, Arc (fun t => H (y t) z)) :
    Bill (cost p) (-cost p) (Function.uncurry (H ∘ x)) Set.univ := by
  refine ⟨⟨?_, ?_⟩, fun w _ => (bill (f.ok w.1)).price _ trivial⟩
  · obtain ⟨a, ha⟩ := exists_jointRapLift
      (fun t (_ : t ∈ Set.univ) => (f.ok t).band) (f.lifts.mono (Set.subset_univ _))
    refine ⟨fun w => F (Grav.proj (a w.1)) w.2, fun w _ _ r => ?_⟩
    exact models (f.ok w.1) (rep_proj (f.ok w.1).pos (ha (Set.mem_univ _) r.fst))
      (Set.mem_univ _) r.snd
  · intro w _
    rw [kBall_prod]
    refine hol_prod (fun t _ => (bill (f.ok t)).reg.hol _ trivial) ?_
    have h := (f.hol w.1).mono (kBall_anti (le_cost (f.ok w.1).nonneg))
    intro z _ b ab mb
    exact arc (h ab mb) (fun t _ => f.ok (b t)) z

lemma Family.joint_h (f : Family p x) :
    Bill (cost p) (-cost p) (Function.uncurry (h ∘ x)) Set.univ :=
  f.joint _ rl1 models_h bill_h arc_h

lemma Family.joint_j (f : Family p x) :
    Bill (cost p) (-cost p) (Function.uncurry (j ∘ x)) Set.univ :=
  f.joint _ rl2 models_j (fun i => bill_cross i i) arc_j

end Canon
end

/-!
## Transferring vacuum and boundary conditions

We check the compatibility of the real-world and `K` vacuum-disk
equations up to the required order. In particular we obtain the
cubic vacuum equations for the canonical coefficients, with corner
identities witnessing the secular slope, and mirror symmetry when
the wall trace respects it. For the latter we transform the real data
by Fourier transform to represent the mirror.

* `Transfer.Cast`: a regular field with its representative.
* `Transfer.Drift`: a quasi-periodic secular variation (increment on
  translation by a period).
* `Canon.Seed.tiles`, `Canon.cube`: the canonical coefficients as tiles
  and cubic data needed for alignment and response.

The `reads_dT` etc lemmas work by first reading weighted jets, relying
on local tame transfer of derivatives. One then only needs algebraic
naturality of the variation formulas, as packaged via `EE.Rel`.
-/

open ZoomCalc Filter
open Ext FG WAction
open Collar (V4 M4 z put tail)
open scoped Matrix
open Ultra Pack
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

namespace Transfer
variable [Zoom]

section
variable {ι : Type}

/-! ### Residual jets -/

local notation "P" => readEERel K ℝ

private def stack (f : Hy (Matrix ι ι ℝ)) : Matrix ι ι (UIdx → ℝ) :=
  Matrix.of fun i j n => @f n i j

private def packJ (h : Hy (Raw.MJ ι ℝ)) : Raw.MJ ι (UIdx → ℝ) :=
  (stack h.1, fun i => stack (h.2.1 i), fun i j => stack (h.2.2 i j))

private def packS (s : Hy (Raw.State ι ℝ)) : Raw.State ι (UIdx → ℝ) :=
  (packJ s.1, stack s.2.1, fun n => (@s n).2.2)

omit [Zoom] in
private lemma evalJ (n) (h : Hy (Raw.MJ ι ℝ)) :
    (EE.Rel.eval n).jet 0 0 (packJ h) (@h n) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

omit [Zoom] in
private lemma evalS (n) (s : Hy (Raw.State ι ℝ)) :
    (EE.Rel.eval n).state 0 0 (packS s) (@s n) :=
  ⟨evalJ _ _, fun _ _ => rfl, rfl⟩

private lemma readM {m : Matrix ι ι K} {t : Hy (Matrix ι ι ℝ)} {b : Matrix ι ι (UIdx → ℝ)}
    (h : (P).mat 0 m b) (e : ∀ n, (EE.Rel.eval n).mat 0 b (@t n)) :
    Reads m t := by
  exact fun i j => Reads.congr (h i j) (.of_forall fun [u : UIdx] => e u i j)

variable [Fintype ι] [DecidableEq ι] [TransferTheory]
variable {z : (ι → K) → K} {Z : Hy ((ι → ℝ) → ℝ)}
variable {g h j k : Tensor ι K K} {G H J' K' : Hy (Tensor ι ℝ ℝ)}
variable {x : ι → K} {X : Hy (ι → ℝ)}

private lemma reads_wjet (r : Reads x X) (w : DrawsAt z Z x) (u : DrawsAt h H x) :
    (P).jet 0 0 (wjet z h x) (packJ (wjet Z H X)) := by
  have a : (P).jet 0 0 (jet h x) (packJ (jet H X)) :=
    ⟨u.reads r, u.spot_dm.reads r, u.spot_ddm.reads r⟩
  exact (P).weight (q := 0) (z := z x) (dz := dz K z x) (ddz := ddz K z x)
    (z' := @(fun [_] => Z X))
    (dz' := fun i => @(fun [_] => dz ℝ Z X i))
    (ddz' := stack (ddz ℝ Z X))
    (w.reads r) (fun i => (w.spot_D i).reads r)
    (fun i j => ((w.spot_D j).spot_D i).reads r) a

variable (r : Reads x X) (w : DrawsAt z Z x) (d : DrawsAt g G x)
variable (det : (g x).det ≠ 0)
include r w d det

private lemma reads_data :
    (P).state 0 0 (data z 0 g x) (packS (data Z 0 G X)) :=
  ⟨reads_wjet r w d, (d.matrix_inv det).reads r, Reads.zero (A := K)⟩

lemma reads_T (o) :
    Reads (T o z 0 g x) (T o Z 0 G X) :=
  readM ((P).T o (reads_data r w d det)) fun _ =>
    (EE.Rel.eval _).T _ (evalS _ _)

variable (u : DrawsAt h H x)
include u

lemma reads_dT (o) :
    Reads (dT o z 0 g h x) (dT o Z 0 G H X) :=
  readM ((P).dT o (reads_data r w d det) (reads_wjet r w u)) fun _ =>
    (EE.Rel.eval _).dT _ (evalS _ _) (evalJ _ _)

variable (v : DrawsAt j J' x)
include v

lemma reads_d2T (o) :
    Reads (d2T o z 0 g h j x) (d2T o Z 0 G H J' X) :=
  readM ((P).d2T o (reads_data r w d det) (reads_wjet r w u) (reads_wjet r w v)) fun _ =>
    (EE.Rel.eval _).d2T _ (evalS _ _) (evalJ _ _) (evalJ _ _)

lemma reads_d3T (a : DrawsAt k K' x) (o) :
    Reads (d3T o z 0 g h j k x) (d3T o Z 0 G H J' K' X) :=
  readM ((P).d3T o (reads_data r w d det) (reads_wjet r w u) (reads_wjet r w v)
    (reads_wjet r w a)) fun _ =>
      (EE.Rel.eval _).d3T _ (evalS _ _) (evalJ _ _) (evalJ _ _) (evalJ _ _)

end

/-! ### Background and FG coordinates -/
section
open Collar

lemma draws_factor (x : KV 4) :
    DrawsAt (fun y => factor (tail y)) (fun y => factor (tail y)) x := by
  unfold factor
  refine .div (.const (.ofNat 2)) (.add .one ?_) ?_
  · exact .sum (fun i _ => .mul (.apply .id i.succ) (.apply .id i.succ))
  · exact (add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))).ne'

lemma draws_z (x : KV 4) : DrawsAt kZ defZ x :=
  (draws_factor x).sub .one

lemma draws_bg (x : KV 4) : DrawsAt kBg bg x := by
  refine .matrix fun i j => ?_
  simp only [kBg, bg, Matrix.diagonal_apply]
  split_ifs
  · exact .neg .one
  · exact (draws_factor x).pow _
  · exact .zero

variable {w : V3 K} {W : Hy (V3 ℝ)}

lemma draws_co : DrawsAt co co (0 : K) :=
  .add .one (.div (.pow .id _) (.const (.ofNat 4)) (by norm_num))

lemma draws_rad : DrawsAt Collar.rad Collar.rad (0 : K) :=
  .div (.sub (.const (.ofNat 2)) .id) (.add (.const (.ofNat 2)) .id) (by norm_num)

lemma draws_slope : DrawsAt Collar.slope Collar.slope (0 : K) :=
  .div (.neg (.const (.ofNat 4))) (.pow (.add (.const (.ofNat 2)) .id) _) (by norm_num)

lemma draws_pt {t : K} {r : Hy ℝ} (ht : Reads t r) (hw : Reads w W) :
    DrawsAt (fun y => pt y t w) (fun y => pt y r W) 0 := by
  refine .pi fun i => ?_
  induction i using Fin.cases with
  | zero => exact .const ht
  | succ i => exact draws_rad.mul (.const (hw i))

lemma reads_proj (hw : Reads w W) : Reads (Collar.proj w) (Collar.proj W) :=
  .sub .one (fun i j => (hw i).mul (hw j))

lemma draws_frame (hw : Reads w W) :
    DrawsAt (fun y => frame y w) (fun y => frame y W) 0 := by
  refine .matrix fun i j => ?_
  induction i using Fin.cases <;> induction j using Fin.cases
  · exact .zero
  · rename_i j; exact .const (hw j)
  · rename_i i; exact draws_slope.mul (.const (hw i))
  · rename_i i j; exact draws_rad.mul (.const ((reads_proj hw).entry i j))

lemma reads_atf {a : M3 K} {A : Hy (M3 ℝ)} (hw : Reads w W) (ha : Reads a A) :
    Reads (atf w a) (atf W A) := by
  have m := reads_proj hw
  have b := ((m.mul (((Reads.ofNat (A := K) 2).inv two_ne_zero).smul
    (ha.add (show Reads aᵀ Aᵀ from fun i j => ha j i)))).mul m)
  exact b.sub (((Reads.sum (fun i _ => b.entry i i)).div (.ofNat 2) two_ne_zero).smul m)

lemma draws_coeff [TransferTheory] {f : K → K} {F : Hy (ℝ → ℝ)} {x : K}
    (h : DrawsAt f F x) (n : ℕ) :
    DrawsAt (Cal.coeff n f) (Cal.coeff n F) x := by
  refine .div ?_ (.const (.natCast _)) (by exact_mod_cast Nat.factorial_ne_zero _)
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    have l : DrawsAt (fun t : Unit → K => t ()) (fun t => t ()) (fun _ => x) :=
      .apply .id ()
    have d : DrawsAt (fun t => fun _ : Unit => t) (fun t _ => t) x :=
      .pi fun _ => .id
    have b := (DrawsAt.comp (f := fun t : Unit → K => t ()) ih l).spot_D ()
    have c := DrawsAt.comp (f := fun t => fun _ : Unit => t) (a := x) b d
    exact c
end

open Collar (M3 V3)

structure Cast (f : Disk K K) (F : Hy RDisk) : Prop where
  smooth : SmoothZ f Set.univ
  draws (x) : DrawsAt f F x

namespace Cast
variable {f g h : Disk K K} {F G H : Hy RDisk}

section
variable {t : K} {w : V3 K} {r : Hy ℝ} {W : Hy (V3 ℝ)}
variable (e : Cast f F) (ht : Reads t r) (hw : Reads w W)
include e ht hw

lemma draws_pack :
    DrawsAt (fun y => FG.pack f y t w) (fun y => FG.pack F y r W) 0 := by
  have v := draws_pt ht hw
  have m := DrawsAt.comp (e.draws _) v
  exact (draws_co.pow 2).smul
    (((draws_frame hw).transpose.matrix_mul m).matrix_mul (draws_frame hw))

lemma reads_wall : Reads (FG.wall f t w) (FG.wall F r W) :=
  fun i j => (e.draws_pack ht hw).reads .zero i.succ j.succ

variable [TransferTheory]

lemma reads_packCoef (n) :
    Reads (packCoef n f t w) (packCoef n F r W) :=
  fun i j => (draws_coeff ((e.draws_pack ht hw).entry i j) n).reads .zero

lemma reads_coef (n) :
    Reads (coef n f t w) (coef n F r W) :=
  fun i j => e.reads_packCoef ht hw n i.succ j.succ
end

lemma models_corner [TransferTheory] (e : Cast f F) :
    ModelsOn (cornerK f) (realATF F) Set.univ := by
  intro x _ X r
  have h : Reads x.2.1 X.2.1 := r.snd
  exact reads_atf h (e.reads_coef r.fst h 3)

lemma corner [TransferTheory] [TT.KTheory] {x : WallOsc} {a : Hy GravOsc}
    (e : Cast f F) (r : RapLift x a) (h : Ev (realATF F = Grav.wallReal a)) :
    cornerK f = Grav.kWallReal x :=
  funext fun y => (e.models_corner trivial (.rep y)).eq
    (TT.KTheory.models_wallReal r trivial (.rep y)) (h.mono fun h => congrFun h _)

lemma quiet [TransferTheory] (e : Cast f F) (h : Ev (RealExact F)) (t) (w : KS2) :
    Quiet f t w.1 := by
  obtain ⟨r, hr⟩ := exists_reads t; obtain ⟨W, hW⟩ := exists_reads w
  have a := e.reads_packCoef hr (show Reads w.1 W.1 from hW)
  exact ⟨fun n hn => (a n).eq .zero (h.mono fun h => (h.quiet (r, W)).lower n hn),
    fun i => ((a 3).entry i 0).eq .zero (h.mono fun h => (h.quiet (r, W)).rad i)⟩

lemma symm (e : Cast f F) (h : Ev (RealField F)) (x) : (f x).IsSymm :=
  Matrix.ext fun i j =>
    let a := (e.draws x).reads (.rep x)
    (a.entry j i).eq (a.entry i j) (h.mono fun h => (h.symm _).apply i j)

end Cast

lemma reads_tx {t : K} {r : Hy ℝ} {w : V3 K} {W : Hy (V3 ℝ)}
    (ht : Reads t r) (hw : Reads w W) : Reads (ktx t w) (tx r W) := by
  intro i
  induction i using Fin.cases with
  | zero => exact ht
  | succ i => exact hw i

lemma inTube {x} (hx : x ∈ kTube) : ∃ X : Hy (V 4), Reads x X ∧ Ev (X ∈ tube) := by
  change tail x ⬝ᵥ tail x ≤ 1 at hx
  rcases hx.lt_or_eq with h | h
  · obtain ⟨X, r⟩ := exists_reads x
    have a : Reads (tail x ⬝ᵥ tail x) (sp X ⬝ᵥ sp X) :=
      .sum fun i _ => (r i.succ).mul (r i.succ)
    exact ⟨_, r, (a.ev_lt .one h).mono fun h => h.le⟩
  · obtain ⟨r, hr⟩ := exists_reads (x 0)
    obtain ⟨w, hw⟩ := exists_reads (⟨tail x, h⟩ : KS2)
    have a : Reads (put (x 0) (tail x)) (tx r w.1) := reads_tx hr hw
    rw [Collar.put_tail] at a
    exact ⟨_, a, .of_forall w.2.le⟩

omit [Zoom] in
lemma radius_of_low {x : V 4} (h : defZ x < 1/100) :
    9/10 < Collar.radius (tail x) := by
  have h0 : 0 ≤ tail x ⬝ᵥ tail x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  change 2 / (1 + tail x ⬝ᵥ tail x) - 1 < _ at h
  rw [sub_lt_iff_lt_add, div_lt_iff₀ (by exact add_pos_of_pos_of_nonneg zero_lt_one h0)] at h
  exact Real.lt_sqrt (by norm_num) |>.mpr (by rw [abs_of_nonneg h0]; rarith [h])

namespace Cast
variable {f g h : Disk K K} {F G H : Hy RDisk}

lemma radial (e : Cast f F) (h : Ev (RealField F)) {p} (hp : 0 < p)
    {x} (hx : x ∈ kTube) (low : kZ x ≤ mon p) :
    RadialVar f x := by
  obtain ⟨X, r, w⟩ := inTube hx
  have u := (ExactPrice.real (c := 1/100) (by norm_num)).low.mon_lt_abs hp
  rw [abs_of_nonneg ((Reads.real _).nonneg (.of_forall (by norm_num)))] at u
  have a := ((draws_z x).reads r).ev_lt (.real _) (lt_of_le_of_lt low u)
  have b : Reads (put 0 (tail x)) (put 0 (tail X)) :=
    reads_tx .zero (fun i => r i.succ)
  exact (((e.draws x).reads r).mulVec b).eq .zero (((h.and w).and a).mono
    fun ⟨⟨h, w⟩, a⟩ => h.radial _ w (radius_of_low a))

lemma period (e : Cast f F) (h : Ev (RealField F)) (t w k) (hk : IntK k) :
    f (ktx (t + 2*K.pi*k) w) = f (ktx t w) := by
  obtain ⟨n, hn⟩ := hk
  obtain ⟨r, hr⟩ := exists_reads t
  obtain ⟨W, hW⟩ := exists_reads w
  have a := (e.draws _).reads (reads_tx hr hW)
  have b := (e.draws _).reads (reads_tx (hr.add
    (((Reads.ofNat 2).mul (.real Real.pi)).mul hn)) hW)
  refine b.eq a (h.mono fun h => ?_)
  have p : Function.Periodic (fun r => F (tx r W)) (2 * Real.pi) :=
    fun r => congrFun h.per (tx r W)
  rw [mul_comm _ (n : ℝ)]
  exact p.int_mul n r

lemma normal [TransferTheory] (e : Cast f F) (h : Ev (RealExact F)) :
    KNormal f :=
  let a := h.mono RealExact.toRealField
  ⟨e.smooth.mono (Set.subset_univ _), fun x _ => e.symm a x,
    fun t w _ => e.period a t w, e.quiet h, _, mon_pos 1,
    fun _ => e.radial a zero_lt_one⟩

lemma wall_zero (e : Cast f F) (h : Ev (RealExact F)) (x : KCyl) :
    FG.wall f x.1 x.2.1 = 0 := by
  obtain ⟨X, r⟩ := exists_reads x
  have a : Reads x.2.1 X.2.1 := r.snd
  exact (e.reads_wall r.fst a).eq .zero (h.mono fun h => congrFun h.fixed X)

lemma fabric (e : Cast f F) (h : Ev (RealField F)) : Fabric f :=
  ⟨e.smooth.mono (Set.subset_univ _), fun x _ => e.symm h x⟩

section
variable [TransferTheory] {x : KV 4} {X : Hy (V 4)}

lemma d1 (e : Cast f F) (r : Reads x X) :
    Reads (dN kZ kBg f x) (dN defZ bg F X) :=
  reads_dT r (draws_z x) (draws_bg x) (det_base_ne (E := K) (x := x)) (e.draws x) _

lemma d2 (e : Cast f F) (a : Cast g G) (r : Reads x X) :
    Reads (d2N kZ kBg f g x) (d2N defZ bg F G X) :=
  reads_d2T r (draws_z x) (draws_bg x) (det_base_ne (E := K) (x := x)) (e.draws x) (a.draws x) _

lemma d3 (e : Cast f F) (r : Reads x X) :
    Reads (d3N kZ kBg f f f x) (d3N defZ bg F F F X) :=
  reads_d3T r (draws_z x) (draws_bg x) (det_base_ne (E := K) (x := x))
    (e.draws x) (e.draws x) (e.draws x) _
end
end Cast

open Canon in
lemma cast_glaze [TransferTheory] {p q : ℝ} {F : Hy RDisk} (h : RateZ F across q p) :
    Cast (glaze F) F :=
  ⟨(bill_glaze h).reg.smoothZ, fun _ => (models_glaze h).drawsAt h.tame (mem_nhdsZ.mp univ_mem)⟩

/-! ### Secular field -/

variable {f k : Disk K K} {F G : Hy RDisk}

def aff (f k : Disk K K) : Disk K K :=
  fun x => f x + (x 0 / (2*K.pi)) • k x

structure Drift (f k : Disk K K) (F G : Hy RDisk) : Prop where
  front : Cast f F
  back : Cast k G
  field : Ev (RealField F)
  exact : Ev (RealExact G)

namespace Drift

variable (d : Drift f k F G)
include d

lemma field' : Ev (RealField G) := d.exact.mono RealExact.toRealField

omit d in
lemma cycle_ne : 2 * K.pi ≠ 0 := mul_ne_zero two_ne_zero K.pi_pos.ne'

lemma cast : Cast (aff f k) (affineR F G) where
  smooth := by
    unfold aff; simp only [div_eq_mul_inv]
    exact d.front.smooth.add (.smul (.mul (.apply .id' _) (.const _)) d.back.smooth)
  draws x := (d.front.draws x).add (.smul
    (.div (.apply .id _) (.const ((Reads.ofNat 2).mul (.real _))) cycle_ne)
    (d.back.draws x))

lemma fabric : Fabric (aff f k) where
  smooth := d.cast.smooth.mono (Set.subset_univ _)
  symm x _ := (d.front.symm d.field x).add ((d.back.symm d.field' x).smul _)

lemma radial (x) (h : x ∈ kTube) (low : kZ x ≤ mon 1) : RadialVar (aff f k) x := by
  rw [RadialVar, aff, Matrix.add_mulVec, Matrix.smul_mulVec,
    d.front.radial d.field zero_lt_one h low,
    d.back.radial d.field' zero_lt_one h low, smul_zero, add_zero]

lemma wall (x : KCyl) : FG.wall (aff f k) x.1 x.2.1 = FG.wall f x.1 x.2.1 := by
  let a := x.1 / (2*K.pi)
  calc
    _ = FG.wall (f + a • k) x.1 x.2.1 := rfl
    _ = FG.wall f x.1 x.2.1 + a • FG.wall k x.1 x.2.1 := by
      simp only [FG.wall, gamma, pack_add, pack_smul]; rfl
    _ = _ := by rw [d.back.wall_zero d.exact x, smul_zero, add_zero]

lemma turn (t w) :
    aff f k (ktx (t+2*K.pi) w) = (aff f k + k) (ktx t w) := by
  have u := d.front.period d.field t w 1 .one
  have v := d.back.period d.field' t w 1 .one
  rw [mul_one] at u v
  change f _ + ((t+2*K.pi) / _) • k _ = f _ + (t / _) • k _ + k _
  rw [u, v, add_div, div_self cycle_ne, add_smul, one_smul, add_assoc]

lemma increment [Cal.ZoomTheory] (t : K) (w : KS2) :
    cornerK (aff f k) (t+2*K.pi, w) - cornerK (aff f k) (t, w) = cornerK k (t, w) := by
  have a (y) : gamma (aff f k) y (t+2*K.pi) w.1 = gamma (aff f k+k) y t w.1 := by
    simp only [gamma, FG.pack, Collar.pt, show put (F := K) = @ktx _ 3 from rfl, d.turn]
  have b : coef 3 (aff f k) (t+2*K.pi) w.1 = coef 3 (aff f k+k) t w.1 := by
    rw [coef, funext a]; rfl
  simp only [cornerK, b, coef_add (d.fabric.nice (put_tube t w))
    ((d.back.fabric d.field').nice (put_tube t w)), atf_add, add_sub_cancel_left]

end Drift

/-! ### Disk symmetries -/
open RSec

def sig : Fin 4 → ℝ := Fin.cons 1 (-1)
def MR := Matrix.diagonal sig

lemma reads_mr : Reads invMat MR := by
  intro i j
  simp only [invMat, MR, Matrix.diagonal_apply]
  split
  · induction i using Fin.cases with
    | zero => exact .one
    | succ i => exact .neg .one
  · exact .zero

omit [Zoom] in
lemma mirror_re (h : TDisk) (x) : ReT (invert h) x = MR * ReT h (MR *ᵥ x) * MR := by
  have a : Collar.border (-1) = MR := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [Collar.border, MR, sig, Matrix.diagonal_apply, Matrix.one_apply,
        Collar.block, put, Ne.symm (Fin.succ_ne_zero _)]
    split <;> simp
  have b : MR.map Complex.ofReal = Matrix.diagonal (fun i => (sig i : ℂ)) := by
    ext i j
    simp only [Matrix.map_apply, MR, Matrix.diagonal_apply]
    split <;> simp
  ext i j
  simp only [ReT, invert, rotate, a, b]
  simp [MR]

section
variable {h : Hy TDisk} {x : KV 4} {X : Hy (V 4)}

lemma reads_mirror (r : Reads x X) (m : ModelsOn f (ReT h) Set.univ) :
    Reads (invMat * f (invMat *ᵥ x) * invMat) (ReT (invert h) X) :=
  ((reads_mr.mul (m trivial (reads_mr.mulVec r))).mul reads_mr).congr
    (.of_forall (mirror_re h X).symm)

lemma invariant (m : ModelsOn f (ReT h) Set.univ)
    (i : ModelsOn f (ReT (invert h)) Set.univ) :
    InvK f := by
  intro t w _
  have a := (i trivial (.rep (ktx t (-w)))).uniq (reads_mirror (.rep _) m)
  rw [← Gate.mirror_act, Gate.mirror_tx, neg_neg] at a
  exact a

lemma reads_anti (t w) (r : Reads (ktx t w) X) (m : ModelsOn f (ReT h) Set.univ) :
    Reads (invMat * f (ktx (t+K.pi) (-w)) * invMat)
      (ReT (invert (shiftT Real.pi h)) X) := by
  have a := reads_mr.mulVec r
  rw [← Gate.mirror_act, Gate.mirror_tx] at a
  have b : Reads (ktx (t+K.pi) (-w))
      (tx ((MR *ᵥ X) 0 + Real.pi) (sp (MR *ᵥ X))) :=
    reads_tx ((a 0).add (.real _)) (fun i => a i.succ)
  exact ((reads_mr.mul (m trivial b)).mul reads_mr).congr
    (.of_forall (mirror_re (shiftT Real.pi h) X).symm)

lemma odd (m : ModelsOn f (ReT h) Set.univ) (e : Ev (POdd h)) : OddK f := by
  intro t w u
  obtain ⟨X, r, rx⟩ := inTube (x := ktx t w) u
  have a : invMat * f (ktx (t+K.pi) (-w)) * invMat = -f (ktx t w) :=
    (reads_anti t w r m).eq (m trivial r).neg ((e.and rx).mono fun h =>
      congrArg (fun A => A.map Complex.re) (h.1 h.2))
  rw [← neg_neg (f (ktx t w)), ← a, mul_neg, neg_mul, neg_neg]
  exact (Gate.cancel .mirror _).symm

lemma even (m : ModelsOn f (ReT h) Set.univ) (e : Ev (PEven h)) : EvenK f := by
  intro t w u
  obtain ⟨X, r, rx⟩ := inTube (x := ktx t w) u
  have a := (reads_anti t w r m).eq (m trivial r)
    ((e.and rx).mono fun h => congrArg (fun A => A.map Complex.re) (h.1 h.2))
  rw [← a]
  exact (Gate.cancel .mirror _).symm

end
end Transfer

/-! ### The canonical triple -/

namespace Canon
open Transfer MetricTheory

lemma wall_apo [TT.Theory] (a : GravOsc) (x : cyl) :
    (apo a).wall x = (Grav.wallReal a x).map Complex.ofReal := by
  rw [TT.Theory.wall_eq]
  ext i j
  simp only [apo, TT.bar, Grav.wallReal, star_star, Pi.add_apply, Matrix.add_apply, Matrix.map_apply]
  rw [Complex.add_conj]
  rfl

variable [Zoom] {p : ℝ} {x : WallOsc} {a : Hy GravOsc}

lemma price_half : Price 0 (1/2 : K) := by
  simpa [show (2 : K) = 1+1 by norm_num, show (2 : ℝ) = 1+1 by norm_num]
    using Price.real (1/2)

/-- In addition to the packet/band price data, compatibility with spatial inversion. -/
structure Seed (p : ℝ) (x : WallOsc) : Prop extends Input p x where
  positive : 0 < p
  mirror (t w) : Grav.kWallReal x (t, -w) = Grav.kWallReal x (t, w)

variable [SecMetric]

def j2 (x : WallOsc) := (1/2 : K) • j x

structure Cube (x : WallOsc) (a : Hy GravOsc) (u : Disk K K) (s : WallOsc) : Prop where
  fabric : Fabric u
  radial (y) (hy : y ∈ kTube) : kZ y ≤ mon 1 → RadialVar u y
  eqs (y) (hy : y ∈ kTube) : Slide.Eqs True (h x) (j2 x) u y
  wall (w : KCyl) : FG.wall u w.1 w.2.1 = 0
  increment (t w) : cornerK u (t+2*K.pi, w) - cornerK u (t, w) =
    (1/6 : K) • Grav.kWallReal s (t, w)
  pos : Pos s
  rep : Rep s (rl4 a)

variable [SecNorm] [MetricTheory] [BridgeTheory] [FockTheory] [TT.KTheory]

lemma Seed.rep_mirror [SchAPI] [FourierTheory] (i : Seed p x) (r : Rep x a) :
    Rep x (SFT a) := by
  have l := r.toRapLift.rapLift_sft i.pos.1
  have s := r.state.mono Grav.State.sft
  have f : fourierZ x = x := by
    refine TT.KTheory.wallReal_inj (pos_of_state i.pos.1.fourierZ l s) i.pos ?_
    funext ⟨t, w⟩
    rw [← i.mirror]
    obtain ⟨u, hu⟩ := exists_reads t
    obtain ⟨W, hW⟩ := exists_reads w
    have hw : Reads (-w) (-W) := (show Reads w.1 W.1 from hW).neg
    exact (TT.KTheory.models_wallReal l trivial (hu.pair hW)).eq
      (TT.KTheory.models_wallReal r.toRapLift trivial (hu.pair hw))
      (r.state.mono fun h => wall_sft h _ _)
  rw [f] at l
  exact ⟨l, s⟩

variable [TransferTheory]

omit [TT.KTheory] in
lemma cast_h (i : Input p x) (r : Rep x a) : Cast (h x) (rl1 a) := by
  rw [h_eq i r]
  exact cast_glaze ((sendsOne i.nonneg).rate i r)

omit [TT.KTheory] in
lemma cast_j (i : Input p x) (r : Rep x a) : Cast (j x) (rl2 a) := by
  rw [j_eq i r]
  exact cast_glaze ((sendsTwo i r).rate i r)

lemma corner_h (i : Input p x) : cornerK (h x) = Grav.kWallReal x :=
  let r := rep_sample i.pos
  (cast_h i r).corner r.toRapLift (r.state.mono fun s => (real_cubic s).corner)

omit [FockTheory] [BridgeTheory] [TT.KTheory] [TransferTheory] in
lemma Rep.trip (r : Rep x a) : Ev (RealCubic a) := r.state.mono real_cubic

variable [Cal.ZoomTheory]

lemma Seed.tiles [TT.Theory] [SchAPI] [FourierTheory] (i : Seed p x) :
    Tile (cost p) (-1) (h x) ∧ Tile (cost p) 1 (j2 x) := by
  have r := rep_sample i.pos
  have u := i.rep_mirror r
  have mv : Ev (StepI (apo (sample x)) (apo (SFT (sample x)))) :=
    r.state.mono fun c t v => by rw [wall_apo, wall_apo, wall_sft c]
  have E := i.toInput
  have P := i.positive.trans_le (le_cost i.nonneg)
  constructor
  · have m := models_h E r
    have I := invariant (h := med1 (apo (sample x))) m
      ((models_h E u).congr_raw (((r.statePair.and u.statePair).and mv).mono
        fun ⟨⟨a, b⟩, l⟩ => congrArg ReT (invert1 a b l).symm))
    have o := odd (h := med1 (apo (sample x))) m (r.statePair.mono odd1)
    have f := r.trip.mono RealCubic.exact1
    have t := cast_h E r
    have n := t.normal f
    exact ⟨P, .of_odd n o I, (bill_h E).restrict (Set.subset_univ _), n.symm, n.quiet,
      fun _ => t.radial (f.mono RealExact.toRealField) P⟩
  · have m := models_j E r
    have I := invariant (h := med2 (apo (sample x)) (apo (sample x))) m
      ((models_j E u).congr_raw (((r.statePair.and u.statePair).and mv).mono
        fun ⟨⟨a, b⟩, l⟩ => congrArg ReT (invert2 a a b b l l).symm))
    have o := even (h := med2 (apo (sample x)) (apo (sample x))) m
      (r.statePair.mono fun a => even2 a a)
    have f := r.trip.mono RealCubic.exact2
    have t := cast_j E r
    have n := t.normal f
    have v : Tile (cost p) 1 (j x) :=
      ⟨P, .of_even n o I, (bill_cross E E).restrict (Set.subset_univ _), n.symm, n.quiet,
        fun _ => t.radial (f.mono RealExact.toRealField) P⟩
    exact v.smul price_half

lemma cube (i : Input p x) (r : Rep x a) : ∃ u s, Cube x a u s := by
  obtain ⟨s, l, b⟩ := pos4 i r
  obtain ⟨_, k⟩ := exists_input l
  have w := cast_glaze (rate3 i r)
  have z := cast_h k b
  let f := glaze (rl3 a)
  have n := r.trip.mono RealCubic.exact3
  have d : Drift f (h s) (rl3 a) (rl1 (rl4 a)) :=
    ⟨w, z, n.mono RealExact.toRealField, b.trip.mono RealCubic.exact1⟩
  have e := d.fabric
  refine ⟨(1/6 : K) • aff f (h s), s,
    ⟨.smul (.const _) e.smooth, fun y hy => (e.symm y hy).smul (1/6 : K)⟩, ?_, ?_, ?_, ?_, l, b⟩
  · intro y hy l
    rw [RadialVar, Pi.smul_apply, Matrix.smul_mulVec, d.radial y hy l, smul_zero]
  · intro y hy
    obtain ⟨Y, m, q⟩ := inTube hy
    have c := r.trip.and q
    have ih := cast_h i r
    have ij := cast_j i r
    have jj := (ij.normal (r.trip.mono RealCubic.exact2)).fabric.nice hy
    refine ⟨(ih.d1 m).eq .zero (c.mono fun ⟨g, t⟩ => g.vac1 Y t), ?_, fun _ => ?_⟩
    · have v := ((ij.d1 m).add (ih.d2 ih m)).eq .zero (c.mono fun ⟨g, t⟩ => g.vac2 Y t)
      rw [j2, dN, (dT_slot ..).smul _ jj, ← smul_add]
      exact (congrArg _ v).trans (smul_zero _)
    · have v := (((d.cast.d1 m).add (ih.d3 m)).add
        ((Reads.ofNat (A := K) 3).smul (ih.d2 ij m))).eq .zero
        (c.mono fun ⟨g, t⟩ => g.vac3 Y t)
      rw [j2, dN, (dT_slot ..).smul _ (e.nice hy), d2N, (d2T_slot2 ..).smul _ jj,
        add_right_comm, ← smul_add,
        show (1/2 : K) = (1/6)*3 by norm_num, mul_smul, ← smul_add]
      exact (congrArg _ v).trans (smul_zero _)
  · intro y
    have h := (d.wall y).trans (w.wall_zero n y)
    rw [FG.wall, gamma, pack_smul]
    exact (congrArg ((1/6 : K) • ·) h).trans (smul_zero _)
  · intro t w
    have scale (t) :
        cornerK ((1/6 : K) • aff f (h s)) (t, w) = (1/6 : K) • cornerK (aff f (h s)) (t, w) := by
      simp only [cornerK, coef_smul (e.nice (put_tube t w)), atf_smul]
    rw [scale, scale, ← smul_sub, d.increment, corner_h k]

end Canon

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward
