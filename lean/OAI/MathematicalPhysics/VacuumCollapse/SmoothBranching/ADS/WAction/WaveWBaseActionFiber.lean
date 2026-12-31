module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionRescale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Compact operators on germs

Transfer of the differential-algebraic results to fields in `Cal`,
proving `WAction.Theory`. See also the coordinate and defining-function
change agreement below.
We use the ring `Fiber x E` of germs of smooth fields at a point
(`EE.Spot`). The operators of `WAction`, acting on fields representing
germs, give representatives for the corresponding `Formal` operators
calculated in this ring.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction

set_option autoImplicit false

@[expose] public section

noncomputable section
section

open Filter Cal Ext Ext.EE.Spot Ext.EE.Spot.Fiber
open scoped Matrix

variable {ι F E : Type} [Fintype ι] [DecidableEq ι]
variable [Field F] [Field E] [Algebra F E] [Streets F] [Spots F F] [Spots F E] [Laws F E]
variable {x : ι → F}
variable {G H K L : Matrix ι ι (Fiber x E)} {M Z : Fiber x E}
  {g h k l : Tensor ι F E} {μ : (ι → F) → E} {z : (ι → F) → F}

lemma SymAt.rep (hh : SymAt h x) : RepM (germM x h) h := repM hh.nice

lemma SymAt.r_symm (hh : SymAt h x) : (germM x h).IsSymm := hh.rep.isSymm_iff.mpr hh.symm

namespace Bridge
open scoped TensorRing.Gen

/-- Scalar representative (embedded from base field). -/
def BaseRep (Z : Fiber x E) (z : (ι → F) → F) :=
  Rep Z (fun y => algebraMap F E (z y))

lemma baseRep (hz : nice z x) :
    BaseRep (germ x (fun y => algebraMap F E (z y))) z :=
  rep (nice_map hz)

variable {V : ι → Fiber x E} {v : (ι → F) → ι → E}

lemma BaseRep.rep (hz : BaseRep Z z) : Rep Z (fun y => algebraMap F E (z y)) := hz

lemma BaseRep.pow (hz : BaseRep Z z) (n : ℕ) : BaseRep (Z ^ n) (fun y => z y ^ n) := by
  simp only [BaseRep, map_pow]
  exact hz.rep.pow n

lemma BaseRep.smul (hz : BaseRep Z z) (hμ : Rep M μ) :
    Rep (Z * M) (fun y => z y • μ y) := by
  simp only [Algebra.smul_def]
  exact hz.rep.mul hμ

lemma BaseRep.smulV (hz : BaseRep Z z) (hv : RepV V v) :
    RepV (Z • V) (fun y => z y • v y) :=
  fun i => hz.smul (hv i)

lemma BaseRep.smulM (hz : BaseRep Z z) (hg : RepM G g) :
    RepM (Z • G) (fun y => z y • g y) :=
  fun i j => hz.smul (hg i j)

lemma cast (n : ℕ) : Rep (n : Fiber x E) (fun _ => n) := by
  rw [← map_natCast (C x)]
  exact rep_C ..

lemma three : Rep (3 : Fiber x E) (fun _ => 3) := by simpa using cast (x := x) (E := E) 3
lemma four : Rep (4 : Fiber x E) (fun _ => 4) := by simpa using cast (x := x) (E := E) 4

lemma zero_of (hg : RepM G g) (he : g =ᶠ[hood x] 0) : G = 0 :=
  (hg.iff .zero).mpr he

/-- Corresponding data at germ and field level. -/
structure Match (Z M : Fiber x E) (G : Matrix ι ι (Fiber x E))
    (z : (ι → F) → F) (μ : (ι → F) → E) (g : Tensor ι F E) : Prop where
  base : BaseRep Z z
  vol : Rep M μ
  frame : Frame G g

lemma match_germ (hz : nice z x) (hg : IsMetricAt g x) (hμ : nice μ x) :
    Match (germ x (fun y => algebraMap F E (z y))) (germ x μ) (germM x g) z μ g :=
  ⟨baseRep hz, rep hμ, hg.frame⟩

variable [LinearOrder F] [IsStrictOrderedRing F] [City F] [Algebra ℚ E]

lemma BaseRep.ds (hz : BaseRep Z z) :
    RepV ((coord x).ds Z) (dz E z) := hz.rep.ds

lemma BaseRep.divW (hz : BaseRep Z z) (hv : RepV V v) :
    Rep (Formal.divW (coord x) Z V) (divW z v) :=
  (hz.smul hv.div).sub (three.mul (hz.ds.dot hv))

lemma BaseRep.divB (hz : BaseRep Z z) (hg : Frame G g) (hh : RepM H h) :
    RepV (Formal.divB (coord x) Z G H) (divB z g h) :=
  (hz.smulV (hg.divDen hh)).add ((hg.inv.mulVec hz.ds).smul (hg.rep.pair hh))

lemma BaseRep.divC (hz : BaseRep Z z) (hg : Frame G g) (hh : RepM H h) :
    RepV (Formal.divC (coord x) Z G H) (divC z g h) :=
  (hz.smulV (hg.divCov hh)).add (hz.ds.smul (hg.inv.pair hh))

lemma repLie (o : Kind) (hv : RepV V v) (ha : Rep M μ) (hh : RepM H h) :
    RepM (Formal.wLie (coord x) o V M H) (wLie o v μ h) := by
  have hr := hh.smul (Rep.two.mul ha)
  cases o
  · exact (hv.lieCov hh).sub hr
  · exact (hv.lieCov hh).sub hr
  · exact (hv.lieDen hh).sub hr

lemma repJet (hg : RepM G g) :
    (rel x).jet 0 0 (Formal.jet (coord x) G) (Raw.stackJet (jet g)) :=
  ⟨hg, hg.dm, hg.ddm⟩

lemma BaseRep.wjet (hz : BaseRep Z z) (hg : RepM G g) :
    (rel x).jet 0 0 (Formal.wjet (coord x) Z G) (Raw.stackJet (wjet z g)) :=
  ⟨hg, hz.rep.weightOne hg, hz.rep.weightTwo hg⟩

lemma repGreen (hg : Frame G g) (hμ : Rep M μ) (hh : RepM H h) (hk : RepM K k) :
    RepV (Formal.green (coord x) M G H K) (green μ g h k) := by
  have hs : (rel x).state 0 0 (Formal.data (coord x) M G)
      (Raw.stackState fun y => (jet g y, (g y)⁻¹, μ y)) :=
    ⟨repJet hg.rep, hg.inv, hμ⟩
  have e := (rel x).W hs (repJet hh) (repJet hk)
  rw [← Raw.stack_W] at e
  exact e

namespace Match

variable (r : Match Z M G z μ g)
include r

lemma state :
    (rel x).state 0 0 (Formal.wdata (coord x) Z M G) (Raw.stackState (data z μ g)) :=
  ⟨r.base.wjet r.frame.rep, r.frame.inv, r.vol⟩

variable {L' A B' C' : Matrix ι ι (Fiber x E)} {l' a b c : Tensor ι F E}

lemma T (o : Kind) :
    RepM (Formal.T (coord x) o Z M G) (T o z μ g) := by
  have e := (rel x).T o r.state
  rw [← Raw.stack_T] at e
  exact e

lemma dT (o : Kind) (hh : RepM H h) :
    RepM (Formal.dT (coord x) o Z M G H) (dT o z μ g h) := by
  have e := (rel x).dT o r.state (r.base.wjet hh)
  rw [← Raw.stack_dT] at e
  exact e

lemma d2T (o : Kind) (hh : RepM H h) (hk : RepM K k) :
    RepM (Formal.d2T (coord x) o Z M G H K) (d2T o z μ g h k) := by
  have e := (rel x).d2T o r.state (r.base.wjet hh) (r.base.wjet hk)
  rw [← Raw.stack_d2T] at e
  exact e

lemma d3T (o : Kind) (hh : RepM H h) (hk : RepM K k) (hl : RepM L l) :
    RepM (Formal.d3T (coord x) o Z M G H K L) (d3T o z μ g h k l) := by
  have e := (rel x).d3T o r.state (r.base.wjet hh) (r.base.wjet hk) (r.base.wjet hl)
  rw [← Raw.stack_d3T] at e
  exact e

lemma J (hh : RepM H h) :
    RepV (Formal.J (coord x) Z M G H) (J z μ g h) := by
  have e := (rel x).J r.state (r.base.wjet hh)
  rw [← Raw.stack_J] at e
  exact e

lemma dJ (hh : RepM H h) (hk : RepM K k) :
    RepV (Formal.dJ (coord x) Z M G H K) (dJ z μ g h k) := by
  have e := (rel x).dJ r.state (r.base.wjet hh) (r.base.wjet hk)
  rw [← Raw.stack_dJ] at e
  exact e

lemma W (hh : RepM H h) (hk : RepM K k) :
    RepV (Formal.W (coord x) Z M G H K) (W z μ g h k) := by
  have e := (rel x).W r.state (r.base.wjet hh) (r.base.wjet hk)
  rw [← Raw.stack_W] at e
  exact e

lemma dW (hl : RepM L l) (hh : RepM H h) (hk : RepM K k) :
    RepV (Formal.dW (coord x) Z M G L H K) (dW z μ g l h k) := by
  have e := (rel x).dW r.state (r.base.wjet hl) (r.base.wjet hh) (r.base.wjet hk)
  rw [← Raw.stack_dW] at e
  exact e

lemma d2W (hl : RepM L l) (hl' : RepM L' l') (hh : RepM H h) (hk : RepM K k) :
    RepV (Formal.d2W (coord x) Z M G L L' H K) (d2W z μ g l l' h k) := by
  have e := (rel x).d2W r.state (r.base.wjet hl) (r.base.wjet hl') (r.base.wjet hh)
    (r.base.wjet hk)
  rw [← Raw.stack_d2W] at e
  exact e

lemma p2T (o : Kind) (hh : RepM H h) (hk : RepM K k) (hc : RepM C' c) :
    RepM (Formal.p2T (coord x) o Z M G H K C') (p2T o z μ g h k c) :=
  (r.d2T o hh hk).add (r.dT o hc)

lemma p3T (o : Kind) (hh : RepM H h) (hk : RepM K k) (hl : RepM L l)
    (ha : RepM A a) (hb : RepM B' b) (hc : RepM C' c) :
    RepM (Formal.p3T (coord x) o Z M G H K L A B' C') (p3T o z μ g h k l a b c) :=
  (((r.d3T o hh hk hl).add (r.d2T o hh ha)).add (r.d2T o hk hb)).add (r.d2T o hl hc)

end Match

/-! ## Green identity -/

theorem green_identity [EE.Theory] (Λ : E) (hg : IsMetricAt g x) (hμ : IsVolumeAt g μ x)
    (hh : SymAt h x) (hk : SymAt k x) :
    div (green μ g h k) x =
      EE.pair (linDensity Λ μ g k x) (h x) - EE.pair (linDensity Λ μ g h x) (k x) :=
  (repGreen hg.frame hμ.rep hh.rep hk.rep).div.eq
    (((hg.frame.linDensity Λ hμ.rep hk.rep).pair hh.rep).sub
      ((hg.frame.linDensity Λ hμ.rep hh.rep).pair hk.rep))
    (Formal.green_identity _ _ hg.germMetric (hμ.germVolume hg) hh.r_symm hk.r_symm)

/-! ## Conformal identity -/

variable [EE.Theory]

theorem ricci_weight {R : Type} [CommRing R] [Algebra ℚ R] {g : Matrix ι ι R} {dg ddg}
    (hg : EE.IsMetricJet g dg ddg) (hd : Fintype.card ι = 4)
    (z : R) (p : ι → R) {pp : Matrix ι ι R} (hs : pp.IsSymm) :
    let H := EE.hess (EE.christ g⁻¹ dg) p pp
    EE.ricci g⁻¹ (EE.weightOne z p g dg) (EE.weightTwo z p pp g dg ddg) + (3 : R) • g =
      z ^ 2 • EE.ricci g⁻¹ dg ddg + (2*z) • H +
      (z * EE.pair g⁻¹ H + 3 * (1 - p ⬝ᵥ (g⁻¹ *ᵥ p))) • g := by
  dsimp only
  rw [(hg.weightFacts z p hs).ricci_weight, EE.conformalTerm, EE.pair_sub, EE.pair_smul,
    EE.pair_smul, hg.isMetric.pair_inv_self, hd, Nat.cast_ofNat]
  ext
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, EE.half]
  tensor_ring over ℚ

omit [EE.Theory] [Algebra ℚ E] in
private lemma symm (r : RepM G g) (hG : G.IsSymm) : (g x).IsSymm :=
  r.transpose.eq r hG

theorem regular (hd : Fintype.card ι = 4) (hz : nice z x) (hg : IsMetricAt g x) :
    Regular z g x := by
  have rb := baseRep (E := E) hz
  have f := hg.frame
  have m := hg.germMetric
  have r (t : E) := match_germ hz hg (nice_const t)
  constructor
  · have hs : (ddz E z x).IsSymm := dds_isSymm (nice_map hz)
    rw [← algebraMap_smul (A := E) ((z x)^2), ← algebraMap_smul (A := E) (2 * z x),
      map_pow, map_mul, map_ofNat, Algebra.smul_def (z x)]
    exact ricci_weight hg.jet hd (algebraMap F E (z x)) (dz E z x) hs
  · intro o μ
    have H := symm ((r (μ x)).T o) (Formal.symm_T _ m ..)
    exact H
  · intro o μ h hh
    have H := symm ((r (μ x)).dT o hh.rep) (Formal.symm_dT _ m _ _ _ hh.r_symm)
    exact H
  · intro o μ h k hh hk
    have H := symm ((r (μ x)).d2T o hh.rep hk.rep)
      (Formal.symm_d2T _ m _ _ _ hh.r_symm hk.r_symm)
    exact H
  · intro o μ h k l hh hk hl
    have H := symm ((r (μ x)).d3T o hh.rep hk.rep hl.rep)
      (Formal.symm_d3T _ m _ _ _ hh.r_symm hk.r_symm hl.r_symm)
    exact H
  · intro μ hμ h hh
    exact (rb.divB f ((f.inv.raise hh.rep).smul hμ.rep)).eq
      ((f.inv.mulVec (rb.divC f hh.rep)).smul hμ.rep)
      (Formal.divB_raise _ m (hμ.germVolume hg))
  · intro h hh n
    exact (rb.divB f ((rb.pow n).smulM hh.rep)).eq
      ((rb.pow n).smulV ((rb.divB f hh.rep).add ((hh.rep.mulVec rb.ds).smul (cast n))))
      (Formal.divB_pow _ hh.r_symm n)
  · intro h hh n
    exact (rb.divC f ((rb.pow n).smulM hh.rep)).eq
      ((rb.pow n).smulV ((rb.divC f hh.rep).add
        ((hh.rep.mulVec (f.inv.mulVec rb.ds)).smul (cast n))))
      (Formal.divC_pow _ m hh.r_symm n)

/-! ## Ward and conservation -/

section

variable {U : Fiber x E}
variable (r : Match Z M G z μ g) (c : Formal.Context (coord x) Z U M G)
include r c

theorem ward : WardLaws z μ g x where
  div_W hh hk :=
    (r.base.divW (r.W hh.rep hk.rep)).eq
      (((r.dT _ hk.rep).pair hh.rep).sub ((r.dT _ hh.rep).pair hk.rep))
      (c.ward hh.r_symm hk.r_symm)
  div_dW hl hh hk :=
    (r.base.divW (r.dW hl.rep hh.rep hk.rep)).eq
      (((r.d2T _ hl.rep hk.rep).pair hh.rep).sub ((r.d2T _ hl.rep hh.rep).pair hk.rep))
      (c.ward1 hl.r_symm hh.r_symm hk.r_symm)
  div_d2W hl hm hh hk :=
    (r.base.divW (r.d2W hl.rep hm.rep hh.rep hk.rep)).eq
      (((r.d3T _ hl.rep hm.rep hk.rep).pair hh.rep).sub
        ((r.d3T _ hl.rep hm.rep hh.rep).pair hk.rep))
      (c.ward2 hl.r_symm hm.r_symm hh.r_symm hk.r_symm)

theorem conservation {o : Kind} {P : Tensor ι F E → Prop}
    (hp : ∀ {H h}, RepM H h → Formal.balance (coord x) o Z G H = 0 → P h) :
    Conservation z μ g x o P where
  base := hp (r.T o) (c.conserve o)
  first hh e :=
    hp (r.dT o hh.rep) (c.conserve1 hh.r_symm (zero_of (r.T o) e))
  second hh hk ha e eh ek :=
    hp (r.p2T o hh.rep hk.rep ha.rep)
      (c.conserve2 hh.r_symm hk.r_symm ha.r_symm (zero_of (r.T o) e)
        (zero_of (r.dT o hh.rep) eh) (zero_of (r.dT o hk.rep) ek))
  third hh hk hl ha hb hc e eh ek el ehk ehl ekl :=
    hp (r.p3T o hh.rep hk.rep hl.rep ha.rep hb.rep hc.rep)
      (c.conserve3 hh.r_symm hk.r_symm hl.r_symm ha.r_symm hb.r_symm hc.r_symm
        (zero_of (r.T o) e) (zero_of (r.dT o hh.rep) eh)
        (zero_of (r.dT o hk.rep) ek) (zero_of (r.dT o hl.rep) el)
        (zero_of (r.p2T o hh.rep hk.rep hc.rep) ehk)
        (zero_of (r.p2T o hh.rep hl.rep hb.rep) ehl)
        (zero_of (r.p2T o hk.rep hl.rep ha.rep) ekl))

theorem bianchiB : Conservation z μ g x .ein (BalanceC z g x) :=
  conservation r c fun rh e => (r.base.divC r.frame rh).eq
    ((rh.mulVec (r.frame.inv.mulVec r.base.ds)).smul four) (sub_eq_zero.mp e)

theorem bianchiS : Conservation z μ g x .den (BalanceB z g x) :=
  conservation r c fun rh e => (r.base.divB r.frame rh).eq
    ((rh.mulVec r.base.ds).smul four) (sub_eq_zero.mp e)

/-! ### Motion -/

theorem motion {a : (ι → F) → E}
    (hv : niceV v x) (ha : nice a x)
    (he : ∀ᶠ y in hood x, v y ⬝ᵥ dz E z y = z y • a y) :
    MotionLaws z μ g x v a := by
  have rv := repV hv
  have ra := rep ha
  have hr := ((rv.dot r.base.ds).iff (r.base.smul ra)).mpr he
  have gg := repLie .ric rv ra r.frame.rep
  constructor
  · intro o
    exact (repLie o rv ra (r.T o)).eq (r.dT o gg) (c.lie_T hr o)
  · intro o h hh
    exact (repLie o rv ra (r.dT o hh.rep)).eq
      ((r.d2T o gg hh.rep).add (r.dT o (repLie .ric rv ra hh.rep)))
      (c.lie_dT hr o hh.r_symm)
  · intro o h k hh hk
    exact (repLie o rv ra (r.d2T o hh.rep hk.rep)).eq
      (((r.d3T o gg hh.rep hk.rep).add (r.d2T o (repLie .ric rv ra hh.rep) hk.rep)).add
        (r.d2T o hh.rep (repLie .ric rv ra hk.rep)))
      (c.lie_d2T hr o hh.r_symm hk.r_symm)
  · intro o h k l hh hk hl ee
    exact (repLie o rv ra (r.d3T o hh.rep hk.rep hl.rep)).eq
      (((r.d3T o (repLie .ric rv ra hh.rep) hk.rep hl.rep).add
        (r.d3T o hh.rep (repLie .ric rv ra hk.rep) hl.rep)).add
        (r.d3T o hh.rep hk.rep (repLie .ric rv ra hl.rep)))
      (c.lie_d3T hr o hh.r_symm hk.r_symm hl.r_symm (zero_of gg ee))
  · intro h hh eh
    have low := r.frame.rep.mulVec rv
    obtain ⟨f, hf⟩ := exists_rep U
    have e := (hh.rep.pair gg).eq
      (Rep.two.mul (((hh.rep.mulVec low).div).sub
        (hf.mul ((r.base.divB r.frame hh.rep).dot low))))
      (c.gauge_pair hr hh.r_symm)
    rw [eh, zero_dotProduct, mul_zero, sub_zero] at e
    exact e
  · intro h k hh hk
    have rh := repM hh
    have rk := repM hk
    have p := rh.pair rk
    exact (((repLie .den rv ra rh).pair rk).add (rh.pair (repLie .ric rv ra rk))).eq
      ((rv.smul p).div.sub ((four.mul ra).mul p))
      (Formal.transport_pair ..)

end

/-! ## Physical scaling and interior result -/

variable {U : Fiber x E}

section
omit [LinearOrder F] [IsStrictOrderedRing F] [City F] [Algebra ℚ E] [EE.Theory]

lemma repPhys (hu : BaseRep U (fun y => (z y)⁻¹)) (hg : RepM G g) :
    RepM (U ^ 2 • G) (phys z g) := by
  unfold phys
  simp only [← inv_pow]
  exact (hu.pow 2).smulM hg

lemma repVol (hu : BaseRep U (fun y => (z y)⁻¹)) (hm : Rep M μ) :
    Rep (U ^ 4 * M) (physVol z μ) := by
  unfold physVol
  simp only [← inv_pow]
  exact (hu.pow 4).smul hm

end

omit [EE.Theory] in
private lemma cancel {R A : Type} [CommRing R] [AddCommMonoid A] [Module R A]
    {v w : R} (hi : v * w = 1) {n : ℕ} {a b : A} (e : w ^ n • a = b) :
    a = v ^ n • b := by
  rw [← e, smul_smul, ← mul_pow, hi, one_pow, one_smul]

variable [Laws F F]

theorem interior (hd : Fintype.card ι = 4) (hz : nice z x)
    (hg : IsMetricAt g x) (hn : z x ≠ 0) :
    Interior z g x := by
  have b := baseRep (E := E) hz
  have u := baseRep (E := E) (hz.inv hn)
  have i := ((b.rep.mul u.rep).iff Rep.one).mpr ((hz.eventually_ne hn).mono fun y hy => by
    beta_reduce
    rw [← map_mul, mul_inv_cancel₀ hy, map_one])
  have gm := hg.germMetric
  have d := gm.isUnit_det
  have pm := metric_phys hz hn hg
  have p := Frame.mk (repPhys u hg.frame.rep) pm.det_ne
  have r (t : E) := match_germ hz hg (nice_const t)
  have c {μ} (hμ : IsVolumeAt g μ x) :=
    Formal.Context.mk hd i gm (hμ.germVolume hg)
  have lam : C x (-3 : E) = -3 := by rw [map_neg, map_ofNat]
  constructor
  · exact pm
  · intro μ hμ
    exact (p.isVolume_iff (repVol u hμ.rep)).mp (c hμ).vol_scale
  · have H := ((r 0).T .ric).eq ((b.pow 2).smulM (p.ricci.add (p.rep.smul three)))
      (cancel i (Formal.T_scale _ i d .ric _))
    exact H
  · have rp := p.einstein (-3)
    rw [lam] at rp
    have H := ((r 0).T .ein).eq ((b.pow 2).smulM rp)
      (cancel i (Formal.T_scale _ i d .ein _))
    exact H
  · intro μ
    have a := r (μ x)
    have rp := p.density (-3) (repVol u a.vol)
    rw [lam] at rp
    have H := (a.T .den).eq ((b.pow 2).smulM rp)
      (cancel i (Formal.T_scale _ i d .den _))
    exact H
  · intro h hh
    have rh := repPhys u (repM hh)
    have H := ((r 0).dT .ric (repM hh)).eq
      ((b.pow 2).smulM ((p.linRicci rh).add (rh.smul three)))
      (cancel i (Formal.dN_scale _ i d _ _))
    exact H
  · intro h hh
    have rp := p.linEinstein (-3) (repPhys u (repM hh))
    rw [lam] at rp
    have H := ((r 0).dT .ein (repM hh)).eq ((b.pow 2).smulM rp)
      (cancel i (Formal.dB_scale _ i d _ _))
    exact H
  · intro μ h hh
    have a := r (μ x)
    have rp := p.linDensity (-3) (repVol u a.vol) (repPhys u (repM hh))
    rw [lam] at rp
    have H := (a.dT .den (repM hh)).eq ((b.pow 2).smulM rp)
      (cancel i (Formal.dS_scale _ i gm _ _))
    exact H
  · intro μ h hh
    have a := r (μ x)
    have H := (a.J (repM hh)).eq
      ((b.pow 3).smulV (p.boundary (repVol u a.vol) (repPhys u (repM hh))))
      (cancel i (Formal.J_scale _ i d _ _))
    exact H
  · intro μ h k hh hk
    have a := r (μ x)
    have H := (a.W (repM hh) (repM hk)).eq
      ((b.pow 3).smulV (repGreen p (repVol u a.vol)
        (repPhys u (repM hh)) (repPhys u (repM hk))))
      (cancel i (Formal.W_scale _ i d _ _ _))
    exact H
  · apply bianchiB (r 0)
    apply c
    refine ⟨nice_const 0, .of_forall fun y j => ?_⟩
    change D j (fun _ => (0 : E)) y = EE.linVol 0 _ _
    rw [D_const, EE.linVol, mul_zero, zero_mul]
  · intro μ hμ
    exact bianchiS (match_germ hz hg hμ.nice) (c hμ)
  · intro μ hμ
    exact ward (match_germ hz hg hμ.nice) (c hμ)
  · intro μ hμ
    exact motion (match_germ hz hg hμ.nice) (c hμ)

end Bridge
end

/-! ## Covariance under coordinate and defining function change

First a differential-algebraic version (`Formal`), and then we
realize the change with the ring homomorphism of germs induced by
the chart.
-/

section
namespace Formal

open Ext Ext.EE
open scoped Matrix DualNumber

variable {ι R S : Type} [Fintype ι] [DecidableEq ι]
variable [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

attribute [local instance] Raw.dualRing Raw.dualAlg

structure Change (D : CoordD ι R) (D' : CoordD ι S) where
  φ : R →+* S
  A : Matrix ι ι S
  jac : D.Jac D' φ A
  ρ : S
  unit : IsUnit ρ
  d : S

namespace Change

variable {D : CoordD ι R} {D' : CoordD ι S} (p : Change D D')

def base (z : R) : S := p.ρ * p.φ z

def pull (g : Matrix ι ι R) : Matrix ι ι S :=
  p.ρ ^ 2 • EE.pull p.A (g.map p.φ)

def vol (μ : R) : S :=
  p.ρ ^ 4 * (p.d * p.φ μ)

def pullT (o : Kind) (h : Matrix ι ι R) : Matrix ι ι S :=
  match o with
  | .ric | .ein => p.pull h
  | .den => p.ρ ^ 2 • (p.d • (p.A⁻¹ * h.map p.φ * p.A⁻¹ᵀ))

def pullJ (V : ι → R) : ι → S :=
  p.ρ ^ 3 • (p.d • (p.A⁻¹ *ᵥ (p.φ ∘ V)))

variable {g : Matrix ι ι R}

lemma metric (hg : IsMetric g) : IsMetric (p.pull g) := by
  have ha := p.jac.isUnit_det
  have hm := hg.map p.φ
  unfold pull EE.pull
  constructor
  · apply Matrix.IsSymm.smul
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hm.isSymm, ← mul_assoc]
  · rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact ((p.unit.pow _).pow _).mul ((ha.mul hm.isUnit_det).mul ha)

lemma inv : p.A⁻¹ * p.A = 1 := p.A.nonsing_inv_mul p.jac.isUnit_det

lemma trace (hg : IsMetric g) (h : Matrix ι ι R) :
    ((p.pull g)⁻¹ * p.pull h).trace = p.φ (g⁻¹ * h).trace := by
  have e : p.pull h =
      p.pull g * ((p.A⁻¹ * (g⁻¹ * h).map p.φ) * p.A) := by
    rw [pull, EE.pull, pull, EE.pull, smul_mul_assoc, mul_assoc, mul_assoc,
      ← mul_assoc p.A, ← mul_assoc p.A, p.A.mul_nonsing_inv p.jac.isUnit_det, one_mul,
      mul_assoc, ← mul_assoc (g.map p.φ), ← Matrix.map_mul, ← mul_assoc g,
      hg.mul_inv, one_mul]
  rw [e, ← mul_assoc, (p.metric hg).inv_mul, one_mul, Matrix.trace_mul_cycle,
    p.A.mul_nonsing_inv p.jac.isUnit_det, one_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, map_sum]

/-! ### Weights -/

structure Scale (p : Change D D') (z w : R) (b : S) : Prop where
  left : z * w = 1
  right : p.base z * b = 1
  cross : b * p.ρ = p.φ w

lemma scale {z : R} (hz : IsUnit z) : ∃ w b, p.Scale z w b := by
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hz
  obtain ⟨s, hs⟩ := isUnit_iff_exists_inv.mp p.unit
  refine ⟨w, p.φ w * s, hw, ?_, ?_⟩
  · rw [base, mul_comm (p.φ w), mul_mul_mul_comm, hs, ← map_mul, hw, map_one, one_mul]
  · rw [mul_assoc, mul_comm s, hs, mul_one]

namespace Scale

variable {p} {z w : R} {b : S} (s : p.Scale z w b)
include s

lemma unit_b : IsUnit b := Formal.unit ((mul_comm ..).trans s.right)

private lemma crossM (g : Matrix ι ι R) :
    (w ^ 2 • g).map p.φ = (b * p.ρ) ^ 2 • g.map p.φ := by
  ext
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, s.cross, map_mul, map_pow]

lemma pull (g : Matrix ι ι R) :
    b ^ 2 • p.pull g = EE.pull p.A ((w ^ 2 • g).map p.φ) := by
  rw [s.crossM, Change.pull, smul_smul, ← mul_pow, EE.pull, EE.pull, mul_smul_comm,
    smul_mul_assoc]

lemma den (h : Matrix ι ι R) :
    b ^ 2 • p.pullT .den h =
      p.d • (p.A⁻¹ * (w ^ 2 • h).map p.φ * p.A⁻¹ᵀ) := by
  rw [s.crossM, pullT, smul_smul, ← mul_pow, mul_smul_comm, smul_mul_assoc, smul_comm]

lemma vol (μ : R) :
    b ^ 4 * p.vol μ = p.d * p.φ (w ^ 4 * μ) := by
  rw [Change.vol, ← mul_assoc, ← mul_pow, s.cross, map_mul, map_pow, mul_left_comm]

lemma pullJ (V : ι → R) :
    b ^ 3 • p.pullJ V =
      p.d • (p.A⁻¹ *ᵥ (p.φ ∘ (w ^ 3 • V))) := by
  have e : p.φ ∘ (w ^ 3 • V) = (p.φ w)^3 • (p.φ ∘ V) := by
    ext; simp
  rw [Change.pullJ, smul_smul, ← mul_pow, s.cross, e, Matrix.mulVec_smul, smul_comm]

end Scale

section

private lemma leftM {L H : Matrix ι ι S} (e : p.A * L * p.Aᵀ = p.d • H) :
    L = p.d • (p.A⁻¹ * H * p.A⁻¹ᵀ) := by
  rw [← smul_mul_assoc, ← mul_smul_comm, ← e, ← mul_assoc, ← mul_assoc, p.inv, one_mul,
    mul_assoc, ← Matrix.transpose_mul, p.inv, Matrix.transpose_one, mul_one]

private lemma leftV {L H : ι → S} (e : p.A *ᵥ L = p.d • H) :
    L = p.d • (p.A⁻¹ *ᵥ H) := by
  rw [← Matrix.mulVec_smul, ← e, Matrix.mulVec_mulVec, p.inv, Matrix.one_mulVec]

variable [EE.Theory]

private lemma plus_ric (hg : IsMetric g) (μ : R) (ν : S) :
    Raw.T .ric (data D' ν (EE.pull p.A (g.map p.φ))) =
      EE.pull p.A ((Raw.T .ric (data D μ g)).map p.φ) := by
  change D'.ricci (EE.pull p.A (g.map p.φ)) + (3 : S) • EE.pull p.A (g.map p.φ) =
    EE.pull p.A ((D.ricci g + (3 : R) • g).map p.φ)
  have e : (D.ricci g + (3 : R) • g).map p.φ =
      (D.ricci g).map p.φ + (3 : S) • g.map p.φ := by
    ext; simp [map_ofNat]
  rw [(p.jac.jacFacts hg).ricci_pull, e]
  simp only [EE.pull, mul_add, mul_smul_comm, add_mul, smul_mul_assoc]

theorem T_pull (o : Kind) {z : R} (hz : IsUnit z) (μ : R) (hg : IsMetric g) :
    T D' o (p.base z) (p.vol μ) (p.pull g) = p.pullT o (T D o z μ g) := by
  obtain ⟨w, b, s⟩ := p.scale hz
  apply (s.unit_b.pow 2).smul_left_cancel.mp
  rw [T_scale D' s.right (p.metric hg).isUnit_det, s.pull, s.vol]
  have gm := (D.scaleFacts hg s.left).isMetric
  have j := p.jac.jacFacts gm
  have e := T_scale D s.left hg.isUnit_det o μ
  cases o with
  | ric =>
    rw [pullT, s.pull, e]
    exact p.plus_ric gm _ _
  | ein =>
    rw [pullT, s.pull, e]
    have h := j.einstein_pull (-3)
    rw [map_neg, map_ofNat] at h
    exact h
  | den =>
    rw [s.den, e]
    have h := j.density_pull (-3) (w ^ 4 * μ) p.d
    rw [map_neg, map_ofNat] at h
    exact p.leftM h

theorem J_pull {z : R} (hz : IsUnit z) (μ : R) (hg : IsMetric g)
    {h : Matrix ι ι R} (hh : h.IsSymm) :
    J D' (p.base z) (p.vol μ) (p.pull g) (p.pull h) = p.pullJ (J D z μ g h) := by
  obtain ⟨w, b, s⟩ := p.scale hz
  apply (s.unit_b.pow 3).smul_left_cancel.mp
  rw [J_scale D' s.right (p.metric hg).isUnit_det, s.pull, s.pull, s.vol, s.pullJ,
    J_scale D s.left hg.isUnit_det]
  have gm := (D.scaleFacts hg s.left).isMetric
  exact p.leftV (((p.jac.jacFacts gm).lin (hh.smul (w ^ 2))).boundary_pull (w ^ 4 * μ) p.d)

end

/-! ### Lift coordinate and weight change through a variation -/

def φdual : R[ε] →+* S[ε] where
  toFun a := duo (p.φ a.fst) (p.φ a.snd)
  map_one' := by
    change duo (p.φ 1) (p.φ 0) = _
    rw [map_one, map_zero]
    rfl
  map_zero' := by
    change duo (p.φ 0) (p.φ 0) = _
    rw [map_zero]
    rfl
  map_add' a b := by
    change duo (p.φ (a.fst + b.fst)) (p.φ (a.snd + b.snd)) = _
    rw [map_add, map_add]
    rfl
  map_mul' a b := by
    change duo (p.φ (a.fst * b.fst)) (p.φ (a.fst * b.snd + a.snd * b.fst)) = _
    rw [map_add, map_mul, map_mul, map_mul]
    rfl

lemma φdual_duo (a b : R) :
    p.φdual (duo a b) = duo (p.φ a) (p.φ b) := rfl

omit [Algebra ℚ R] in
lemma unit_duo {z : R} (hz : IsUnit z) : IsUnit (duo z 0) := by
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp hz
  exact isUnit_iff_exists_inv.mpr ⟨duo w 0, duo_mul_eq_one hw⟩

def dual : Change D.dual D'.dual where
  φ := p.φdual
  A := duoM p.A 0
  ρ := duo p.ρ 0
  unit := unit_duo p.unit
  d := duo p.d 0
  jac := by
    constructor
    · exact isUnit_det_duoM p.jac.isUnit_det 0
    · intro i j k
      simp only [D'.dm_duoM, duoM_apply, p.jac.mixed i j k]
      simp only [CoordD.dm_apply, Matrix.zero_apply, map_zero]
    · intro i f
      obtain ⟨a,b,rfl⟩ : ∃ a b, f = duo a b := ⟨f.fst, f.snd, rfl⟩
      simp only [D.dual_duo, φdual_duo, D'.dual_duo, duoM_apply, Matrix.zero_apply, duo_mul,
        zero_mul, add_zero, sum_duo, p.jac.chain]

lemma base_duo (z : R) : p.dual.base (duo z 0) = duo (p.base z) 0 := by
  simp only [dual, base, φdual_duo, map_zero, duo_mul, zero_mul, mul_zero, add_zero]

lemma vol_duo (a b : R) : p.dual.vol (duo a b) = duo (p.vol a) (p.vol b) := by
  simp only [dual, vol, duo_pow, φdual_duo, duo_mul, zero_mul, add_zero]

lemma matrix_duo (a b : Matrix ι ι R) :
    (duoM a b).map p.φdual = duoM (a.map p.φ) (b.map p.φ) := rfl

lemma pull_duo (a b : Matrix ι ι R) :
    p.dual.pull (duoM a b) = duoM (p.pull a) (p.pull b) := by
  simp only [pull, dual, EE.pull, duo_pow, matrix_duo, duoM_transpose, Matrix.transpose_zero,
    duoM_mul, zero_mul, mul_zero, add_zero, zero_add, duoM_smul, zero_smul]

lemma pull_duo_zero (a : Matrix ι ι R) :
    p.dual.pull (duoM a 0) = duoM (p.pull a) 0 := by
  rw [pull_duo]
  simp [pull, EE.pull]

lemma inv_duo : p.dual.A⁻¹ = duoM p.A⁻¹ 0 := by
  simp [dual, inv_duoM p.jac.isUnit_det, linInv, raise]

lemma pullT_duo (o : Kind) (a b : Matrix ι ι R) :
    p.dual.pullT o (duoM a b) = duoM (p.pullT o a) (p.pullT o b) := by
  cases o with
  | ric | ein => exact p.pull_duo a b
  | den =>
    rw [pullT, inv_duo]
    simp only [pullT, dual, duo_pow, matrix_duo, duoM_transpose, Matrix.transpose_zero,
      duoM_mul, zero_mul, mul_zero, add_zero, zero_add, duoM_smul, zero_smul]

lemma pullJ_duo (a b : ι → R) :
    p.dual.pullJ (duoV a b) = duoV (p.pullJ a) (p.pullJ b) := by
  rw [pullJ, inv_duo]
  funext i
  simp only [pullJ, dual, duo_pow, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
    Function.comp_apply, duoV, φdual_duo, duoM_apply, Matrix.zero_apply, duo_mul, zero_mul,
    add_zero, sum_duo]

lemma vol_duoVol (hg : IsMetric g) (μ : R) (h : Matrix ι ι R) :
    p.dual.vol (duoVol μ g h) = duoVol (p.vol μ) (p.pull g) (p.pull h) := by
  rw [duoVol, duoVol, vol_duo, Raw.dvol, Raw.dvol, p.trace hg]
  congr 1
  simp only [vol, map_mul, map_half]
  ring

variable [EE.Theory] (o : Kind) {z : R} (hz : IsUnit z) (μ : R) (hg : IsMetric g)
variable {h k l : Matrix ι ι R}
include hz hg

theorem dT_pull (hh : h.IsSymm) :
    dT D' o (p.base z) (p.vol μ) (p.pull g) (p.pull h) =
      p.pullT o (dT D o z μ g h) := by
  have e := p.dual.T_pull o (unit_duo hz) (duoVol μ g h) (hg.duo hh)
  rw [base_duo, p.vol_duoVol hg, pull_duo, T_duo D' (p.metric hg).isUnit_det,
    T_duo D hg.isUnit_det, pullT_duo] at e
  exact duoM_snd e

theorem d2T_pull (hh : h.IsSymm) (hk : k.IsSymm) :
    d2T D' o (p.base z) (p.vol μ) (p.pull g) (p.pull h) (p.pull k) =
      p.pullT o (d2T D o z μ g h k) := by
  have e := p.dual.dT_pull o (unit_duo hz) (duoVol μ g h) (hg.duo hh) (duoSym hk)
  rw [base_duo, p.vol_duoVol hg, pull_duo, pull_duo_zero,
    dT_duo_const D' (p.metric hg).isUnit_det,
    dT_duo_const D hg.isUnit_det, pullT_duo] at e
  exact duoM_snd e

theorem d3T_pull (hh : h.IsSymm) (hk : k.IsSymm) (hl : l.IsSymm) :
    d3T D' o (p.base z) (p.vol μ) (p.pull g) (p.pull h) (p.pull k) (p.pull l) =
      p.pullT o (d3T D o z μ g h k l) := by
  have e := p.dual.d2T_pull o (unit_duo hz) (duoVol μ g h) (hg.duo hh) (duoSym hk) (duoSym hl)
  rw [base_duo, p.vol_duoVol hg, pull_duo, pull_duo_zero, pull_duo_zero,
    d2T_duo_const D' (p.metric hg).isUnit_det,
    d2T_duo_const D hg.isUnit_det, pullT_duo] at e
  exact duoM_snd e

theorem dJ_pull (hh : h.IsSymm) (hk : k.IsSymm) :
    dJ D' (p.base z) (p.vol μ) (p.pull g) (p.pull h) (p.pull k) =
      p.pullJ (dJ D z μ g h k) := by
  have e := p.dual.J_pull (unit_duo hz) (duoVol μ g h) (hg.duo hh) (duoSym hk)
  rw [base_duo, p.vol_duoVol hg, pull_duo, pull_duo_zero,
    J_duo_const D' (p.metric hg).isUnit_det, J_duo_const D hg.isUnit_det, pullJ_duo] at e
  exact duoV_snd e

theorem W_pull (hh : h.IsSymm) (hk : k.IsSymm) :
    W D' (p.base z) (p.vol μ) (p.pull g) (p.pull h) (p.pull k) =
      p.pullJ (W D z μ g h k) := by
  have e (u v : ι → R) : p.φ ∘ (u - v) = p.φ ∘ u - p.φ ∘ v :=
    funext fun _ => map_sub ..
  change dJ D' _ _ _ _ _ - dJ D' _ _ _ _ _ = p.pullJ (dJ D _ _ _ _ _ - dJ D _ _ _ _ _)
  rw [p.dJ_pull hz μ hg hh hk, p.dJ_pull hz μ hg hk hh]
  simp only [pullJ, e, Matrix.mulVec_sub, smul_sub]

end Change
end Formal
end

section
namespace Bridge

open Filter Cal Ext
open Ext.EE.Spot hiding jac pull
open Ext.EE.Spot.Fiber
open scoped Matrix

variable {ι F E : Type} [Fintype ι] [DecidableEq ι]
variable [Field F] [Field E] [Algebra F E] [Streets F] [Spots F F] [Spots F E] [Laws F E]
variable {x : ι → F}
variable [LinearOrder F] [IsStrictOrderedRing F] [City F] [Algebra ℚ E]

theorem covariant [EE.Theory] [Laws F F]
    {f : (ι → F) → ι → F} {ρ z z' : (ι → F) → F} {g : Tensor ι F E}
    (hf : niceV f x) (hj : (Jac f x).det ≠ 0)
    (hρ : nice ρ x) (hr : ρ x ≠ 0) (hz : nice z (f x)) (hn : z (f x) ≠ 0)
    (he : ∀ᶠ y in hood x, z' y = ρ y * z (f y))
    (hg : IsMetricAt g (f x))
    (μ μ' : (ι → F) → E) (d : E) (hμ : μ' x = (ρ x)^4 • (d * μ (f x))) :
    Covariant f ρ z z' g x μ μ' d := by
  have hc : IsChartAt f x := ⟨hf, hj⟩
  have rr := baseRep (E := E) hρ
  have rj := repM (nice_jac (E := E) hf)
  let p : Formal.Change (coord (E := E) (f x)) (coord (E := E) x) :=
    ⟨_, _, RepM.isJac hc rj, _, rr.rep.isUnit ((map_ne_zero _).mpr hr), C x d⟩
  have rd := rep_C x d
  have ri := rj.inv (hc.det_jac_ne E)
  have tensor {g G} (r : RepM G g) :
      RepM (p.pull G) (pull f ρ g) :=
    (rr.pow 2).smulM ((rj.transpose.mul (r.comp hf)).mul rj)
  let ν := fun y => ρ y ^ 4 • (d * μ (f x))
  let Z := germ (f x) (fun y => algebraMap F E (z y))
  let M := germ (f x) (fun _ => μ (f x))
  let G := germM (f x) g
  have r : Match Z M G z (fun _ => μ (f x)) g := match_germ hz hg (nice_const _)
  have hz0 := r.base.rep.isUnit ((map_ne_zero _).mpr hn)
  have m := hg.germMetric
  have r' : Match (p.base Z) (p.vol M) (p.pull G) z' ν (pull f ρ g) := by
    refine ⟨(rr.rep.mul (r.base.rep.comp hf)).congr ?_,
      (rr.pow 4).smul (rd.mul (r.vol.comp hf)),
      ⟨tensor r.frame.rep, (metric_pull hf hj hρ hr hg).det_ne⟩⟩
    filter_upwards [he] with y hy
    rw [hy, map_mul]
  have ed : data z' μ' (pull f ρ g) x = data z' ν (pull f ρ g) x := by
    rw [data, data, hμ]
  have atT (o) {G' G₀ g' g₀} (a : RepM G' g') (b : RepM G₀ g₀)
      (e : G' = p.pullT o G₀) {t} (e' : g₀ (f x) = t (f x)) :
      g' x = pullT f ρ o d t x := by
    have eqT : pullT f ρ o d g₀ x = pullT f ρ o d t x := by
      cases o <;> simp only [pullT, pull, e']
    rw [← eqT]
    apply a.eq _ e
    cases o with
    | ric | ein => exact tensor b
    | den =>
      exact (rr.pow 2).smulM (((ri.mul (b.comp hf)).mul ri.transpose).smul rd)
  have atJ {V' V v' v} (a : RepV V' v') (b : RepV V v) (e : V' = p.pullJ V)
      {t} (e' : v (f x) = t (f x)) : v' x = pullJ f ρ d t x := by
    have b' : RepV (p.φ ∘ V) (v ∘ f) := fun i => (b i).comp hf
    have e₀ := a.eq ((rr.pow 3).smulV ((ri.mulVec b').smul rd)) e
    rw [pullJ, ← e']
    exact e₀
  constructor
  · intro o
    rw [T, ed]
    exact atT o (r'.T o) (r.T o) (p.T_pull o hz0 M m) rfl
  · intro o h hh
    rw [dT, ed]
    exact atT o (r'.dT o (tensor hh.rep)) (r.dT o hh.rep) (p.dT_pull o hz0 M m hh.r_symm) rfl
  · intro o h k hh hk
    rw [d2T, ed]
    exact atT o (r'.d2T o (tensor hh.rep) (tensor hk.rep)) (r.d2T o hh.rep hk.rep)
      (p.d2T_pull o hz0 M m hh.r_symm hk.r_symm) rfl
  · intro o h k l hh hk hl
    rw [d3T, ed]
    exact atT o (r'.d3T o (tensor hh.rep) (tensor hk.rep) (tensor hl.rep))
      (r.d3T o hh.rep hk.rep hl.rep) (p.d3T_pull o hz0 M m hh.r_symm hk.r_symm hl.r_symm) rfl
  · intro h hh
    rw [J, ed]
    exact atJ (r'.J (tensor hh.rep)) (r.J hh.rep) (p.J_pull hz0 M m hh.r_symm) rfl
  · intro h k hh hk
    rw [W, ed]
    exact atJ (r'.W (tensor hh.rep) (tensor hk.rep)) (r.W hh.rep hk.rep)
      (p.W_pull hz0 M m hh.r_symm hk.r_symm) rfl

end Bridge
end

theorem theory [Ext.EE.Theory] : Theory where
  green_identity Λ := Bridge.green_identity Λ
  regular := Bridge.regular
  interior := Bridge.interior
  covariant _ := Bridge.covariant

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WAction.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction
