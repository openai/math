module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tor.Verses
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Linearized KL during iteration

Assembly from metric controllability. We use the transport
solver on a deep target window, then restrict and tape for
storage. Any nominal residual of KL contributes only an error
proportional, up to price losses, to its product with the
requested correction size.

# Metric kick from spatial shears

Realize KL-control root impulses by pullback at an infinitesimal
level. Shear the time column in the spatial direction `-β`; on the
Hamiltonian side this adds `β • p`. Volume is unchanged, as needed
for the downstream null decomposition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith RealArith

open ZoomCalc Set
open scoped FastAdd

variable [Zoom]

section
open TS

/-- Eulerian metric contribution to KL linearization. -/
def strike (b : Testament K) (g dg : KV 4 → KMat 4 4) (z : TS K) :=
  difZ (fun w => OpticK.root w.1 w.2)
    (b.sky g z.loc,z.2.2 + (gradTS b.A z).2.1)
    (b.sky dg z.loc,0)

theorem sky_line (b : Booth K) (g dg : KV 4 → KMat 4 4) (x) (t : K) :
    b.sky (g+t • dg) x = b.sky g x + t • b.sky dg x := by
  simp only [Booth.sky,Pi.add_apply,Pi.smul_apply,mul_add,add_mul,
    Matrix.mul_smul,Matrix.smul_mul]

section
variable [ArcTheory] [ElemTheory]

private theorem strike_slope {p : K → KV 3} {G : KMat 4 4} {v}
    (g : Gate G (p 0)) (h : HasDifZ p 0 1 v) (N : KMat 4 4) :
    HasDifZ (fun t => OpticK.root (G + t • N) (p t) - OpticK.root G (p t)) 0 1
      (difZ (fun w => OpticK.root w.1 w.2) (G,p 0) (N,0)) := by
  have a : HasDifZ (fun t : K => G+t • N) 0 1 N := by
    simpa using (HasDifZ.const G).add ((HasDifZ.id (x:=(0:K)) (v:=1)).smul (.const N))
  have e := (a.pair h).comp (show HolAt (fun w => OpticK.root w.1 w.2) _ by
    rw [zero_smul,add_zero]; exact g.holAt)
  rw [zero_smul,add_zero] at e
  refine (e.sub (((HasDifZ.const G).pair h).comp g.holAt)).congr_value ?_
  rw [← g.holAt.difZ_dir_sub,Prod.mk_sub_mk,sub_zero,sub_self]

theorem tune_eq {b : Testament K} {g} {z} (h : b.Edge (b.sky g) b.A b.Q z)
    (r : Gate (b.sky g z.loc) (z.2.2 + (gradTS b.A z).2.1))
    (dg) {A L} (k : HolAt A z) (j : HolAt L (z.castTo b.A)) :
    tune b g dg A L z = strike b g dg z +
      difZ A z (b.pArrow (b.sky g) b.A b.Q z) - L (z.castTo b.A) := by
  let X (t : K) := gradTS b.A z + t • gradTS A z
  let Y (v : TS K) := (z.1,z.2.1+v.2.2,z.2.2)
  have i := HasDifZ.id (x := (0 : K)) (v := (1 : K))
  have d : HasDifZ X 0 1 (gradTS A z) := by
    simpa using (HasDifZ.const (gradTS b.A z)).add (i.smul (.const (gradTS A z)))
  have zero : X 0 = gradTS b.A z := by simp [X]
  have w := strike_slope (G:=b.sky g z.loc) (by rw [zero]; exact r)
    ((HasDifZ.const z.2.2).add d.snd.fst) (b.sky dg z.loc)
  have a := d.comp (show HolAt (b.pkAlg _ _ z) (X 0) by rw [zero]; exact h.alg)
  have n := (HasDifZ.const z.1).pair
    (((HasDifZ.const z.2.1).add d.snd.snd).pair (.const z.2.2))
  have t := (w.add a).sub (i.mul (n.comp (show HolAt L (Y (X 0)) by rw [zero]; exact j)))
  rw [zero,zero_mul,one_mul,add_zero,exchange_grad h.alg k] at t
  unfold tune
  refine (difZ_congr (Filter.Eventually.of_forall ?_) 1).trans t.difZ
  intro u
  rw [Booth.kl_def,Booth.pkl,grad_line h.generator k,sky_line]
  simp only [X,Booth.pkAlg,Booth.target,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  karith

end

namespace Harps

variable (a : Harps) {f : TS K → K} {z : TS K} {p : ℝ} {i j : K}

abbrev Raw (i : K) (p : ℝ) (f : TS K → K) :=
  Ribbon (Mesh.disc a.ρ (a.b.Reel i)).pad a.sheet.axes p f

theorem band (hi : i ∈ Icc 0 1) (hz : z ∈ a.b.Reel i) :
    z ∈ a.b.Band (-1) :=
  (Booth.reel_rink a.good.ticks (by karith [hi.1]) (low_coin (by karith [hi.1])) hz).1

private theorem abs {i} (hi : i ∈ Icc (0:K) 1) : |i| ≤ 1 :=
  (abs_of_nonneg hi.1).le.trans hi.2

variable [ArcTheory] [ElemTheory] [IntegrationTheory]

theorem collar (hi : i ∈ Icc 0 1) : (Mesh.disc a.ρ (a.b.Reel i)).Cozy :=
  a.plain.cozy (abs hi) a.live.le

theorem pack_raw (hi : i ∈ Icc 0 1) (hj : j ∈ Icc 0 1) (l : Room i j)
    (h : a.Raw i p f) :
    ∃ F, Stored p a.ρ a.b.optPer F ∧ EqOn (rehom F) f (a.b.Reel j) := by
  have t : TilesOn a.b.trueOpt (a.b.Reel i) f := by
    intro d k x hx
    have m := Ticks.drift_trueOpt k
    have w := a.plain.drift (abs hi) m hx
    rw [m.eq_slide] at w ⊢
    exact h.slide_eq ⟨k.1,k.2.1 0⟩ hx w
  have q := a.plain.tape_fringes (abs hi) l.lt l.low a.base h.toFringe
  refine ⟨_, (q.store Mesh.cozy_disc_univ rfl
    (a.plain.tape_tiles (abs hi) l.lt t) le_rfl).wrap a.b.wrap_opt a.live.le, ?_⟩
  intro x hx
  have w := a.plain.west (abs hj) hx
  have n := neg_pos.mpr (a.plain.reel (abs hj) hx).well.crown.west
  have sub : a.b.Reel j ⊆ _ := Booth.reel_mono a.good.ticks l.lt.le
  have e : f x.west = _ * _ :=
    h.lofted (sub hx) (inv_pos.mpr n) (sub w)
  change -x.2.2 0 * (a.b.tape i j (foldOpt x.west) • f (foldOpt x.west)) = _
  rw [(a.plain.reel (abs hj) w).fold,a.plain.tape_one (abs hj) l.lt l.low w,one_smul,
    e,mul_inv_cancel_left₀ n.ne']

theorem from_reel [GenericTheory] (hi : i ∈ Icc 0 1) (hj : j ∈ Icc 0 1) (l : Room i j)
    (h : a.Raw i p f) :
    ∃ R, a.Silk p R ∧ ∀ z ∈ a.b.Reel j, R (a.ξ z) = f z := by
  obtain ⟨F,k,e⟩ := a.pack_raw hi hj l h
  let u : Fringe (Mesh.disc a.ρ univ).pad p F :=
    .mesh k.lift (fun _ _ => k.price _) (fun _ _ => k.hol _)
  let id := Light.id (r:=a.ρ) (S:=water)
  have m : Ribbon (Mesh.disc a.ρ water).pad a.sheet.axes p (rehom F) := by
    refine Ribbon.deck ?_ (lofted_rehom ..) (fun _ k' _ _ => (k.tile.weaken a.b.opt_true).rehom k' _)
    exact ((id.snd.snd.apply 0).fringe (fun _ hx => (show Well _ from hx).mom 0)).neg.mul0K
      (u.comp ((id.west a.live.le (fun _ hx => hx)).map (mapsTo_univ ..)))
  let b := (a.back_light a.base).map (S:=water) fun _ hz => a.well (a.back_flat hz)
  refine ⟨_, ⟨m.toFringe.comp b,?_⟩,?_⟩
  · intro y u z hz hz'
    beta_reduce
    rw [a.back_act u hz hz']
    exact m.law u (b.maps hz) ((a.back_act u hz hz') ▸ b.maps hz')
  intro z hz
  have r := a.band hj hz
  rw [a.left (a.band_flat le_rfl r) (a.deep_band r),e hz]

omit [ElemTheory] [IntegrationTheory] in
theorem pull (hi : i ∈ Icc 0 1) (g : a.Silk p f) :
    a.Raw i p (fun z => f (a.ξ z)) := by
  have w : a.b.Reel i ⊆ {z | a.Flat z} := fun _ hz => a.band_flat le_rfl (a.band hi hz)
  have l := (a.good.melody_a a.base).toTune.castTo (cozy_water a.live.le)
  let b := (l.mono (fun _ hz => a.well (w hz))).map (S:=a.deepSet)
    fun _ hz => a.deep_band (a.band hi hz)
  refine ⟨g.toFringe.comp b,?_⟩
  intro y u z hz hz'
  have e : a.ξ _ = y.act (a.ξ z) := (a.link u (w hz) (w hz')).cast
  beta_reduce
  rw [e]
  exact g.law u (b.maps hz) (e ▸ b.maps hz')

theorem tapes [GenericTheory] [Glow.Theory]
    (hi : i ∈ Icc 0 1) (hj : j ∈ Icc 0 1) (l : Room i j)
    (g : a.Silk p f) (s : a.Hush f) :
    ∃ F L,
      Stored (p-a.ρ) a.ρ a.b.optPer F ∧
      Stored (p-3*a.ρ) a.ρ a.b.optPer L ∧
      EqOn (rehom F) (fun z => a.song f (a.ξ z)) (a.b.Reel j) ∧
      EqOn (clean L) (a.refrain f) {z | a.b.Deep 8 z} := by
  obtain ⟨F,hF,e⟩ := a.pack_raw hi hj l (a.pull hi (a.song_ok g s))
  have w : a.desk.deep = a.deep := congrArg Mesh.pad (sweep_disc a.ρ _)
  have r : Reserve (7:K) 8 :=
    ⟨⟨by karith,low_coin (by karith)⟩,abs_le.mpr ⟨by karith,le_rfl⟩⟩
  have k : Ribbon a.desk.deep a.sheet.axes (p-3*a.ρ) (a.refrain f) := w.symm ▸ a.refrain_ok g s
  refine ⟨F,_,hF,Desk.file_store k r (fun _ _ => id) le_rfl,e,?_⟩
  intro z hz
  have t : a.Deep z.foot := (Booth.Thick.mono hz (by karith : (7:K) ≤ 8)).foot
  rw [Desk.file_clean k r hz (a.refrain_flat g s t (foot_foot _)),a.blank g s t (foot_foot _),sub_zero]

/-- Reduced problem: clear foot moments by metric control.
The hand-off identity is needed only on the nominal reel. -/
def Guide : Prop :=
  ∀ {g fleet e}, Ground a.b.toBooth g fleet e →
    ∀ {R p}, a.Silk p R →
    ∃ dg f,
      Control a.b.toTicks (p-1) a.ρ g a.t₀ dg ∧
      a.Silk (p-100*a.ρ) f ∧ a.Hush f ∧
      ∀ z ∈ a.b.Reel e, strike a.b g dg z + f (a.ξ z) = R (a.ξ z)

variable [GenericTheory] [Glow.Theory] [PorchTheory]
  {g : KV 4 → KMat 4 4} {fleet : Fleet K} {e : K}

theorem tune_on (w : a.Guide) (ground : Ground a.b.toBooth g fleet e)
    {k : ℝ} (nom : ∀ z ∈ a.b.Reel e, Price k (a.b.kl g a.b.A a.b.Q z))
    (ei : e ≤ i) (hj : j ≤ 1) (l : Room i j)
    (h : a.Raw i p f) :
    ∃ dg F L,
      Control a.b.toTicks (p-1) a.ρ g a.t₀ dg ∧
      Stored (p-1) a.ρ a.b.optPer F ∧
      Stored (p-1) a.ρ a.b.optPer L ∧
      ∀ z ∈ a.b.Reel j, Price (p+k-2) (tune a.b g dg (rehom F) (clean L) z - f z) := by
  have hi : i ∈ Icc (0:K) 1 := ⟨ground.mem.1.trans ei,l.lt.le.trans hj⟩
  have r : j ∈ Icc (0:K) 1 := ⟨hi.1.trans l.lt.le,hj⟩
  obtain ⟨R,q,eq⟩ := a.from_reel hi r l h
  obtain ⟨dg,X,ctrl,gx,s,hx⟩ := w ground q
  obtain ⟨F,L,ff,ll,hF,hL⟩ := a.tapes hi r l gx s
  refine ⟨dg,F,L,ctrl,{ ff with price := fun z => (ff.price z).mono (by rarith [a.rate.2]) },
    { ll with price := fun z => (ll.price z).mono (by rarith [a.rate.2]) }, ?_⟩
  intro z hz
  have zz : z ∈ a.b.Reel e :=
    Booth.reel_mono a.good.ticks (ei.trans l.lt.le) hz
  have z8 := (a.deflect_band (a.band r hz)).2
  have deep := a.deep_band (a.band r hz)
  have V := a.song_ok gx s
  have v := V.holAt a.cozy deep
  have op := Stage.optics a.good ground a.hues
  have edge : a.b.Edge (a.b.sky g) a.b.A a.b.Q z := op.edge zz
  have gen : HolAt (rehom F) z :=
    holAt_rehom (op.well zz).crown.west.ne ⟨_,ff.hol _⟩
  have loft : HolAt (clean L) (a.ξ z) :=
    holAt_clean (holAt_rehom deep.crown.west.ne ⟨_,ll.hol _⟩)
      (holAt_rehom deep.foot.crown.west.ne ⟨_,ll.hol _⟩)
  let res := a.b.pkl (a.b.sky g) a.b.A a.b.Q
  let d := dx (gradTS res z).2.2
  have gerr : tune a.b g dg (rehom F) (clean L) z - f z =
      difZ (a.song X) (a.ξ z) d := by
    have ev : Filter.EventuallyEq (nhdsZ z) (rehom F) (fun y => a.song X (castTo a.b.A y)) :=
      ((a.collar r).around hz).mono (fun _ hx => hF hx)
    have push := edge.push_grad v
    rw [v.difZ_dir_add] at push
    rw [tune_eq edge (op.gate zz) dg gen loft, difZ_congr ev, push, hL z8,
      ← eq z hz, ← hx z zz,refrain,advect]
    abel
  have g0 : Fringe (Mesh.disc a.ρ (a.b.Reel e)).pad k res := by
    have W := op.regular (show _ ≤ a.ρ by rarith [a.rate.1])
    exact { W with price := fun hy => nom _ hy }
  have grad := ((g0.grad (a.collar ground.mem)).price zz).snd.snd
  have dp : Price (k-a.ρ) d := ⟨.zero,grad,.zero⟩
  rw [gerr]
  exact ((V.hol a.cozy deep).price_difZ_disc
    (fun _ hy => V.price (a.cozy.sub deep hy)) mem_disc_self dp).mono
      (by rarith [a.rate.2])

theorem plays_of (w : ∀ h : Harps, h.Guide)
    {d : Stage} (g : d.Good) (v : Vitric.Tests false d.seed.pact) : Plays d := by
  refine ⟨fun _ he => ?_, ?_⟩
  · let a : Harps := ⟨d,g,v,σG,⟨le_rfl,by rarith⟩,0⟩
    exact a.prism he.1
  intro _ _ _ ground _ nom _ _ ei lt hj gap r p t hr _ h tile loft
  let b : Harps := ⟨d,g,v,r,hr,t⟩
  exact b.tune_on (w b) ground nom ei hj ⟨lt,gap⟩ (Ribbon.deck h loft tile)

end Harps
end

section
namespace Shear
open AxK
open scoped Matrix

abbrev Mat := KMat 4 4
abbrev Vec := KV 4

def dt : Vec := Pi.single 0 1
def col (v : Vec) : Mat := Matrix.vecMulVec v dt
def changeBy (g : Mat) (v : Vec) : Mat := -(col v)ᵀ * g - g * col v
def step (v : Vec) : Mat := 1 - col v

def pull (g : Mat) (v : Vec) := (step v)ᵀ * g * step v

theorem dt_dot (x) : dt ⬝ᵥ x = x 0 := by rw [dt,single_dotProduct,one_mul]

theorem head (g : Mat) : (g *ᵥ dt) 0 = g 0 0 := by
  change g 0 ⬝ᵥ dt = _
  rw [dotProduct_comm,dt_dot]

theorem symm {g : Mat} (h : g.IsSymm) (v) : (changeBy g v).IsSymm := by
  simp only [Matrix.IsSymm, changeBy, Matrix.transpose_sub,Matrix.transpose_mul,
    Matrix.transpose_neg,Matrix.transpose_transpose,h.eq,neg_mul]
  abel

theorem trace (g : Mat) {v : Vec} (k : v 0 = 0) :
    (g⁻¹ * changeBy g v).trace = 0 := by
  by_cases h : IsUnit g.det
  · rw [changeBy,mul_sub,Matrix.trace_sub, ← mul_assoc, ← mul_assoc,
      Matrix.trace_mul_comm _ g, ← mul_assoc,g.mul_nonsing_inv h,g.nonsing_inv_mul h,
      one_mul,one_mul,Matrix.trace_neg,Matrix.trace_transpose,col,Matrix.trace_vecMulVec,
      dotProduct_comm,dt_dot,k,neg_zero,sub_self]
  rw [Matrix.nonsing_inv_apply_not_isUnit _ h,zero_mul,Matrix.trace_zero]

theorem push (v : Vec) (k : v 0 = 0) : (step v)⁻¹ = 1 + col v := by
  apply Matrix.inv_eq_left_inv
  rw [step,add_mul,mul_sub,mul_sub,one_mul,one_mul,mul_one,col,
    Matrix.vecMulVec_mul_vecMulVec,dt_dot,k,zero_smul,Matrix.vecMulVec_zero,
    sub_zero,sub_add_cancel]

theorem under (g : Mat) (v : Vec) (k : v 0 = 0) (x y) :
    x ⬝ᵥ (pull g v)⁻¹ *ᵥ y =
      (x+(v ⬝ᵥ x) • dt) ⬝ᵥ g⁻¹ *ᵥ (y+(v ⬝ᵥ y) • dt) := by
  have e (x : Vec) : (1 + col v)ᵀ *ᵥ x = x+(v ⬝ᵥ x) • dt := by
    rw [Matrix.transpose_add,Matrix.transpose_one,Matrix.add_mulVec,Matrix.one_mulVec,
      col,Matrix.transpose_vecMulVec,Matrix.vecMulVec_mulVec]
    exact congrArg _ (funext fun _ => mul_comm ..)
  rw [pull,Matrix.mul_inv_rev,Matrix.mul_inv_rev,← Matrix.transpose_nonsing_inv,
    push v k,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,e,e]

theorem energy {g : Mat} (h : g.IsSymm) (n : g⁻¹ 0 0 ≠ 0)
    (v : Vec) (k : v 0 = 0) (p : KV 3) :
    OpticK.root (pull g v) p = OpticK.root g p + v ⬝ᵥ ktx 0 p := by
  let x := ktx 0 p
  let y := v ⬝ᵥ x
  have e := (dotProduct_comm v dt).trans ((dt_dot v).trans k)
  have a := under g v k dt dt
  rw [e,zero_smul,add_zero,dt_dot,head,dt_dot,head] at a
  have b := under g v k dt x
  rw [e,zero_smul,add_zero,Matrix.mulVec_add,Matrix.mulVec_smul,dotProduct_add,
    dotProduct_smul,smul_eq_mul,dt_dot,dt_dot,dt_dot,head] at b
  have w : x ⬝ᵥ g⁻¹ *ᵥ dt = (g⁻¹ *ᵥ x) 0 := by
    rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,h.inv.eq,
      dotProduct_comm,dt_dot]
  have d :
      x ⬝ᵥ (pull g v)⁻¹ *ᵥ x =
        x ⬝ᵥ g⁻¹ *ᵥ x + 2*y*(g⁻¹ *ᵥ x) 0+y^2*g⁻¹ 0 0 := by
    rw [under _ _ k]
    simp only [Matrix.mulVec_add,Matrix.mulVec_smul,dotProduct_add,dotProduct_smul,
      add_dotProduct,smul_dotProduct,smul_eq_mul,dt_dot,w,head,y]
    karith
  have j :
      ((pull g v)⁻¹ *ᵥ x) 0 ^ 2 - g⁻¹ 0 0 * (x ⬝ᵥ (pull g v)⁻¹ *ᵥ x) =
        (g⁻¹ *ᵥ x) 0 ^ 2 - g⁻¹ 0 0 * (x ⬝ᵥ g⁻¹ *ᵥ x) := by
    rw [b,d]
    dsimp only [y]
    karith
  unfold OpticK.root
  dsimp only
  rw [a,j,b,add_sub_right_comm,add_div,mul_div_cancel_right₀ _ n]

theorem line (g : Mat) (v : Vec) (t : K) : pull g (t • v) =
    g + t • changeBy g v + (t*t) • ((col v)ᵀ * g * col v) := by
  simp only [pull,step,changeBy,col,Matrix.smul_vecMulVec,
    Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_smul,sub_mul,mul_sub,
    smul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
    neg_mul,smul_neg,smul_smul]
  abel

theorem kick [ArcTheory] [ElemTheory] {g : Mat} {p : KV 3} (h : g.IsSymm)
    (r : Gate g p) (v : Vec) (k : v 0 = 0) :
    difZ (fun w => OpticK.root w.1 w.2) (g,p) (changeBy g v,0) = v ⬝ᵥ ktx 0 p := by
  have i := HasDifZ.id (x:=(0:K)) (v:=1)
  have d : HasDifZ (fun t : K => pull g (t • v)) 0 1 (changeBy g v) := by
    simp only [line]
    simpa using ((HasDifZ.const g).add (i.smul (.const (changeBy g v)))).add
      ((i.mul i).smul (.const ((col v)ᵀ * g * col v)))
  have z : pull g ((0:K) • v) = g := by rw [line,mul_zero,zero_smul,zero_smul,add_zero,add_zero]
  have w := (d.pair (.const p)).comp
    (show HolAt (fun w => OpticK.root w.1 w.2) _ by rw [z]; exact r.holAt)
  rw [z] at w
  let y := v ⬝ᵥ ktx 0 p
  have b := (HasDifZ.const (OpticK.root g p)).add (i.mul (.const y))
  rw [zero_add,one_mul,mul_zero,add_zero] at b
  exact same_slope w b (.of_forall fun t =>
    (energy h r.upper.low.ne_zero _ (by rw [Pi.smul_apply,k,smul_zero]) p).trans
      (by rw [smul_dotProduct]; rfl))

theorem change_basis (D : Mat) (d : dt ᵥ* D = dt) (g : Mat) (v : Vec) :
    Dᵀ * changeBy g (D *ᵥ v) * D = changeBy (Dᵀ*g*D) v := by
  have w : col (D *ᵥ v) * D = D * col v := by
    rw [col,col,Matrix.vecMulVec_mul,d,Matrix.mul_vecMulVec]
  rw [changeBy,changeBy]
  simp only [mul_sub,sub_mul,mul_neg,neg_mul,mul_assoc,w]
  rw [← mul_assoc Dᵀ,← Matrix.transpose_mul,w,Matrix.transpose_mul,mul_assoc]

theorem change_zero (g : Mat) : changeBy g 0 = 0 := by
  simp [changeBy,col]

theorem fringe_change {A A₀ : Type} [Reps A A₀] {M : Pad A}
    {g : A → Mat} {p} {v : A → Vec}
    (h : Fringe M 0 g) (k : Fringe M p v) :
    Fringe M p (fun x => changeBy (g x) (v x)) := by
  have d (i) : Price 0 (dt i) := by
    rw [dt,Pi.single_apply]; split; exact .one; exact .zero
  have f : Fringe M p (fun x => col (v x)) :=
    .matrix fun i j => (k.apply i).mulK0 (.const (d j))
  exact ((f.transpose.neg.matMul h).mono (add_zero _).ge).sub
    ((h.matMul f).mono (zero_add _).ge)

end Shear
end

section
namespace Harps

open TS
open scoped Matrix

abbrev Place := K × KV 3

variable (a : Harps)

structure Cue (z : TS K) : Prop where
  deep : a.Deep z
  foot : z.foot = z
  time : z.1 = a.t₀
  p : z.2.2 0 = -1

def note (β : Place → KV 3) (z : TS K) :=
  β (z.1,z.2.1) ⬝ᵥ (z.2.2 + (gradTS a.b.A z).2.1)

def played (β) (z : TS K) := a.note β (a.back z)

abbrev hall {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A] [Arcs A] := (Mesh.disc a.ρ (univ : Set A)).pad

/-- A speaker command in polar coordinates. No latitude/radius
restrictions; we'll restrict manually when going to Cartesian. -/
structure Solo (p : ℝ) (β : Place → KV 3) : Prop where
  ok : Fringe a.hall p β
  shift {t φ} : a.sheet t φ → ∀ x : Place, β (x.1+t,x.2+vec3 φ 0 0) = β x
  short {x} : β x ≠ 0 → ∃ y, Slides a.P y ∧ |x.1-a.t₀-y| ≤ 200

def Symphony : Prop :=
  ∀ {R p}, a.Silk p R →
    ∃ β, a.Solo (p-100*a.ρ) β ∧
      ∀ z, a.Cue z → 0.060 ≤ z.c → a.moment (a.played β) z = a.moment R z

/-- Command realization in physical Cartesian coordinates. -/
structure Stereo (β : Place → KV 3) (p : ℝ) (v : KV 4 → KV 4) : Prop where
  ok : Fringe a.hall p v
  tile : Tiles a.b.trueSpace v
  support {x} : v x ≠ 0 → x ∈ boothSet a.b.toTicks a.t₀
  spatial (x) : v x 0 = 0
  same {z} : z ∈ a.b.Band (-1) →
    v (a.b.seat z) = AxK.polarJac z.loc *ᵥ ktx 0 (β (z.1,z.2.1))

variable {p : ℝ} {β : Place → KV 3} {z : TS K}

variable [ArcTheory]

theorem note_act (h : a.Solo p β) {m} (u : a.sheet.Uses m)
    (hz : a.Flat z) (k : a.Flat (m.act z)) :
    a.note β (m.act z) = m.l * a.note β z := by
  have e : (m.act z).2.2 + (gradTS a.b.A (m.act z)).2.1 =
      m.l • (z.2.2 + (gradTS a.b.A z).2.1) := by
    funext i
    rw [Pi.add_apply,(a.link u hz k).grad_x i]
    change m.sp i * _ + _ = m.l * (_ + _)
    rw [u.sp,mul_add]
  rw [note,note,e,a.clock u,a.pos u,h.shift (a.tickle u) (z.1,z.2.1),dotProduct_smul]
  rfl

variable [IntegrationTheory] [GenericTheory]

theorem played_ok (h : a.Solo p β) : a.Silk p (a.played β) where
  law u z hz k := by
    rw [played,played,a.back_act u hz k]
    exact a.note_act h u (a.back_flat hz) ((a.back_act u hz k) ▸ a.back_flat k)
  toFringe :=
    let b := a.back_light a.base
    let w : MapsTo a.back a.deep.s water := fun _ hz => a.well (a.back_flat hz)
    let d := (b.snd.snd.fringe (fun _ hz => Well.mom (w hz))).add
      (((a.grad a.base).fringe.comp (b.map w)).snd.fst)
    ((h.ok.comp ((b.fst.pair b.snd.fst).map (mapsTo_univ ..))).dot d).mono (add_zero _).ge

variable [ElemTheory] {R : TS K → K}

theorem hush (h : a.Silk p R) (e : ∀ z, a.Cue z → a.moment R z = 0) :
    a.Hush R := by
  let k := a.moment_ok h
  suffices w : ∀ z, a.Deep z → z.foot = z → z.1 = a.t₀ → a.moment R z = 0 by
    intro z hz f t
    let x := -(z.1-a.t₀)
    let m := Motion.shift x 0
    have u : a.sheet.Uses m := .shift ⟨t.neg,.zero⟩
    have y : a.Deep (m.act z) := by
      rw [Motion.act_shift]
      exact hz.drift (slide_drift ..)
    refine (mul_eq_zero.mp ?_).resolve_left m.pos.ne'
    rw [← k.law u hz y]
    exact w _ y (by rw [m.foot_act,f]) (by rw [a.clock u]; change _ + -(z.1-a.t₀) = _; karith)
  intro z hz f t
  let c := inv_pos.mpr (neg_pos.mpr hz.crown.west)
  let m := Motion.scale c
  have mw : m.act z = z.west := Motion.act_scale ..
  have u : a.sheet.Uses m := .scale c
  have y : a.Deep (m.act z) := by rw [mw]; exact hz.west a.look₇.aperture
  refine (mul_eq_zero.mp ?_).resolve_left m.pos.ne'
  rw [← k.law u hz y]
  exact e _ ⟨y,by rw [m.foot_act,f],by rw [mw]; exact t,
    by rw [mw]; exact west_eq hz.crown.west.ne⟩

theorem patch (h : a.Silk p R)
    (e : ∀ z, a.Cue z → 0.060 ≤ z.c → a.moment R z = 0) :
    ∃ f, a.Silk p f ∧ a.Hush f ∧ ∀ z ∈ a.b.Band (-1), f (a.ξ z) = R (a.ξ z) := by
  let c := guardLow 0.0005 0.060
  have g : Fringe a.deep 0 (fun z => c z.c) :=
    ((fringe_light a.c).lower (low_coin (by karith)) _).fringe
  let f (z : TS K) := c z.c * R z
  have k : a.Silk p f :=
    ⟨g.mul0K h.toFringe,fun {m} u _ x y => by dsimp only [f]; rw [m.c_act,h.law u x y,mul_left_comm]⟩
  refine ⟨f,k,a.hush k ?_,?_⟩
  · intro z hz
    have l : a.moment f z = c z.c * a.moment R z := by
      rw [moment,moment,pathSum,pathSum,← smul_eq_mul,← integralZ_smul]
      exact integralZ_congr fun _ _ => by dsimp only [f]; rw [a.flow_c hz.deep.crown]; rfl
    by_cases n : c z.c = 0
    · rw [l,n,zero_mul]
    rw [l,e z hz (low_support (by karith) n),mul_zero]
  intro z hz
  dsimp only [f,c]
  rw [low_one (by karith) (by karith [(a.deflect_band hz).1]),one_mul]

open AxK

omit [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory] in
theorem jac_dt (x : KV 4) : Shear.dt ᵥ* polarJac x = Shear.dt := by
  funext i
  rw [Matrix.vecMul,Shear.dt_dot]
  fin_cases i <;> rfl

variable [PorchTheory]

omit [IntegrationTheory] [GenericTheory] in
theorem shear {v} (h : a.Stereo β p v) {g fleet e} (k : Ground a.b.toBooth g fleet e) :
    ∃ dg, Control a.b.toTicks p a.ρ g a.t₀ dg ∧
      ∀ z ∈ a.b.Reel e, strike a.b g dg z = a.note β z := by
  let dg x := Shear.changeBy (g x) (v x)
  refine ⟨dg,⟨?_,fun _ => Shear.symm (k.symm _) _,fun _ => Shear.trace _ (h.spatial _),
    fun x n => h.support (fun m => n (by dsimp only [dg]; rw [m,Shear.change_zero]))⟩, ?_⟩
  · have u : Fringe a.hall 0 g :=
      .mesh k.stored.lift (fun _ _ => k.stored.price _) (fun _ _ =>
        (k.stored.hol _).mono
          (fun _ hy => (mem_disc.mp hy).mono (by rarith [a.rate.1])))
    refine (Shear.fringe_change u h.ok).store Mesh.cozy_disc_univ rfl ?_ le_rfl
    intro d hd x
    beta_reduce
    rw [h.tile hd,(k.stored.tile.weaken a.b.space_true) hd]
  intro z hz
  have m := h.same (a.band k.mem hz)
  unfold Ticks.seat at m
  have s : (a.b.sky g z.loc).IsSymm := by
    simp only [Booth.sky,Matrix.IsSymm,Matrix.transpose_mul,Matrix.transpose_transpose,
      (k.symm _).eq,mul_assoc]
  have e' : a.b.sky dg z.loc = Shear.changeBy (a.b.sky g z.loc) (ktx 0 (β (z.1,z.2.1))) := by
    simp only [Booth.sky,dg,m,Shear.change_basis _ (jac_dt _)]
  have r : Gate (a.b.sky g z.loc) (z.2.2 + (gradTS a.b.A z).2.1) :=
    (Stage.optics a.good k a.hues).gate hz
  rw [strike,e',Shear.kick s r _ rfl,ktx_dotProduct,zero_mul,zero_add]
  rfl

theorem score (s : a.Symphony)
    (lift : ∀ {p β}, a.Solo p β → ∃ v, a.Stereo β p v) : a.Guide := by
  intro g fleet e ground R p h
  obtain ⟨β,k,r⟩ := s h
  obtain ⟨_,v⟩ := lift k
  obtain ⟨dg,c,t⟩ := a.shear v ground
  let F z := R z - a.played β z
  have q : a.Silk (p-100*a.ρ) F :=
    (h.mono (by rarith [a.live])).sub (a.played_ok k)
  obtain ⟨f,w,u,d⟩ := a.patch q (fun z hz l =>
    (integralZ_sub ..).trans (sub_eq_zero.mpr (r z hz l).symm))
  refine ⟨dg,f,{ c with stored :=
    {c.stored with price := fun x => (c.stored.price x).mono (by rarith [a.rate.2])}},
    w,u,fun z hz => ?_⟩
  have y := a.band ground.mem hz
  rw [d z y,t z hz]
  dsimp only [F,played]
  rw [a.left (a.band_flat le_rfl y) (a.deep_band y),add_sub_cancel]

end Harps
end

/-! ### Lift polar commands to Cartesian

Use two overlapping charts, with coordinate masks and
global desingularization. No global longitude chart required:
the deck property lets us compare two lifts. Only need
reproduction in-band.
-/

def soothe (x : K) :=
  let y := guardLow 0.001 0.001 x
  x*y + (1-y)

theorem soothe_low (x : K) : Low 0 (soothe x) := by
  let y := guardLow 0.001 0.001 x
  have i : 0 ≤ y := K.smoothTransition.nonneg _
  have j : y ≤ 1 := K.smoothTransition.le_one _
  refine low_coin ?_
  change _ ≤ x*y + (1-y)
  by_cases h : y = 0
  · rw [h]; karith
  karith [(low_support (by karith) h)*i,j]

theorem soothe_eq {x : K} (h : 0.002 ≤ x) : soothe x = x := by
  rw [soothe,low_one (by karith) (by karith [h])]; simp

variable {A B : Type} [Reps A B] {P : Pad A} {f : A → K} {r : ℝ}

theorem Light.gate [ArcTheory] [ElemTheory] (h : Light P r f)
    (hr : 0 ≤ r) {d} (k : Low 0 d) (a : K) :
    Star P r (fun x => guardLow d a (f x)) :=
  ((h.sub (.const _)).div_const k (add_zero _).le).smoothTransition hr

theorem Star.soothe [ArcTheory] [ElemTheory] (h : Star P r f) (hr : 0 ≤ r) :
    Star P r (fun x => Tor.soothe (f x)) :=
  let y := h.gate hr (low_coin (by karith : (1e-8:K) ≤ 0.001)) 0.001
  (h.mul y).add (Star.one.sub y)

namespace Harps

def arc (d x y : K) := 2*K.arctan (y/soothe (d+x))

theorem arc_ok {d x y θ : K} (hx : x = d*K.cos θ) (hy : y = d*K.sin θ)
    (h : 0.002 ≤ d+x) : Slides (2*K.pi) (arc d x y-θ) := by
  obtain ⟨φ,u,l⟩ := centered (p := 2*K.pi) (by karith [K.pi_pos]) θ
  have e := phase_tiles u θ
  rw [add_sub_cancel] at e
  rw [← KC.phase_re,← e,KC.phase_re] at hx
  rw [← KC.phase_im,← e,KC.phase_im] at hy
  suffices a : K.arctan (y/(d+x)) = φ/2 by
    rw [arc,soothe_eq h,a,mul_div_cancel₀ _ (by karith)]
    exact u
  refine K.arctan_eq ?_ ?_
  · have f : |φ| < K.pi := by
      refine lt_of_le_of_ne (by karith [l]) (fun eq => ?_)
      have q : K.cos |φ| = K.cos φ := by
        rcases abs_choice φ with k | k <;> simp only [k,K.cos_neg]
      rw [← q,eq,K.cos_pi] at hx
      karith [hx,h]
    rw [abs_div,abs_of_pos (by karith : (0:K)<2)]
    karith [f]
  rw [div_mul_eq_mul_div,eq_div_iff (by karith [h])]
  let z := φ/2
  have g : φ=z+z := by dsimp [z]; karith
  rw [g,K.cos_add] at hx
  rw [g,K.sin_add] at hy
  rw [hx,hy]
  karith [K.sin_sq_add_cos_sq z*(d*K.sin z)]

open AxK
open scoped Matrix

variable (a : Harps) {β : Place → KV 3} {p : ℝ}

def poke (β : Place → KV 3) (t φ r y : K) : KV 4 :=
  let w := vec3 φ r y
  polarJac (ktx t w) *ᵥ ktx 0 (β (t,w))

theorem poke_shift (s : a.Solo p β) {t u φ θ r y} (h : a.sheet (t-u) (φ-θ)) :
    poke β t φ r y = poke β u θ r y := by
  let z : TS K := (u,vec3 θ r y,0)
  have sd := Ward.deck_slide h
  have e := Ticks.jac_shift sd z
  have b := s.shift h (u,z.2.1)
  have m : z.2.1 + vec3 (φ-θ) 0 0 = vec3 φ r y := by
    apply funext
    exact TS.three (add_sub_cancel ..) (add_zero r) (add_zero y)
  rw [add_sub_cancel,m] at b
  change polarJac (ktx (u+(t-u)) (z.2.1 + vec3 (φ-θ) 0 0)) = _ at e
  rw [add_sub_cancel,m] at e
  simp only [poke,e,b]
  rfl

def safe (x : K) := guardBox 1 (-10) 10 x

def bell (β : Place → KV 3) (t x y z : K) : KV 4 :=
  let X := fold x; let Y := fold y; let Z := fold z
  let q := X^2+Y^2
  let w := q+Z^2
  let d := K.sqrt (soothe q)
  let r := K.sqrt (soothe w)
  let lat := K.arctan (Z / soothe d)
  let l := guardLow 0.02 (-0.01) X
  (safe x*safe y*safe z*guardBox 1 4 16 w) •
    (l • poke β t (arc d X Y) r lat +
    (1-l) • poke β t (arc d (-X) (-Y) + K.pi) r lat)

theorem poke_ok [ArcTheory] [ElemTheory] (s : a.Solo p β)
    {t φ r y} (ht : Light P a.ρ t) (hφ : Light P a.ρ φ)
    (hr : Star P a.ρ r) (hy : Star P a.ρ y) :
    Fringe P p (fun x => poke β (t x) (φ x) (r x) (y x)) :=
  let w := hφ.vector hr.toLight hy.toLight
  let j := (ht.event w).polarJac a.live.le (fun _ hx => hr.price hx)
  let b := s.ok.comp ((ht.pair w).map (mapsTo_univ ..))
  (j.fringe.mulVec (.pi (fun i => by
    fin_cases i
    exact .zero
    exact b.apply 0
    exact b.apply 1
    exact b.apply 2))).mono (zero_add _).ge

theorem bell_ok [ArcTheory] [ElemTheory] (s : a.Solo p β)
    {t x y z} (ht : Light P a.ρ t) (hx : Light P a.ρ x)
    (hy : Light P a.ρ y) (hz : Light P a.ρ z) :
    Fringe P p (fun i => bell β (t i) (x i) (y i) (z i)) :=
  let h := a.live.le
  let X := hx.fold h; let Y := hy.fold h; let Z := hz.fold h
  let q := (X.pow 2).add (Y.pow 2)
  let w := q.add (Z.pow 2)
  let d := (q.soothe h).sqrt h (fun _ _ => soothe_low _)
  let r := (w.soothe h).sqrt h (fun _ _ => soothe_low _)
  let v := (Z.div (d.soothe h) h (fun _ _ => soothe_low _)).arctan h
  let l := (X.gate h (d:=0.02) (low_coin (by karith)) (-0.01)).fringe
  let one : Low 0 (1:K) := low_coin (by karith)
  let safe' {u} (k : Light P a.ρ u) := (k.mono h).guard one (-10) 10
  let g := (((safe' hx).mul (safe' hy)).mul (safe' hz)).mul ((w.mono h).guard one 4 16)
  let ang {f g} (i : Star P a.ρ f) (j : Star P a.ρ g) :=
    (j.div ((d.add i).soothe h) h (fun _ _ => soothe_low _)).arctan h
      |>.const_mul (.ofNat 2)
  let e := (l.smul (a.poke_ok s ht (ang X Y) r v)).add
    (((Fringe.const .one).sub l).smul (a.poke_ok s ht ((ang X.neg Y.neg).add (.const K.pi)) r v))
  (g.fringe.smul e).mono (by simp)

theorem splice (s : a.Solo p β) (t r lat) {φ d x y} (hd : 0.02 ≤ d)
    (hx : x = d*K.cos φ) (hy : y = d*K.sin φ) :
    let l := guardLow 0.02 (-0.01) x
    l • poke β t (arc d x y) r lat +
    (1-l) • poke β t (arc d (-x) (-y)+K.pi) r lat =
    poke β t φ r lat := by
  intro l
  have k {b θ} (h : b ≠ 0 → Slides (2*K.pi) (θ-φ)) :
      (b:K) • poke β t θ r lat = b • poke β t φ r lat := by
    by_cases e : b = 0
    · rw [e,zero_smul,zero_smul]
    rw [a.poke_shift s ⟨by rw [sub_self]; exact .zero,h e⟩]
  rw [k (b:=l) ?_,k (b:=1-l) ?_,← add_smul,add_sub_cancel,one_smul]
  · intro n
    rw [show _+K.pi-φ = arc d (-x) (-y)-(φ-K.pi) by abel]
    refine arc_ok (by simp [K.cos_sub,hx]) (by simp [K.sin_sub,hy]) ?_
    by_contra! j
    exact n (sub_eq_zero.mpr (low_one (by karith) (by karith [hd,j])).symm)
  · exact fun h => arc_ok hx hy (by karith [hd,low_support (by karith) h])

private theorem inside {x : K} (h : x^2 ≤ 15) : safe x = 1 ∧ fold x = x := by
  have l := (sq_le_sq.mp (by karith [h]) : |x| ≤ |4|)
  rw [abs_of_pos (by karith : (0:K)<4)] at l
  exact ⟨box_abs_one zero_lt_one (by karith [l]),fold_small (by karith [l])⟩

theorem ring_bell (s : a.Solo p β) (t φ) {r lat x y z} (l : 2.5 ≤ r)
    (u : r ≤ 3.5) (v : |lat| < K.pi/2) (c : 0.02 ≤ K.cos lat)
    (hx : x = r*(K.cos lat*K.cos φ)) (hy : y = r*(K.cos lat*K.sin φ))
    (hz : z = r*K.sin lat) :
    bell β t x y z = poke β t φ r lat := by
  let d := r*K.cos lat
  have hd : 0.05 ≤ d := by
    dsimp [d]
    karith [l*c,l,c]
  rw [← mul_assoc] at hx hy
  change x = d*_ at hx
  change y = d*_ at hy
  have q : x^2+y^2 = d^2 := by
    rw [hx,hy]; karith [K.sin_sq_add_cos_sq φ*(d^2)]
  have w : x^2+y^2+z^2 = r^2 := by
    rw [q,hz]; dsimp [d]; karith [K.sin_sq_add_cos_sq lat*(r^2)]
  have i : 5 ≤ r^2 := by karith [l*l,l]
  have j : r^2 ≤ 15 := by karith [(show 0≤r+3.5 by karith [l])*u]
  obtain ⟨a₁,b₁⟩ := inside (x:=x) (by karith [w,j,sq_nonneg y,sq_nonneg z])
  obtain ⟨a₂,b₂⟩ := inside (x:=y) (by karith [w,j,sq_nonneg x,sq_nonneg z])
  obtain ⟨a₃,b₃⟩ := inside (x:=z) (by karith [w,j,sq_nonneg x,sq_nonneg y])
  have latitude : K.arctan (z/d) = lat := by
    rw [hz,mul_div_mul_left _ _ (by karith [l]),K.arctan_tan v]
  simp only [bell,a₁,a₂,a₃,b₁,b₂,b₃,one_mul]
  rw [w,q,box_one zero_lt_one (by karith [i]) (by karith [j]),one_smul,
    soothe_eq (x:=r^2) (by karith [i]),soothe_eq (x:=d^2) (by karith [hd*hd,hd]),
    K.sqrt_sq (by karith [hd] : 0 ≤ d), K.sqrt_sq (by karith [l]),
    soothe_eq (by karith [hd]),latitude]
  exact a.splice s t r lat (by karith [hd]) hx hy

theorem bell_shift (s : a.Solo p β) {t u} (h : Slides a.P (t-u)) (x y z) :
    bell β t x y z = bell β u x y z := by
  have e (φ r lat) : poke β t φ r lat = poke β u φ r lat :=
    a.poke_shift s ⟨h,by rw [sub_self]; exact .zero⟩
  simp only [bell,e]

theorem bell_head (t x y z) : bell β t x y z 0 = 0 := by
  have e (φ r lat) : poke β t φ r lat 0 = 0 := by
    simp only [poke]
    refine (Shear.dt_dot _).symm.trans ?_
    rw [Matrix.dotProduct_mulVec,jac_dt,Shear.dt_dot]
    rfl
  simp only [bell,Pi.smul_apply,Pi.add_apply,e,smul_zero,add_zero]

theorem bell_support (s : a.Solo p β) {t x y z} (h : bell β t x y z ≠ 0) :
    x^2+y^2+z^2 ∈ Icc (4:K) 16 ∧ ∃ j, Slides a.P j ∧ |t-a.t₀-j| ≤ 200 := by
  constructor
  · simp only [bell] at h
    have e := left_ne_zero_of_smul h
    simp only [ne_eq,mul_eq_zero,not_or] at e
    obtain ⟨⟨⟨u,v⟩,w⟩,e⟩ := e
    have f {X} (k : safe X ≠ 0) := fold_small ((box_abs zero_lt_one k).trans (by karith))
    rw [f u,f v,f w] at e
    exact box_support zero_lt_one e
  by_contra n
  have e (w) : β (t,w) = 0 := by_contra fun k => n (s.short k)
  exact h (by simp [bell,poke,e])

private theorem radial_sq {m : K} {x : KV 4} (hm : 0 < m)
    (h : (x 1/m)^2+(x 2/m)^2+(x 3/m)^2 ∈ Icc (4:K) 16) :
    srad x ∈ Icc (2*m) (4*m) := by
  rw [srad,dotProduct,Fin.sum_univ_three]
  let r := K.sqrt (x 1^2+x 2^2+x 3^2)
  have eq : r^2 = _ := K.sq_sqrt (by positivity)
  have p : 0 ≤ r := K.sqrt_nonneg _
  rw [← sq,← sq,← sq]
  simp only [div_pow,← add_div] at h
  have j := pow_pos hm 2
  change r ∈ _
  exact ⟨le_of_sq_le_sq (by karith [(le_div_iff₀ j).mp h.1,eq]) p,
    le_of_sq_le_sq (by karith [(div_le_iff₀ j).mp h.2,eq]) (by karith [hm])⟩

variable [ArcTheory] [ElemTheory]

theorem stereo (s : a.Solo p β) : ∃ v, a.Stereo β p v := by
  let m := a.b.m
  have hm : 0 < m := a.good.ticks.m_pos
  refine ⟨fun x => bell β (x 0/m) (x 1/m) (x 2/m) (x 3/m),
    ?_, ?_, ?_, fun _ => bell_head .., ?_⟩
  · have f (i) : Light a.hall a.ρ (fun x : KV 4 => x i/m) := by
      simp only [div_eq_inv_mul]
      exact (Light.id.apply i).const_mul a.good.frugal.m
    exact a.bell_ok s (f _) (f _) (f _) (f _)
  · intro d k x
    obtain ⟨j,w,rfl⟩ := (Ticks.slides_trueSpace _).mp k
    change bell β ((x 0+j*a.b.period)/m) ((x 1+0)/m) ((x 2+0)/m) ((x 3+0)/m) = _
    rw [add_zero,add_zero,add_zero]
    exact a.bell_shift s ⟨j,w, by rw [add_div,add_sub_cancel_left,mul_div_assoc]⟩ _ _ _
  · intro x h
    obtain ⟨l,_,⟨j,w,rfl⟩,e⟩ := a.bell_support s h
    refine ⟨radial_sq hm l,j,w,?_⟩
    replace e := mul_le_mul_of_nonneg_right e hm.le
    rw [← abs_of_pos hm, ← abs_mul, abs_of_pos hm] at e
    unfold P at e
    rwa [sub_mul,sub_mul,mul_assoc,div_mul_cancel₀ _ hm.ne',
      div_mul_cancel₀ _ hm.ne',mul_comm a.t₀] at e
  intro z hz
  have k := a.band_flat le_rfl hz
  obtain ⟨l,u⟩ := abs_le.mp (k.radial' a.look₂)
  have w : a.b.scale ≤ 0.001 := a.good.ticks.scale_le
  dsimp only [m] at hm ⊢
  simp only [Ticks.seat,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ hm.ne']
  refine (a.ring_bell s z.1 (z.2.1 0) (r:=z.2.1 1) (by karith [l,w]) (by karith [u,w]) k.crown.lat
    (by karith [hz.2.2.1,k.crown.c_cos]) rfl rfl rfl).trans ?_
  simp only [poke]
  rw [show vec3 (z.2.1 0) (z.2.1 1) (z.2.1 2) = z.2.1 from funext (TS.three rfl rfl rfl)]
  rfl

end Harps

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tor
