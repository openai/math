module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Launcher.Palette

/-!
# Motion and weather for wall charts

After the launch widths (`Lamp`) we prove the sharp analytic
claim about the charts. The proof uses trajectory comparisons
and derivative estimates (of the kind also needed for the wall
geometry) to control movement. We then appeal to the general
drizzle theory along all prefixes. This also prepares the sharp
handshakes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Launcher

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc DSL Geod Drizzle Set
open scoped Grease
variable [Zoom]

/-! ## Moving on an angular disc -/

section
variable {A B : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

/-- Has cheap derivatives at a point. -/
def Chill (f : A → B) (x : A) : Prop :=
  ∀ d, Price 0 d → ∃ v, HasDifZ f x d v ∧ Price 0 v

variable {f : A → B} {x : A} {t : ℝ}

theorem Chill.high (h : Chill f x) {d} (k : High t d) :
    ∃ v, HasDifZ f x d v ∧ High t v := by
  obtain ⟨u,l,p⟩ := k
  obtain ⟨v,j,b⟩ := h (mon (-u) • d) (by simpa using (Price.mon (-u)).smul p)
  refine ⟨mon u • v,?_,u,l,?_⟩
  · have i := j.dir_smul (mon u)
    rwa [mon_neg,smul_inv_smul₀ (mon_pos u).ne'] at i
  · simpa using (Price.mon u).smul b

open ZoomCalc.Cart

variable [IntegrationTheory] {X Y : Type}
    [AddCommGroup X] [Module ℝ X] [Reps A X] [RepsCart A X]
    [AddCommGroup Y] [Module ℝ Y] [Reps B Y] [RepsCart B Y]

/-- Movement test getting from first derivative estimates
to disc-wide variation. -/
theorem on_ice (lift : LiftsOn f (disc t x)) (h : ∀ z ∈ disc t x, Chill f z)
    {y} (k : High t (y-x)) : High t (f y - f x) := by
  let p (u : K) := x + u • (y-x)
  let g u := f (p u)
  have m : MapsTo p (Icc 0 1) (disc t x) := by
    intro u hu
    simpa [p,mem_disc] using (unit_price hu).smul_high k
  have n : LiftsOn g (Icc 0 1) :=
    lift.comp ((LiftsOn.const x).add (.smul .id (.const _))) m
  have step (u) (hu : u ∈ Ioo 0 1) :
      HasDifZ g u 1 (difZ g u 1) ∧ High t (difZ g u 1) := by
    obtain ⟨v,i,j⟩ := (h _ (m (Ioo_subset_Icc_self hu))).high k
    have a : HasDifZ g u 1 v :=
      i.congr_line (.of_forall fun s => by simp [g,p,add_smul,add_assoc])
    rw [a.difZ]
    exact ⟨a,j⟩
  refine Cart.high_iff.mpr fun i => ?_
  obtain ⟨u,hu,j⟩ := mean_valueZ (f':=fun u => coord (difZ g u 1) i)
    zero_lt_one (n.coord.apply i) (fun u hu => ((step u hu).1.linear coord.toLinearMap).apply i)
  have a : g 0 = f x := by simp [g,p]
  have b : g 1 = f y := by simp [g,p]
  rw [map_sub,Pi.sub_apply,←a,←b,j,sub_zero,mul_one]
  exact Cart.high_iff.mp (step u hu).2 _

end

namespace Court

theorem of_band {p b} (h : b ∈ band p) : Court p b :=
  ⟨h.1,h.2.trans (by norm_num)⟩

theorem of_sheet {p b} (hp : 0 < p) (h : b ∈ Course.sheet p) : Court p b :=
  ⟨⟨by linarith only [hp,h.1.1],by linarith only [hp,h.1.2]⟩,h.2.trans (by norm_num)⟩

theorem interior {r : Rig K} {σ} (k : Taut r σ) {b} (h : Court r.p b) :
    disc 0 b ⊆ field r.p := by
  intro y hy
  have a := mem_disc.mp hy
  have e : Low 0 (0.004*r.p) := by zprice [k.grain]
  have i : |y.1 1 - b.1 1| < |0.004*r.p| := (a.fst.apply 1).abs_lt e
  have j : |y.2 - b.2| < |0.008| := a.snd.abs_lt (by zprice [])
  rw [abs_of_pos (mul_pos (by norm_num) k.p_pos)] at i
  rw [abs_of_pos (show (0:K)<0.008 by norm_num)] at j
  exact ⟨⟨by linarith only [h.1.1,(abs_lt.mp i).1],by linarith only [h.1.2,(abs_lt.mp i).2]⟩,
    by linarith only [h.2,(abs_sub_abs_le_abs_sub _ _).trans_lt j]⟩

theorem back {f : Mold K} (r : f.r.OK) {b} (h : Court f.r.p b)
    {y} (k : y ∈ back f b) : Court f.r.p y := by
  have a : |f.r.start _| ≤ 1.162 := (r.start_abs (b.1 1)).trans (by norm_num)
  exact ⟨k.1.symm ▸ h.1, abs_le.mpr
    ⟨(le_min (abs_le.mp a).1 (abs_le.mp h.2).1).trans k.2.1,
      k.2.2.trans (max_le (abs_le.mp a).2 (abs_le.mp h.2).2)⟩⟩

end Court

open AxK (srad)

namespace LitAt
variable {f : Mold K} {b} (h : LitAt f b)
include h

theorem span : srad (f.place b) = 3 + f.r.s * (f.course b).2.2 := by
  rw [h.stamp.at_place]
  change _ = 3 + f.r.s * ((srad (f.arrive b).1 - 3)/f.r.s)
  rw [mul_div_cancel₀ _ h.lit.s_ne,add_sub_cancel]

theorem solid : ExactPrice 0 (srad (f.place b)) := by
  rw [h.stamp.at_place]
  have a := abs_le.mp h.stamp.frame.band
  have b : 2 ≤ srad (f.arrive b).1 := by linarith only [a.1]
  exact ⟨(Price.ofNat 4).of_le h.stamp.rad.le (by linarith only [a.2]),
    box_low (by zprice []) (by norm_num) b⟩

theorem angular : Price 0 (f.course b).2.1 := by
  let n := (f.course b).2.1
  intro i
  refine Price.one.of_abs_le (sq_le_sq.mp ?_)
  rw [one_pow,←h.stamp.unit,sq]
  exact Finset.single_le_sum (f:=fun j => n j * n j) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ i)

theorem range :
    Price 0 (Fin.tail (f.place b)) := by
  have i : Price 0 ((3 + f.r.s * (f.course b).2.2) • (f.course b).2.1) := by
    rw [←h.span]
    simpa using h.solid.price.smul h.angular
  unfold Mold.place Course.place cart
  cases f.r.south
  · exact i
  intro j; fin_cases j
  · exact i.apply 0
  · exact (i.apply 1).neg
  · exact (i.apply 2).neg
theorem vicinity (cheap : Price 0 f.r.s) {t} (ht : 0 ≤ t)
    {y : State K} (k : High t (y - f.course b)) :
    High t (flip f.r.south (cart f.r.s y) - f.place b) := by
  let s := Sweep.pad (f.course b) t ht
  have i := Sweep.id (f.course b) t ht
  have a := (Keeps.const 3).add (i.snd.snd.left cheap)
  have c := a.smul i.snd.fst (h.span ▸ h.solid.price) h.angular
  have g : Keeps s (fun x => flip f.r.south (cart f.r.s x)) := (i.fst.cons c).hemisphere _
  exact g.cost k

end LitAt

/-- The assumptions on motion through a palette. First derivatives
in parameters; high-cost variation in spectator. Use both physical
state and momentum (`answer`). -/
structure Cool (p : Palette) (σ w : ℝ) : Prop extends Lamp p σ w where
  lifts : Lifts p.nom
  chill (v) {b} : b ∈ field p.r.p → Chill (p.mix v).answer b
  shift {t v u b} : 0 ≤ t → High t (u-v) → b ∈ field p.r.p →
    High t ((p.mix u).answer b - (p.mix v).answer b)

namespace Cool
variable [ArcTheory] [ElemTheory] [Drizzle.Theory]
variable [ShootAPI] [TransferTheory] [FilterTheory] [IntegrationTheory]
variable {p : Palette} {σ w : ℝ} (c : Cool p σ w)
  {t} (ht : 0 ≤ t) {b} (h : Court p.r.p b)
  {v u : K} (dv : High t (u-v)) {z : Param K} (db : High t (z-b))
include c ht h dv db

theorem glide : High t ((p.mix u).answer z - (p.mix v).answer b) := by
  have i : disc t b ⊆ field p.r.p :=
    fun _ k => h.interior c.toTaut ((mem_disc.mp k).mono ht)
  have j : LiftsOn (p.mix u).answer (disc t b) :=
    (c.answers c.lifts).comp ((LiftsOn.const u).pair .id) (fun _ m => i m)
  exact (on_ice j (fun _ m => c.chill u (i m)) db).sub_trans
    (c.shift ht dv (h.inner c.p_pos))

theorem walk : High t ((p.mix u).place z - (p.mix v).place b) :=
  (c.burn v (h.inner c.p_pos)).vicinity c.cheap ht (c.glide ht h dv db).fst

theorem travel :
    High t ((p.mix u).guide.ride (p.r.encode z) - (p.mix v).guide.ride (p.r.encode b)) := by
  have i := c.burn v (h.inner c.p_pos)
  have j := c.burn u (h.interior c.toTaut (db.mono ht))
  refine high_prod_iff.mpr ⟨?_,?_⟩
  · change High t ((p.mix u).guide.Z _ - (p.mix v).guide.Z _)
    erw [j.stamp.match_place j.lit,i.stamp.match_place i.lit]
    exact c.walk ht h dv db
  · erw [Prod.snd_sub,j.response,i.response]
    exact (c.glide ht h dv db).snd

theorem stride :
    High t ((srad ((p.mix u).place z) - srad ((p.mix v).place b))/p.r.s) := by
  have i := c.burn v (h.inner c.p_pos)
  have j := c.burn u (h.interior c.toTaut (db.mono ht))
  rw [j.span,i.span,add_sub_add_left_eq_sub]
  change High t ((p.r.s * _ - p.r.s * _)/_)
  rw [←mul_sub,mul_div_cancel_left₀ _ c.s_pos.ne']
  exact (c.glide ht h dv db).fst.snd.snd

end Cool

/-! ## Normalization of drizzle boxes -/

open Heel (Step)

def calm (r : Rig K) (t : ℝ) : Profile := .pace ⟨r.s,t⟩

def dial (r : Rig K) (v : K) (b : Param K) : Step := (v,r.encode b)

namespace Taut
variable {r : Rig K} {σ : ℝ} (o : Taut r σ)

def diag (s : K) := Matrix.diagonal ![1,1,s⁻¹]

theorem diag_det (s : K) : (diag s).det = s⁻¹ := by
  simp [diag,Matrix.det_diagonal,Fin.prod_univ_three]

def ruler : Ruler :=
  (diag r.s).toLinearEquiv' <| IsUnit.invertible <| by
    rw [Matrix.isUnit_iff_isUnit_det,diag_det]
    exact (isUnit_iff_ne_zero.mpr o.s_pos.ne').inv

theorem det : o.ruler.toLinearMap.det = r.s⁻¹ :=
  (LinearMap.det_toLin' (diag r.s)).trans (diag_det _)

theorem normalize (l : Launch K) : o.ruler l = ![l 0,l 1,l 2/r.s] := by
  funext i
  change (diag r.s).mulVec l i = _
  rw [diag,Matrix.mulVec_diagonal]
  fin_cases i <;> simp [div_eq_mul_inv,mul_comm]

include o

theorem valid {t} (ht : 0 ≤ t) : (calm r t).Valid :=
  ⟨ht,o.cheap,o.s_pos.ne',Price.one⟩

abbrev run (t) := (calm r t).run o.ruler
abbrev box (t) := (calm r t).box o.ruler

theorem run_iff {t} {e a : Step} :
    o.run t e a ↔
      High t (a-e) ∧ High t (a.2.1 2/r.s - e.2.1 2/r.s) := by
  rw [run,calm,Profile.run_pace,o.normalize,high_prod_iff,high_prod_iff,←sub_div]
  constructor
  · rintro ⟨i,j,k⟩
    refine ⟨⟨i,high_pi_iff.mpr (fun u => ?_),k⟩, j.apply 2⟩
    fin_cases u
    · exact j.apply 0
    · exact j.apply 1
    have m : High t ((a.2.1-e.2.1) 2 / r.s) := j.apply 2
    have n := m.mul_price o.cheap
    rw [add_zero,div_mul_cancel₀ _ o.s_pos.ne'] at n
    exact n
  · rintro ⟨⟨i,j,k⟩,m⟩
    refine ⟨i,high_pi_iff.mpr fun u => ?_,k⟩
    fin_cases u
    · exact j.apply 0
    · exact j.apply 1
    · exact m

def shape {t : ℝ} (ht : 0 ≤ t) (e : Step) : Sweep Step where
  U := o.box t e
  x := e
  self := Profile.here
  t := t
  val := ht

theorem holds {t} (ht : 0 ≤ t) (e) : Keeps (o.shape ht e) (fun a => a) :=
  ⟨.id, fun j => (o.run_iff.mp j).1⟩

theorem roll {t} (ht : 0 ≤ t) (e) : Keeps (o.shape ht e) (fun a => a.2.1 2 / r.s) where
  hol := by
    simp only [div_eq_mul_inv]
    exact ((Hol.id.snd.fst).apply 2).mul (.const _)
  cost j := (o.run_iff.mp j).2

theorem branch {t} {e a} (k : o.run t e a) {u} (hu : u ∈ Icc (0:K) 1) :
    o.run t (e.1,e.2.1,e.2.2*u) (a.1,a.2.1,a.2.2*u) := by
  rcases Profile.run_pace.mp k with ⟨i,j,m⟩
  refine Profile.run_pace.mpr ⟨i,j,?_⟩
  change High t (a.2.2 * _ - _)
  rw [←sub_mul]
  simpa using m.mul_price (unit_price hu)

variable [ArcTheory] [ElemTheory] {t : ℝ}

theorem joint {X : Type} [Arcs X] {s : Sweep X} {z : X → Param K} {v : X → K}
    (i : Keeps s v) (j : Keeps s z) (p : Price 0 (z s.x).2) :
    Hol (fun y => dial r (v y) (z y)) s.U ∧
    MapsTo (fun y => dial r (v y) (z y)) s.U (o.box s.t (dial r (v s.x) (z s.x))) := by
  have a := i.pair (o.encode j p)
  refine ⟨a.hol,fun y k => o.run_iff.mpr ⟨a.cost k, ?_⟩⟩
  change High s.t ((r.s * r.form (z y).1)/r.s - (r.s * r.form (z s.x).1)/r.s)
  simp only [mul_div_cancel_left₀ _ o.s_pos.ne']
  exact (o.form j.fst).cost k

theorem neighbor (ht : 0 ≤ t) {b} (h : Court r.p b) {v a}
    (k : o.run t (dial r v b) a) :
    High t (a.1 - v) ∧ High t (r.parse a.2 - b) ∧ r.parse a.2 ∈ field r.p := by
  have i := o.holds ht (dial r v b)
  have j := (o.parse i.snd (o.affine (h.inner o.p_pos)) (o.roll ht _)).cost k
  change High t (r.parse a.2 - r.parse (r.encode b)) at j
  rw [o.parse_encode] at j
  exact ⟨i.fst.cost k,j,h.interior o (j.mono ht)⟩

end Taut

/-! ## Prefix arguments -/

def Palette.guides (p : Palette) := fun v => (p.mix v).guide
def Palette.edges (p : Palette) := fun v => (p.mix v).fringe
def Palette.courses (p : Palette) := fun v => (p.mix v).course

def leg (a : Step) (u : K) : Step := (a.1,a.2.1,a.2.2*u)

/-- Weather through prefixes. -/
def Weather (p : Palette) (t : ℝ) (v : K) (b : Param K) : Prop :=
  ∀ y ∈ back (p.mix v) b, Hol p.nom (disc t (v,(p.mix v).place y))

namespace Cool
variable {p : Palette} {σ w : ℝ} (c : Cool p σ w)
  {t : ℝ} (ht : 0 ≤ t) {v : K} {b} (h : Court p.r.p b)
include c ht h

local notation "e" => dial p.r v b

omit ht in
theorem scene :
    pose p.guides e = (p.mix v).place b :=
  let i := c.burn v (h.inner c.p_pos)
  i.stamp.match_place i.lit

omit ht in
theorem leg_in {u} (hu : u ∈ Icc (0:K) 1) :
    ∃ y ∈ back (p.mix v) b, Court p.r.p y ∧ leg e u = dial p.r v y := by
  obtain ⟨y,j,k⟩ := parse_back (f:=p.mix v) (b:=b) (partway _ hu)
  exact ⟨y,j,h.back c.toOK j,Prod.ext rfl k.symm⟩

variable [ArcTheory] [ElemTheory]

theorem latch {a} (k : c.run t e a) :
    (socket p.guides a).b = 1 ∧ (socket p.guides a).delta = 1 ∧
    ExactPrice 0 (socket p.guides a).E.det := by
  have j := c.burn a.1 (c.neighbor ht h k).2.2
  let z := p.r.parse a.2
  have m : a = dial p.r a.1 z := Prod.ext rfl (c.encode_parse _).symm
  rw [m]
  exact ⟨j.lit.pure.b, j.lit.pure.delta, j.frame⟩

theorem street {a} (k : c.run t e a) :
    pose p.guides a = (p.mix a.1).place (p.r.parse a.2) := by
  have j := c.burn a.1 (c.neighbor ht h k).2.2
  change (p.mix a.1).guide.Z _ = _
  exact (congrArg _ (c.encode_parse a.2).symm).trans (j.stamp.match_place j.lit)

variable [Drizzle.Theory]

theorem fuel {a} (k : c.run t e a) :
    Fresh t (p.g a.1) (Drizzle.start p.guides a) (duration a) := by
  have j := c.burn a.1 (c.neighbor ht h k).2.2
  rw [show a = dial p.r a.1 (p.r.parse a.2) from Prod.ext rfl (c.encode_parse _).symm]
  exact j.fresh ht

variable (sky : Weather p t v b)
include sky

theorem lines : BrightWire (c.shape ht e) (fun a => p.mix a.1) (fun a => a.2.1) :=
  let i := c.holds ht e
  let j := c.printed le_rfl v
  let H (x : Pt K) := Hol p.nom (disc t (v,x))
  c.wire i.fst i.snd.fst (c.roll ht e)
    (j.at_launch (h.inner c.p_pos) (P:=H) sky)

theorem silk : Silk p.edges (c.box t e) :=
  let i := c.lines ht h sky
  ⟨i.tile.hol,i.base.hol,i.tilt,i.focus,i.bias⟩

omit ht [ArcTheory] [ElemTheory] in
theorem wet_air {u} (hu : u ∈ Icc (0:K) 1) :
    (calm p.r t).Mist p.g (v,pose p.guides (leg e u)) := by
  obtain ⟨y,i,j,k⟩ := c.leg_in h (v:=v) hu
  rw [k,c.scene j]
  exact .of_hol (sky y i)

variable [ShootAPI] [TransferTheory] [FilterTheory] [IntegrationTheory]

omit sky

theorem swing {a} (k : c.run t e a) :
    High t ((p.guides a.1).ride a.2 - (p.guides v).ride (p.r.encode b)) := by
  have i := c.neighbor ht h k
  rw [←c.encode_parse a.2]
  exact c.travel ht h i.1 i.2.1

theorem rim : (calm p.r t).Rim c.ruler (pose p.guides) e where
  rad := by
    rw [c.scene h]
    exact (c.burn v (h.inner c.p_pos)).solid
  stride k := by
    rw [c.scene h,c.street ht h k]
    have i := c.neighbor ht h k
    exact c.stride ht h i.1 i.2.1

include sky

theorem flight : (calm p.r t).Flies c.ruler p.guides e where
  valid := c.valid ht
  fresh := c.fuel ht h
  mist _ hu := c.wet_air h sky hu
  swing {a θ φ} k u hu := by
    have j : c.run t (leg e u) (leg a u) := c.branch (k.run (c.valid ht)) hu
    have zero (x : Phase K) : blow θ φ x = x := by
      rw [k.whiff.1,k.whiff.2]
      ext i <;> fin_cases i <;> simp [blow,Drizzle.shift,AxK.rot,AxK.shiftT]
    rw [zero]
    let F (z : Step) := (p.guides z.1).ride z.2
    change High t (F (leg a u) - F (leg e u))
    obtain ⟨y,_,i,m⟩ := c.leg_in h (v:=v) hu
    rw [m] at j ⊢
    exact c.swing ht i j
  q := (c.lines ht h sky).q.hol
  lead := (c.lines ht h sky).lead
  j := (c.lines ht h sky).j
  pos_b _ k := (c.latch ht h k).1.symm ▸ one_pos
  pos_delta _ k := (c.latch ht h k).2.1.symm ▸ one_pos
  det := ⟨0,fun _ k => (c.latch ht h k).2.2⟩
  b := ⟨0,fun _ k => by beta_reduce; rw [(c.latch ht h k).1]; exact ExactPrice.one⟩
  delta := ⟨0,fun _ k => by beta_reduce; rw [(c.latch ht h k).2.1]; exact ExactPrice.one⟩

theorem ice_pose :
    Keeps (c.shape ht e) (pose p.guides) :=
  ⟨(c.flight ht h sky).hol_pose,fun k => (c.swing ht h k).fst⟩

end Cool

theorem Mold.showplace [ArcTheory] [ElemTheory] {X : Type} [Arcs X]
    {S : Set X} {q : X → Pt K} (h : Hol q S)
    (r : ∀ x ∈ S, ExactPrice 0 (srad (q x))) (f : Mold K) :
    Hol (fun x => f.observe (q x)) S := by
  have i : Hol (fun x => ksp (q x)) S := hol_pi_iff.mpr fun j => h.apply j.succ
  have m (x) (k : x ∈ S) : ExactPrice 0 (ksp (q x) ⬝ᵥ ksp (q x)) := by
    have j : srad (q x) ^ 2 = _ := K.sq_sqrt (self_nonneg (ksp (q x)))
    rw [←j]; zprice [r x k]
  have radius : Hol (fun x => srad (q x)) S :=
    fun _ a b => (i.dotZ i a b).sqrt (m _ (b zero_mem_delta)).low
      fun _ k => (m _ (b k)).price.sub (m _ (b zero_mem_delta)).price
  have n : Hol (fun x => AxK.sdir (q x)) S := (radius.inv r).smul i
  refine ((Hol.const _).mul (h.apply 0)).pair (Hol.pair ?_ ?_)
  · change Hol (fun x => tail f.r.south _) S
    cases f.r.south; exact n
    apply hol_pi_iff.mpr
    intro j; fin_cases j
    · exact n.apply 0
    · exact (n.apply 1).neg
    · exact (n.apply 2).neg
  · unfold Round.R
    simp only [div_eq_mul_inv]
    exact (radius.sub (.const _)).mul (.const _)

namespace Cool
variable [ArcTheory] [ElemTheory] [Drizzle.Theory]
variable [ShootAPI] [TransferTheory] [FilterTheory] [IntegrationTheory]
variable {p : Palette} {σ w : ℝ} (c : Cool p σ w)
include c

section

variable {t} (ht : 0 ≤ t) {v : K} {b} (h : Court p.r.p b)
  (sky : Weather p t v b)
include ht h sky

theorem wet :
    Keeps (Sweep.pad (v,b) t ht) (Function.uncurry p.courses) := by
  let s := Sweep.pad (v,b) t ht
  let G (y : K × Param K) := pose p.guides (dial p.r y.1 y.2)
  have i := Sweep.id (v,b) t ht
  have j := c.joint i.fst i.snd (time_cost (h.inner c.p_pos))
  have q : Hol G s.U := (c.ice_pose ht h sky).hol.comp j.1 j.2
  have m {y} (k : y ∈ s.U) : LitAt (p.mix y.1) y.2 :=
    c.burn _ (h.interior c.toTaut ((i.snd.cost k).mono ht))
  have span (y) (k : y ∈ s.U) : ExactPrice 0 (srad (G y)) := by
    have e : G y = (p.mix y.1).place y.2 := (m k).stamp.match_place (m k).lit
    rw [e]; exact (m k).solid
  refine ⟨((p.mix v).showplace q span).congr ?_,
    fun k => (c.glide ht h (i.fst.cost k) (i.snd.cost k)).fst⟩
  intro y k
  have a := h.interior c.toTaut ((i.snd.cost k).mono ht)
  exact ((c.printed le_rfl y.1).portrait a).symm

end

omit [ArcTheory] [ElemTheory] [Drizzle.Theory] [ShootAPI]
  [TransferTheory] [FilterTheory] [IntegrationTheory] in
theorem normal (v b) : Weather p w v b :=
  fun _ _ => c.air _

theorem clip {u} (pay : w + σ ≤ u) (x : Step) :
    Hol (fun y : Step => (p.mix y.1).panelPlace y.2) (disc u x) := by
  let d := c.le pay
  have i := Sweep.id x u (c.price.trans d)
  have j := c.panel (f:=p.mix x.1) (i.snd.mono d c.price)
    ((i.snd.fst.app 2).scaleLoss c.spin.low pay c.price)
  have h := Mold.panel_court (f:=p.mix x.1) c.p_pos x.2
  have a := c.joint (i.fst.mono d c.price) j (time_cost (h.inner c.p_pos))
  have m := (c.ice_pose c.price h (c.normal x.1 _)).hol.comp a.1 a.2
  exact m

end Cool

/-! ## Jacobian and prices -/

namespace Taut
variable {r : Rig K} {σ t u : ℝ} (o : Taut r σ) (pay : t + σ ≤ u)
include o pay

theorem enough : (calm r t).Enough o.ruler u := by
  have l : t ≤ u := (le_add_of_nonneg_right o.cost).trans pay
  refine ⟨l, ?_⟩
  intro x h
  rw [o.normalize]
  refine high_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact (h.apply 0).mono l
  · exact (h.apply 1).mono l
  · change High t (_/r.s); rw [div_eq_mul_inv]
    exact ((h.apply 2).mul_price o.spin.low.inv).mono (by linarith only [pay])

theorem opens (a : Step) : disc u a ⊆ o.box t a := by
  intro y k
  have e := o.enough pay
  have j := mem_disc.mp k
  exact Profile.run_pace.mpr ⟨j.fst.mono e.le,e.lab j.snd.fst,j.snd.snd.mono e.le⟩

theorem covers (a : Step) : apron u (o.box t a) ⊆ o.box t a := by
  rintro _ ⟨e,j,l,k,rfl⟩
  have i : (e.1,e.2.1+l,e.2.2) ∈ disc u e := by
    simpa [mem_disc,high_prod_iff] using k
  exact Profile.run.trans j (o.opens pay e i)

omit pay in
/-- The resolved determinant is simply the guide determinant. -/
theorem cortex (d : K → Guide K) (e : Step) :
    (calm r t).cortex o.ruler (pose d) e = ((d e.1).jac e.2).det := by
  unfold Profile.cortex
  rw [o.det,show (calm r t).σ = r.s from rfl]
  rw [mul_inv_cancel₀ o.s_pos.ne',div_one]; rfl

end Taut

def Solid (p : Palette) : Prop := ∀ v, (p.mix v).course.Sound p.r.p p.r.s

theorem Lamp.jac [ArcTheory] [ElemTheory] [Drizzle.Theory] [ShootAPI]
    {p : Palette} {σ w} (l : Lamp p σ w) (s : Solid p)
    {b} (h : b ∈ Course.sheet p.r.p) (v) :
    ExactPrice 0 ((p.guides v).jac (p.r.encode b)).det := by
  obtain ⟨i,j⟩ := (l.printed le_rfl v).jac_box (s v) h
  have k : ExactPrice 0 (p.r.p ^ 5) := by zprice [l.grain]
  exact ⟨Price.of_abs_le (b:=(p.r.p ^ 5)⁻¹) (by zprice [k]) (j.trans (le_abs_self _)),
    k.low.of_abs_le (by rw [abs_of_pos (pow_pos l.p_pos _)]; exact i)⟩

private theorem chill_pad [ArcTheory] {A B : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {f : A → B} {s : Sweep A} (k : Keeps s f) {σ : ℝ}
    (m : disc (s.t + σ) s.x ⊆ s.U) {d} (hd : Price 0 d) :
    Price (-σ) (difZ f s.x d) := by
  have i := k.hol.mono m
  have a := ((i.at_disc mem_disc_self).hasDifZ d).sub (.const (f s.x))
  have b := (i.sub (.const (f s.x))).price_difZ_disc
    (fun _ j => (k.cost (m j)).price) mem_disc_self hd
  rw [a.difZ,sub_zero] at b
  simpa using b

namespace Cool
variable [ArcTheory] [ElemTheory] [Drizzle.Theory]
variable [ShootAPI] [TransferTheory] [FilterTheory] [IntegrationTheory]
variable {p : Palette} {σ w : ℝ} (c : Cool p σ w) (s : Solid p)
include c s

theorem trust {t} (ht : 0 ≤ t) {v b} (h : b ∈ Course.sheet p.r.p)
    (sky : Weather p t v b) :
    (calm p.r t).Trust c.ruler (pose p.guides) (dial p.r v b) := by
  have i := Court.of_sheet c.p_pos h
  exact {
    toDrift := (c.flight ht i sky).drift (c.rim ht i)
    det := by rw [c.cortex]; exact (c.jac s h v).low
    off := False.elim
  }

theorem sharp [LensTheory] {g : Stave.Gear} (pay : σ ≤ g.η / 100) (r : Wick K) :
    Half.SharpThrough g (p.half r) := by
  intro v a ha
  let b := p.r.parse a
  have cinch := (c.framed le_rfl (s v)).cinch r
  have h : b ∈ Course.sheet p.r.p :=
    cinch.sheet (by rw [cinch.ink_light ha]; exact one_pos)
  rw [←c.encode_parse a]
  refine ⟨fun {d} hd => ?_, (c.jac s h v).low.mono (c.cost.trans pay)⟩
  have i := c.ice_pose c.price (Court.of_sheet c.p_pos h) (c.normal v b)
  have j : Price (-σ) (difZ (pose p.guides) (dial p.r v b) d) :=
    chill_pad i (c.opens le_rfl _) hd
  exact j.mono (by linarith only [pay])

end Cool

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Launcher
