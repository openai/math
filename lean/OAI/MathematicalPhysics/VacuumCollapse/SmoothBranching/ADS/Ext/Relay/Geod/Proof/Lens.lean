module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens.Coordinates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Proof.Screen

/-!
# Lens identities

Implements `Geod.LensTheory`.

* At a token, the leaf Jacobian columns are leaf ray variations.
  Thus the leaf duality test by the patch law; also rank-one
  registration via the shared central chart (`Germ.facts`).
  Mirror under matching input germs follows from matching of
  patch shots.
* Rendering, width estimates and sharper arcs are applications
  of the guide/fringe APIs. No tile image bound is needed.
* At a marked point we can test the lens screen on the shaft
  directions (their launch phase variation on the leaf vanishes).
  This gives the Gram matrix G. This calculation also works
  when tv vanishes. It gives the slope rate via exact shear
  formulas on the affine ray; and the margin tests.
* Finally compute separation invariants at nonconjugate points.
  A vector orthogonal to the ray has squared norm read off from
  its test pairings against a screen basis. Apply to the raised
  tile conormal, testing against central columns. For the heading
  mismatch test instead against leaf columns.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Proof

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped RealArith

open Ultra Set Filter ZoomCalc DSL
open ZoomCalc.Cart (size)
open scoped Matrix

attribute [local irreducible] HasDifZ HolAt High Low

variable [Zoom]

open Lens (Shot)
open Stave

-- Carry theory parameters throughout blocks of internal lemmas.

set_option linter.unusedSectionVars false
variable [ArcTheory] [Theory] [ElemTheory] [GenericTheory]

variable {h : ℝ} {o : Shot K} {d : Guide K} {f : Fringe K} {a : Coord K}

/-! ## Germ computation -/

theorem unit_cast (i : Fin 3) :
    Wing.unit i.castSucc = ((Pi.single i 1,0) : Coord K) := by
  apply Prod.ext
  · funext j
    simp [Wing.unit,Pi.single_apply]
  · simp [Wing.unit]
    exact i.castSucc_ne_last.symm

theorem dot_unit (k : Launch K) (i) : k ⬝ᵥ (Wing.unit i).1 = pack k 0 i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [pack_last, show Fin.last 3 = 3 from rfl,Lens.unit_last]
    exact dotProduct_zero _
  · rw [pack_cast, unit_cast, dotProduct_single,mul_one]

theorem opt_i (p : Overlay o d f) (μ) (a : Coord K) (i) :
    o.opt μ a i = f.du μ a.1 (Wing.unit i).1 := by
  rw [Shot.opt,Shot.leaf,p.tile,p.u,Fringe.du]
  exact difZ_congr_line (Eventually.of_forall fun _ => rfl)

theorem center_hit (p : Overlay o d f) : o.hit 0 = d.Z := by
  rw [p.hit]; exact funext (f.hit_zero d)

variable {w : Scale}

theorem shift (a : Coord K) {μ : K} {b : ℝ} (s : High b μ) :
    (μ,a) ∈ disc b ((0:K),a) :=
  d12 (show High b (μ-0) from (sub_zero μ).symm ▸ s) mem_disc_self

theorem holTrip (r : d.Ready h w a) (s : f.Ready h d a.1) {μ}
    (e : (μ,a) ∈ disc (fee h) ((0:K),a)) :
    HolAt (Function.uncurry (f.trip d)) (μ,a) :=
  Leaf.trip_hol
    ((keysStep s r).hol.at_disc
      (disc_anti (by unfold fee; rarith [r.wide.nonneg]) (d12 (d1 e) mem_disc_self)))
    (Leaf.laws s r e).launch.hol

namespace Germ
variable (p : Token h o d f a)
include p

theorem holTile : HolAt o.tile a.1 :=
  p.tile.symm ▸ (smooth p.fringe).tile.at_disc mem_disc_self

theorem holHit : HolAt (Function.uncurry o.hit) (0,a) := by
  obtain ⟨_,r⟩ := p.guide
  rw [p.hit]; exact (holTrip r p.fringe mem_disc_self).fst

theorem core : o.core a = d.jac a := by
  ext i j; rw [Shot.core,Matrix.of_apply,difZ_congr p.pos,Guide.jac]
  cases j using Fin.lastCases with
  | last => rw [basis_last,show Fin.last 3 = 3 from rfl,Lens.unit_last]; rfl
  | cast => rw [unit_cast,basis_cast]

theorem facts : Facts o d f a := by
  have z := center_hit p.toOverlay
  have g : o.hit 0 =ᶠ[nhdsZ a] o.chart.pos := z.symm ▸ p.pos.symm
  have c : o.correction a = f.correction d a := by
    rw [Shot.correction,core p,p.hit]; rfl
  have b : o.head 0 = d.heading := funext fun _ => by rw [Shot.head,z]; rfl
  refine ⟨core p,?_,(of_eventually_nhdsZ g : _),fun n => ?_,congrFun b a,c,?_⟩
  · funext i; rw [opt_i p.toOverlay,Leaf.du0 p.fringe,dot_unit]
  · rw [Shot.ratio_eq (holHit p) (holTile p) g (by rwa [core p]),c,p.tile]
    rfl
  · rw [Shot.mismatch,b,c]
    simp only [Shot.head,p.hit]; rfl

theorem dual {μ} (s : High (fee h) μ) : o.Dual μ a := by
  obtain ⟨_,r⟩ := p.guide
  have e := shift a s
  have l := Leaf.laws p.fringe r e
  have t : HolAt (f.trip d μ) a :=
    (holTrip r p.fringe e).comp (f := fun v => (μ,v)) ((HolAt.const _).pair HolAt.id)
  let v := f.trip d μ a
  have head : o.head μ a = vel d.g v := by
    rw [Shot.head,p.hit]
    exact (t.difZ_fst _).trans (congrArg Prod.fst l.time)
  have reg : Regular d.g v := regularEnd l.launch.safe
  intro i
  rw [Matrix.mul_assoc,opt_i p.toOverlay,p.g,p.hit]
  change bil (d.g v.1) (fun j => o.jac μ a j 3) (fun j => o.jac μ a j i) = _
  have sym : (d.g v.1).IsSymm := l.launch.symm _ mem_disc_self
  rw [funext (o.jac_last μ a),head,bil_comm sym,reg.bil_v]
  simp only [Shot.jac,Matrix.of_apply,p.hit,Shot.leaf,p.tile]
  exact congrArg Neg.neg (l.leaf _)

end Germ

theorem fee2 {b : ℝ} (n : 0 ≤ h) (e : 10^12*h ≤ b) :
    fee h ≤ b ∧ 2 * fee h ≤ b := by
  unfold fee
  constructor <;> rarith [n,e]

namespace Germ

theorem patch (p : Token h o d f a) {b} (e : 10^12*h ≤ b) : Shot.Patch b o a := by
  obtain ⟨_,r⟩ := p.guide
  have m := (fee2 r.wide.nonneg e).1
  refine ⟨?_,fun {μ} s => ?_,fun {μ} s => ?_⟩
  · filter_upwards [eventually_high_nhdsZ (x := (0:K)) (fee h)] with μ s
    rw [sub_zero] at s; exact dual p s
  · rw [p.g,p.hit]
    exact ((patchFair p.fringe r).bound _ (shift a (s.mono m))).snd.snd.mono (neg_le_neg m)
  · rw [p.g,p.hit]
    exact (Leaf.laws p.fringe r (shift a (s.mono m))).launch.symm _ mem_disc_self

theorem plain (p : Overlay o d f) (t : f.tile = 0) (x : f.tilt = 0)
    (e : f.focus = 0) (b : f.bias = 0) (h) : Shot.Plain h o := by
  have z (l) : grad3 0 l = 0 := funext fun _ => difZ_const ..
  refine ⟨p.tile.trans t,fun _ => ?_,fun _ _ => ?_⟩
  · rw [p.u]
    ext
    simp [Fringe.u,x,e,Fringe.m,b]
  · rw [p.hit]
    simp [Fringe.hit, Fringe.trip, Fringe.key, Fringe.keyWith,x,e,z,Fringe.m,b]

theorem base (p : Overlay o d f) (l) : o.u 0 l = f.base l := by
  simp [p.u,Fringe.u,Fringe.m,Fringe.nu]

variable {o' : Shot K} {d' : Guide K} {f' : Fringe K} {m : Motion}

theorem mirror (p : Token h o d f a)
    {e : Launch K} (p' : Token h o' d' f' (a.1+e,a.2))
    (M : m.Match h d d' a e) (N : f.Match f' a.1 e) :
    Mirrors m o o' a (a.1+e,a.2) := by
  obtain ⟨w,r⟩ := p.guide
  obtain ⟨w',r'⟩ := p'.guide
  have mirror {s} (hs : s ∈ uIcc 0 a.2) :
      Shot.Mirrors m.A m.c o o' (a.1,s) (a.1+e,s) := by
    rw [segment_image] at hs
    obtain ⟨t,ht,rfl⟩ := hs
    let b := (a.1,a.2*t)
    let b' := (a.1+e,a.2*t)
    have tM : m.Match h d d' b e := by
      refine ⟨M.det,M.price,M.launch,fun v hv => ?_⟩
      simp only [b,mul_assoc a.2]
      exact M.metric _ ⟨mul_nonneg ht.1 hv.1,(mul_le_of_le_one_left hv.1 ht.2).trans hv.2⟩
    have rt : d.Ready h w b := r.subtime ht
    have eb : b + (e,0) = b' := Prod.ext rfl (add_zero _)
    have rt' : d'.Ready h w' (b+(e,0)) := by rw [eb]; exact r'.subtime ht
    obtain ⟨c,k⟩ := M.metric t ht
    have ha : HolAt (Function.uncurry o.hit) (0,b) := by
      rw [p.hit]; exact (holTrip rt p.fringe mem_disc_self).fst
    have hh : HolAt (fun z : K × Coord K => o.hit z.1 (b+z.2)) 0 := by
      apply HolAt.comp (f := fun z : K × Coord K => (z.1,b+z.2))
        (g := Function.uncurry o.hit)
      · simpa using ha
      · exact HolAt.id.fst.pair ((HolAt.const _).add HolAt.id.snd)
    filter_upwards [hh.contAtZ.tendsto (disc_mem_nhdsZ c),eventually_high_nhdsZ (fee h)]
      with z hz s
    change o.hit _ _ ∈ disc c (o.hit 0 (b+0)) at hz
    rw [add_zero,center_hit p.toOverlay] at hz
    rw [sub_zero] at s
    have g : o'.hit z.1 (b'+z.2) = m.pos (o.hit z.1 (b+z.2)) := by
      rw [p'.hit,p.hit,← eb,add_right_comm]
      exact congrArg Prod.fst (tM.patch N rt rt' p.fringe p'.fringe
        s.fst _ (add_mem_disc s.snd)).1
    exact ⟨g,by rw [p.g,p'.g,g]; exact (k _ hz).symm⟩
  refine ⟨?_,?_,fun s => mirror s,fun A c => ?_⟩
  · rw [p.tile,p'.tile]
    obtain ⟨c,k⟩ := N
    filter_upwards [eventually_high_nhdsZ c] with x s
    rw [sub_zero] at s; rw [add_right_comm a.1 e]
    exact congrArg Prod.fst (k _ (add_mem_disc s))
  · filter_upwards [eventually_high_nhdsZ (fee h)] with x s
    rw [sub_zero] at s
    rw [base p.toOverlay,base p'.toOverlay,p.u,p'.u,add_right_comm a.1 e]
    have ee : a + (e,0) = (a.1+e,a.2) := Prod.ext rfl (add_zero _)
    exact (M.patch N r (w' := w') (by rw [ee]; exact r') p.fringe p'.fringe
      s.fst _ (d12 (add_mem_disc s.snd) (mem_disc_self (x := a.2)))).2.symm
  · filter_upwards [mirror right_mem_uIcc] with x hx
    simpa only [A,c,Matrix.one_mulVec,add_zero] using hx.1.symm

theorem mirrors (p : Token h o d f a) {b} (p' : Token h o' d' f' b) (e : a.2 = b.2)
    (M : m.Match h d d' a (b.1-a.1)) (N : f.Match f' a.1 (b.1-a.1)) :
    Mirrors m o o' a b := by
  have z : (a.1 + (b.1-a.1),a.2) = b := Prod.ext (add_sub_cancel ..) e
  rw [← z]
  exact mirror p (by rw [z]; exact p') M N

end Germ

/-! ## Rendering -/

section
variable {τ : Hy ℝ} {o' : Hy (Shot ℝ)} {d' : Hy (Guide ℝ)} {f' : Hy (Fringe ℝ)}

theorem rendersLocal (m : f.Renders f') (l) : f.Models h f' l :=
  ⟨fun _ _ => m.tile trivial,fun _ _ => m.base trivial,
    fun _ _ => m.tilt trivial,fun _ _ => m.focus trivial,fun _ _ => m.bias trivial⟩

theorem renderU (m : f.Renders f') {μ : K} {μ' : Hy ℝ} {l : Launch K}
    {l' : Hy (Launch ℝ)} (r : Reads μ μ') (s : Reads l l') :
    Reads (f.u μ l) (f'.u μ' l') := by
  have k := s.add (r.smul (m.bias trivial s))
  have e := r.add ((m.tile trivial k).sub (m.tile trivial s))
  exact ((m.base trivial k).add (e.mul (m.tilt trivial k))).add
    (((e.pow 2).div (.ofNat 2) two_ne_zero).mul (m.focus trivial k))

theorem renderHit {b} (p : Token h o d f a)
    (g : d.Models h d' a) (m : f.Renders f') (q : Fine h τ) (b' : fee h ≤ b)
    {μ} (s : High b μ) {μ' : Hy ℝ} {a' : Hy (Coord ℝ)}
    (r : Reads μ μ') (t : Reads a a') :
    Reads (o.hit μ a) (Raw.hit τ f' d' μ' a') := by
  obtain ⟨_,R⟩ := p.guide
  rw [p.hit]
  exact (p.fringe.reads R (rendersLocal m _) g q (shift a (s.mono b')) r t).fst

theorem models (p : Overlay o d f) (e : Ev (Raw.Overlay τ o' d' f')) (q : Fine h τ)
    (t : ∀ a, o.Filled a → Token h o d f a)
    (g : ∀ a, o.Filled a → d.Models h d' a)
    (m : f.Renders f') {b} (n : 0 ≤ h) (b' : 10^12*h ≤ b) : Rendered b o o' := by
  constructor
  · rw [p.tile]
    intro a ha x r
    exact (m.tile ha r).congr (e.mono fun k => congrFun k.tile.symm x)
  · rw [p.u]
    intro a _ x r
    exact (renderU m r.fst r.snd).congr (e.mono fun k =>
      congrFun (congrFun k.u.symm x.1) x.2)
  · intro a ha x r
    exact (renderHit (t _ ha.2) (g _ ha.2) m q (fee2 n b').1 ha.1 r.fst r.snd).congr
      (e.mono fun k => congrFun (congrFun k.hit.symm x.1) x.2)

end

/-! ## Joint widths -/

namespace Width

theorem rel {A Y : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
    {c : Y} {x} {f : A → Y} {b : ℝ}
    (hf : FairZ h x (fun x => f x - c)) (hb : 2*h ≤ b)
    {y} (hy : y ∈ disc b x) {v} (hv : Price 0 v) :
    Price (-b) (difZ f y v) := by
  have g := (((hf.mono (show h ≤ b by rarith [hb,hf.nonneg])).hol.at_disc hy).hasDifZ v).add
    (HasDifZ.const c)
  simp only [sub_add_cancel,add_zero] at g
  rw [g.difZ]
  exact ((hf.dif hv).mono hb).bound _ hy

theorem swap {A B C : Type} [Sub A] [Prices A] [Arcs A] [Sub B] [Prices B] [Arcs B]
    [Sub C] [Prices C] [Arcs C] (x : A × B × C) :
    Step 0 x (fun y => (y.2.1,y.1,y.2.2)) :=
  Step.id.snd.fst.pair (Step.id.fst.pair Step.id.snd.snd)

variable {ρ : Type} [Finite ρ] {O : (ρ → K) → Shot K}
  {D : (ρ → K) → Guide K} {F : (ρ → K) → Fringe K}
  (p : Program h O D F)
include p

theorem fringe :
    ∃ F' : Hy ((ρ → ℝ) → Fringe ℝ),
      ∀ {v} {v' : Hy (ρ → ℝ)}, Reads v v' → (F v).Renders (F' v') := by
  obtain ⟨t,kt⟩ := p.tile.lifts
  obtain ⟨u,ku⟩ := p.base.lifts
  obtain ⟨x,kx⟩ := p.tilt.lifts
  obtain ⟨y,ky⟩ := p.focus.lifts
  obtain ⟨b,kb⟩ := p.bias.lifts
  exact ⟨(fun v => ⟨fun l => t (v,l), fun l => u (v,l), fun l => x (v,l),
        fun l => y (v,l), fun l => b (v,l)⟩),
    fun r => ⟨fun _ _ _ s => kt trivial (r.pair s),fun _ _ _ s => ku trivial (r.pair s),
      fun _ _ _ s => kx trivial (r.pair s),fun _ _ _ s => ky trivial (r.pair s),
      fun _ _ _ s => kb trivial (r.pair s)⟩⟩

theorem guide :
    ∃ D' : Hy ((ρ → ℝ) → Guide ℝ),
      ∀ {v} {v' : Hy (ρ → ℝ)}, Reads v v' → ∀ {c}, (O v).Filled c →
        (D v).Models h (D' v') c := by
  obtain ⟨g,G⟩ := p.lifts_g
  obtain ⟨l,L⟩ := p.launch_lifts
  refine ⟨(fun v => ⟨fun z => g (v,z),fun z => (l (v,z)).1,
    fun z => (l (v,z)).2.1,fun z => (l (v,z)).2.2⟩), ?_⟩
  intro v v' r c k
  refine ⟨fun _ u _ s => (L (a := (v,_)) ⟨c,k,u⟩ (r.pair s)).fst,
    fun _ u _ s => (L (a := (v,_)) ⟨c,k,u⟩ (r.pair s)).snd.fst,
    fun _ u _ s => (L (a := (v,_)) ⟨c,k,u⟩ (r.pair s)).snd.snd,
    fun _ _ _ _ _ s => G trivial (r.pair s)⟩

theorem holU (v l) {b : ℝ} (hb : 2*h ≤ b) :
    Hol (fun x : K × (ρ → K) × Launch K => (F x.2.1).u x.1 x.2.2)
      (disc b (0,v,l)) := by
  let s := disc b ((0:K),v,l)
  let t := disc h (v,l)
  let m (x : K × (ρ → K) × Launch K) := (x.2.1,(F x.2.1).m x.1 x.2.2)
  have a : MapsTo Prod.snd s t := fun _ hx =>
    disc_anti (by rarith [hb,p.nonneg]) (d2 hx)
  have g := (p.bias.hol _).comp Hol.id.snd a
  have hm : Hol m s := Hol.id.snd.fst.pair (Hol.id.snd.snd.add (Hol.id.fst.smul g))
  have j : MapsTo m s t := by
    intro x hx
    have r : High b x.1 := by simpa using mem_disc.mp (d1 hx)
    refine d12 (d1 (a hx)) (disc_subset (d2 (a hx)) (add_mem_disc ?_))
    exact (r.smul_price (p.bias_price _ _)).mono (show h ≤ _ by rarith [hb])
  have k := Hol.id.fst.add
    (((p.tile.hol _).comp hm j).sub ((p.tile.hol _).comp Hol.id.snd a))
  simp only [Fringe.u,div_eq_mul_inv]
  exact (((p.base.hol _).comp hm j).add (k.mul ((p.tilt.hol _).comp hm j))).add
    (((k.pow 2).mul (.const _)).mul ((p.focus.hol _).comp hm j))

theorem width {b} (hb : 10^12 * h ≤ b) : Widths b O := by
  obtain ⟨e,j⟩ := fee2 p.nonneg hb
  have n : h ≤ b := (hFee p.nonneg).trans e
  have b2 : 2*h ≤ b := by rarith [hFee p.nonneg,j]
  have tile v := (p.overlay v).tile
  have met v := (p.overlay v).g
  have hit v := (p.overlay v).hit
  have u v := (p.overlay v).u
  have k {v c} (r : (O v).Filled c) :
      FairZ (fee h) ((0:K),v,c)
        (fun x => (F x.2.1).report (D x.2.1) ((F v).base c.1) ((D v).Z c) (x.1,x.2.2)) := by
    have l := p.token r
    obtain ⟨_,g⟩ := l.guide
    exact (swap ((0:K),v,c)).use (l.fringe.joint g (p.fringe r) (p.guide r))
  obtain ⟨F',fr⟩ := fringe p
  constructor
  · simp only [tile]
    exact ⟨p.tile.lifts, fun x => (p.tile.hol x).mono (disc_anti n)⟩
  · simp only [met]; exact p.lifts_g
  · obtain ⟨D',gd⟩ := guide p
    obtain ⟨τ,q⟩ := exists_reads (mon (h+1))
    have fine : Fine h τ := ⟨_,_,q,.mon _,by rarith [p.nonneg],by rarith⟩
    refine ⟨fun x => Raw.hit τ (F' x.2.1) (D' x.2.1) x.1 x.2.2, ?_⟩
    intro x hx _ r
    exact renderHit (p.token hx.2) (gd r.snd.fst hx.2) (fr r.snd.fst) fine e
      hx.1 r.fst r.snd.snd
  · simp only [u]
    exact ⟨fun x => (F' x.2.1).u x.1 x.2.2,
      fun _ _ _ r => renderU (fr r.snd.fst) r.fst r.snd.snd⟩
  · simp only [met,hit]
    intro v c r
    exact ((k r).mono e).hol.snd.snd
  · simp only [hit]
    intro v c r
    exact ((Step.ofRel ((D v).Z c) (k r).snd.fst.fst).mono j).hol
  · simp only [u]
    exact fun v l => holU p v l b2
  · simp only [tile]
    intro v c r i hi
    exact rel (p.fringe r).launch.fst b2 mem_disc_self hi
  · simp only [hit]
    intro v c r μ d m hd
    exact rel (k r).snd.fst.fst j (d12 (mem_disc.mpr (by simpa using m)) mem_disc_self) hd
  · simp only [u]
    intro v c r μ d m hd
    exact rel ((swap ((0:K),v,c.1)).use ((p.fringe r).u_joint)) j
      (d12 (mem_disc.mpr (by simpa using m)) mem_disc_self) hd

end Width

/-! ## Sharper arcs -/

section
variable {W : K → Scale} {O : K → Shot K} {D : K → Guide K} {F : K → Fringe K}
  {A : K → Coord K} (g : Guide.Along h W D A)
include g

theorem along_piece (j) (hj : j ∈ Icc (0:K) 1) :
    Guide.Along h W D (fun t => ((A t).1,(A t).2 * j)) := by
  have m {k} (hk : k ∈ Icc (0:K) 1) : j*k ∈ Icc (0:K) 1 :=
    ⟨mul_nonneg hj.1 hk.1,(mul_le_of_le_one_left hk.1 hj.2).trans hk.2⟩
  refine ⟨fun t ht => (g.ready t ht).subtime hj,g.scales,g.time.mul (.const _),g.launch,
    fun k hk => ?_,fun k hk => ?_,g.steady_frame,g.steady_b,g.steady_delta⟩
  · simp only [mul_assoc]; exact g.center _ (m hk)
  · simp only [mul_assoc]; exact g.metric _ (m hk)

theorem protocol (f : Fringe.Along h F D A)
    (p : ∀ t ∈ delta, Overlay (O t) (D t) (F t))
    {r : Gear} (e : fee h ≤ r.pitch/3) : Protocol r O A := by
  have fp (j) : Fringe.Along h F D (fun t => ((A t).1,(A t).2 * j)) :=
    ⟨f.ready,f.launch⟩
  constructor
  · refine ⟨fun _ => mul_zero _,fun _ => mul_one _,fun _ x hx => ?_,
      fun _ => (LiftsOn.const _).mul .id,fun _ => .const _,fun _ _ => ?_,fun _ => g.time⟩
    · rw [segment_image]; exact mem_image_of_mem _ hx
    · exact ((HasDifZ.const _).mul .id).congr_value (by rw [zero_mul,mul_one,zero_add])
  · intro j hj d μ hd s
    refine ((fp j).arc (along_piece g _ hj) (s.mono e) (hd.mono e)).snd.fst.fst.congr ?_
    intro t ht; dsimp only; rw [(p t ht).hit,Fringe.hit_zero]; rfl
  · intro j hj d μ hd s
    refine ((fp j).arc (along_piece g _ hj) (s.mono e) (hd.mono e)).snd.snd.congr ?_
    intro t ht; dsimp only; rw [(p t ht).hit,(p t ht).g]; rfl
  · intro d hd
    have n := (g.ready 0 zero_mem_delta).wide.nonneg
    refine (f.launch _ (hd.mono ((hFee n).trans e))).fst.congr ?_
    intro t ht; dsimp only; rw [(p t ht).tile]; rfl
  · intro d μ hd s
    refine (f.arc g (s.mono e) ((hd.mono e).pair High.zero)).fst.congr ?_
    intro t ht; dsimp only; rw [Germ.base (p t ht),(p t ht).u]; rfl

end

/-! ## Screen Gram data -/

theorem mix_comp (R D g : Mat2 K) : mix D (mix R g) = mix (R*D) g := by
  simp only [mix,Matrix.transpose_mul,Matrix.mul_assoc]

theorem mix_cancel {R : Mat2 K} (d : R.det ≠ 0) (g) :
    mix R⁻¹ (mix R g) = g := by
  rw [mix_comp,R.mul_nonsing_inv d.isUnit,mix,
    Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]

theorem mix_deriv (R : Mat2 K) {g} {s : K} (hg : HolAt g s) :
    HasDifZ (fun t => mix R (g t)) s 1 (mix R (difZ g s 1)) := by
  have m := (((HasDifZ.const Rᵀ).matMulZ (hg.hasDifZ 1)).matMulZ (.const R))
  simp only [Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero] at m; exact m

variable {x : Shaft} {s : K}

namespace Mark
variable (m : x.Marked h o s)
include m

theorem path : ∃ w, Path x h w s :=
  let ⟨_,g⟩ := m.token.guide
  ⟨_,g,m.token.fringe⟩

theorem opt0 : o.opt 0 (x.ℓ,s) 0 ≠ 0 := by
  rw [(Germ.facts m.token).opt]; exact m.basis.j_zero_ne

theorem active {v : Launch K} (jv : x.d.j x.ℓ ⬝ᵥ v = 0) :
    o.opt 0 (x.ℓ,s) ⬝ᵥ Lens.pack (v,0) = 0 := by
  rw [(Germ.facts m.token).opt]
  change pack (x.d.j x.ℓ) 0 ⬝ᵥ pack v 0 = 0
  simp only [dot_pack,pack_cast,jv,mul_zero,add_zero]

theorem jac (v : Launch K) :
    o.jac 0 (x.ℓ,s) *ᵥ Lens.pack (v,0) =
      (Path.J x (x.f.leaf x.ℓ (v,0)) s).1 := by
  rw [Shot.jac_mul (Germ.holTile m.token) (Germ.holHit m.token), m.token.hit,m.token.tile]
  obtain ⟨_,p⟩ := path m
  exact p.holTrip.difZ_fst _

theorem gram : mix x.lo (o.screen 0 (x.ℓ,s)) = x.G s := by
  obtain ⟨_,p⟩ := path m
  have a (u v) (ju : x.d.j x.ℓ ⬝ᵥ u = 0) (jv : x.d.j x.ℓ ⬝ᵥ v = 0) :=
    Shot.screen_action (opt0 m) (active m ju) (active m jv)
  have e : Path.J x (x.f.leaf x.ℓ (x.u,0)) s = x.U s :=
    p.shared m.basis.tile_u
  have j : x.d.j x.ℓ ⬝ᵥ x.leafV = 0 := by
    rw [Shaft.leafV,dotProduct_sub,m.basis.jv,dotProduct_smul,p.f.bias_j,smul_zero,sub_zero]
  simp only [jac m,m.token.g,center_hit m.token.toOverlay] at a
  have c : column x.lo 0 = fun i => x.u i.succ := by funext i; fin_cases i <;> rfl
  have d : column x.lo 1 = fun i => x.leafV i.succ := by funext i; fin_cases i <;> rfl
  rw [Shaft.G, ← e]
  ext i l; rw [Chirps.mix_entry]
  have k (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases k i with rfl | rfl <;> rcases k l with rfl | rfl
  · rw [c]; exact a _ _ m.basis.ju m.basis.ju
  · rw [c,d]; exact a _ _ m.basis.ju j
  · rw [c,d]; exact a _ _ j m.basis.ju
  · rw [d]; exact a _ _ j j

theorem gamma : o.screen 0 (x.ℓ,s) = x.gamma s := by
  rw [Shaft.gamma, ← gram m,mix_cancel m.basis.lo]

theorem near : ∀ᶠ t in nhdsZ s, x.Marked h o t := by
  obtain ⟨_,p⟩ := path m
  have e : Tendsto (fun t => (x.ℓ,t)) (nhdsZ s) (nhdsZ _) :=
    ((HolAt.const _).pair HolAt.id).contAtZ.tendsto
  filter_upwards [p.near,e.eventually (eventually_eventually_nhdsZ m.token.pos)]
    with t r g
  exact ⟨⟨m.token.toOverlay,g,⟨_,r.g⟩,r.f⟩,m.basis⟩

theorem grams : x.Grams o s := by
  obtain ⟨_,p⟩ := path m
  have g : HolAt x.G s := gramHol p.holG p.holU.fst p.holV.fst
  refine ⟨gramSymm p.sym _ _,g,gram m,gamma m,?_,fun tv => ?_⟩
  · rw [Lens.difZ_right]
    exact ((mix_deriv x.lo⁻¹ g).congr ((near m).mono fun _ r => (gamma r).symm)).difZ
  · have v : x.leafV = x.v := by rw [Shaft.leafV,tv,zero_smul,sub_zero]
    change Path.J x (difZ x.f.tile x.ℓ x.leafV,x.leafV,0) s = _
    rw [p.tv,tv,v]
    exact p.nEq

theorem holF (H : Mat2 K) : HolAt (x.F H) s :=
  ((HolAt.const _).matMulZ (grams m).hol).matMulZ (.const _)

theorem screenSym : (o.screen 0 (x.ℓ,s)).IsSymm := by
  rw [gamma m]; exact Chirps.sym_mix _ (grams m).symm

theorem toF (H) : mix (x.lo * H) (o.screen 0 (x.ℓ,s)) = x.F H s := by
  rw [← mix_comp,gram m]; rfl

omit m in
theorem positive {g D : Mat2 K} (hg : g.IsSymm) (d : 0 < (mix D g).det)
    (a : 0 < mix D g 0 0) : 0 < g.det ∧ 0 < g 0 0 := by
  rw [Chirps.det_mix] at d
  have n := pos_of_mul_pos_right d (sq_nonneg _)
  refine ⟨n,?_⟩
  have k : 0 ≤ g 0 0 * mix D g 0 0 := by
    convert add_nonneg (sq_nonneg (g 0 0 * D 0 0 + g 0 1 * D 1 0))
      (mul_nonneg n.le (sq_nonneg (D 1 0))) using 1
    simp only [mix,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two,
      Matrix.det_fin_two,hg.apply 0 1]
    ring
  refine lt_of_le_of_ne (nonneg_of_mul_nonneg_left k a) (fun e => ?_)
  rw [Matrix.det_fin_two, ← e,hg.apply 0 1,zero_mul, ← sq] at n
  exact (sq_nonneg _).not_gt (sub_pos.mp n)

variable [ScreenTheory] {H : Mat2 K} {Q P : K}

theorem numbers (d : (x.F H s).det ≠ 0) (Q P) :
    Chirp.Numbers (x.lo * H) (o.screen 0 (x.ℓ,s)) Q P := by
  rw [← toF m,Chirps.det_mix] at d
  exact Chirp.numbers (screenSym m) (right_ne_zero_of_mul d)
    (by simpa using left_ne_zero_of_mul d) Q P

theorem tilt (d : (x.F H s).det ≠ 0) (q : o.q x.ℓ = Chirp.q (x.lo*H) Q)
    (p : o.p x.ℓ = Chirp.p (x.lo*H) Q P) (n : Q ≠ 0) :
    o.tilt (x.ℓ,s) = x.tilt H P s := by
  simp only [Shot.tilt,q,p,Shaft.tilt, ← toF m]
  exact (numbers m d Q P).ratio n

variable (u : x.Setup H Q P o s)
include u

theorem pos : 0 < (o.screen 0 (x.ℓ,s)).det ∧ 0 < o.screen 0 (x.ℓ,s) 0 0 :=
  positive (screenSym m) (D := x.lo * H)
    (by rw [toF m]; exact u.det) (by rw [toF m]; exact u.diag)

theorem rate : o.rate (x.ℓ,s) = x.rate H P s := by
  have z := holF m H
  have i (i j) : HolAt (fun t => x.F H t i j) s := holAt_matrix_iffZ.mp z i j
  have l : HolAt (fun t => Chirp.shear (x.F H t)) s := (i _ _).div (i _ _) u.diag.ne'
  have e := (HasDifZ.const P).mul (l.hasDifZ 1)
  have df : difZ (x.F H) s 1 = _ := (mix_deriv H (grams m).hol).difZ
  rw [zero_mul,zero_add, Chirp.dif_shear z u.diag.ne', df, ← mul_div_assoc] at e
  rw [Shot.rate,Lens.difZ_right]
  refine (e.congr ?_).difZ
  filter_upwards [near m,near_ne z.detZ u.det.ne'] with t k d
  exact (tilt k d u.q u.p u.pos.ne').symm

theorem formulas : x.Formulas H Q P o s := by
  have c : o.charge (x.ℓ,s) = x.charge H Q s := by
    simp only [Shot.charge,u.q,Shaft.charge, ← toF m]
    exact congrArg (· / 2) (numbers m u.det.ne' Q P).q_pair
  exact ⟨c, tilt m u.det.ne' u.q u.p u.pos.ne',rate m u,
    by rw [Shot.gain,Shaft.gain,c,rate m u]⟩

omit u in
theorem center {b r} (l : x.Label H Q P b r o s) : Shot.Center b r o (x.ℓ,s) := by
  have f := Germ.facts m.token
  have g := formulas m l.toSetup
  have n := numbers m l.det.ne' Q P
  have d := pos m l.toSetup
  have e : o.ratio (x.ℓ,s) = x.b s := f.ratio l.core_low.ne_zero
  refine ⟨f.zero, ?_, ?_, ?_, ?_, d.1,d.2, ?_, ?_,
    l.price_q,l.price_p,l.q.symm ▸ n.q_symm,l.p.symm ▸ n.p_symm,
    ?_, ?_, fun _ => ?_, ?_, ?_, ?_, ?_⟩
  · rw [f.core]; exact l.core_low
  · rw [f.opt]; exact l.opt_low
  · rw [e]; exact l.ratio_lower
  · rw [e]; exact l.ratio_upper
  · rw [gamma m]; exact l.screen
  · rw [gamma m]; exact l.screen_inv
  · rw [g.charge]; exact div_pos (div_pos (mul_pos l.pos l.diag) l.det) two_pos
  · rw [g.charge]; exact l.charge_low
  · rw [g.tilt]; exact l.tilt
  · rw [g.rate]; exact l.rate_pos
  · rw [g.rate]; exact l.rate_low
  · rw [g.gain]; exact l.gain
  · rw [g.gain]; exact l.gain_low

end Mark

/-! ## Tile normal and mismatch length -/

theorem screen_norm {g : Mat4 K} (hs : g.IsSymm) {L u v q z : K4}
    (lu : bil g L u = 0) (lv : bil g L v = 0) (ll : bil g L L = 0)
    (lq : bil g L q ≠ 0) (det : (gram g u v).det ≠ 0) (lz : bil g L z = 0) :
    bil g z z = bil (gram g u v)⁻¹
      ![bil g u z, bil g v z] ![bil g u z, bil g v z] := by
  have d : (quad q u v L).det ≠ 0 := by
    intro n
    have k := nullVolume hs q u v L lu lv ll
    simp [n,lq,det] at k
  let c := (quad q u v L)⁻¹ *ᵥ z
  have e : z = c 0 • q + c 1 • u + c 2 • v + c 3 • L := by
    refine (show z = quad q u v L *ᵥ c from (vm_cancel d _).symm).trans ?_
    funext i; rw [Matrix.mulVec,dotProduct_comm,dotProduct,Fin.sum_univ_four]; rfl
  have a : c 0 = 0 := by
    have k := lz
    rw [e] at k
    simpa [bil_add,bil_smul,lu,lv,ll,lq] using k
  rw [a,zero_smul,zero_add] at e
  conv_rhs => rw [bil]
  conv_rhs => rhs; rw [← screen_tests hs lu lv _ _ _ e, vm_inv det]
  nth_rw 1 [e]
  rw [add_bil,add_bil,smul_bil,smul_bil,smul_bil,lz,mul_zero,add_zero,
    dotProduct_comm,dotProduct,Fin.sum_univ_two]; rfl

namespace Volume
open Proof.Frame Ultra.Frame

variable (R : x.Ready h w s)
include R

theorem basis : x.Basis :=
  ⟨R.axes.j_zero_ne,R.axes.ju,R.axes.jv,R.axes.tile_u,lo_ne R⟩

theorem transverse : bil (x.g s) (x.L s) (q x s) ≠ 0 := by
  rw [q_test R]
  exact neg_ne_zero.mpr R.axes.j_zero_ne

theorem det : (x.g s).det ≠ 0 := (path R).reg.det

def normal (x : Shaft) (s : K) := (x.g s)⁻¹ *ᵥ x.grad s

theorem gradTest (hd : (x.jac s).det ≠ 0) (l t) :
    bil (x.g s) (difZ x.d.Z (x.ℓ,s) (l,t)) (normal x s) =
      difZ x.f.tile x.ℓ l := by
  rw [normal,bil, vm_cancel (det R),Shaft.grad,Matrix.dotProduct_transpose_mulVec]
  have h := (smooth R.fringe).tile.at_disc mem_disc_self
  refine (Lens.apply_unpack_dot (h.difZLinear.comp (LinearMap.fst K _ _)) _).symm.trans ?_
  change difZ x.f.tile x.ℓ (x.d.toChart (x.ℓ,s) _).1 = _
  rw [(to_chart (zHol R.guide) hd).1]

theorem volume : x.Volume s := by
  refine ⟨loDet R,Frame.volume R,fun hd => ?_⟩
  have n : bil (x.g s) (x.L s) (normal x s) = 0 :=
    (gradTest R hd 0 1).trans (difZ_dir_zero ..)
  have u := gradTest R hd x.u 0
  have v := gradTest R hd x.v 0
  rw [z_u R,R.axes.tile_u] at u
  rw [z_n R, ← Shaft.tv] at v
  calc
    _ = bil (x.g s) (normal x s) (normal x s) := by
      rw [bil,bil,normal,vm_cancel (det R),dotProduct_comm]
    _ = _ := by
      rw [screen_norm (path R).sym (orth_u R) (orth_n R)
        (orth_ll R) (transverse R) (Law.cdet R hd) n,u,v, ← Shaft.C]
      simp [bil,Matrix.inv_def,Matrix.adjugate_fin_two,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
      ring

theorem separation (hd : (x.jac s).det ≠ 0) (hb : x.b s ≠ 0) :
    bil (x.g s) (x.M s) (x.M s) =
      x.b s ^ 2 * (x.gap ⬝ᵥ ((x.G s)⁻¹ *ᵥ x.gap)) := by
  have d : (x.G s).det ≠ 0 := by
    have c : (x.change s).det ≠ 0 := by
      simpa [Shaft.change,Matrix.det_fin_two] using hb
    rw [Law.gramEq R hd,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero c (Law.cdet R hd)) c
  have k := Law.tests R hd
  have l : bil (x.g s) (x.L s) (x.M s) = 0 := by
    apply mul_left_cancel₀ R.axes.tv_ne
    rw [← bil_smul,Law.mism R hd]
    simp only [bil_add,bil_smul, orth_u R,orth_n R,orth_ll R,mul_zero,add_zero]
  have t :
      ![bil (x.g s) (x.U s).1 (x.M s),bil (x.g s) (x.V s).1 (x.M s)] =
        (-x.b s) • x.gap := by
    funext i; apply mul_left_cancel₀ R.axes.tv_ne
    fin_cases i
    · change x.tv * bil (x.g s) (x.U s).1 (x.M s) = x.tv * (-x.b s * (x.twist / x.tv))
      rw [← bil_smul,k.1]; field_simp [R.axes.tv_ne]
    · change x.tv * bil (x.g s) (x.V s).1 (x.M s) = x.tv * (-x.b s * (x.kappa / x.tv))
      rw [← bil_smul,Law.position R hd,add_bil,add_bil,smul_bil,smul_bil,smul_bil,k.1,k.2,
        bil_smul,l]
      field_simp [R.axes.tv_ne]
      ring
  rw [screen_norm (path R).sym (orth_u R) (orth_v R)
    (orth_ll R) (transverse R) d l, t,smul_bil,bil_smul, ← Shaft.G,bil]
  ring

end Volume

omit [Zoom] in
theorem makeLensTheory [ScreenTheory] : LensTheory where
  facts := Germ.facts
  patch := Germ.patch
  plain := Germ.plain
  mirrors p q := Germ.mirrors p q
  models := models
  widths := Width.width
  protocol g _ f _ p _ e := protocol g f p e
  basis := Volume.basis
  volume := Volume.volume
  separation := Volume.separation
  gram := Mark.grams
  formulas m _ _ _ u := Mark.formulas m u
  center m _ _ _ _ _ l := Mark.center m l

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Geod.Proof.makeLensTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Proof
