module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Blur

/-!
# Responding to cap queries

We check the slot invoices for the years attended by this counter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Ground

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open Ultra ZoomCalc Geod Silo
open ZoomCalc.Cart (size)
open scoped Matrix Short

variable [Zoom] [Request] [Design] [Forecast] [Block]

open Zinc Room

variable [Desk] [Calendar] [Grain] [Peaks] [PiecerAll] [Iron]

/-- Operating terms through the years of a coupon. Includes
geographical facts ensuring that the higher queries never see
a cap. -/
structure Board (p : Ground) (c : Coupon) (w : Bool → ℝ) : Prop where
  post : p.Posted c
  day (d) : p.Live (c.day d) (w d)
  turns : c.pair → p.Turns c.y c.z (w false) (w true)
  solo : c.pair = false → c.z = c.y
  valid (i : Seat) : i.token.Valid
  radius {i x u} : p.Grid i x u → p.hall.R x ∈ Set.Icc 0.004 0.006
  settled {i x u} : p.Grid i x u → Settled p.hall i.token x
  low {i q y u} : Domain c q → y ∈ nudge p.hall q → p.Grid i y.2 u → q.high = false

variable {p : Ground} {c : Coupon} {w : Bool → ℝ}
variable {i : Seat} {q : Query} {y : Pin} {d : Bool}

namespace Board
open scoped KSolve
variable (B : p.Board c w)
include B

theorem venue : c.y.hall = p.hall := B.post.venue

theorem coast : p.park.Coastline := (B.day false).coast

theorem value (i d a x) :
    Zinc.value c i.token d a x = p.value (c.day d) i .full x.1 x.2 :=
  B.post.value ..

theorem solid (i q) :
    (Iron.get c i.token).solid q ↔ p.Solid c.y i q.x.1 q.x.2 :=
  B.post.solid ..

theorem flag (i d x) :
    (Iron.get c i.token).flag d x ↔ (p.piece (c.day d) i .full x.1).Flag x.2 :=
  B.post.flag ..

theorem E (i : Seat) (q d) :
    (reply c i.token q).E d = fun _ => (c.day d).slip.dial.Δ :=
  funext (B.post.E i q d)

theorem tide (d) : p.tide (c.day d) .full ≤ p.tide c.y .full := by
  cases d
  · exact le_rfl
  change p.tide c.z _ ≤ _
  cases g : c.pair
  · rw [B.solo g]
  · exact (B.turns g).tide

section
variable (hq : Domain c q)
include hq

theorem crest (d) : 0.865 * p.tide (c.day d) .full ≤ p.level q.x.2 := by
  refine le_trans (mul_le_mul_of_nonneg_left (B.tide d) (by norm_num)) ?_
  have f := hq.far
  rw [B.venue] at f
  rcases f with f | f
  · change 0.865 * p.tide (c.day false) .full ≤ _
    exact (le_trans (by ks p.park [(B.day false).tide_le .full])
      (show p.ε 630 ≤ p.level q.x.2 from f))
  · exact f.2.2

theorem ratio (d) : 0.865 ≤ p.ratio (c.day d) .full q.x.2 :=
  (ratio_ge ((B.day d).tide_pos .full)).mpr (B.crest hq d)

theorem nonneg : 0 ≤ p.level q.x.2 :=
  le_trans (mul_nonneg (by norm_num) ((B.day false).tide_pos _).le) (B.crest hq false)

end

variable [Observatory]

theorem D (i q d) :
    (reply c i.token q).D d = Function.uncurry (p.D (c.day d) i) :=
  funext fun x => (B.post.D i q d x).trans ((B.day d).depth i .full x.1 x.2)

theorem slope (i q d α x τ) :
    (reply c i.token q).slope d α x τ = p.slope (c.day d) i x.1 x.2 τ := by
  unfold Reply.slope Reply.Z
  rw [B.D,B.E, ((B.day d).hol_D i x).difZ_sub (.const _),difZ_const,sub_zero]
  exact (B.day d).slope_eq ..

omit [Observatory] in
theorem bite : Zinc.bite c.y.hall = p.ε 655 := by rw [B.venue]; rfl

theorem drift {i x u} (g : p.Grid i x u) (d v) :
    High 0 ((p.D (c.day d) i v x - p.D c.y i v x) / c.y.slip.dial.Δ) := by
  cases d
  · change High 0 ((p.D c.y _ _ _ - _) / _)
    rw [sub_self,zero_div]; exact High.zero
  cases e : c.pair
  · rw [show c.day true = c.y from B.solo e,sub_self,zero_div]; exact High.zero
  · exact (B.turns e).drift g v

/-! ## Edge test -/

theorem wind (a : Anchor c q) {u} (g : p.Grid i q.x.2 u) (d) :
    p.D (c.day d) i q.x.1 q.x.2 ≤ p.ε 638 := by
  by_contra! k
  obtain ⟨j,-,s⟩ := (B.day d).restore g (B.nonneg a.toDomain)
    (le_trans (by ks p.park []) k.le)
  exact a.void (B.valid j) a.rank.1 ((B.solid ..).mpr (s.solid (B.day d) (B.day false) _))

theorem exposed (a : Anchor c q) {u} (g : p.Grid i q.x.2 u)
    (e : -p.ε 638 ≤ p.D (c.day d) i q.x.1 q.x.2) :
    p.Edge (c.day d) i q.x.1 q.x.2 u :=
  ⟨g,B.nonneg a.toDomain,e,fun _ j => B.wind a (g.same j) d⟩

theorem scan (a : Due c q i.token) :
    ∃ y ∈ nudge p.hall q, ∃ d, p.Access (c.day d) i .full y.1 y.2 := by
  obtain ⟨y,hy,d,s⟩ := a.scan
  rw [B.venue] at hy
  refine ⟨y,hy,d,?_⟩
  rcases s with ⟨w,-,v⟩ | ⟨-,j,g⟩ | t
  · rw [B.value] at v
    exact (B.day d).access (lt_of_lt_of_le (by norm_num) v)
  · rw [B.post.sleeve] at g
    exact (not_le_of_gt (show (0:K) < 0.3 by norm_num) g).elim
  · exact (B.day d).flag ((B.flag ..).mp t)

theorem no_high (a : Due c q i.token) : q.high = false := by
  obtain ⟨y,hy,d,t⟩ := B.scan a
  obtain ⟨_,r⟩ := t.tight (B.day d)
  exact B.low a.anchor.toDomain hy r.grid

variable (a : Due c q i.token)
include a

theorem small (hy : y ∈ nudge p.hall q) : size (y.2 - q.x.2) ≤ p.ε 650 := by
  rcases hy with rfl | ⟨_,s⟩ | ⟨h,_⟩
  · rw [sub_self,Cart.size_zero]; exact (p.park.pos _).le
  · exact s
  · rw [B.no_high a] at h; contradiction

/-- The edge condition really holds at every query we must address. -/
theorem edge (d) : ∃ u, p.Edge (c.day d) i q.x.1 q.x.2 u := by
  obtain ⟨y,hy,s,t⟩ := B.scan a
  obtain ⟨_,r⟩ := t.tight (B.day s)
  have k : size (q.x.2 - y.2) ≤ p.ε 650 := by rw [BigZ.size_sub_rev]; exact B.small a hy
  have l := r.here (B.day s)
  have e := k.trans (show _ ≤ p.ε 613 by ks p.park [])
  obtain ⟨_,g,-⟩ := l.move B.coast e
  have m := (B.day s).transfer l (B.day d) e y.1 q.x.1
  exact ⟨_, B.exposed a.anchor g (by ks p.park [m,k,t.D (B.day s)])⟩

theorem edge_at {u} (g : p.Grid i q.x.2 u) (d) :
    p.Edge (c.day d) i q.x.1 q.x.2 u :=
  let ⟨_,e⟩ := B.edge a d
  e.again g

theorem here : ∃ u, p.Here i q.x.2 u :=
  let ⟨_,e⟩ := B.edge a false
  ⟨_,e.here (B.day false)⟩

theorem nudge_tide (hy : y ∈ nudge p.hall q) (d) :
    0.8 * p.tide (c.day d) .full ≤ p.level y.2 := by
  have s := B.small a hy
  rcases hy with rfl | ⟨f,-⟩ | ⟨k,-⟩
  · exact le_trans (by ksolve [(B.day d).tide_pos .full]) (B.crest a.anchor.toDomain d)
  · obtain ⟨_,g⟩ := B.here a
    have l := g.level_lip B.coast (s.trans (by ks p.park []))
    change p.ε 630 ≤ p.level q.x.2 at f
    ks p.park [l,s,f,(B.day d).tide_le .full]
  · rw [B.no_high a] at k; contradiction

/-- Throughout this box all values with sufficient tide are
exactly the clipped upper score. -/
theorem surrounds (s : size (y.2 - q.x.2) ≤ p.ε 649) (d) :
    (∃ u, p.Inlet (c.day d) i y.1 y.2 u) ∧
    0.9 ≤ p.m (c.day d) i y.1 y.2 := by
  obtain ⟨_,e⟩ := B.edge a d
  obtain ⟨_,r,-⟩ := (e.tight (B.day d)).move (B.day d) (B.day d)
    (s.trans (by ks p.park [])) y.1
  have t := (B.day d).transfer (e.here (B.day d)) (B.day d)
    (s.trans (by ks p.park [])) q.x.1 y.1
  rw [Ground.D,Ground.D,sub_sub_sub_cancel_left] at t
  exact ⟨⟨_,r⟩,by ks p.park [t,s,e.m (B.day d)]⟩

theorem formula (s : size (y.2 - q.x.2) ≤ p.ε 649) (k : Crop)
    (t : 0.47 * p.tide (c.day d) k ≤ p.level y.2) :
    p.value (c.day d) i k y.1 y.2 = clip (p.U (c.day d) i y.1 y.2) := by
  obtain ⟨⟨_,r⟩,m⟩ := B.surrounds a s d
  exact (B.day d).upper r (le_trans (by norm_num) m)
    ((ratio_ge ((B.day d).tide_pos k)).mpr t)

theorem near (hy : y ∈ nudge p.hall q) (d) :
    ∀ᶠ z in nhdsZ y,
      p.value (c.day d) i .full z.1 z.2 = clip (p.U (c.day d) i z.1 z.2) := by
  have t := B.nudge_tide a hy d
  have s := B.small a hy
  obtain ⟨⟨_,r⟩,-⟩ := B.surrounds a (s.trans (by ks p.park [])) d
  let h := r.here (B.day d)
  have e := (B.day d).tide_pos .full
  filter_upwards [Bounds.near_size (LimZ.id (x := y)).snd (p.park.pos 650),
    Bounds.near_size (LimZ.id (x := y)).snd (mul_pos (p.park.pos 603) e)] with z m n
  have g := h.level_lip B.coast (m.le.trans (by ks p.park []))
  refine B.formula a ?_ _ (by ks p.park [g,t,n,e])
  exact (BigZ.size_sub_le_size_sub_add_size_sub _ y.2 _).trans (by ks p.park [m,s])

theorem current : Current c i.token q (reply c i.token q) where
  pos d _ _ := by rw [B.E]; exact (B.day d).Δ.1
  value d w _ _ hy := by
    rw [B.venue] at hy
    rw [B.D,Reply.cost,B.post.tag]
    rw [ite_eq_right (by cases w <;> decide)]
    rw [B.E]
    exact (B.near a hy d).mono fun z hz => (B.value ..).trans hz
  depth_lift d := by
    rw [B.D]
    exact ((B.day d).lift_D i).mono (Set.subset_univ _)
  retreat_lift d := by rw [B.E]; exact .const _
  depth d _ _ := by rw [B.D]; exact (B.day d).hol_D ..
  retreat d _ _ := by rw [B.E]; exact .const _
  shrink e _ := by rw [B.E,B.E]; exact (B.turns e).shrink
  drift _ hy := by
    rw [B.venue] at hy
    obtain ⟨⟨_,g⟩,-⟩ := B.surrounds a ((B.small a hy).trans (by ks p.park [])) false
    rw [B.E,B.D,B.D]
    exact B.drift g.grid true _
  solo e := by
    rw [B.D,B.D,B.E,B.E,show c.day true = c.day false from B.solo e]
    exact ⟨rfl,rfl⟩

/-! ## Corner tests -/

theorem clean {u τ} (g : p.Grid i q.x.2 u) (k : p.Clean i u τ)
    (d α) (hy : y ∈ box c.y.hall q) :
    Zinc.bite c.y.hall ≤ (reply c i.token q).slope d α y τ := by
  rw [B.venue] at hy
  have e := (B.edge_at a g d).tight (B.day d)
  rw [B.bite,B.slope]
  exact le_trans (by ks p.park []) (e.attack (B.day d) k
    ((show _ ≤ p.ε 650 from hy.2).trans (by ks p.park [])) (B.day d) y.1)

theorem corner : CurrentCorner c.y.hall q (reply c i.token q) where
  lip d := by
    intro _ y τ _ hy ht
    rw [B.venue] at hy
    rw [B.bite,B.slope]
    obtain ⟨⟨_,g⟩,-⟩ := B.surrounds a
      ((show _ ≤ p.ε 650 from hy.2).trans (by ks p.park [])) d
    exact ((B.day d).slope_size (g.here (B.day d)) _ _).trans (by kv p.park [ht])
  trial := by
    obtain ⟨_,e⟩ := B.edge a false
    obtain ⟨τ,t,s,k⟩ := e.test (B.day false)
    exact ⟨τ,(B.post.test ..).mpr t,s,
      fun d α _ _ hy => B.clean a e.grid k d α hy⟩

theorem cross {j} (sep : i ≠ j) (f : Due c q j.token) :
    Cross c.y.hall q i.token j.token (reply c i.token q) (reply c j.token q) := by
  obtain ⟨u,e⟩ := B.edge a false
  obtain ⟨_,g⟩ := B.here f
  have m := (e.grid.both B.coast g.grid).1
  have s := e.grid.same m
  have t {τ} (h : τ ∈ (reply c i.token q).test) : p.Clean j u τ :=
    e.crossing (B.day false) (B.edge_at f s false) m sep ((B.post.test ..).mp h)
  have k := B.no_high a
  exact {
    strict := fun d _ _ _ h _ => lt_of_lt_of_le (by rw [B.bite]; exact p.park.pos _)
      (B.clean f s (t h) d _ (by
        rw [B.venue]
        exact ⟨rfl,by rw [sub_self,Cart.size_zero]; exact (p.park.pos 650).le⟩))
    high := fun _ _ _ h => by rw [k] at h; contradiction
    corner := fun d _ _ _ _ h _ hy => B.clean f s (t h) d _ hy
    distinct := fun h => by rw [k] at h; contradiction }

/-! ## Interactions with other layers -/

omit a in
private theorem gap {u} (e : p.Edge c.y i q.x.1 q.x.2 u)
    (east : i.gate = .east) {r} (near : |p.dz i r u| ≤ 0.01) :
    Gap p.hall (i.site u) r (reply c i.token q) where
  depth := by
    dsimp only
    have l := e.lower (B.day false) near
    have t := e.upper (B.day false) near
    unfold dv dz at l t
    rw [east] at l t
    have m : p.ε 637 ≤ p.ε 630 := by ks p.park []
    exact ⟨le_trans (sub_le_sub le_rfl m) l,t.trans (add_le_add le_rfl m)⟩
  heading h := by
    obtain ⟨n,nτ,g⟩ := ((e.here (B.day false)).out B.coast).mp ((B.post.test ..).mp h)
    refine ⟨n,nτ,g.min,g.size,g.slope,?_⟩
    intro k
    have s := e.side (B.day false) near (by rw [dz,east]; exact k)
    have t := g.turns (le_trans (by norm_num) s.1) s.2
    rw [dz,east] at t
    exact t

theorem response : Response p.hall q (reply c i.token q) := by
  obtain ⟨u,e⟩ := B.edge a false
  have f := e.here (B.day false)
  refine {
    low := B.no_high a
    location := B.radius e.grid
    site := ⟨i.site u,e.grid.pos,⟨e.grid.nonneg B.coast e.level,
        (le_abs_self _).trans <| f.depth.trans (by norm_num)⟩, f.lat.trans (by norm_num)⟩
    corner := ?_
    shallow := ?_
    positive := ?_ }

  · intro v r pch
    obtain ⟨k,g⟩ := e.grid.through B.coast pch
    rw [k]
    intro east t
    change i.gate = _ at east
    exact B.gap (e.again g) east (by rw [dz,east]; exact t)
  · intro v pch
    obtain ⟨k,g⟩ := e.grid.through B.coast pch
    rw [k]
    intro t
    have m := e.again g
    exact ⟨le_trans (by norm_num) (m.shallow (B.day false) t).2,
      fun _ h => m.falling (B.day false) t ((B.post.test ..).mp h)⟩
  · intro v τ d α y pch
    obtain ⟨k,g⟩ := e.grid.through B.coast pch
    rw [k]
    intro t _ hy
    have l := B.clean a g ((e.again g).inbound (B.day false) t) d α (y := y)
      (by rw [B.venue]; exact hy)
    rw [B.venue] at l
    exact l

omit a

theorem wet {x : Pin} (g : Wet p.hall x.2)
    (t : 0.6 * p.tide (c.day d) .full ≤ p.level x.2) :
    ∃ i : Seat, (∀ w, 19 ≤ Zinc.value c i.token d w x) ∧
      ∀ q, q.x = x → (Iron.get c i.token).solid q := by
  obtain ⟨i,_,s⟩ := (B.day false).penetration g x.1
  have k := s.solid (B.day false) (B.day false) x.1
  refine ⟨i,fun w => ?_,fun q e => (B.solid ..).mpr (by rw [e]; exact k)⟩
  have m := (ratio_ge ((B.day d).tide_pos _)).mpr t
  rw [B.value,k.value (B.day false) (B.day d) (le_trans (by norm_num) m)]
  norm_num

/-! ## Walks -/

theorem coat (g : Domain c q) (h : (Iron.get c i.token).solid q)
    (d w) : Zinc.value c i.token d w q.x = 30 := by
  rw [B.value]
  exact ((B.solid ..).mp h).value (B.day false) (B.day d)
    (le_trans (by norm_num) (B.ratio g d)) _

open DSL

/-- Even if the walk is hosted on day d, a natural measured
value for all its on-walk anchors compares its fixed launch
depth with the *first* gap. -/
private theorem stride {m : Coord K}
    (a : Anchor c q) (g : p.park.Strip 40 4 m)
    (w : 38 * (c.day d).slip.dial.Δ ≤ p.height i - p.park.M₀ m)
    (e : q.x.2 = p.pos (c.day d) i q.x.1 m) :
    Scan c i.token (Iron.get c i.token).flag q ∧
      High 0 (Zinc.value c i.token false false q.x -
        clip ((p.height i - p.park.M₀ m) / c.y.slip.dial.Δ - 50)) := by
  have D : p.D (c.day d) i q.x.1 q.x.2 = p.height i - p.park.M₀ m := by
    rw [Ground.D,e,(B.day d).spool i q.x.1 g]
  have t : p.park.M₀ m ≤ 1.02 := by ksolve [w,(B.day d).Δ.1,(B.day d).high i]
  have k := B.nonneg a.toDomain
  rw [e] at k
  have r := (B.day d).launch i q.x.1 g t k
  rw [← e] at r
  have n : -p.ε 638 ≤ p.D (c.day d) i q.x.1 q.x.2 := by
    rw [D]; ks p.park [w,(B.day d).Δ.1]
  have md := (B.exposed a r.grid n).m (B.day d)
  have val := (B.day d).upper r (by ksolve [md]) (le_trans (by norm_num) (B.ratio a.toDomain d))

  have s : Scan c i.token (Iron.get c i.token).flag q := by
    refine ⟨_,.inl rfl,d,.inl ⟨false, by simp, ?_⟩⟩
    rw [B.value,val]
    refine clip_lower ((B.day d).U_ge.mpr ?_) (by norm_num)
    rw [D]
    ksolve [w,(B.day d).Δ.1]
  have f : Due c q i.token := ⟨B.valid i,a.rank.1,a,s⟩
  have t := B.formula f (d := false) (y := q.x)
    (by rw [sub_self,Cart.size_zero]; exact (p.park.pos _).le) .full
    (le_trans (by ksolve [(B.day false).tide_pos .full]) (B.crest a.toDomain false))
  refine ⟨s, ?_⟩
  rw [B.value,t,U,← D]
  apply high_rev
  apply high_clip
  rw [sub_sub_sub_cancel_right,show c.day false = c.y from rfl,← sub_div]
  exact B.drift r.grid d _

theorem walks {z : Walk} (f : Step c i.token z) : Walks c i.token z := by
  let b := c.day z.day
  have h : p.Live b (w z.day) := B.day z.day
  have t : (p.piece b i .full z.v).Foot z := (B.post.foot ..).mp f.onFoot
  obtain ⟨l,s,d,hd,lab,top,run,hf⟩ := t
  rw [h.height] at top
  let m : K := l 2 / p.L^2
  change 0.0003 ≤ m at lab
  change 38 * b.slip.dial.Δ ≤ p.height i - m at top
  have mt : m ≤ 1.02 := by ksolve [top,h.Δ.1,h.high i]

  let path (t) : Coord K := (l,s+d*t)
  have tm {t} (ht : t ∈ z.span) :
      d*p.park.σ (path t) ∈ Set.Icc (-0.001) 2 := (hf t ht).1
  have strip {t} (ht : t ∈ z.span) : p.park.Strip 40 4 (path t) :=
    ⟨show |m| < _ by ksolve [lab,mt], by ksolve [(tm ht).1,(tm ht).2,hd]⟩
  have r : z.run = fun t => p.pos b i z.v (path t) := funext run

  have walkHol (t) : HolAt path t :=
    (HolAt.const _).pair ((HolAt.const _).add ((HolAt.const _).mul .id))
  have posU : UniformZ _ (Function.uncurry (p.pos b i)) :=
    (h.ready i).pose
  have posHol (a) : HolAt (p.pos b i z.v) a :=
    (show HolAt (Function.uncurry (p.pos b i)) (z.v,a) from ⟨_,posU.hol _⟩).comp
      ((HolAt.const z.v).pair .id)

  have pos {q t} (a : On c i.token z q t) : q.x.2 = p.pos b i q.x.1 (path t) := by
    rw [a.pos]; exact run t

  exact {
    regular := by
      rw [r]
      exact posU.lifts.comp ((LiftsOn.const z.v).pair ((LiftsOn.const l).pair
        ((LiftsOn.const s).add ((LiftsOn.const d).mul .id)))) (fun _ _ => trivial)
    hol := fun {t} _ => by rw [r]; exact (posHol _).comp (walkHol t)
    flag := fun {t} v ht => (B.flag ..).mpr ((hf t ht).2 v)
    scan := fun a => (B.stride (d := z.day) a.anchor (strip a.time) top (pos a)).1
    tangent := by
      intro q t a
      refine ⟨1,one_pos,fun _ => rfl,?_⟩
      have k := B.nonneg a.anchor.toDomain
      rw [a.pos] at k
      change 0 ≤ p.level (z.run t) at k
      rw [r] at k
      have v : HasDifZ path t 1 (0,d) := by
        simpa using ((HasDifZ.const l).pair ((HasDifZ.const s).add
          ((HasDifZ.const d).mul (HasDifZ.id (x := t) (v := 1)))))
      rw [one_smul, B.post.test,a.pos, Walk.velocity, Walk.trace,r,(v.comp (posHol _)).difZ]
      exact h.ruling (strip a.time) mt k hd (tm a.time).1
    wafer := ⟨clip ((p.height i - m) / c.y.slip.dial.Δ - 50),
      fun _ _ a => (B.stride (d := z.day) a.anchor (strip a.time) top (pos a)).2⟩ }

/-! ## Invoices -/

theorem earns (i : Seat) : Earns c i.token where
  value_lifts d w := by
    rw [funext (B.value i d w)]
    exact (B.day d).lifts i _
  value_mem d w x := by rw [B.value]; exact p.range ..
  solid g _ h := by rw [B.coat g h]; norm_num
  current t := B.current t
  corner t _ := B.corner t
  high t e := by rw [B.no_high t] at e; contradiction
  flag _ _ h := by
    rw [B.flag] at h
    rw [B.E,B.D]
    exact (B.day _).flag_D h
  walk t := B.walks t

theorem pair {j} (s : i ≠ j) : PairTest c i.token j.token where
  cross e f := B.cross e s f
  ahead := by
    intro _ _ _ _ _ k _ _ f
    exact False.elim (not_le_of_gt k f.rank)
  concession := fun t => by cases t

theorem located (i : Seat) : Located c i.token := by
  intro d w x r
  rw [B.venue]
  rw [B.value,B.flag] at r
  have h := B.day d
  have t : p.Access (c.day d) i .full x.1 x.2 :=
    r.elim (fun g => h.access (lt_of_lt_of_le (by norm_num) g)) h.flag
  obtain ⟨_,k⟩ := t.tight h
  exact B.settled k.grid

end Board

variable [Observatory] [Show] [Cast] [Fit]

namespace Board
variable (B : p.Board c w)
include B

theorem funded (h : Hops c .rim) : Funded c .rim where
  slot x v := by obtain ⟨i,rfl⟩ := exists_seat x v; exact B.earns _
  located x v := by obtain ⟨i,rfl⟩ := exists_seat x v; exact B.located _
  pair := by
    intro X Y x r v k sep
    obtain ⟨i,rfl⟩ := exists_seat x v
    have y : Y.role = .rim := by
      change (Y.role.rank.val : ℤ) ≤ 3 at r
      revert r; cases Y.role <;> decide
    obtain ⟨j,rfl⟩ := exists_seat y k
    have s : i ≠ j := fun e => sep (congrArg _ e)
    exact ⟨B.pair s,B.pair s.symm⟩
  roof := by
    intro x f
    unfold owner at f
    split at f
    · contradiction
    · split at f <;> contradiction
  hops := h

theorem spray : Spray c where
  wet := by
    intro d x
    rw [B.venue]
    intro g t
    obtain ⟨i,v,f⟩ := B.wet g t
    exact ⟨_,rfl,B.valid i,v,f⟩
  response x t := by
    obtain ⟨i,rfl⟩ := exists_seat x t.valid
    rw [B.venue]
    exact B.response t

end Board

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Ground
