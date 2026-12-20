module

public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.Grading
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.Translator
public import OAI.NumberTheory.RankCircuits.DeskTheory.Watch

@[expose] public section
noncomputable section

/-! ## Source: RC DeskTheory.Sees -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

/-- World seen at an anchor by the run of sessions. -/
structure XSees [Finite Ω] [Nonempty Ω] (R : XArena C v.2)
    (x : Clock → XSession S v Ω) (h : ℝ) (a : Ω → α) (w : World S v.1 α) : Prop where
  exposed : ∀ᶠ s in horizon, (x s).Open h a
  lim : Tendsto (fun s => (x s).signal R h a) horizon (𝓝 w.N)

namespace XSees

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x : Clock → XSession S v Ω} {y : Clock → XSession S v Ω'}
variable {R : XArena C v.2} {h k : ℝ} {a : Ω → α} {b : Ω' → β}
variable {w : World S v.1 α} {u : World S v.1 β}

lemma atWord (hx : XSees R x h a w) (z) :
    Tendsto (fun s => (x s).signal R h a z) horizon (𝓝 (w.N z)) :=
  tendsto_pi_nhds.mp hx.lim z

lemma exists_world [Finite α] (R : XArena C v.2) (light : Light x)
    (exp : ∀ᶠ s in horizon, (x s).Open h a) :
    ∃ w : World S v.1 α, XSees R x h a w := by
  obtain ⟨N,r,g⟩ := (light.map (fun z => z.signal R h a)).compact (R.compact α)
    (exp.mono fun _ t => t.realizable R)
  obtain ⟨M,z,e⟩ := r
  let w : World S v.1 α := ⟨M,z⟩
  exact ⟨w,exp,(show w.N = N from funext e).symm ▸ g⟩

lemma comp (hx : XSees R x h a w) (f : α → β) :
    XSees R x h (f ∘ a) (w.map f) where
  exposed := hx.exposed.mono fun _ t => t.comp f
  lim := by
    rw [tendsto_pi_nhds]
    intro z
    rw [World.N_map]
    simp only [← XSession.signal_comp]
    exact hx.atWord _

lemma rest (hx : XSees R x h a w) :
    XSees R (fun s => x s.rest) h a w :=
  ⟨rest_tendsto.eventually hx.exposed,hx.lim.comp rest_tendsto⟩

lemma shift (hx : XSees R x h a w) {b : Ω' → α} {u}
    (hy : XSees R y k b u)
    {g : Ω' → Ω} {m : ℝ} (e : b = a ∘ g)
    (grow : ∀ᶠ s in horizon, (x s).Grows g m (y s)) :
    w.Shift u (k-(h+m)) := by
  subst b
  intro F U i _ d hd z
  apply le_of_tendsto_of_tendsto (hy.atWord _) ((hx.atWord _).const_mul _)
  filter_upwards [hx.exposed, hy.exposed, grow] with s ox oy q
  exact ((ox.grows q oy.valid).transport R oy F U i d hd z).trans
    (mul_le_mul_of_nonneg_left (ox.grows_signal R q oy.valid _) (Real.exp_pos _).le)

private lemma toMap {p : Nat.Primes} (w : World S p α) (f : α → β) :
    w.Carries f (w.map f) id where
  zero F U _ _ z := by rw [World.proj_map]; exact id
  xi n F U _ _ z := by unfold World.Xi; rw [World.proj_map]; exact id

private lemma ofMap {p : Nat.Primes} (w : World S p α) (f : α → β) :
    (w.map f).Carries id w f where
  zero F U _ _ z := by rw [World.proj_map]; exact id
  xi n F U _ _ z := by unfold World.Xi; rw [World.proj_map]; exact id

variable [World.Rules S v.1]

lemma carries (hx : XSees R x h a w) (hy : XSees R y k b u)
    {g : Ω' → Ω} {m : ℝ}
    (grow : ∀ᶠ s in horizon, (x s).Grows g m (y s))
    {X : Type} {f : α → X} {f' : β → X}
    (e : f' ∘ b = (f ∘ a) ∘ g) :
    w.Carries f u f' :=
  (toMap _ _).trans ((World.Rules.shift_carries
    ((hx.comp f).shift (hy.comp f') e grow)).trans (ofMap _ _))

/-- Expose a slower scale, so it can be fixed e.g. in a frame shift. -/
lemma carries_cons [Finite β] (hy : XSees R y k b u) (light : Light y)
    {X : Type} {f : α → X} {g : β → X}
    (step : ∀ t, ∀ u' : World S v.1 β, XSees R (fun s => y (Clock.cons t s)) k b u' →
      w.Carries f u' g) :
    w.Carries f u g := by
  apply World.Rules.carries_closed
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨V,hV,cV,sub⟩ := exists_mem_nhds_isClosed_subset hU
  have ev : ∀ᶠ s in horizon, (y s).signal R k b ∈ V := hy.lim hV
  obtain ⟨t,j⟩ := (horizon_cons.mp (hy.exposed.and ev)).exists
  obtain ⟨u',hu'⟩ := exists_world R (light.partial_left t) (j.mono fun _ p => p.1)
  exact ⟨u'.N,sub (cV.mem_of_tendsto hu'.lim (j.mono fun _ p => p.2)), u',step t u' hu',rfl⟩

end XSees

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-! ## Source: RC DeskTheory.Far -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

open scoped RealInnerProductSpace Pointwise

/-- A wall held at arbitrarily far depth (uniform in a cell). -/
def XFar (x : Clock → XSession S v Ω) (h : ℝ) (f : Ω → α) (F : Frame S) (U : Set F.M) :=
  ∀ B : ℝ, ∀ᶠ s in horizon, ∃ z : F.M,
    (x s).c.Holds (Scene.shift h (F.site z)) f ∧ ∀ q ∈ U, B ≤ ⟪z,q⟫

variable [Finite Ω] [Nonempty Ω]
variable {x : Clock → XSession S v Ω} {R : XArena C v.2}
variable {h : ℝ} {a : Ω → α} {w : World S v.1 α}

variable {f : α → β} {F : Frame S} {U : Set F.M}

lemma XSees.wall (hx : XSees R x h a w) (i : IsCell U) (d : XFar x h (f ∘ a) F U)
    (g : β → Cp v.1) (hg : ∀ b, ‖g b‖ ≤ 1) :
    w.N ((Word.leaf (g ∘ f)).cut F U i) = 0 := by
  refine le_antisymm ?_ (norm_nonneg _)
  apply ge_of_tendsto' Real.tendsto_exp_neg_atTop_nhds_zero
  intro B
  apply le_of_tendsto (hx.atWord _)
  filter_upwards [hx.exposed,d B] with s o t
  obtain ⟨z,hz,e⟩ := t
  exact R.wall o.valid h F z _ (o.held.comp (g ∘ f)) (hz.comp g) (fun _ => hg _) i B e

lemma XSees.proj_zero (hx : XSees R x h a w) (i : IsCell U) (d : XFar x h (f ∘ a) F U)
    (g : β → Ainf v.1) :
    w.proj F U (g ∘ f) = 0 := by
  rw [World.proj_eq_zero_iff _ F i]
  intro j
  let t := (v.1.val : ℝ)^j
  have ht : 0 < t := Model.scale_pos _ _
  have dz : XFar x h (f ∘ a) F (t • U) := by
    intro B
    filter_upwards [d (B/t)] with _ k
    obtain ⟨z,m,e⟩ := k
    refine ⟨z,m,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    rw [real_inner_smul_right]
    exact (div_le_iff₀' ht).mp (e q hq)
  exact hx.wall (i.smul ht) dz (fun b => W.ghost j (g b)) (fun _ => W.norm_ghost_le ..)

omit [Finite Ω] [Nonempty Ω] [NumberField K] in
lemma far_rayX {g : Ω → α} (n : F.M)
    (hn : ∃ b > 0, ∀ q ∈ U, b ≤ ⟪n,q⟫)
    (ray : ∀ e : ℝ, 0 ≤ e → ∀ᶠ s in horizon, ∃ t : ℝ, e ≤ t ∧
      (x s).c.Holds (Scene.shift h (t • F.site n)) g) :
    XFar x h g F U := by
  intro B
  obtain ⟨b,bp,bq⟩ := hn
  filter_upwards [ray (max 0 (B/b)) (le_max_left ..)] with s r
  obtain ⟨t,ht,m⟩ := r
  obtain ⟨tp,tq⟩ := max_le_iff.mp ht
  refine ⟨t • n,?_,?_⟩
  · rw [Frame.site, Scene.Apt.site_smul _ tp]
    exact m
  · intro q hq
    rw [real_inner_smul_left]
    exact ((div_le_iff₀ bp).mp tq).trans (mul_le_mul_of_nonneg_left (bq q hq) tp)

lemma XSees.vanish (hx : XSees R x h a w)
    (d : ∀ e : ℝ, ∀ᶠ s in horizon, ∃ t : ℝ, e ≤ t ∧
      (x s).c.Holds (S.core t) (f ∘ a)) :
    w.Vanish f := by
  rintro F U i ⟨u,_,up,uq⟩
  apply hx.proj_zero i
  apply far_rayX F.H ⟨u,up,fun q hq => by rw [F.inner_H]; exact (uq hq).1.le⟩
  intro e ep
  filter_upwards [d (e+h)] with _ r
  obtain ⟨t,ht,m⟩ := r
  have le := le_sub_iff_add_le.mpr ht
  refine ⟨t-h,le,?_⟩
  rw [Frame.site_H, Scene.smul_core (ep.trans le), Scene.shift_core, mul_one,
    sub_add_cancel]
  exact m

lemma XSees.forward [Finite α] {z : XReel C Ω α}
    (hx : XSees R x h z.port w) (hz : z.Behind)
    (add : ∀ᶠ s in horizon, ∃ d, (x s).c = (z.shot s).cfg + d) :
    w.Forward := by
  apply w.forward_of_sep
  intro F i j ne
  obtain ⟨f,t,n⟩ := hz ne
  let g : Bool → Cp v.1 := fun b => if b then 1 else 0
  refine ⟨g ∘ f, ?_, ?_⟩
  · rintro U c ⟨u,un,uq⟩
    have dz : XFar x h (f ∘ z.port) F U := by
      apply far_rayX (-F.H) ⟨-u, neg_pos.mpr un,fun q hq => by
        rw [inner_neg_left,F.inner_H]; exact neg_le_neg (uq q hq).le⟩
      intro e ep
      filter_upwards [add, t (h-e)] with s p t
      obtain ⟨d,r⟩ := p
      obtain ⟨b,le,m⟩ := t
      have l : e ≤ h-b := by linarith
      refine ⟨h-b,l,?_⟩
      rw [Frame.site_neg_H, Scene.smul_core (ep.trans l), Scene.shift_core,
        show (h-b)*-1+h = b by ring, r]
      exact m.add
    exact norm_eq_zero.mp (hx.wall c dz g (by rintro (_|_) <;> simp [g]))
  · simp only [Function.comp_apply]
    revert n
    cases f i <;> cases f j <;> simp [g]

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-! ## Source: RC DeskTheory.Watch -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

namespace XReel

def bare (x : XReel C Ω α) (s : Clock) : XSession S v Ω := ⟨(x.shot s).cfg,0⟩

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {R : XArena C v.2}
variable {x : XReel C Ω α} {y : XReel C Ω' β}

abbrev Watches (x : XReel C Ω α) (R : XArena C v.2) (w : World S v.1 α) :=
  XSees R x.bare 0 x.port w

lemma Pulse.bare_light (hx : x.Pulse) : Light (x.bare (v := v)) :=
  hx.light.map (fun r => (⟨r.cfg,0⟩ : XSession S v Ω))

lemma Stock.finite (hx : x.Stock) : Finite α := Finite.of_surjective _ hx.onto

lemma Stock.exists_watch (hx : x.Stock) (R : XArena C v.2) :
    ∃ w : World S v.1 α, x.Watches R w := by
  have := hx.finite
  refine XSees.exists_world R hx.bare_light ?_
  filter_upwards [eventually_ge 0] with s hs
  exact ⟨⟨hx.valid hs, by simp [bare]⟩,hx.ported hs⟩

def Stock.world (hx : x.Stock) (R : XArena C v.2) : World S v.1 α :=
  (hx.exists_watch R).choose

lemma Stock.watches (hx : x.Stock) (R : XArena C v.2) :
    x.Watches R (hx.world R) :=
  (hx.exists_watch R).choose_spec

omit [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] in
lemma bare_grows {g : Ω' → Ω} {m : ℝ} {s} {z : XSession S v Ω'}
    (hg : Function.Surjective g)
    (e : ∃ d, z.c = XCfg.pull g (XCfg.shift m (x.shot s).cfg) + d) :
    (x.bare s).Grows g m z :=
  ⟨hg,e,z.ts,by simp [bare]⟩

lemma Watches.vanish_residual {f : α → β} {w} (wx : (x.residual f).Watches R w) :
    w.Vanish f := by
  apply wx.vanish
  intro t
  filter_upwards [Clock.eventually_now t,Clock.eventually_now 0] with s ht hs
  refine ⟨s.now,ht,?_⟩
  simp only [bare, residual_port,residual_cfg _ hs]
  exact holds_record.add_left

variable [World.Rules S v.1]

lemma Watches.inlet {w u} (wx : x.Watches R w) (wy : y.Watches R u)
    {f} (h : x.Inlet y f) :
    w.Carries id u f := by
  obtain ⟨g,hg,e,grow⟩ := h
  refine wx.carries wy (m := 0) ?_ e
  exact Eventually.of_forall fun s => bare_grows hg (by rw [shift_zero]; exact grow s)

lemma Watches.sees {w} (wx : x.Watches R w)
    {z : Clock → XSession S v Ω'} {k u} (wy : XSees R z k y.port u)
    (add : ∀ᶠ s in horizon, ∃ d, (z s).c = (y.shot s).cfg + d)
    {m f} (h : (x.placeAt m).Inlet y f) :
    w.Carries id u f := by
  obtain ⟨g,hg,e,grow⟩ := h
  refine wx.carries wy (m := m) ?_ e
  filter_upwards [add] with s ⟨d,hd⟩
  obtain ⟨b,r⟩ := grow s
  exact bare_grows hg ⟨b+d, by rw [hd,r,add_assoc]; rfl⟩

lemma Watches.attach {w} (wx : x.Watches R w) {T u}
    (wy : (x.attach T).Watches R u) :
    w.Carries id u id := by
  refine wx.rest.carries wy (g := id) (m := 0) ?_ rfl
  apply Eventually.of_forall
  intro s
  refine bare_grows Function.surjective_id ?_
  rw [pull_id,shift_zero]
  exact ⟨_,attach_cfg⟩

lemma Watches.flight {w} (wx : x.Watches R w) {f : α → β} {T}
    (hy : (x.flight f T).Stock) {u} (wy : (x.flight f T).Watches R u) :
    w.Carries f u id := by
  have := hy.finite
  apply wy.carries_cons hy.bare_light
  intro t _ wy
  apply wy.carries_cons (hy.bare_light.partial_left t)
  intro q _ wy
  refine wx.carries wy (g := id) (m := -q) ?_ rfl
  apply Eventually.of_forall
  intro s
  refine bare_grows Function.surjective_id ?_
  rw [pull_id]
  simp only [bare, flight_shot]
  change ∃ d, shift (-q) (((x.residual f).attach T).shot _).cfg = _ + d
  rw [attach_cfg,residual,attach_cfg,map_add,map_add,add_assoc]
  exact ⟨_,rfl⟩

end XReel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-! ## Source: RC DeskTheory.Estate -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

open Flow (Test Read Ctx Request)
open XKit
variable [WAPI] {k : XKit C}

/-- Worlds for a XKit from the sessions pricing its lab. -/
structure XEstate (k : XKit C) where
  arena (v : FinPlace K) : XArena C v.2
  lab (v : FinPlace K) : k.lab (some v) = hotLabX (arena v)
  see {α : Type} (d : Desk k.setup α) (v : FinPlace K) :
    (st d).reel.Watches (arena v) (d.world v)

theorem exists_estateX (A : XArenas C) :
    ∃ (k : XKit C) (E : XEstate k), ∀ v, E.arena v = A v.1 v.2 := by
  let arena (v : FinPlace K) : XArena C v.2 := A v.1 v.2
  let k : XKit C :=
    { lab := fun
        | none => simpleLabX C .cold
        | some v => hotLabX (arena v)
      world := fun d v => d.ready.world (arena v) }
  exact ⟨k, ⟨arena, fun _ => rfl, fun d v => (st d).ready.watches (arena v)⟩, fun _ => rfl⟩

namespace XEstate

variable (E : XEstate k)
variable [Finite Ω] [Nonempty Ω] {x : XReel C Ω α}

lemma watch (hx : x.Ready) (v : FinPlace K) :
    x.Watches (E.arena v) ((k.desk hx).world v) :=
  E.see (k.desk hx) v

include E

lemma traffic : k.Traffic where
  inlet hx hy _ h v := (E.watch hx v).inlet (E.watch hy v) h
  residual hx f :=
    ⟨fun v => (E.watch hx v).attach (E.watch (hx.residual f) v),
      fun v => (E.watch (hx.residual f) v).vanish_residual⟩
  flight hx _ hf _ hT v :=
    (E.watch hx v).flight (hx.flight hf hT).toStock (E.watch _ v)

theorem grading : Grading k.setup := E.traffic.grading

lemma forward (d : Desk k.setup α) (v : FinPlace K) : (d.world v).Forward :=
  have := (st d).ready.toStock.finite
  (E.see d v).forward (st d).ready.behind (Eventually.of_forall fun _ =>
    ⟨0,(add_zero _).symm⟩)

end XEstate

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-! ## Source: RC DeskTheory.Lift -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

open Flow (Test Read Ctx Request)
open XKit
variable [WAPI] {k : XKit C}

namespace XEstate

variable (E : XEstate k) [Finite Ω] [Nonempty Ω] {x : XReel C Ω α} {T : XCfg S K α}

lemma promote (hx : x.Stock) (v : FinPlace K) :
    (hx.world (E.arena v)).Carries id ((k.desk hx.promote).world v) id :=
  (hx.watches _).flight hx.promote.toStock (E.watch hx.promote v)

lemma intermediate (hx : x.Stock) (hT : T.Good) (v : FinPlace K) :
    ((hx.attach hT).world (E.arena v)).Carries id ((k.desk (hx.upgrade hT)).world v) id :=
  E.promote (hx.attach hT) v

include E

lemma upgrade (hx : x.Ready) (hT : T.Good) :
    (k.desk hx).Carries id (k.desk (hx.upgrade hT)) id := fun v =>
  ((E.watch hx v).attach ((hx.attach hT).watches _)).trans (E.intermediate hx.toStock hT v)

end XEstate

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
