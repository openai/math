module

public import OAI.NumberTheory.BSD.C02.Packet.Desk.Session
public import OAI.NumberTheory.RankCircuits.DeskTheory.Vanish
public import OAI.NumberTheory.BSD.C02.Packet.Desk.Attach
public import OAI.NumberTheory.BSD.C02.Packet.Desk.Traffic
public import OAI.NumberTheory.BSD.C02.Packet.Desk.Factory

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mill.BuildDesk

open RankCircuits hiding Config
open DeskTheory
open DeskTheory.Proof

variable {O : Objects}

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

open Spectrum hiding Arena Arenas

variable {v : FinPlace K}

/-- World seen at an anchor by the run of sessions. -/
structure Sees [Finite Ω] [Nonempty Ω] (R : Arena C v.2)
    (x : Clock → Session O S v Ω) (h : ℝ) (a : Ω → α) (w : World S v.1 α) : Prop where
  exposed : ∀ᶠ s in horizon, (x s).Open h a
  lim : Tendsto (fun s => (x s).signal R h a) horizon (𝓝 w.N)

namespace Sees

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x : Clock → Session O S v Ω} {y : Clock → Session O S v Ω'}
variable {R : Arena C v.2} {h k : ℝ} {a : Ω → α} {b : Ω' → β}
variable {w : World S v.1 α} {u : World S v.1 β}

lemma atWord (hx : Sees R x h a w) (z) :
    Tendsto (fun s => (x s).signal R h a z) horizon (𝓝 (w.N z)) :=
  tendsto_pi_nhds.mp hx.lim z

lemma exists_world [Finite α] (R : Arena C v.2) (light : Light x)
    (exp : ∀ᶠ s in horizon, (x s).Open h a) :
    ∃ w : World S v.1 α, Sees R x h a w := by
  obtain ⟨N,r,g⟩ := (light.map (fun z => z.signal R h a)).compact (R.compact α)
    (exp.mono fun _ t => t.realizable R)
  obtain ⟨M,z,e⟩ := r
  let w : World S v.1 α := ⟨M,z⟩
  exact ⟨w,exp,(show w.N = N from funext e).symm ▸ g⟩

lemma comp (hx : Sees R x h a w) (f : α → β) :
    Sees R x h (f ∘ a) (w.map f) where
  exposed := hx.exposed.mono fun _ t => t.comp f
  lim := by
    rw [tendsto_pi_nhds]
    intro z
    rw [World.N_map]
    simp only [← Session.signal_comp]
    exact hx.atWord _

lemma rest (hx : Sees R x h a w) :
    Sees R (fun s => x s.rest) h a w :=
  ⟨rest_tendsto.eventually hx.exposed,hx.lim.comp rest_tendsto⟩

lemma shift (hx : Sees R x h a w) {b : Ω' → α} {u}
    (hy : Sees R y k b u)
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

lemma carries (hx : Sees R x h a w) (hy : Sees R y k b u)
    {g : Ω' → Ω} {m : ℝ}
    (grow : ∀ᶠ s in horizon, (x s).Grows g m (y s))
    {X : Type} {f : α → X} {f' : β → X}
    (e : f' ∘ b = (f ∘ a) ∘ g) :
    w.Carries f u f' :=
  (toMap _ _).trans ((World.Rules.shift_carries
    ((hx.comp f).shift (hy.comp f') e grow)).trans (ofMap _ _))

/-- Expose a slower scale, so it can be fixed e.g. in a frame shift. -/
lemma carries_cons [Finite β] (hy : Sees R y k b u) (light : Light y)
    {X : Type} {f : α → X} {g : β → X}
    (step : ∀ t, ∀ u' : World S v.1 β, Sees R (fun s => y (Clock.cons t s)) k b u' →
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

end Sees


end

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

open Spectrum hiding Arena Arenas

variable {v : FinPlace K}

open scoped RealInnerProductSpace Pointwise

/-- A wall held at arbitrarily far depth (uniform in a cell). -/
def Far (x : Clock → Session O S v Ω) (h : ℝ) (f : Ω → α) (F : Frame S) (U : Set F.M) :=
  ∀ B : ℝ, ∀ᶠ s in horizon, ∃ z : F.M,
    (x s).c.Holds (Scene.shift h (F.site z)) f ∧ ∀ q ∈ U, B ≤ ⟪z,q⟫

variable [Finite Ω] [Nonempty Ω]
variable {x : Clock → Session O S v Ω} {R : Arena C v.2}
variable {h : ℝ} {a : Ω → α} {w : World S v.1 α}

variable {f : α → β} {F : Frame S} {U : Set F.M}

lemma Sees.wall (hx : Sees R x h a w) (i : IsCell U) (d : Far x h (f ∘ a) F U)
    (g : β → Cp v.1) (hg : ∀ b, ‖g b‖ ≤ 1) :
    w.N ((Word.leaf (g ∘ f)).cut F U i) = 0 := by
  refine le_antisymm ?_ (norm_nonneg _)
  apply ge_of_tendsto' Real.tendsto_exp_neg_atTop_nhds_zero
  intro B
  apply le_of_tendsto (hx.atWord _)
  filter_upwards [hx.exposed,d B] with s o t
  obtain ⟨z,hz,e⟩ := t
  exact R.wall o.valid h F z _ (o.held.comp (g ∘ f)) (hz.comp g) (fun _ => hg _) i B e

lemma Sees.proj_zero (hx : Sees R x h a w) (i : IsCell U) (d : Far x h (f ∘ a) F U)
    (g : β → Ainf v.1) :
    w.proj F U (g ∘ f) = 0 := by
  rw [World.proj_eq_zero_iff _ F i]
  intro j
  let t := (v.1.val : ℝ)^j
  have ht : 0 < t := Model.scale_pos _ _
  have dz : Far x h (f ∘ a) F (t • U) := by
    intro B
    filter_upwards [d (B/t)] with _ k
    obtain ⟨z,m,e⟩ := k
    refine ⟨z,m,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    rw [real_inner_smul_right]
    exact (div_le_iff₀' ht).mp (e q hq)
  exact hx.wall (i.smul ht) dz (fun b => W.ghost j (g b)) (fun _ => W.norm_ghost_le ..)

omit [Finite Ω] [Nonempty Ω] [NumberField K] in
lemma far_ray {g : Ω → α} (n : F.M)
    (hn : ∃ b > 0, ∀ q ∈ U, b ≤ ⟪n,q⟫)
    (ray : ∀ e : ℝ, 0 ≤ e → ∀ᶠ s in horizon, ∃ t : ℝ, e ≤ t ∧
      (x s).c.Holds (Scene.shift h (t • F.site n)) g) :
    Far x h g F U := by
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

lemma Sees.vanish (hx : Sees R x h a w)
    (d : ∀ e : ℝ, ∀ᶠ s in horizon, ∃ t : ℝ, e ≤ t ∧
      (x s).c.Holds (S.core t) (f ∘ a)) :
    w.Vanish f := by
  rintro F U i ⟨u,_,up,uq⟩
  apply hx.proj_zero i
  apply far_ray F.H ⟨u,up,fun q hq => by rw [F.inner_H]; exact (uq hq).1.le⟩
  intro e ep
  filter_upwards [d (e+h)] with _ r
  obtain ⟨t,ht,m⟩ := r
  have le := le_sub_iff_add_le.mpr ht
  refine ⟨t-h,le,?_⟩
  rw [Frame.site_H, Scene.smul_core (ep.trans le), Scene.shift_core, mul_one,
    sub_add_cancel]
  exact m

lemma Sees.forward [Finite α] {z : Reel C Ω α}
    (hx : Sees R x h z.port w) (hz : z.Behind)
    (add : ∀ᶠ s in horizon, ∃ d, (x s).c = (z.shot s).cfg + d) :
    w.Forward := by
  apply w.forward_of_sep
  intro F i j ne
  obtain ⟨f,t,n⟩ := hz ne
  let g : Bool → Cp v.1 := fun b => if b then 1 else 0
  refine ⟨g ∘ f, ?_, ?_⟩
  · rintro U c ⟨u,un,uq⟩
    have dz : Far x h (f ∘ z.port) F U := by
      apply far_ray (-F.H) ⟨-u, neg_pos.mpr un,fun q hq => by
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


end

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

open Spectrum hiding Arena Arenas

variable {v : FinPlace K}

variable [Finite Ω] [Nonempty Ω]
variable {x : Clock → Session O S v Ω} {R : Arena C v.2}
variable {h : ℝ} {a : Ω → α} {w : World S v.1 α}

namespace Sees

lemma stable (hx : Sees R x h a w) {z : Word S (Cp v.1) α} {F : Frame S} {U g}
    (window : F.Window U) (cont : Continuous g)
    (m : Meets w.N z F U g) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in horizon, Meets ((x s).signal R h a) z F U (fun r => g r - ε) := by
  filter_upwards [hx.exposed, hx.lim.eventually (R.stable window cont m ε he)] with s o t
  exact t (o.realizable R)

variable {l : WLabel S} {f : α → Ainf v.1} {j : ℤ} {e d ε : ℝ}

lemma accepts (hx : Sees R x h a w) {n : ℕ} (m : l.Accepts w.N f j e d n) (he : 0 < ε) :
    ∀ᶠ s in horizon, l.Accepts ((x s).signal R h a) f j (e-ε) d n := by
  let z := (v.1.val : ℝ)^j
  let t := l.test f j 0 e d n
  have zm : Meets w.N t.word t.F t.U (fun r => z*e+d*r) := m
  have hp : 0 < z*ε := mul_pos (Model.scale_pos _ _) he
  filter_upwards [hx.stable t.window (by fun_prop) zm hp] with s g
  change Meets _ t.word t.F t.U (fun r => z*(e-ε)+d*r)
  simpa only [mul_sub, sub_add_eq_add_sub] using g

section
variable [World.Rules S v.1]

lemma to_hit (hx : Sees R x h a w)
    (ev : ∀ᶠ s in horizon, (x s).Has R h l e d (f ∘ a)) :
    w.Hit l e d f :=
  (pass_world w).mp (pass_lim hx.lim (ev.mono fun _ t => Session.has_comp.mp t))

lemma exact (hx : Sees R x h a w)
    (ev : ∀ᶠ s in horizon, (x s).c.Holds (S.core d) (f ∘ a)) :
    w.Hit l 0 (d-h) f := by
  apply hx.to_hit
  filter_upwards [hx.exposed,ev] with s o t
  exact (o.comp f).has_exact ⟨o.valid,t⟩

lemma of_hit (hx : Sees R x h a w) (hit : w.Hit l e d f) (he : 0 < ε) :
    ∀ᶠ s in horizon, (x s).Has R h l (e-ε) d (f ∘ a) := by
  obtain ⟨j,j₀,j₁⟩ :=
    ((l.eventually_ready v.1 e d).and (l.eventually_ready v.1 (e-ε) d)).exists
  have ev : ∀ᶠ s in horizon, ∀ n ∈ Set.Iio l.k,
      l.Accepts ((x s).signal R h a) f j (e-ε) d n :=
    (eventually_all_finite (Set.finite_Iio _)).mpr
      (fun n hn => hx.accepts ((pass_world w).mpr hit j j₀ n hn) he)
  filter_upwards [hx.exposed,ev] with s o t
  rw [(o.comp f).has_iff j₁]
  exact fun n hn => (accepts_map ..).mp (t n hn)

end

variable {y : Clock → Session O S v Ω}

def Spectator (x y : Clock → Session O S v Ω) :=
  ∀ᶠ s in horizon, (x s).Sub (y s) ∧ (y s).valid

lemma scan_le [World.Rules S v.1] (hx : Sees R x h a w) (hy : Spectator x y)
    (r : l.Ready v.1 j 0 d) {b c : ℝ} (sl : Slack l b c) {m : ℕ} (hm : m ≤ l.k)
    (low : w.Hit {l with k := m} 0 d f)
    (full : w.Hit l (-b) (d-c) f)
    {z : ℝ} (lim : Tendsto (fun s =>
      ((y s).ask (l.compile (f ∘ a) j h 0 d)).cost R - (y s).cost R) horizon (𝓝 z)) :
    z ≤ ((l.k-m:ℕ):ℝ) * scanFee l b c := by
  let fee (ε : ℝ) :=
    m * scanFee l ε 0 + ((l.k-m:ℕ):ℝ) * scanFee l (b+ε) c
  have cont : Continuous fee := by unfold fee scanFee; fun_prop
  suffices z ≤ fee 0 by simpa [fee, scanFee] using this
  apply ge_of_tendsto (cont.continuousWithinAt (s := Set.Ioi 0) (x := 0))
  filter_upwards [self_mem_nhdsWithin] with ε he
  change 0 < ε at he
  apply le_of_tendsto lim
  filter_upwards [hy,hx.exposed,hx.of_hit low he,hx.of_hit full he] with s sy o vl vf
  unfold fee
  rw [sub_le_iff_le_add', ← add_assoc]
  refine ((o.comp f).sub sy.1 sy.2).partial_scan r ?_ ?_ hm ?_ ?_
  · intro q hq
    linarith only [sl q hq, he]
  · rw [show 0-(b+ε) = -b-ε by ring]
    exact vf.subsession (o.comp f) sy.1 sy.2
  · intro q hq
    simpa using he.le
  · rw [sub_zero]
    exact vl.subsession (o.comp f) sy.1 sy.2

lemma bit_le (hx : Sees R x h a w) (hy : Spectator x y)
    (F : Frame S) (hd : h ≤ d) (g : α → Bool)
    (bit : ∀ b : Band, w.N ((Word.leaf (fun j => if g j then 1 else 0)).cut F
      (F.slab b) (F.slab_cell b)) ≤ Real.exp (-((d-h)*b.a)))
    {z : ℝ} (lim : Tendsto (fun s =>
      ((y s).put (send d (g ∘ a))).cost R - (y s).cost R) horizon (𝓝 z)) :
    z ≤ 0 := by
  rcases hd.eq_or_lt with rfl|lt
  · apply le_of_tendsto lim
    filter_upwards [hy,hx.exposed] with s sy o
    exact sub_nonpos.mpr (R.free sy.2 (((o.sub sy.1 sy.2).comp g).held)).le
  refine le_of_forall_gt_imp_ge_of_dense ?_
  intro ε he
  obtain ⟨bs,copy⟩ := R.copy_bit F (d-h) ε (by linarith) he
  let t (b : Band) : Word S (Cp v.1) α :=
    (Word.leaf (fun j => if g j then 1 else 0)).cut F (F.slab b) (F.slab_cell b)
  have ev : ∀ᶠ s in horizon, ∀ b ∈ (↑bs : Set Band),
      (x s).signal R h a (t b) ≤ Real.exp (ε-(d-h)*b.a) := by
    refine (eventually_all_finite bs.finite_toSet).mpr fun b _ =>
      (hx.atWord (t b)).eventually (ge_mem_nhds ((bit b).trans_lt ?_))
    exact Real.exp_lt_exp.mpr (by linarith)
  apply le_of_tendsto lim
  filter_upwards [hy,hx.exposed,ev] with s sy o r
  rw [sub_le_iff_le_add', show d = h + (d-h) by ring]
  refine copy sy.2 ((o.sub sy.1 sy.2).comp g).held ?_
  exact fun i hi => (o.sub_signal R sy.1 sy.2 (t i)).trans (r i hi)

end Sees


end

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

open Spectrum hiding Arena Arenas

variable {v : FinPlace K}


lemma Clock.eventually_now (t : ℝ) : ∀ᶠ s in horizon, t ≤ s.now :=
  (eventually_ge (cons t 0)).mono fun _ h => h 0

namespace Reel

def bare (x : Reel C Ω α) (s : Clock) : Session O S v Ω := ⟨(x.shot s).cfg,0⟩

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {R : Arena C v.2}
variable {x : Reel C Ω α} {y : Reel C Ω' β}

abbrev Watches (x : Reel C Ω α) (R : Arena C v.2) (w : World S v.1 α) :=
  Sees R x.bare 0 x.port w

lemma Pulse.bare_light (hx : x.Pulse) : Light (x.bare (v := v)) :=
  hx.light.map (fun r => (⟨r.cfg,0⟩ : Session O S v Ω))

lemma Stock.finite (hx : x.Stock) : Finite α := Finite.of_surjective _ hx.onto

lemma Stock.exists_watch (hx : x.Stock) (R : Arena C v.2) :
    ∃ w : World S v.1 α, x.Watches R w := by
  have := hx.finite
  refine Sees.exists_world R hx.bare_light ?_
  filter_upwards [eventually_ge 0] with s hs
  exact ⟨⟨hx.valid hs, by simp [bare]⟩,hx.ported hs⟩

def Stock.world (hx : x.Stock) (R : Arena C v.2) : World S v.1 α :=
  (hx.exists_watch R).choose

lemma Stock.watches (hx : x.Stock) (R : Arena C v.2) :
    x.Watches R (hx.world R) :=
  (hx.exists_watch R).choose_spec

omit [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] in
lemma bare_grows {g : Ω' → Ω} {m : ℝ} {s} {z : Session O S v Ω'}
    (hg : Function.Surjective g)
    (e : ∃ d, z.c = Mill.Config.pull g (Mill.Config.shift m (x.shot s).cfg) + d) :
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
    {z : Clock → Session O S v Ω'} {k u} (wy : Sees R z k y.port u)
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

end Reel


end

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

open Spectrum hiding Arena Arenas

variable {v : FinPlace K}

open Flow (Test Read Ctx Request)
open Kit
variable [WAPI] {k : Kit C}

/-- Worlds for a Kit from the sessions pricing its lab. -/
structure Estate (k : Kit C) where
  arena (v : FinPlace K) : Arena C v.2
  lab (v : FinPlace K) : k.lab (some v) = hotLab (arena v)
  see {α : Type} (d : Desk k.setup α) (v : FinPlace K) :
    (st d).reel.Watches (arena v) (d.world v)

theorem exists_estate (A : Arenas C) : ∃ k : Kit C, Nonempty (Estate k) := by
  let arena (v : FinPlace K) : Arena C v.2 := A v.1 v.2
  let k : Kit C :=
    { lab := fun
        | none => simpleLab C .cold
        | some v => hotLab (arena v)
      world := fun d v => d.ready.world (arena v) }
  exact ⟨k, ⟨⟨arena, fun _ => rfl, fun d v => (st d).ready.watches (arena v)⟩⟩⟩

namespace Estate

variable (E : Estate k)
variable [Finite Ω] [Nonempty Ω] {x : Reel C Ω α}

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

end Estate


end

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

open Spectrum hiding Arena Arenas

variable {v : FinPlace K}

open Flow (Test Read Ctx Request)
open Kit
variable [WAPI] {k : Kit C}

namespace Estate

variable (E : Estate k) [Finite Ω] [Nonempty Ω] {x : Reel C Ω α} {T : Config O S K α}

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

end Estate


end

end OAI.NumberTheory.BSD.C02.Mill.BuildDesk
