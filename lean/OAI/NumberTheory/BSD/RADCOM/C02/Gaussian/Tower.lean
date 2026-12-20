module
public import OAI.NumberTheory.BSD.RADCOM.C02.Gaussian.Clones
public import OAI.NumberTheory.BSD.RADCOM.C02.Stable
public import OAI.NumberTheory.HeckeWeil.G.GaussianConstruction

/-!
# Locking and Gaussian upgrade
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02.Gaussian

open OAI.NumberTheory.HeckeWeil AR Ent G

open Scene Web Filter Topology OAI.NumberTheory.Transcendence.Schanuel.CAT.UL

/-!
Adaptation of HW G/{Whiten, Query, Pareto, Tower, GaussianConstruction}.
We restrict to scenes on admissible stages, and require arrows to relay anchors.
-/

variable {P : Type} {ν : P → ℝ} {F : Frame} {A B : F}
variable {S T V : Scene ν F} {ok final : Stage ν → Prop}

structure Allowed (ok : Stage ν → Prop) (n : ℕ) (a : Arrow S T) : Prop where
  good : ok T.st
  pres : a.Pres n
  relays : Relays a

section
variable {n m : ℕ} {a : Arrow S T}

lemma Allowed.trans (ha : Allowed ok n a)
    {b : Arrow T V} (hb : Allowed ok n b) : Allowed ok n (a.trans b) :=
  ⟨hb.good, ha.pres.trans hb.pres, ha.relays.trans hb.relays⟩

lemma Allowed.weaken (ha : Allowed ok n a) (h : m ≤ n) : Allowed ok m a :=
  ⟨ha.good, ha.pres.weaken h, ha.relays⟩

end

section
variable [RescaleAPI.{1}] [ResetAPI] [TransverseAPI.{1}]
  [RecognitionAPI.{1}] [CutAPI.{1}] [ScoreAPI.{1}] [StrikeAPI] [DisplAPI.{1}]

/-- Extra properties required of whitening arrows. -/
structure Bright (ok : Stage ν → Prop) (a : Arrow S T) : Prop extends a.White where
  allowed (n : ℕ) : Allowed ok n a
  factor : Factor T.st.X
  factorLoc (v) : Factor (T.st.Y v)
  finish {final : Stage ν → Prop} : Finishable ok final → final T.st.trim

open White in
omit [TransverseAPI.{1}] in
lemma white_relays (S : Scene ν F) :
    ∃ b : Arrow S (world S), Relays b ∧ b.White := by
  obtain ⟨b, hb⟩ := Ultra.exists_arrow (U := U) ⊤ (fun i _ => jump S i) (by
    intro A x hx
    obtain ⟨_, l, -⟩ := target S x hx
    exact ⟨_, l⟩)
  refine ⟨b, Relays.ultra (fun i _ => (replication_relays S.st (pos i)).lift) hb,
    fun n => hb.sync (.of_forall fun _ _ => S.lift_sync _ n),
    Ultra.robust U (fun i => (node S i).st), ?_, ?_⟩
  · intro A x hx
    obtain ⟨y, ly, ny⟩ := target S x hx
    have e : b.gen.pt x = y := Region.ext ((hb.gen hx).unique ly)
    exact e.symm ▸ ny
  intro A k hk
  let m := fun i => N i / k
  have hm : ∀ᶠ i in U, m i * k = N i :=
    (dvd k hk).mono fun _ => Nat.div_mul_cancel
  let p : G.Patch U := ⟨_, hm⟩
  choose f hf using fun (i : I) (hi : p i) =>
    mul_powReg (S.st.X.scaled (√(N i))⁻¹) (S.r A) (n := m i) (k := k) (m := N i) hi
  obtain ⟨g, hg⟩ := Ultra.pow_assembly ((world S).r A) (reg S A m) k p f
  refine ⟨reg S A m, g, fun x hx => ?_⟩
  obtain ⟨y, ly, cy, ny⟩ := whiten S x hx k hk hm (tends_div k hk)
  have l := hb.gen hx
  rw [Ultra.aGen_top] at l
  refine ⟨y, cy, ny, hg l ly ?_⟩
  intro i hi
  change f i hi ▷ᵍ powPt (scalePt (√(N i))⁻¹ (powPt x (m i))) k =
    scalePt (√(N i))⁻¹ (powPt x (N i))
  rw [scalePt_pow, scalePt_pow, hf]


open scoped Real

variable (hk : Stable ok)
include hk

lemma brighter (h : ok S.st) :
    ∃ T, ∃ a : Arrow S T, Bright ok a := by
  obtain ⟨b, r, w⟩ := white_relays S
  let T := White.world S
  have t : ok T.st :=
    hk.ultra White.U (fun i => (White.node S i).st)
      (fun i => hk.scaled h (√(White.N i))⁻¹ (by have := White.pos i; positivity))
  let : Dup.Rich T.st.F := inferInstanceAs (Dup.Rich
    (Ultra.frame White.U fun i => (White.node S i).st.F))
  refine ⟨_, b.trans (Fog.arrow T), Fog.white T w,
    fun n => ⟨hk.reset (hk.dup t), fun _ _ => (Fog.white T w).sync _, r.trans (Fog.relays T)⟩,
    ?_, ?_, fun hf => hf t⟩
  · exact Dup.factor (W := Dup.web T.st.X)
  · exact fun v => Dup.factor (W := Dup.web (T.st.Y v))

lemma installs (h : ok S.st) (n : ℕ) :
    ∃ T, ∃ a : Arrow S T, Allowed ok n a ∧ a.Installs n := by
  obtain ⟨T, w, hw⟩ := brighter hk h
  let b : Arrow T (Double.out T n) := T.liftArrowWith _ _
  have ib : b.Installs n :=
    ⟨Double.installs T n hw.factor, fun v => Double.installs T n (hw.factorLoc v)⟩
  refine ⟨_, w.trans b, (hw.allowed n).trans ⟨hk.scaled (hw.allowed n).good _ (by positivity),
    ?_, (double_relays T.st).liftWith _⟩, ib.pre w⟩
  intro m hm
  apply T.lift_sync_with
  funext A
  exact ite_eq_right hm.ne

end

section
variable (c : Spec ν) (q : Query S A) {a : Arrow S T} {n : ℕ}

def Locked (ok : Stage ν → Prop) (a : Arrow S T) (n : ℕ) : Prop :=
  ∀ {V} (b : Arrow T V), Allowed ok n b → ∀ (c : Spec ν) {A : F} (q : Query S A),
    size (opt c ((a.trans b).send q)) ≤ size (opt c (a.send q))

lemma Locked.trans (ha : Locked ok a n) {b : Arrow T V} (hb : Allowed ok n b) : Locked ok (a.trans b) n :=
  fun _ hc _ _ _ => (ha _ (hb.trans hc) _ _).trans (b.improves ..)

lemma Locked.lift (ha : Locked ok a n) {b : Arrow T V} (hb : Allowed ok n b) :
    b.gen.pt (opt c (a.send q)) = opt c ((a.trans b).send q) := by
  apply ((opt_bid ..).send b (center_opt ..)).eq
  rw [b.gen.size_eq (center_opt ..)]
  exact ha _ hb c q

end

section
variable [RescaleAPI.{1}] [ResetAPI] [TransverseAPI.{1}]
  [RecognitionAPI.{1}] [CutAPI.{1}] [ScoreAPI.{1}] [StrikeAPI] [DisplAPI.{1}]

variable (hk : Stable ok) {ι : Type 1}
include hk

lemma upper (U : Ultrafilter ι) [Free U] {T : ι → Scene ν F} (n : ℕ)
    (a : ∀ i, Arrow S (T i)) (ha : ∀ i, Allowed ok n (a i)) :
    ∃ V, ∃ b : Arrow S V, Allowed ok n b ∧
      ∀ (p : Test S) (r : ℝ), (∀ᶠ i in U, r ≤ (a i).profile p) → r ≤ b.profile p := by
  choose W w hw using fun i => brighter hk (ha i).good
  let d := fun i => (a i).trans (w i)
  obtain ⟨b, hb⟩ := Ultra.exists_arrow_of_normal (U := U) ⊤ (fun i _ => d i)
    (by
      intro i _ A x hx
      exact (hw i).normal ((a i).gen.center hx))
  refine ⟨_, b, ⟨hk.ultra U (fun i => (W i).st) (fun i => ((hw i).allowed n).good),
    fun _ h => hb.sync (.of_forall fun i _ =>
    ((ha i).pres h).trans ((hw i).sync _)),
    Relays.ultra (fun i _ => (ha i).relays.trans ((hw i).allowed n).relays) hb⟩, ?_⟩
  rintro ⟨A, c, q⟩ r hr
  let z := fun i => opt c ((a i).send q)
  let x := fun i => (w i).gen.pt (z i)
  have xs i : size (x i) = size (z i) := (w i).gen.size_eq (center_opt ..)
  have xn : Near U x 0 :=
    ⟨priceCap c q, .of_forall fun i =>
      (xs i).trans_le ((opt_cap ..).trans_eq ((a i).priceCap_send ..))⟩
  obtain ⟨y, ly, -⟩ := Ultra.exists_normal_of_normal
    (R := fun i => (W i).st) (A := (Ultra.scene U W).r A) xn
    (.of_forall fun i => (hw i).normal (center_opt ..))
  have hy : Bid c (b.send q) y := by
    refine Pareto.bid_limit (q := fun i => (d i).send q) ?_ ?_ ly
      (fun i => (opt_bid ..).send (w i) (center_opt ..))
    · have h := hb.gen q.cg
      rw [Ultra.aGen_top] at h
      exact h
    · intro v
      have h := hb.loc v (q.cz v)
      rw [Ultra.aLoc_top] at h
      exact h
  refine le_trans (ge_of_tendsto ly.size ?_) hy.size_le
  exact hr.mono fun i hi => (xs i).ge.trans' hi

/-- Attainable profiles preserving the first n flips. -/
def achievable (ok : Stage ν → Prop) (S : Scene ν F) (n : ℕ) : Set (Test S → ℝ) :=
  {p | ∃ T, ∃ a : Arrow S T, Allowed ok n a ∧ a.profile = p}

lemma maximal (S : Scene ν F) (hg : ok S.st) (n : ℕ) :
    ∃ p, Maximal (· ∈ achievable ok S n) p := by
  refine Exists.imp (fun _ h => h.2) (zorn_le_nonempty₀ (achievable ok S n) ?_
    (Arrow.refl S).profile ⟨_, _, ⟨hg, Arrow.pres_refl, Relays.refl S⟩, rfl⟩)
  intro C hc hchain p hp
  have : Nonempty C := ⟨⟨p, hp⟩⟩
  have : IsDirectedOrder C := by
    constructor
    intro x y
    obtain ⟨z, hz, h, k⟩ := hchain.directedOn _ x.property _ y.property
    exact ⟨⟨z, hz⟩, h, k⟩
  let U : Ultrafilter (C × ℕ) := Ultrafilter.of (atTop ×ˢ atTop)
  have fst : Tendsto Prod.fst (U : Filter (C × ℕ)) atTop :=
    tendsto_fst.mono_left (Ultrafilter.of_le _)
  have : Free U := ⟨⟨_, tendsto_snd.mono_left (Ultrafilter.of_le _)⟩⟩
  choose T a ha ea using fun i : C × ℕ => hc i.1.property
  obtain ⟨V, b, hb, h⟩ := upper hk U n a ha
  refine ⟨_, ⟨_, b, hb, rfl⟩, fun z hz q => h q (z q) ?_⟩
  filter_upwards [fst.eventually (eventually_ge_atTop ⟨z, hz⟩)] with i hi
  rw [ea]
  exact hi q

lemma lock (S : Scene ν F) (hg : ok S.st) (n : ℕ) :
    ∃ T, ∃ a : Arrow S T, Allowed ok n a ∧ Locked ok a n := by
  obtain ⟨_, ⟨T, a, ha, rfl⟩, h⟩ := maximal hk S hg n
  refine ⟨_, a, ha, ?_⟩
  intro V b hb c A q
  have k : a.profile ≤ (a.trans b).profile :=
    fun p => b.improves p.c (a.send p.q)
  exact h ⟨V, a.trans b, ha.trans hb, rfl⟩ k ⟨A, c, q⟩

end

structure High (ok : Stage ν → Prop) (F : Frame) where
  node : ℕ → Scene ν F
  good (n : ℕ) : ok (node n).st
  jump (n : ℕ) : Arrow (node n) (node (n+1))
  allowed (n : ℕ) : Allowed ok n (jump n)
  installs (n : ℕ) : (jump n).Installs n
  lock (n : ℕ) : Locked ok (jump n) n

section
variable [RescaleAPI.{1}] [ResetAPI] [TransverseAPI.{1}]
  [RecognitionAPI.{1}] [CutAPI.{1}] [ScoreAPI.{1}] [StrikeAPI] [DisplAPI.{1}]

lemma high (hk : Stable ok) (S : Scene ν F) (hg : ok S.st) :
    ∃ d : High ok F, ∃ a : Arrow S (d.node 0), Relays a := by
  let G := {T : Scene ν F // ok T.st}
  have step (n : ℕ) (T : G) :
      ∃ V : G, ∃ a : Arrow T.1 V.1, Allowed ok n a ∧ a.Installs n ∧ Locked ok a n := by
    obtain ⟨_, b, hb, hl⟩ := lock hk T.1 T.2 n
    obtain ⟨_, c, hc, hi⟩ := installs hk hb.good n
    exact ⟨⟨_, hc.good⟩, _, hb.trans hc, hi.pre b, hl.trans hc⟩
  choose N a p i l using step
  let D : ℕ → G := Nat.rec ⟨S, hg⟩ N
  exact ⟨⟨fun n => (D n).1, fun n => (D n).2, fun n => a n (D n), fun n => p n (D n),
    fun n => i n (D n), fun n => l n (D n)⟩, Arrow.refl S, Relays.refl S⟩

end

namespace High

variable (d : High ok F) {n m : ℕ}

/-- Precompose with the arrows between levels. -/
def back (a : Arrow (d.node m) S) (h : n ≤ m) : Arrow (d.node n) S :=
  Nat.decreasingInduction (motive := fun n _ => Arrow (d.node n) S)
    (fun k _ => (d.jump k).trans) a h

lemma back_self (a : Arrow (d.node m) S) : d.back a le_rfl = a :=
  Nat.decreasingInduction_self ..

lemma back_jump (a : Arrow (d.node m) S) (h : n + 1 ≤ m) :
    d.back a (show n ≤ m by omega) = (d.jump n).trans (d.back a h) :=
  Nat.decreasingInduction_succ_left ..

lemma back_allowed {a : Arrow (d.node m) S} (ha : Allowed ok m a) (h : n ≤ m) :
    Allowed ok n (d.back a h) := by
  induction h using Nat.decreasingInduction with
  | self => rwa [back_self]
  | of_succ k h ih =>
    rw [d.back_jump _ h]
    exact (d.allowed k).trans (ih.weaken (Nat.le_succ k))

lemma back_normal {a : Arrow (d.node m) S} (ha : a.White) (h : n ≤ m) :
    ∀ ⦃x : (d.node n).st.X ((d.node n).r A)⦄, Center x →
      Normal ((d.back a h).gen.pt x) := by
  induction h using Nat.decreasingInduction with
  | self => rw [back_self]; exact fun _ => ha.normal
  | of_succ k h ih =>
    rw [d.back_jump _ h]
    exact fun _ hx => ih ((d.jump k).gen.center hx)

/-- Cocone (compatibility on centers). -/
structure Cocone (T : Scene ν F) where
  leg (n : ℕ) : Arrow (d.node n) T
  allowed (n : ℕ) : Allowed ok n (leg n)
  gen (n : ℕ) {A : F} {x : (d.node n).st.X ((d.node n).r A)} (hx : Center x) :
    (leg (n + 1)).gen.pt ((d.jump n).gen.pt x) = (leg n).gen.pt x
  loc (n : ℕ) (v : P) {A : F} {x : (d.node n).st.Y v ((d.node n).r A)} (hx : Center x) :
    ((leg (n + 1)).loc v).pt (((d.jump n).loc v).pt x) = ((leg n).loc v).pt x

def Cocone.post [ResetAPI] {d : High ok F} (b : d.Cocone T) (a : Arrow T V)
    (ha : Bright ok a) :
    d.Cocone V where
  leg n := (b.leg n).trans a
  allowed n := (b.allowed n).trans (ha.allowed n)
  gen n _ _ hx := congrArg a.gen.pt (b.gen n hx)
  loc n v _ _ hx := congrArg (a.loc v).pt (b.loc n v hx)

variable [RescaleAPI.{1}] [ResetAPI] [TransverseAPI.{1}]
  [RecognitionAPI.{1}] [CutAPI.{1}] [ScoreAPI.{1}] [StrikeAPI] [DisplAPI.{1}]

lemma cocone (hk : Stable ok) : ∃ T, Nonempty (d.Cocone T) := by
  let U := Ultra.standard
  choose W w hw using fun (i : White.I) => brighter hk (d.good i.down)
  let p (n : ℕ) : G.Patch U := ⟨fun i => n ≤ i.down, Ultra.down.eventually
    (eventually_ge_atTop n)⟩
  let a (n : ℕ) (i) (hi : p n i) := d.back (w i) (show n ≤ i.down from hi)
  choose b hb using fun (n : ℕ) => Ultra.exists_arrow_of_normal (p n) (a n) (by
    intro i hi A x hx
    exact d.back_normal (hw i).toWhite hi hx)
  refine ⟨_, ⟨b, ?_, ?_, ?_⟩⟩
  · intro n
    have ha (i : White.I) (hi : p n i) : Allowed ok n (a n i hi) :=
      d.back_allowed ((hw i).allowed _) hi
    exact ⟨hk.ultra U (fun i => (W i).st) (fun i => ((hw i).allowed 0).good),
      fun _ hm => (hb n).sync (.of_forall fun i hi => (ha i hi).pres hm),
      Relays.ultra (fun i hi => (ha i hi).relays) (hb n)⟩
  · intro n A x hx
    refine Region.ext <| ((hb (n + 1)).gen ((d.jump n).gen.center hx)).eq_of_ae
      ((hb n).gen hx) ?_
    filter_upwards [(p (n + 1)).often, (p n).often] with i hi him
    simp only [Ultra.aGen, dite_eq_left hi, dite_eq_left him, a, d.back_jump _ hi]
    rfl
  · intro n v A x hx
    refine ((hb (n + 1)).loc v (((d.jump n).loc v).center hx)).eq_of_ae
      ((hb n).loc v hx) ?_
    filter_upwards [(p (n + 1)).often, (p n).often] with i hi him
    simp only [Ultra.aLoc, dite_eq_left hi, dite_eq_left him, a, d.back_jump _ hi]
    rfl

end High

namespace High.Cocone

variable {d : High ok F} (b : d.Cocone T)

def g : Ladder d.node T (fun n => (d.node n).st.X) T.st.X where
  leg n := (b.leg n).gen
  jump n := (d.jump n).gen
  comm := b.gen
  sync h := ((b.allowed _).pres h).gen
  installs n := (d.installs n).gen

def l (v) : Ladder d.node T (fun n => (d.node n).st.Y v) (T.st.Y v) where
  leg n := (b.leg n).loc v
  jump n := (d.jump n).loc v
  comm n := b.loc n v
  sync h := ((b.allowed _).pres h).loc v
  installs n := (d.installs n).loc v

lemma cone {x} (hx : x ∈ b.g.set A) (t) : dil t x ∈ b.g.set A := by
  obtain ⟨x, c, h⟩ := b.g.seq hx
  apply b.g.closed.mem_of_tendsto (tendsto_const_nhds.dil h)
  filter_upwards with n
  rw [← (b.g.leg n).dil_pt (c n)]
  exact b.g.hit ((c n).dil _)

lemma solar (v) {x} (hx : x ∈ b.g.set A) : T.st.R v x ∈ (b.l v).set A := by
  obtain ⟨x, c, h⟩ := b.g.seq hx
  apply (b.l v).closed.mem_of_tendsto (((T.st.solar v).continuous.tendsto _).comp h)
  filter_upwards with n
  change T.st.R v ((b.leg n).gen.pt (x n)) ∈ _
  exact (b.leg n).solar v (c n) ▸
    ((b.l v).hit (((d.node n).st.center_R v _).mpr (c n)))

/-- The optimizer for a query from level n already lies on level n+1. -/
lemma opt_level (c : Spec ν) (n) (q : Query (d.node n) A) :
    opt c ((b.leg n).send q) ∈ b.g.set A := by
  have e : opt c (((d.jump n).trans (b.leg (n + 1))).send q) =
      opt c ((b.leg n).send q) := by
    unfold opt
    congr 2
    · funext v
      exact b.loc n v (q.cz v)
    · exact b.gen n q.cg
  rw [← e, ← Locked.lift c q (d.lock n) ((b.allowed (n + 1)).weaken (Nat.le_succ n))]
  exact b.g.hit (n := n + 1) (center_opt ..)

lemma optimal (c : Spec ν) (r : Query T A)
    (hg : r.g ∈ b.g.set A) (hz : ∀ v, r.z v ∈ (b.l v).set A) :
    opt c r ∈ b.g.set A := by
  obtain ⟨p, hp, lp⟩ := b.g.seq hg
  choose z cz lz using fun v => (b.l v).seq (hz v)
  let q (n) : Query (d.node n) A := ⟨p n, fun v => z v n, hp n, fun v => cz v n⟩
  exact b.g.closed.mem_of_tendsto (opt_tends c (fun n => (b.leg n).send (q n)) r lp lz)
    (.of_forall fun _ => b.opt_level c _ _)

lemma post_image [ResetAPI] (a : Arrow T V) (ha : Bright ok a) :
    (b.post a ha).g.set A ⊆ a.gen.ran A :=
  (a.gen.closed_ran A).closure_subset_iff.mpr (Set.iUnion_subset fun n => by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, (b.leg n).gen.center hx, rfl⟩)

end High.Cocone

variable [RescaleAPI.{1}] [ResetAPI] [TransverseAPI.{1}]
  [RecognitionAPI.{1}] [CutAPI.{1}] [ScoreAPI.{1}] [StrikeAPI] [DisplAPI.{1}]

lemma upgrade (hk : Stable ok) (hf : Finishable ok final) (s : Stage ν) (hs : ok s) :
    ∃ u : Upgrade s, StepRelays u.step ∧ final u.T.trim := by
  obtain ⟨d, η, hη⟩ := high hk (start s) hs
  obtain ⟨V, ⟨c⟩⟩ := d.cocone hk
  obtain ⟨T, a, ha⟩ := brighter hk (c.allowed 0).good
  let b := c.post a ha
  let p := (η.trans (b.leg 0)).step
  exact ⟨{
    T := T.st
    robust := ha.robust
    step := p
    flips := T.f
    X := b.g.core p.gen (fun hx => ⟨_, η.gen.center hx, rfl⟩)
    Y := fun v => (b.l v).core (p.loc v) (fun hx => ⟨_, (η.loc v).center hx, rfl⟩)
    cone := b.cone
    solar := b.solar
    optim := fun A μ hμ le s z hz x hx => b.optimal ⟨μ, hμ, le, s⟩
      ⟨x, z, b.g.center hx, fun v => (b.l v).center (hz v)⟩ hx hz
    normal := by
      intro A x hx
      obtain ⟨_, h, rfl⟩ := c.post_image a ha hx
      exact ha.normal h
    refine_all := fun A n hn => by
      obtain ⟨B, f, h⟩ := ha.root A n hn
      refine ⟨B, f, fun x hx => ?_⟩
      obtain ⟨y, hy, rfl⟩ := c.post_image a ha hx
      exact h y hy
  }, (hη.trans (b.allowed 0).relays).step, ha.finish hf⟩

end OAI.NumberTheory.BSD.RADCOM.C02.Gaussian
