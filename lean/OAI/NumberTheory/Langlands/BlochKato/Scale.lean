module

public import OAI.NumberTheory.Langlands.BlochKato.StageValueAPI
public import OAI.NumberTheory.Langlands.Mark.Exists
public import OAI.NumberTheory.Langlands.BlochKato.Receipt
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Engine
public import OAI.NumberTheory.Langlands.BlochKato.Resonance
public import OAI.NumberTheory.Langlands.BlochKato.Valve
public import OAI.NumberTheory.Langlands.BlochKato.Driver
public import OAI.NumberTheory.Langlands.BlochKato.Envelope
import OAI.NumberTheory.Langlands.BlochKato.Counter
import OAI.NumberTheory.Langlands.BlochKato.Kit.Basic.Staff
import OAI.NumberTheory.Langlands.BlochKato.Cast

/-!
# Stage price

Reading the stage price: by the pasting lemma on casts, a job is expressing
a value of Meter.price in an arbitrary placement. That value is
placement-independent by gate invariance and presentation-independent by
price_scan. Then the stability estimates (Engine.Tuned) via price_nearHeat:
warm toward the heater for the common quotient. Slot readings coalesce at heat,
rigs close at given finite heat T.
For gain: fresh-copy dividend via Valve; far contribution via interaction
(for zero spur rig use j_right on positive/negative temperatures, cost zero;
otherwise spotlight full temperature → j_motor). Finally stage Deflation,
i.e. deficit monotonicity in shrinking slots.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam EN Lab Mark Descent _root_.Filter _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {K : Kit F}
  {A U V : Lab finiteKit}
  {ι : Type} [Fintype ι] {d : ι → B.D}

namespace Kit

variable [Fintype B.Bad] [F.Sound] [AxisAPI] [BasicAPI] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI]
  [SiteAPI]
  (h : K.Valid)

include h
namespace Valid

lemma cast_limit {p : Place A} {J : K.Job A} (j : J.Valid p)
    {D : Script.Chart B A} (t : D.Good) (z) :
    Tendsto (fun n => ((J n).cast D z).chi.toReal) atTop
      (𝓝 (K.price D.d (K.temp p ∘ D.t) (K.float p z))) := by
  let x n i := (J n).clip (D.d i) (D.t i)
  let m n (a : Bank B) := (J n).out a.1 a.2 (z a.1 a.2)
  have f n : Fine (x n) := fun i => (j.valid n).clip_step (t.slot i) (t.tone i)
  have c n : Coin (m n) := fun _ => (j.valid n).out .. 
  refine (h.meter.limit t.tray (h.rich_float p z)
    (.of_forall fun n => ⟨f n, c n⟩)
    (tendsto_pi_nhds.mpr fun i => j.clip (t.slot i) (t.tone i))
    (tendsto_pi_nhds.mpr fun _ => j.out ..)).congr' (.of_forall fun n => ?_)
  suffices K.bill D.d (x n) (m n) = (J n).cast D z by exact congrArg _ this
  refine (h.meter.paste t.tray (f n) (c n)).unique ⟨?_, ?_⟩
  · rw [Fintype.sum_sum_type]
    have e := (j.valid n).near_cast t z
    rw [deepSlot, show K.farSet = .univ by exact Finset.eq_univ_of_forall K.mem_farSet] at e
    exact e
  · rintro (i | a) _
    · exact (j.valid n).here_cast t z i
    · exact (j.valid n).here_cast_far t z a.1 a.2

variable [StabilizeAPI] [Scope.ActionAPI]
  {C D : Script.Chart B A}

lemma bill_chart (p : Place A) (g : C.Good) (z) :
    K.Bills ⟨C.script, z⟩ (K.price C.d (K.temp p ∘ C.t) (K.float p z)) := by
  intro q J j D s
  obtain ⟨c, l⟩ := q.exists_sends p
  rw [← h.meter.price_scan s.1.tray g.tray (x := K.temp p ∘ D.t) (h.rich_float p z),
    show K.float p z = c • K.float q z from
      funext fun a => ((h.far a.1 a.2).sends l (z ..)).symm,
    show K.temp p ∘ D.t = c • (K.temp q ∘ D.t) from
      funext fun i => (h.cart.temp_sends l _).symm,
    h.meter.price_gate s.1.tray h.cart _ (h.rich_float q z)]
  · exact h.cast_limit j s.1 z
  intro a
  have m {X : Script.Chart B A} (u : X.Good) :
      scan X.d (K.temp p ∘ X.t) a = K.temp p (X.script.see a.r) := by
    unfold Script.Chart.script
    by_cases e : ∃ i, 0 < a.r (X.d i)
    · obtain ⟨i, h'⟩ := e
      rw [u.tray.scan_at _ h', u.see_eq _ h'.ne', h.cart.temp_smul _ (u.tone i) h'.le,
        Score2.dilate_eq, Function.comp_apply]
    · rw [scan_blank _ (not_exists.mp e), Script.see_chart,
        Finset.sum_eq_zero, h.cart.temp_zero]
      intro i _
      rw [le_antisymm (not_lt.mp (not_exists.mp e i)) (a.r.nonneg (u.nonneg i)), zero_smul]
  rw [m s.1, m g, show D.script = _ from s.2]

lemma cast_bills {m : Act K.remote A} (g : m.Valid) :
    K.Bills m (K.pay m) := by
  obtain ⟨p⟩ : Nonempty (Place A) := inferInstance
  obtain ⟨D, f, e⟩ := Script.Valid.exists_chart g
  cases m
  dsimp at e
  subst_vars
  exact Classical.epsilon_spec ⟨_, h.bill_chart p f _⟩

lemma chart_pay (p : Place A) (g : C.Good) (z) :
    K.pay ⟨C.script, z⟩ = K.price C.d (K.temp p ∘ C.t) (K.float p z) := by
  obtain ⟨_, j, _⟩ := h.exists_job p
  exact tendsto_nhds_unique (h.cast_bills (m := ⟨_, z⟩) g.valid j ⟨g, rfl⟩)
    (h.cast_limit j g z)

open Script Chart in
lemma pay_at_zero (A) : K.pay (0 : Act K.remote A) = 0 := by
  obtain ⟨p⟩ : Nonempty (Place A) := inferInstance
  let c := (nil : Chart B A)
  have g : c.Good := nil_good
  have f : Fine (K.temp p ∘ c.t) := fun i => i.elim
  rw [show (0 : Act K.remote A) = ⟨c.script, 0⟩ by rw [show c.script = 0 from nil_script]; rfl,
    h.chart_pay p g, h.float_zero p, ← cash_free,
    h.meter.pay g.tray f (Coin.base h.affine)]
  have b := h.meter.paste g.tray f (Coin.base h.affine)
  have e := b.unique (w := F.free) (by
    convert Paste.refl (Cart.Meter.split K.toCart g.tray) F.free using 1
    apply funext
    rintro (i | j)
    · exact i.elim
    · rfl)
  rw [e, Trace.χ, F.ax.chi_free, EReal.toReal_zero]

omit [F.Sound] [Fintype B.Bad] in
theorem value_proof : K.StageValue := by
  refine ⟨?_⟩
  intro A p _ ι _ d t g z
  let := h.cart.sound
  exact h.chart_pay (C := ⟨ι, d, t⟩) p g z

end Valid
end Kit
end OAI.NumberTheory.Langlands.BlochKato

/-!
## Stage stability
-/

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Assembly

open Section Fam

class DeckAPI : Prop where
  needAxisAPI : AxisAPI
  needBasicAPI : BasicAPI
  needRRAPI : RRAPI
  needOrdinaryAPI : OrdinaryAPI
  needScopeRoomAPI : Scope.RoomAPI
  needPaintAPI : PaintAPI
  needScopeSunAPI : Scope.SunAPI
  needScopeActionAPI : Scope.ActionAPI
  needKitSiteAPI : Kit.SiteAPI
  needStabilizeAPI : StabilizeAPI
  needSweepAPI : SweepAPI
  needCartWindowAPI : Cart.WindowAPI

attribute [scoped instance]
  DeckAPI.needAxisAPI
  DeckAPI.needBasicAPI
  DeckAPI.needRRAPI
  DeckAPI.needOrdinaryAPI
  DeckAPI.needScopeRoomAPI
  DeckAPI.needPaintAPI
  DeckAPI.needScopeSunAPI
  DeckAPI.needScopeActionAPI
  DeckAPI.needKitSiteAPI
  DeckAPI.needStabilizeAPI
  DeckAPI.needSweepAPI
  DeckAPI.needCartWindowAPI

end Assembly

open Section Fam EN Lab Mark Descent _root_.Filter _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {K : Kit F}
  {A U V : Lab finiteKit}
  {ι : Type} [Fintype ι] {d : ι → B.D}

open Assembly

namespace Kit.Valid

variable [Fintype B.Bad] [DeckAPI]
  (h : K.Valid)

include h

lemma line_price (p : Place A) {t : ι → Tone A} (g : Script.Good d t) (z) :
    K.engine.line d t z = K.price d (K.temp p ∘ t) (K.float p z) :=
  h.value_proof.price p g z

lemma bound_gap (p : Place A) (t u : ι → Tone A) (x y) :
    (∀ j, dist (K.temp p (t j)) (K.temp p (u j)) ≤ K.engine.gap t u x y) ∧
    (∀ b, dist (K.float p x b) (K.float p y b) ≤ K.engine.gap t u x y) :=
  ⟨fun _ => (h.cart.temp_dist p ..).le.trans (K.engine.le_gap ..), fun b =>
   ((h.far b.1 b.2).dist p ..).le.trans ((K.remote.le_spread x y b.1 b.2).trans
     (K.engine.spread_le_gap ..))⟩

lemma bound_gap_zero (p : Place A) (t : ι → Tone A) (x) :
    (∀ j, dist (K.temp p (t j)) 0 ≤ K.engine.gap t 0 x 0) ∧
    (∀ b, dist (K.float p x b) 0 ≤ K.engine.gap t 0 x 0) := by
  simpa only [Pi.zero_apply, h.float_zero, h.cart.temp_zero] using h.bound_gap p t 0 x 0

lemma tuned [F.Sound] (d : ι → B.D) :
    K.engine.Tuned d (K.board d).loud where
  resonance := by
    intro A t u ht hu x y
    let p : Place A := Classical.ofNonempty
    rw [h.line_price p ht, h.line_price p hu]
    exact h.meter.resonance ht.tray (h.rich_float p _) (h.rich_float p _)
      (K.engine.gap_nonneg ..) (K.engine.gap_nonneg ..)
      (h.bound_gap_zero ..).1 (h.bound_gap_zero ..).2
      (h.bound_gap ..).1 (h.bound_gap ..).2
  slide_bound := by
    intro U V u v hu hv t ht x y g hg T hT z w b e
    let p : Place (U.prod V) := Classical.ofNonempty
    have he : 0 ≤ e := K.remote.spread_nonneg .. 
    obtain ⟨m⟩ : Nonempty F.Glint := glint_exists
    rw [h.line_price p (hu.slid hv ht), h.line_price p (show Script.Good d b from hu.pairing hv)]
    refine h.meter.price_nearHeat hu.tray (h.cart.kilnIso m) (h.cart.temp_heater_poles p)
      (h.rich_float p _) (h.rich_float p _) (K.engine.gap_nonneg ..) he
      (h.bound_gap_zero ..).1 (h.bound_gap_zero ..).2
      (fun j => ((h.kiln m).slide p (hu.tone j) (hv.tone j) (ht j)).nearHeat he) ?_
    rintro ⟨i, a⟩
    have k := h.kilnFar (i, a)
    refine ⟨k.gloss_split p (x i a) (y i a), fun _ l => ⟨T, hT, lt_of_le_of_lt ?_ l⟩⟩
    have s := congrArg₂ dist (k.ray_gate p (x i a) (y i a) (g i a) (hg i a) hT)
      (k.ray_split p (x i a) (y i a) hT)
    exact s.le.trans ((k.dist p ..).le.trans (K.remote.le_spread (K.engine.remote.route g w) w i a))

omit [Fintype B.Bad] in
lemma float_pad (p : Place A) (q : Place V) (a) (x) :
    K.float (p.prod q a) (K.engine.remote.tens x 0) = K.float p x := by
  apply funext
  rintro ⟨i, b⟩
  have s := h.far i b
  refine (s.tens p q a (x i b) 0).trans ?_
  rw [s.zero]
  exact (h.small i b).valid.tensor_zero (s.mem p _)

variable {t : ι → Tone A}

lemma spacer (ht : Script.Good d t) (z : K.engine.remote.Refs A) (V : Lab finiteKit) :
    K.engine.line d (fun j => (t j).product 0) (K.engine.remote.tens z (A' := V) 0) =
    K.engine.line d t z := by
  let p : Place A := Classical.ofNonempty
  obtain ⟨q, hq⟩ := Place.exists_disjoint V (.of_finite p.finite)
  have e : Script.Good d (fun j => (t j).product (0 : Tone V)) := ht.pairing (ht.blank V)
  rw [h.line_price (p.prod q hq.symm) e, h.line_price p ht, h.float_pad]
  congr 1
  funext j
  simp only [Function.comp_apply, h.cart.temp_product _ _ _ (ht.tone j) Tone.good_zero,
    h.cart.temp_zero, add_zero]

lemma relabel (ht : Script.Good d t) (z : K.engine.remote.Refs A) (g : Gate A U) :
    K.engine.line d (fun j => (t j).pull g.symm) (K.engine.remote.push g z) =
    K.engine.line d t z := by
  let p : Place U := Classical.ofNonempty
  rw [h.line_price p (ht.like fun j => (ht.tone j).pull g.symm),
    h.line_price (p.trans g.toEquiv.symm) ht]
  congr 1
  · exact funext fun j => h.cart.temp_pull p g.symm (ht.tone j)
  · exact funext fun a => (h.far a.1 a.2).push p g (z ..)

end Kit.Valid
end OAI.NumberTheory.Langlands.BlochKato

/-!
## Stage gain
-/

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam EN Lab Mark Descent _root_.Filter _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {K : Kit F}
  {A U V : Lab finiteKit}
  {ι : Type} [Fintype ι] {d : ι → B.D}

open Assembly

namespace Kit.Valid

variable [Fintype B.Bad] [F.Sound] [DeckAPI]
  (h : K.Valid)

include h

open ArithmeticIntersections.Packet

variable [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]

variable {u : ι → Tone U} {v : Tone V}

lemma gain (hu : Script.Good d u) (hv : v.Good)
    (x : K.engine.remote.Refs U) {y : K.engine.remote.Refs V}
    (hy : y = 0 ∨ v = Tone.full V 1)
    {c : ι → ℝ} (hc : 0 ≤ c) :
    let z := K.engine.remote.tens x y
    let D := ∑ j, c j • d j
    K.engine.line d (fun j => (u j).product (c j • v)) z -
      K.engine.line d (fun j => (u j).product 0) z =
        dist (v.state K.engine.X) 0 ^ 2 * B.form D +
          ∑ i, B.D.deg D (!i) * K.engine.remote.bill i y := by
  intro z D
  let q : Place V := Classical.ofNonempty
  obtain ⟨p, a⟩ := Place.exists_disjoint U (.of_finite q.finite)
  let s := p.prod q a
  let b := K.float s z
  let J (l : Bank B) (w : Tone V) :=
    (lamp F l).R.J (K.hom.mapScore2 (K.temp q w)) (b l)
  have ex : ∃ w, ConeOpposite (K.temp q v) (K.temp q w) ∧
      (∀ l, J l v = lon (y l.1 l.2)) ∧ (∀ l, J l w = -lon (y l.1 l.2)) := by
    rcases hy with e|e
    · obtain ⟨w, hw, o⟩ := h.cart.temp_poles q hv
      have f (l) t (ht : Tone.Good t) : J l t = 0 := by
        refine ((h.kilnFar l).j_right p q a _ _ ht).trans ?_
        rw [e]; exact (h.kilnFar l).law.zero_right _
      subst y
      exact ⟨w, o, fun l => by simp [f l v hv], fun l => by simp [f l w hw]⟩
    · subst v
      exact ⟨_, h.cart.temp_full_poles q,
        fun l => ((h.kilnFar l).j_motor p q a (x ..) (y ..) 1).trans (one_mul _),
        fun l => ((h.kilnFar l).j_motor p q a (x ..) (y ..) (-1)).trans (neg_one_mul _)⟩
  obtain ⟨w, o, j, j'⟩ := ex
  have apart : Apart (K.temp p ∘ u) (K.temp q v, K.temp q w) :=
    ⟨_, _, .of_finite p.finite, .of_finite q.finite,
      supports_pi.mpr fun _ => h.cart.temp_supports _ _,
      (h.cart.temp_supports _ _).prod (h.cart.temp_supports _ _), a⟩
  have r := h.meter.valve h.bare hu.tray hc (z := b) (h.rich_float s z)
    o (K.mean_temp ..) apart (fun l => show J l v + J l w = 0 by rw [j, j', add_neg_cancel])
  have t : Script.Good d (fun i => c i • v) := hu.like fun i => hv.smul (hc i)
  have blank : Script.Good d (fun i => (u i).product (0 : Tone V)) := hu.pairing (hu.blank V)
  rw [h.line_price s (hu.pairing t), h.line_price s blank,
    show K.temp s ∘ (fun i => (u i).product (c i • v)) =
        fun i => (K.temp p ∘ u) i + (K.temp q v).scale (c i) from
      funext fun i => (h.cart.temp_product p q a (hu.tone i) (t.tone i)).trans
        (congrArg _ (h.cart.temp_smul q hv (hc i))),
    show K.temp s ∘ (fun i => (u i).product 0) = K.temp p ∘ u from
      funext fun i => (h.cart.temp_product p q a (hu.tone i) Tone.good_zero).trans
        (by rw [h.cart.temp_zero, add_zero]; rfl),
    r, Cart.dividend, h.cart.temp_norm, Fintype.sum_prod_type]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [Remote.bill, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  change B.cross D (B.far i l) * J (i, l) v = _
  rw [j, B.cross_eq, B.deg_far,
    show B.cls (B.far i l) = 0 by
      change B.score.vec (B.age _) = _
      rw [B.age_far, map_zero]]
  cases i <;> simp [wp, mul_assoc]

theorem supply : K.engine.Flow where
  pay_zero := h.pay_at_zero
  relabel := h.relabel
  spacer := h.spacer
  slide hu _ hv _ ht _ _ _ hz := (h.tuned _).slide hu hv ht hz
  gain hu _ hv := h.gain hu hv

end Kit.Valid
end OAI.NumberTheory.Langlands.BlochKato

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam EN Lab Mark Descent _root_.Filter _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {K : Kit F}
  {A U V : Lab finiteKit}
  {ι : Type} [Fintype ι] {d : ι → B.D}

namespace Engine

/-- Monotonicity of deficit under trimming slots (no rig). -/
def Deflation (E : Engine B) : Prop :=
  ∀ {A : Lab finiteKit} {ι : Type} [Fintype ι]
    {d e : ι → B.D} {t : ι → Tone A},
    Script.Good d t → Script.Good e t → e ≤ d →
    let r j := dist ((t j).state E.X) 0
    E.line d t 0 - ample d r ≤ E.line e t 0 - ample e r

end Engine

open Assembly

lemma Kit.Valid.deflation [DeckAPI] [Fintype B.Bad] [F.Sound] (h : K.Valid) :
    K.engine.Deflation := by
  intro A ι _ d e t g g' l r
  let p : Place A := Classical.ofNonempty
  have f (v : ι → B.D) :
      ample (K.board v).d (K.radii (K.temp p ∘ t) 0) = ample v r := by
    unfold ample
    congr 1
    rw [Fintype.sum_sum_type]
    change (∑ j, dist (K.temp p (t j)) 0 • v j) + _ = _
    simp [Cart.radii, h.cart.temp_norm]
    rfl
  rw [h.line_price p g, h.line_price p g', h.float_zero, ← f, ← f]
  exact h.meter.deficit g.tray _ (Rich.zero h.affine) g'.nonneg l

end OAI.NumberTheory.Langlands.BlochKato
