module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.EraseAPI
public import OAI.NumberTheory.Langlands.BlochKato.Scale
public import OAI.NumberTheory.Langlands.BlochKato.AssemblyReplica

/-!
# Paving

Trimmed centered heat dials.
-/

@[expose] public noncomputable section

open OAI.Analysis.Langlands

namespace OAI.NumberTheory.Langlands.BlochKato

open Combinatorics.Langlands

open Section Fam EN Lab Mark Descent _root_.Filter _root_.Topology Assembly ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {K : Kit F}
  {A U V : Lab finiteKit}
  {ι : Type}

namespace Descent.Dial

variable {E : Type} [CompleteLattice E] [Ranked E] [CutOK E]
  {q : Dial E} {x y : Score2 E}

lemma Trims.reads (t : q.Trims x y) :
    Ramp.Reads x q.calibrated.up := by
  intro a
  have e : q.calibrated.up.ge a = q.up.ge (a + q.up.mean) := by
    rw [ge_up, ge_up]
    have : q.calibrated.north a = q.north (a + q.up.mean) :=
      Set.ext fun i => (show a ≤ q.f i - q.up.mean ↔ _ from le_sub_iff_add_le)
    rw [this]; rfl
  rw [e]
  rcases t (a + q.up.mean) with h|h|⟨r, h, _⟩
  · exact .inl h.1
  · exact .inr (.inl h.1)
  · exact .inr (.inr ⟨r, h⟩)

lemma Trims.supp_down [MulAction Sym E] [RankAction Sym E] (t : q.Trims x y)
    {s} (a : Supports s x) (b : Supports s y) : Supports s q.calibrated.down := by
  intro g h
  apply Score2.ext; funext r
  rw [Score2.toScore_smul, Score.ge_smul]
  exact q.fixed_part t g (a _ h) (b _ h) _

lemma center_down (unit : rk (⊤ : E) = 1) (q : Dial E) :
    q.calibrated.down.mean = 0 := by
  have e := Score.mean_add q.calibrated.up.l2.l1 q.calibrated.down.l2.l1
  rw [(opp_iff ..).mp q.calibrated.opposite, Score.mean_zero, (q.accuracy unit).2, zero_add] at e
  exact e.symm

lemma exists_calibrated (unit : rk (⊤ : E) = 1) (o : ConeOpposite x y)
    (center : x.mean = 0) :
    ∃ q : ℕ → Dial E, (∀ n, (q n).Trims x y) ∧
      Tendsto (fun n => (q n).calibrated.up) atTop (𝓝 x) := by
  obtain ⟨q, b, h⟩ := exists_approx o
  refine ⟨q, b, h.congr_dist ?_⟩
  simp_rw [((q _).accuracy unit).1]
  simpa [center] using ((continuous_scoreMean.tendsto x).comp h).abs

end Descent.Dial

namespace Kit.Valid

lemma pave_temp [DeckAPI] (h : K.Valid)
    (p : Place A) {t : ι → Tone A} (ht : ∀ j, (t j).Good) :
    ∃ x : ℕ → ι → Score2 K.Ext, (∀ n, K.Paved p (x n)) ∧
      Tendsto x atTop (𝓝 (K.temp p ∘ t)) := by
  choose u _ o using fun j => h.cart.temp_poles p (ht j)
  choose q b z using fun j => Dial.exists_calibrated h.bare.one (o j) (K.mean_temp p _)
  exact ⟨_, fun n => ⟨fun j => ((q j n).accuracy h.bare.one).2,
    fun j => (b j n).reads.supp (h.cart.temp_supports p _),
    fun j => ⟨_, inferInstance, (q j n).calibrated.frame, (q j n).calibrated.f, rfl⟩⟩,
    tendsto_pi_nhds.mpr z⟩

end Kit.Valid

namespace Kit

structure Spur (U V : Lab finiteKit) where
  p : Place U
  q : Place V
  d : Disjoint p.wires q.wires

namespace Spur

variable (s : Spur U V)

def place : Place (U.prod V) := s.p.prod s.q s.d

variable (K)

def turned (x : Score2 K.Ext) (g : Driver U V) (c : ℝ) :=
  g.run s.place • x.scale c

variable {K} [DeckAPI]

lemma pave_turned (h : K.Valid)
    {q : Dial K.Ext} (t : q.Trims (K.motor s.q 1) (K.motor s.q (-1)))
    (g : ι → Driver U V) {c : ι → ℝ} (hc : 0 ≤ c) :
    K.Paved s.place (fun j => s.turned K q.calibrated.up (g j) (c j)) where
  center j := by
    rw [turned, Score2.toScore_smul, Score.mean_smul, Score2.toScore_scale,
      Score.mean_scale _ (hc j), (q.accuracy h.bare.one).2, mul_zero]
  supp j := h.cart.run_supports _ _ _ _ (t.reads.scale _)
  frame j := by
    let u := q.calibrated
    refine ⟨_, inferInstance, u.frame.map (RankAction.iso K.Ext ((g j).run s.place)),
      c j • u.f, ?_⟩
    rw [turned, Dial.up, ← CellFrame.point_scale _ _ (hc j)]
    rfl

end Spur

end Kit

lemma Pitched.ready [Fintype ι] {f : ι → Age G} (b : Pitched B f) :
    Tray (fun j => B.rel (f j)) :=
  (b.tray_good (A := finiteKit.unit) fun _ => Tone.good_zero).tray

namespace Kit.Valid

variable [DeckAPI] [Fintype B.Bad] [Fintype ι]
  {f : ι → Age G}
  (h : K.Valid)

include h

lemma sing_at (p : Place A) (b : Pitched B f)
    {t : ι → Tone A} (ht : ∀ j, (t j).Good) (z) :
    K.engine.sing f t z = K.reckoning p f (K.temp p ∘ t) z :=
  h.line_price p (b.tray_good ht) z

lemma sing_join (p : Place A) (q : Place U) (d) (b : Pitched B f)
    {t : ι → Tone A} {u : ι → Tone U} (ht : ∀ j, (t j).Good)
    (hu : ∀ j, (u j).Good) (z) :
    K.engine.sing f (fun j => (t j).product (u j)) z =
      K.reckoning (p.prod q d) f ((K.temp p ∘ t) + (K.temp q ∘ u)) z := by
  rw [h.sing_at (p.prod q d) b (fun j => (ht j).product (hu j))]
  exact congrArg (fun x => K.reckoning _ f x z)
    (funext fun j => h.cart.temp_product p q d (ht j) (hu j))

variable [F.Sound]

lemma reckon_limit (p : Place A) (b : Pitched B f) (z)
    {x : ℕ → ι → Score2 K.Ext} {y} (u : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => K.reckoning p f (x n) z) atTop (𝓝 (K.reckoning p f y z)) :=
  h.meter.tendsto b.ready (h.rich_float p z) (.of_forall fun _ => h.rich_float p z)
    u tendsto_const_nhds

lemma insert_passive (T : K.Tandem) (b : Pitched B f)
    {t : ι → Tone A} (ht : ∀ j, (t j).Good) (z)
    {w : K.remote.Refs U} {i} (hw : K.remote.OneSide i w) :
    K.engine.sing f (fun j => (t j).product 0) (K.remote.tens z w) =
      K.engine.sing f t z := by
  let q : Place U := Classical.ofNonempty
  obtain ⟨p, d⟩ := Place.exists_disjoint A (.of_finite q.finite)
  rewrite [h.sing_join p q d b ht (fun _ => Tone.good_zero), h.sing_at p b ht,
    show K.temp q ∘ (fun _ : ι => 0) = 0 from funext fun _ => h.cart.temp_zero q, add_zero]
  obtain ⟨x, u, v⟩ := h.pave_temp p ht
  exact tendsto_nhds_unique_of_eventuallyEq
    (h.reckon_limit (A := A.prod U) (p.prod q d) b (K.remote.tens z w) v)
    (h.reckon_limit p b z v) (.of_forall fun n => T.passive q d b (u n) z hw)

end Kit.Valid
end OAI.NumberTheory.Langlands.BlochKato

/-!
## Price ceiling

Erasing a trimmed mask by warming, then fresh uncoupled valve.
-/

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam EN Lab Mark Descent _root_.Filter _root_.Topology Assembly ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {K : Kit F}
  {A U V : Lab finiteKit}
  {ι : Type}

namespace Kit.Valid

open Langlands

variable [DeckAPI] [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]
  [Fintype B.Bad] [F.Sound] [UnfoldAPI]
  (h : K.Valid)

include h

lemma bare_fee [Fintype ι]
    (p : Place A) (s : Spur U V) (da : Disjoint p.wires s.q.wires)
    {q : Dial K.Ext} (t : q.Trims (K.motor s.q 1) (K.motor s.q (-1)))
    {f : ι → Age G} (b : Pitched B f) {x : ι → Score2 K.Ext}
    (hx : Supports p.wires x) (z) {c : ι → ℝ} (hc : 0 ≤ c) :
    K.reckoning p f (fun j => x j + q.calibrated.up.scale (c j)) z =
      K.reckoning p f x z +
        B.form (B.rel (∑ j, c j • f j)) * dist q.calibrated.up 0 ^ 2 := by
  have u := t.reads.supp (h.cart.motor_supp s.q 1)
  have v := t.supp_down (h.cart.motor_supp s.q 1) (h.cart.motor_supp s.q _)
  have e := (q.accuracy h.bare.one).2
  have J (l : Bank B) (y : Score2 K.Ext) (r : Supports s.q.wires y) (a : y.mean = 0) :
      (lamp F l).R.J (K.hom.mapScore2 y) (K.float p z l) = 0 :=
    h.far_J_fresh a ((h.far l.1 l.2).mem p _)
      (wireApart da.symm r ((h.far l.1 l.2).on p _).2.1)

  have m := h.meter.valve h.bare b.ready hc (h.rich_float p z) q.calibrated.opposite e
    (wireApart da hx (u.prod v)) (fun l => by
      erw [Cart.Gloss, J l _ u e, J l _ v (q.center_down h.bare.one), add_zero])
  rw [add_comm, ← sub_eq_iff_eq_add, reckoning, reckoning, m, Cart.dividend]
  simp [J _ _ u e, map_sum, map_smul, mul_comm]

omit [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}] [Fintype B.Bad] [F.Sound] [UnfoldAPI] in
lemma float_inner (p : Place A) (s : Spur U V) (d : Disjoint p.wires s.place.wires)
    (a) (z : K.remote.Refs A) (w : K.remote.Refs U) :
    K.float (p.prod s.place d) (K.remote.tens z (K.remote.tens (A' := V) w 0)) =
      K.float (p.prod s.p a) (K.remote.tens z w) := by
  apply funext
  rintro ⟨i, l⟩
  let k := h.far i l
  refine (k.tens p s.place d (z ..) (w i l ⊗ₑ 0)).trans
    (Eq.trans ?_ (k.tens p s.p a (z ..) (w i l)).symm)
  exact congrArg _ (congrFun (h.float_pad s.p s.q s.d w) (i, l))

variable (T : K.Tandem)
  (p : Place A) (s : Spur U V) (d : Disjoint p.wires s.place.wires)
  {i : Bool} {w : K.remote.Refs U}

include T

lemma turned_upper [Fintype ι]
    {q : Dial K.Ext} (t : q.Trims (K.motor s.q 1) (K.motor s.q (-1)))
    {f : ι → Age G} (b : Pitched B f)
    {x} (hx : K.Paved p x)
    (z) (hw : K.remote.OneSide i w) (g : ι → Driver U V)
    {c : ι → ℝ} (hc : 0 ≤ c) :
    K.reckoning (p.prod s.place d) f (x + fun j => s.turned K q.calibrated.up (g j) (c j))
        (K.remote.tens z (K.remote.tens (A' := V) w 0)) ≤
      K.reckoning p f x z +
        B.form (B.rel (∑ j, c j • f j)) * dist q.calibrated.up 0 ^ 2 := by
  have a : Disjoint p.wires s.p.wires := d.mono_right Set.subset_union_left
  have da : Disjoint (p.prod s.p a).wires s.q.wires :=
    Disjoint.sup_left (d.mono_right Set.subset_union_right) s.d
  rw [← T.passive s.p a b hx z hw, 
    ← h.bare_fee (A := A.prod U) (p.prod s.p a) s da t b
      (supports_pi.mpr fun j => (hx.supp j).mono Set.subset_union_left) _ hc,
    reckoning, reckoning, h.float_inner p s d a]
  obtain ⟨m⟩ : Nonempty F.Glint := glint_exists
  have iso := h.cart.kilnIso m
  exact (h.meter.price_warm m iso b.ready (h.cart.temp_full_poles s.p)
    (h.rich_float (A := A.prod U) (p.prod s.p a) (K.remote.tens z w))
    (fun j => (h.cart.wipe_lane s.p s.q s.d (g j) (t.reads.scale (c j))
      p d (hx.supp j)).image m iso)
    (fun l => (h.kilnFar l).motor_still p s.p a (z ..) (w ..))).2

lemma turned_ceiling
    {q : Dial K.Ext} (t : q.Trims (K.motor s.q 1) (K.motor s.q (-1)))
    (z) (hw : K.remote.OneSide i w) (g : ι → Driver U V)
    {c : ι → ℝ} (hc : 0 ≤ c) :
    K.Ceiling p s.place d (fun j => s.turned K q.calibrated.up (g j) (c j)) c
      (dist q.calibrated.up 0 ^ 2) z (K.remote.tens (A' := V) w 0) := by
  intro κ _ f b x u hx r l
  have step j : ∃ g', 0 ≤ r j ∧ u j = s.turned K q.calibrated.up g' (r j) := by
    rcases l j with ⟨e, a⟩|⟨m, t, b, e, a⟩
    · exact ⟨⟨.refl _, fun _ => rfl⟩, a.ge,
        by rw [e, Spur.turned, a, ← Score2.dilate_eq, zero_dilate, Score2.smul_zero]⟩
    · rw [a, e]
      exact ⟨g m, mul_nonneg b (hc m), by
        simp only [Spur.turned, Ramp.carry_scale]
        simp only [← Score2.dilate_eq,
          dilate_dilate _ b (hc m)]⟩
  choose g' hg e using step
  rw [funext e]
  exact h.turned_upper T p s d t b hx z hw g' hg

lemma turned_both [Fintype ι]
    {f : ι → Age G} (b : Pitched B f)
    (stairs : ∀ j, (Set.range (f j).sig).Finite)
    {t : ι → Tone A} (ht : ∀ j, (t j).Good)
    (z) (hw : K.remote.OneSide i w) (g : ι → Driver U V)
    {c : ι → ℝ} (hc : 0 ≤ c) :
    let v := K.motor s.q 1
    let x := K.temp p ∘ t
    let y := fun j => s.turned K v (g j) (c j)
    let r := K.remote.tens (A' := V) w 0
    K.reckoning (p.prod s.place d) f (x+y) (K.remote.tens z r) -
      K.reckoning p f x z ∈ Set.Icc (K.reckoning s.place f y r)
      (B.form (B.rel (∑ j, c j • f j)) * dist v 0 ^ 2) := by
  intro v x y r
  obtain ⟨xn, hx, X⟩ := h.pave_temp p ht
  have o : ConeOpposite v (K.motor s.q (-1)) := h.cart.temp_full_poles s.q
  obtain ⟨q, t, Q⟩ := Dial.exists_calibrated h.bare.one o (K.mean_temp ..)
  let yn n j := s.turned K (q n).calibrated.up (g j) (c j)
  have Y : Tendsto yn atTop (𝓝 y) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    simp only [yn, y, Spur.turned, ← Score2.dilate_eq]
    exact ((Score2.isometry_smul _).continuous.tendsto _).comp
      (tendsto_const_nhds.dilate Q)
  have Z : Tendsto (fun n => xn n + yn n) atTop (𝓝 (x+y)) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    simp only [Pi.add_apply, ← Score2.coneAdd_eq, coneAdd]
    exact tendsto_const_nhds.dilate
      ((tendsto_pi_nhds.mp X j).interp (tendsto_pi_nhds.mp Y j) tendsto_const_nhds)
  have l := (h.reckon_limit (A := A.prod (U.prod V)) (p.prod s.place d)
    b (K.remote.tens z r) Z).sub (h.reckon_limit p b z X)
  constructor
  · have hr : K.remote.OneSide i r := by
      intro b
      change _ ⊗ₑ (0 : State _ V) = _
      rw [hw b, zero_tens_zero]
    refine le_of_tendsto_of_tendsto' (h.reckon_limit s.place b r Y) l fun n =>
      le_sub_iff_add_le'.mpr ?_
    exact T.insert b stairs (hx n) (s.pave_turned h (t n) g hc) hr hc
      (h.turned_ceiling T p s d (t n) z hw g hc)
  · exact le_of_tendsto_of_tendsto' l
      (tendsto_const_nhds.mul ((Q.dist tendsto_const_nhds).pow 2)) fun n =>
        sub_le_iff_le_add'.mpr (h.turned_upper T p s d (t n) b (hx n) z hw g hc)

end Kit.Valid
end OAI.NumberTheory.Langlands.BlochKato
