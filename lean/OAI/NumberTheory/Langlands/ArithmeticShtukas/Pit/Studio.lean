module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.YearLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainRadio

/-!
# Low (hum and anchor) and high (messages)

Common assembly for all the year theorems. To construct a radio:
* give low unary flags (`HumReady`), and single-note **tickets**
  (existence of one flag each for listening to high trajectories).
* each low flag is passed forward along a specified axis to the root system,
  each high flag ticket is directly issued there.
* optionally require landing already in a subsystem.
* get playback against any specialized mission **redeeming** those tickets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit
open LatticeModifications FundamentalCurve EN FieldSetup Supply _root_.Filter Compression WireSys

variable {F : Type} [Field F] [NumberField F]
  {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
  {K : LabelKit} {S : FieldSetup F} {L : T.Lock} {R : RateAtlas K}
  [GenericKit.{0}] [VelocityKit.{0}]

variable {P : Pit S L R} {E : Set P.Mic}
  {U V W : WireSys B.R.N} [U.Complete] [V.Complete] [W.Complete]
  {f : Face} {gear : Gears}

structure Note (S : FieldSetup F) (b : S.clock.Summand) where
  m : Micro
  k : ℝ
  w : PosReal
  M : Lab finiteKit
  z : Msg (S.Idx b) Unit M

variable {b : S.clock.Summand}

abbrev Note.Tape (P : Pit S L R) (V : WireSys B.R.N) [V.Complete] (n : Note S b) :=
  V.Flag (P.staff.wire (R n.w n.M))

abbrev Note.Ripe (n : Note S b) := RipeAt n.m n.k n.z

abbrev Mic.beat (d : P.Mic) (n : Note S b) (t : Traj d.p (S.Idx b)) :
    n.Tape P d.sys := d.hears ((d.choir.sing n.m n.z t).take n.w)

abbrev Note.Close (n : Note S b) (d : P.Mic) (t : Traj d.p (S.Idx b))
    (u : n.Tape P d.sys) :=
  dist u (d.beat n t) ≤ Audition.tolerance n.m * √n.w

abbrev Recorded (i : U.Emb V) {X} (p : V.Flag X) : Prop :=
  ∃ q, i.flag q = p

structure HumReady (E : Set P.Mic) (i : U.Emb V) (axis : L.unary.Emb V) : Prop where
  air : P.audition.Air
  signal : ∀ d ∈ E, ∀ {b} (n : Note S b) t, P.airy d.sys n.w (d.beat n t)
  anchor (M : Lab finiteKit) (w : PosReal) :
    ∃ x, Recorded i (axis.flag x) ∧
      ∀ d ∈ E, d.r.still.flag x = d.hears ((RayBeam.anchors R d.geo M).take w)
  hum (m : Micro) (ι : Type) [Fintype ι] (w : PosReal) :
    ∃ x : L.unary.Flag (P.staff.wire (R w (m.spareLab ι))), Recorded i (axis.flag x) ∧
      ∀ d ∈ E, d.r.still.flag x = d.hears ((m.hum ι).take w)

abbrev Tickets (P : Pit S L R) (V : WireSys B.R.N) [V.Complete] (f : Face) :=
  ∀ (b) (n : Note S b), Trigger S f → n.Tape P V → Prop

def Stocked (i : U.Emb V) (T : Tickets P V f) (N : ℝ) : Prop :=
  ∀ b n τ, N ≤ n.m.M → n.Ripe → ∃ q, Recorded i q ∧ T b n τ q

variable {d : P.Mic} [Subsingleton (Eval d.C)] {y : ℕ → S.QuakeShape}
  {x : Mission W (d.outpost gear) d.scope y}
  {i : U.Emb V} {axis : L.unary.Emb V} {N : ℝ}

def Anchored (axis : L.unary.Emb V) (μ : V.Spec W)
    (x : Mission W (d.outpost gear) d.scope y) : Prop :=
  ∀ X (q : L.unary.Flag X),
    x.crossing.Matched x.U (μ.flag (axis.flag q)) (fun _ => d.r.still.flag q)

def Redeems (μ : V.Spec W) (c : x.Seat f) (n : Note S b)
    (τ : Trigger S f) (q : n.Tape P V) : Prop :=
  ∃ p, x.crossing.Matched x.U (μ.flag q) p ∧
    ∀ᶠ j in x.U.f, P.airy d.sys n.w (p j) ∧
      let t := τ.path (c j) b
      t.Hot n.k → n.Close d t (p j)

omit [Subsingleton (Eval d.C)] in
lemma Note.Close.flutter {n : Note S b} {t u} (h : n.Close d t u) (ready : HumReady E i axis)
    (hd : d ∈ E) (air : P.airy d.sys n.w u) :
    u.Flutter (d.beat n t) (n.m.buzz * n.w) := by
  refine ⟨_, ?_, ready.air.pair air (ready.signal d hd n t)⟩
  rw [Real.coe_toNNReal _ (sq_nonneg _)]
  refine (pow_le_pow_left₀ dist_nonneg h 2).trans ?_
  rw [mul_pow, Real.sq_sqrt n.w.2.le,sq]
  gcongr
  · exact n.w.2.le
  · exact mul_le_of_le_one_right n.m.buzz_pos.le n.m.buzz_le_one

theorem HumReady.radio (ready : HumReady E i axis) (gear : Gears)
    {t : Tickets P V f} {H : Prop} (avail : H → Stocked i t N) :
    ∃ r : Radio S (P.backdrop gear) U f, H →
      ∀ {W : WireSys B.R.N} [W.Complete] (μ : V.Spec W),
      ∀ d ∈ E, ∀ [Subsingleton (Eval d.C)] {y}
        {x : Mission W (d.outpost gear) d.scope y} {c : x.Seat f},
        x.Valid → Anchored axis μ x →
        (∀ b n τ q, n.Ripe → t b n τ q → Redeems μ c n τ q) →
        ((r.along i.spec).along μ).Live x c N := by
  have step b (n : Note S b) τ :
      ∃ q, H → N ≤ n.m.M → n.Ripe → t b n τ (i.flag q) := by
    by_cases h : H ∧ N ≤ n.m.M ∧ n.Ripe
    · obtain ⟨_,⟨q,rfl⟩,ok⟩ := avail h.1 b n τ h.2.1 h.2.2
      exact ⟨q, fun _ _ _ => ok⟩
    exact ⟨0, fun u v w => (h ⟨u,v,w⟩).elim⟩
  choose note good using step
  let r : Radio S (P.backdrop gear) U f := {
    sing := fun m k w b {M} z => note b ⟨m,k,w,M,z⟩
    hum := fun m ι _ w => (ready.hum m ι w).choose_spec.1.choose
    anchor := fun M w => (ready.anchor M w).choose_spec.1.choose
  }
  refine ⟨r, ?_⟩
  intro h W _ μ d hd _ y x c valid low high
  refine ⟨valid, ?_, ?_, ?_⟩
  · intro m hm b M k z hz w τ
    obtain ⟨p,sync,hp⟩ := high b ⟨m,k,w,M,z⟩ τ _ hz (good _ _ τ h hm hz)
    refine ⟨p, sync, ?_⟩
    filter_upwards [hp] with j hj hot using (hj.2 hot).flutter ready hd hj.1
  · intro m ι _ w
    have h := low _ (ready.hum m ι w).choose
    have u := (ready.hum m ι w).choose_spec
    rw [← u.1.choose_spec, u.2 d hd] at h
    exact h
  · intro M w
    have h := low _ (ready.anchor M w).choose
    have u := (ready.anchor M w).choose_spec
    rw [← u.1.choose_spec, u.2 d hd] at h
    exact h

omit [GenericKit] [VelocityKit] in
lemma Recorded.id {X} (p : V.Flag X) : Recorded (.id _) p := by
  refine ⟨p, ?_⟩
  ext; rw [Emb.ge_flag]; rfl

lemma Certified.ready [IsEmpty S.clock.Aux] (cert : P.Certified E) (axis : L.unary.Emb V) :
    HumReady E (.id _) axis := by
  refine ⟨cert.air, ?_, ?_, ?_⟩
  · rintro d hd (_|b) n t
    · exact cert.signal d hd _ _ _ _
    · exfalso; exact isEmptyElim b
  · intro M w
    obtain ⟨x,p⟩ := cert.anchor M w
    exact ⟨_, .id _, p⟩
  · intro m ι _ w
    obtain ⟨x,p⟩ := cert.hum m ι w
    exact ⟨_, .id _, p⟩

/-- Short ticket: a unary flag forecasts, at every Mic, the response for
a given family of trajectories. -/
def Short (E : Set P.Mic) (axis : L.unary.Emb V)
    (read : ∀ d : P.Mic, Traj d.p (S.Idx b) → Prop)
    (n : Note S b) (q : n.Tape P V) : Prop :=
  ∃ z, axis.flag z = q ∧ P.airy L.unary n.w z ∧
    ∀ d ∈ E, ∀ t, read d t → t.Hot n.k → n.Close d t (d.r.still.flag z)

lemma Short.redeems {read : ∀ d : P.Mic, Traj d.p (S.Idx b) → Prop}
    {μ : V.Spec W} {c : x.Seat f} {n : Note S b} {τ : Trigger S f} {q}
    (h : Short E axis read n q)
    (air : P.audition.Air) (hd : d ∈ E) (low : Anchored axis μ x)
    (sees : ∀ᶠ j in x.U.f, read d (τ.path (c j) b)) :
    Redeems μ c n τ q := by
  obtain ⟨z,rfl,a,r⟩ := h
  refine ⟨_, low _ z, ?_⟩
  filter_upwards [sees] with j hj using ⟨air.spec a d.r.still.spec, r d hd _ hj⟩

omit [VelocityKit] in
lemma anchors {μ : L.unary.Spec W}
    (still : ∀ {X} (q : L.unary.pred X),
      x.crossing.rel (μ.sp q) (fun _ => d.r.still.app q)) : Anchored (.id _) μ x := by
  intro X z
  have e : (Emb.id _).flag z = z := by
    ext; rw [Emb.ge_flag]; rfl
  rw [e]
  refine ⟨fun t => ?_, .of_forall fun _ => ?_⟩
  · simp only [Spec.ge_flag, Emb.ge_flag]
    exact still _
  · rw [Spec.law_flag]
    exact d.r.still.spec.law_flag z

theorem Certified.brief [IsEmpty S.clock.Aux] (cert : P.Certified E) (gear : Gears)
    (law : ∀ m : Micro, N ≤ m.M → P.audition.Brief (Mic.ear '' E) m)
    (staff : Trigger S f → S.Batten) (step : ∀ τ, (staff τ).Step) :
    ∃ r : Radio S (P.backdrop gear) L.unary f,
    ∀ {W : WireSys B.R.N} [W.Complete] (μ : L.unary.Spec W),
      ∀ d ∈ E, ∀ [Subsingleton (Eval d.C)] {y}
        (x : Mission W (d.outpost gear) d.scope y) (c : x.Seat f),
        d.Bets μ staff x c → (r.along μ).Live x c N := by
  let t : Tickets P L.unary f
    | none, n, τ => Short (b := none) E (.id _) (fun d => (staff τ).Reads d.scope) n
    | some _, _, _ => fun _ => False
  have stock : Stocked (.id _) t N := by
    rintro (_|b) n τ hm hz
    · obtain ⟨z,a,r⟩ := law n.m hm hz (step τ) n.w
      refine ⟨_, .id _, z, rfl, a, ?_⟩
      exact fun d hd _ hit hot => r d.ear ⟨d,hd,rfl⟩ hit hot.1 hot.2
    · exfalso; exact isEmptyElim b
  obtain ⟨r, play⟩ := (cert.ready (.id _)).radio gear (fun (_ : True) => stock)
  refine ⟨r.along (Emb.id _).spec, ?_⟩
  intro W _ μ d hd _ y x c bet
  have low := anchors bet.still
  apply play trivial μ d hd bet.valid low
  rintro (_|b) n τ q _ h
  · exact Short.redeems h cert.air hd low (bet.reads τ)
  · exfalso; exact isEmptyElim b

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit
