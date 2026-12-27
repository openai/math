module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops.Duets
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Box

/-!
# Box tunes and assembly
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops

open _root_.Filter Filter Topology MeasureTheory Approx Model P2

namespace Frame

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
  (F : Frame p K) {M : ℕ} [NeZero M]

open NumberField

lemma cube (x : Letter K M) :
    InCube (RingOfIntegers.basis K) M (readLetter K M x) := by
  intro i
  change coef K (readLetter K M x) i ∈ _
  rw [coef_readLetter]
  exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (ZMod.val_lt _)⟩

lemma size :
    Real.log (Nat.card (Letter K M)) = Module.finrank ℚ K * Real.log M := by
  rw [Letter, Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card,card_idx,
    Nat.cast_pow,Real.log_pow]

def Deep (M : ℕ) := p.val ^ F.m ∣ M

variable {X Y : Reel Temp (CPlus p) (Letter K M)} {a b : ℝ} {R : ℕ+}

lemma price (d : F.Deep M) {u x}
    (h : BoxOp (F.box north) (readLetter K M) X u x) :
    Price X ((F.box north).area M x) := by
  intro _ l
  rw [← Zoom.play_id_zero]
  exact ⟨h.good_alone l 0,h.price_alone l 0 ⟨NeZero.pos _,d⟩ cube size⟩

omit [NeZero M] in
lemma as_is (h : F.Lit a R X) :
    BoxOp (F.box north) (readLetter K M) X 0 (F.flag north a R) := by
  specialize h (.refl ..)
  change BoxOp _ _ (Reel.map (fun _ => Space.map id) X) _ _ at h
  rwa [show (Space.map id : Point → Point) = id from funext Space.map_id,Reel.map_id] at h

lemma price_pair (d : F.Deep M) (ha : F.Lit a R X) (hb : F.Lit b R Y) (H : ℝ) :
    Price (X * Reel.shift (fun _ => H • (east:Base)) Y)
      (∫ q, Collar.peak ((F.box north).γ M) F.m a b (F.pane R).ψ H
        (horizontal north q) (horizontal east q) ∂F.collar.shell north) := by
  refine (F.price d ((F.as_is ha).mul ((F.as_is hb).shift _))).congr ?_
  refine integral_congr_ae (.of_forall fun q => ?_)
  simp [flag,Collar.peak,max_comm (0:ℝ)]
  rfl

omit [NumberField K] in
lemma pulse (R) : Collar.Pulse (F.pane R).ψ := Tent.pulse _

omit [NumberField K] in
lemma limit :
    Tendsto (fun R => F.collar.square (F.pane R).ψ) atTop (𝓝 F.B.len) := by
  rw [← F.B.band_len]
  refine F.collar.square_limit F.pulse F.B.asBand ?_ (fun R => (F.pane R).off) (sharpens _)
  intro r hr
  rw [Collar.strip,_root_.Set.mem_ofPred_eq,abs_of_pos (F.B.a_pos.trans hr.1)]
  exact ⟨hr.1,hr.2.trans (F.B.b_lt p)⟩

lemma earn (d : F.Deep M) {x y : Loop (CPlus p) (Letter K M)}
    (hx : F.Ready a x) (hy : F.Ready b y) :
    x.Earn y (F.m * (a-b)^2 * F.B.len) := by
  have sz : Real.log (Nat.card (Letter K M)) =
      ((F.box north).γ M + F.m) * Real.log p := by
    rw [size,← div_mul_cancel₀ (_ * Real.log M) (Model.log_pos p).ne',
      ← (F.box north).gamma_add]
    rfl
  refine ⟨_, F.limit.const_mul _, fun R => ?_⟩
  rw [sz]
  refine ⟨_, ?_, F.collar.ray_expands _ F.m a b north_east (F.pulse R)⟩
  intro H _
  obtain ⟨_,xa,ex⟩ := hx R
  obtain ⟨_,yb,ey⟩ := hy R
  rw [Loop.meet,ex,ey]
  exact ((F.price_pair d xa yb H).coin_pair _ _).congr (by unfold credit; ring)

end Frame

open Sync H2
open P2.Count (Scale)
variable {σ : Scale} {F : Level} {S : Finset (FPlace F)}

namespace BandTune

variable (r : Request σ F) (M : Radix σ) (v : FPlace F)

abbrev frame (n : ℕ) : Frame v.p r.s.K :=
  ⟨r.B,r.s.branch v,rounds σ r.B.h n⟩

abbrev read (t : ℝ) (n : ℕ) : r.reel M n → r.pad v t n :=
  Frame.readPage (r.c n) v.p (rounds σ (r.margin v t) n)

abbrev One (n : ℕ) :=
  Loop (CPlus v.p) (Model.Letter r.s.K (M n))

abbrev copy (n) (x : One r M v n) : Loop (CPlus v.p) (r.reel M n) :=
  Loop.pi fun _ => x

def Partner (t : ℝ) (n : ℕ) (x : One r M v n) : Prop :=
  ∃ y, Portrays y (σ.k n) ((r.mask v t).val n) ∧
    ((copy r M v n x).Act → y.Act → Link (copy r M v n x) y (read r M v t n))

lemma acquire {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ∃ x, (frame r v n).Ready (σ.k n * t) x ∧ Partner r M v t n x :=
  (frame r v n).duet _ _ (mul_pos (kpos ..) ht).le (Wash.dip_le _ le_rfl n)

def solo (t : ℝ) (n) : One r M v n :=
  if h : 0 < t then (acquire r M v h n).choose else 0

lemma zero (n) : solo r M v 0 n = 0 := by simp [solo]

lemma partner {t : ℝ} (ht : 0 < t) (n) : Partner r M v t n (solo r M v t n) := by
  rw [solo,_root_.dite_eq_left ht]
  exact (acquire r M v ht n).choose_spec.2

lemma ready {t : ℝ} (ht : 0 ≤ t) (n) :
    (frame r v n).Ready (σ.k n * t) (solo r M v t n) := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero,mul_zero]; exact Frame.ready_zero _
  rw [solo,_root_.dite_eq_left ht]
  exact (acquire r M v ht n).choose_spec.1

def tune (t : ℝ) : Leaves v.p (r.reel M) :=
  fun n => copy r M v n (solo r M v t n)

def pace (n : ℕ) : ℝ :=
  Nat.card (r.c n) * (rounds σ r.B.h n * (σ.k n : ℝ)^2 * r.B.len)

lemma phrase (n) (d : (frame r v n).Deep (M n)) :
    Loop.Phrase (fun t => tune r M v t n) (pace r n) := by
  refine Loop.Phrase.copy (x := fun t => solo r M v t n)
    (g := rounds σ r.B.h n * (σ.k n : ℝ)^2 * r.B.len) ⟨zero ..,?_⟩ (r.c n)
  intro t u ht hu
  rw [mul_right_comm _ r.B.len,mul_assoc _ ((σ.k n : ℝ)^2),← mul_pow,mul_sub]
  exact (frame r v n).earn d (ready r M v ht n) (ready r M v hu n)

lemma limit :
    Tendsto (fun n => power σ n (pace r n)) σ.f (𝓝 r.rank) := by
  apply (r.c.tendsto.mul ((rounds_tendsto σ r.B.pos.le).mul_const r.B.len)).congr
  intro n
  have kn := kpos σ n
  have sn := σ.s_pos n
  rw [pace,power,Nat.card_eq_fintype_card,Count.Index.card]
  field_simp

def score (S : Finset (FPlace F)) : Score S (tag (r.reel M)) :=
  fun v t => edition (tune r M v.val t)

variable {r M} (d : DeepBox S r.B M)

lemma song (d : DeepBox S r.B M) : Song (score r M S) r.rank :=
  ⟨pace r,fun v => edition_melody fun n => phrase r M v.val n (d v n),limit r⟩

include d in
lemma sends_zero (v : S) (z : Site v.val) {t} (ht : 0 ≤ t) :
    (assignment σ F).emits (trail (score r M S) v z t)
      (fun _ => id) (trail (anchors S _) v z 0) := by
  rw [anchor_zero]
  exact control_zero_play σ z
    (Edition.act z ((phrase r M v.val _ (d v _)).act ht)) (fun _ => Equiv.addRight)

include d in
lemma sends_digit (v : S) (z : Site v.val) {t} (ht : 0 < t) :
    (assignment σ F).emits (trail (score r M S) v z t)
      (r.readTag v.val M t) (page v z (r.mask v.val t)) := by
  choose y hy g using partner r M v.val ht
  have ya := Portrays.act ((r.mask v.val t).dies z.n) (kpos σ _) (hy z.n)
  rw [page_eq v z _ y (hy z.n)]
  have a := (phrase r M v.val z.n (d v _)).act ht.le
  exact Edition.emit z a (f := read r M v.val t) ya (g z.n a ya)

private lemma amplify {p : Nat.Primes} {D E I J : Type} [Fintype I] [Fintype J]
    (e : E ≃ (I → D)) {x : Loop (CPlus p) D} {Y} {a : ℝ} {R}
    (h : x.reel R = Y * coin a) (t) :
    ∃ c, (Loop.pi fun _ : J => (Loop.pi fun _ => x).pull e).reel R t =
      (∏ j, ∏ i, Factor.pull (fun u => e (u j) i) (Y t)) * Factor.cash c := by
  simp only [Loop.reel_pi,Loop.reel_pull,h,map_mul,pull_coin,map_prod,
    Reel.pull_pull,Finset.prod_mul_distrib,Finset.prod_const,← coin_nsmul]
  simp only [Pi.mul_apply,Finset.prod_apply]
  exact ⟨_,rfl⟩

lemma tape (r : Request σ F) (M : Radix σ) (S : Finset (FPlace F)) :
    BoxTape r.s r.c (panel r.B) M (wagon (score r M S)) := by
  intro i
  let e : tag (r.reel M) i.n ≃ (_ → _) := (enc (r.reel M) i.n).symm.toEquiv
  refine ⟨fun _ => Equiv.piCongrRight (fun _ => e), fun t ht v => ?_⟩
  obtain ⟨Y,h,g⟩ := ready r M v.val ht.le i.n i.R
  exact ⟨Y,h,amplify (J := Fin i.N) e g⟩

include d in
lemma gen (ne : S.Nonempty) {t} (h : Covers t) :
    Gen (trail (score r M S)) (r.price t M.width) :=
  h ne (song d).fit (sharpens _) d (tape r M S) r.generators

end BandTune

def widen (M N : Radix σ) : Radix σ where
  val n := M n * N n
  pos n := Nat.mul_pos (M.pos n) (N.pos n)
  width := M.width + N.width
  tendsto := (M.tendsto.add N.tendsto).congr fun _ => by
    rw [Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr (NeZero.ne _))
      (Nat.cast_ne_zero.mpr (NeZero.ne _)),add_div]

lemma depth (σ : Scale) (B : FreqBox) (w : ℝ) (S : Finset (FPlace F)) :
    ∃ M : Radix σ, w ≤ M.width ∧ DeepBox S B M := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨.standard σ w,le_posPart _,fun v => False.elim (Finset.notMem_empty _ v.property)⟩
  | insert v S _ ih =>
    obtain ⟨M,h,d⟩ := ih
    let N := pRadix σ v.p B.h
    refine ⟨widen M N,h.trans (le_add_of_nonneg_right N.nonneg),?_⟩
    rintro ⟨u,hu⟩ n
    rcases Finset.mem_insert.mp hu with rfl|hu
    · exact dvd_mul_left (N n) (M n)
    · exact dvd_mul_of_dvd_left (d ⟨_,hu⟩ n) _


theorem assemble :
    ∃ t : Tariff, ∀ (σ : Scale) (F : Level) (S : Finset (FPlace F)),
      S.Nonempty → Nonempty (Portfolio t σ F S) := by
  obtain ⟨t,h⟩ := exists_covers
  refine ⟨t, fun σ F S ne => ⟨{
    anchor := fun A => trail (anchors S A)
    coil := fun _ z => chorus_coil σ z σ
    anchor_law := fun A => (anchor_song S A).law
    anchor_gen := anchor_gen S
    page := fun v z _ f => page v z f
    page_vol := fun v z _ f => page_vol v z f
    page_dist := fun v _ f => page_dist v f
    page_full := fun v z _ d => page_full v z d
    page_emit := fun v z _ _ f => page_emit v z f
    box := ?_
  }⟩⟩
  intro r w
  obtain ⟨M,wM,d⟩ := depth σ r.B w S
  exact ⟨M,wM,trail (BandTune.score r M S),
    (BandTune.song d).law,BandTune.gen d ne h,
    fun v z _ hp => ⟨BandTune.sends_zero d v z hp.le,BandTune.sends_digit d v z hp⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops
