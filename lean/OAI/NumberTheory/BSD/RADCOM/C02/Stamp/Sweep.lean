module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.CommonBids

/-!
# Price session forward sweep

Induct on scale. For every pattern bid the average previous price plus
its toll, switching short to long. Admissibility uses exactly the
mixed-list comparison and admissibility of the previous price
thresholds at each sample. Constants (up to box equivalence) are among
the patterns, with zero toll, so extensions must obey our fixed session,
hence have the same constant prices including taxes. In particular, the
step inequality on moving queries loses nothing to taxes.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open scoped Classical
open OAI.NumberTheory.BSD.RADCOM.Layout

open OAI.NumberTheory.BSD.RADCOM.C02 OAI.NumberTheory.RankCircuits

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

variable {P : Type} [Fintype P] [Nonempty P] {ν : P → ℝ} {R : Rhythm ν}
  {V : Venue R I D} {k : Contact D} {z : Session V.cold k}
  {A E : Type 1} {T : Tour V A E} {i : ℕ}

/-- Expectation at one scale. -/
def avg (R : Rhythm ν) (i : ℕ) (f : ∀ v, R.Sample i v → ℝ) : ℝ :=
  (∑ v, ν v * (R.mean i v).avg (f v)) / R.mass

lemma avg_const (R : Rhythm ν) (i : ℕ) (c : ℝ) : avg R i (fun _ _ => c) = c :=
  R.avg_const i c

omit [Nonempty P] in
lemma avg_add (f g : ∀ v, R.Sample i v → ℝ) :
    avg R i (fun v j => f v j + g v j) = avg R i f + avg R i g := by
  simp [avg,mul_add,Finset.sum_add_distrib,add_div]

lemma avg_mono {f g : ∀ v, R.Sample i v → ℝ} (hf : ∀ v, Mean.Bounded (f v))
    (hg : ∀ v, Mean.Bounded (g v)) (p : ∀ v j, f v j ≤ g v j) : avg R i f ≤ avg R i g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left ((R.mean i v).mono (hf v) (hg v) (p v)) (R.wt_pos v).le)
    R.mass_pos.le

lemma avg_list {X : Type*} (f : ∀ v, R.Sample i v → X → ℝ) (l : List X) :
    avg R i (fun v j => (l.map (f v j)).sum) =
      (l.map fun x => avg R i (fun v j => f v j x)).sum := by
  induction l with
  | nil => exact avg_const ..
  | cons x l ih => simp only [List.map_cons,List.sum_cons,avg_add,ih]

lemma bounded_list {X Y : Type*} (f : Y → X → ℝ) (p : ∀ x, Mean.Bounded (f · x))
    (l : List X) : Mean.Bounded (fun y => (l.map (f y)).sum) := by
  induction l with
  | nil => exact Mean.Bounded.const 0
  | cons x l ih => exact (p x).add ih

variable [ScoreAPI] [WidthAPI] [GetsAPI]

lemma Quest.total_val (q : Quest D) (F : Hand s D) :
    F.val (q.ticket K I).card = ↑(Money.cast s.u q.base + q.total F) := by
  have h := (q.valid S).price_total F
  rw [(q.valid S).pile_eq,q.base_eq] at h
  exact h

lemma total_mono {r : OAI.NumberTheory.HeckeWeil.G.Slots} {x y : QBox r (D.Let L)} (hx : x.Good) (hy : y.Good)
    (p : x ≤ y) {H} (hp : 0 < H) (F : Hand s D) :
    Quest.total ⟨⟨L,r,x,hx⟩,H,hp⟩ F ≤ Quest.total ⟨⟨L,r,y,hy⟩,H,hp⟩ F := by
  let q : Quest D := ⟨⟨L,r,x,hx⟩,H,hp⟩
  let t : Quest D := ⟨⟨L,r,y,hy⟩,H,hp⟩
  change q.total F ≤ t.total F
  refine Money.le_of_eps (fun ε hε => ?_)
  have e : x ≤ y.shift 0 := by
    rwa [show y.shift 0 = y from by cases y; simp [QBox.shift]]
  have h : F.val (q.ticket K I).card ≤ F.val (t.ticket K I).card +
      ↑(s.mkMoney (fun _ => ε)) :=
    F.cheaper (q.valid S).card_caged (t.valid S).card_caged (c := fun _ => ε)
    ((QBox.eventually_push S e hε).mono (fun i hi => hi.contract_cheaper (S.na i) _ _ _))
  rwa [q.total_val, t.total_val, s.mkMoney_const, ← WithBot.coe_add, WithBot.coe_le_coe,
    add_assoc, show t.base = q.base from rfl, add_le_add_iff_left] at h

lemma Ticket.GoodList.bounded {l : List (Ticket D K I)} (p : GoodList S l) (a : ℝ) :
    Mean.Bounded (phi (S := S) a l) := by
  obtain ⟨B,h⟩ := (p.regular a).bounded
  exact ⟨B,fun s => le_of_tendsto ((p.regular a).tendsto s).abs
    ((s.eventually_fst.mpr h).mono fun t ht => ht _)⟩

omit [ScoreAPI] [WidthAPI] [GetsAPI] [Nonempty P] in
lemma Tour.Ready.ticket (h : T.Ready) (long : Bool) (i v x) :
    ∃ b, (T.ticket long i v x).Valid (V.w i v).setup b := by
  cases x with
  | fixed a H hp => exact ⟨_, (Quest.valid ⟨T.constRC a,H,hp⟩ _)⟩
  | move e t j =>
    obtain ⟨_,_,p⟩ := h.valid e
    refine ⟨_, (p i v).ticket (T.clock.j_pos j) ?_⟩
    cases long
    · exact T.clock.t_pos _
    · exact T.clock.l_pos _ _

structure Band (V : Venue R I D) {k : Contact D} (z : Session V.cold k) (i : ℕ) where
  hand : ∀ v j, Hand (V.spec i v j) D
  holds : ∀ v j, z.Holds (hand v j)

namespace Band

variable (b : Band V z i) (T)

def adj (long : Bool) (v : P) (j : R.Sample i v) (x : Pattern A E) : ℝ :=
  (T.ticket long i v x).adjusted (b.hand v j)

def price (long : Bool) (v : P) (j : R.Sample i v) (x : Pattern A E) : ℝ :=
  b.adj T long v j x + z.tax (T.ticket long i v x).L

def nextPrice (x : Pattern A E) := avg R i (fun v j => b.price T false v j x) + T.toll i x

omit [Fintype P] [Nonempty P] in
lemma total (long : Bool) (v j x) :
    (T.ticket long i v x).total (b.hand v j) =
      Money.cast (V.spec i v j).u (b.price T long v j x) := by
  rw [price,map_add,← (b.holds v j).tax]
  rfl

lemma nextPrice_fixed (a : A) (H : ℝ) (hp : 0 < H) :
    b.nextPrice T (.fixed a H hp) = z.quote ⟨T.constRC a,H,hp⟩ := by
  have e : ∀ v j, b.price T false v j (.fixed a H hp) = _ :=
    fun v j => (b.holds v j).adjusted ⟨T.constRC a,H,hp⟩
  simp [nextPrice,e,avg_const,Tour.toll]

variable {T}

omit [Nonempty P] in
lemma adj_bounded (h : T.Ready) (long : Bool) (v x) :
    Mean.Bounded (fun j => b.adj T long v j x) :=
  (h.ticket long i v x).imp fun _ p _ => p.abs_adjusted _

omit [Nonempty P] in
lemma phi (h : T.Ready) (long : Bool) (v j l) :
    T.phi long z.a l ⟨i,v,j⟩ ≤ (l.map (b.price T long v j)).sum := by
  refine (Ticket.admissible_iff _ (h.ticket long i v) _ _ _).mp
    ((b.holds v j).step.admissible ?_) l
  rintro _ ⟨x,rfl⟩
  obtain ⟨_,p⟩ := h.ticket long i v x
  exact (p.accept ..).mpr (b.total ..).le

lemma admissible (h : T.Ready) (v j) :
    ((V.spec (i+1) v j).raw D).Admissible z.a
      (Set.range fun x => (T.ticket true (i+1) v x).bid _ (b.nextPrice T x)) := by
  rw [Ticket.admissible_iff _ (h.ticket true _ _)]
  intro l
  apply (h.compare _ z.pos l i v j).trans
  unfold nextPrice
  rw [List.sum_map_add, ← avg_list, add_le_add_iff_right]
  refine avg_mono ?_ ?_ (fun v j => b.phi h false v j l)
  · intro v
    have p : Ticket.GoodList (V.w i v).setup (l.map (T.ticket false i v)) := by
      intro t ht
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
      exact h.ticket false _ _ _
    exact (p.bounded z.a).comp (V.spec i v)
  · exact fun v => bounded_list _ (fun x => (b.adj_bounded h false v x).add (.const _)) l

/-- Upper bounds on fixed patterns imply respecting every constant offer. -/
lemma respects (h : T.Ready) (F : Hand s D)
    (upper : ∀ a H hp, Quest.total ⟨T.constRC a,H,hp⟩ F ≤
      Money.cast s.u (b.nextPrice T (.fixed a H hp)))
    (o : Offer D) (ho : o ∈ z.m) :
    o.q.total F ≤ Money.cast s.u o.v := by
  let v := Classical.arbitrary P
  obtain ⟨j⟩ := (R.mean i v).nonempty
  obtain ⟨⟨⟨L,r,x,hx⟩,H,hp⟩,val⟩ := o
  obtain ⟨y,hy,p,q,a,e⟩ := h.covers ⟨L,r,x,hx⟩

  specialize upper a H hp
  rw [nextPrice_fixed,e] at upper
  refine (total_mono hx hy p hp F).trans (upper.trans (Money.cast_le.mpr ?_))
  rw [← Money.cast_le (U := (V.spec i v j).u), ← (b.holds v j).total]
  exact (total_mono hy hx q hp _).trans
    ((b.holds v j).upper ⟨⟨⟨L,r,x,hx⟩,H,hp⟩,val⟩ ho)

variable [SliceAPI] [FanBound]

lemma next (hc : V.Common) (h : T.Ready) :
    ∃ d : Band V z (i+1), ∀ v j x, d.price T true v j x ≤ b.nextPrice T x := by
  choose F step ok using fun v j => (b.admissible h v j).extend
    (Hand.stage_raw _ _ z.pos) (by
      intro n sub full L
      obtain ⟨_,_,_,_,a,e⟩ := h.covers (QRC.identity D L)
      let x := Pattern.fixed (E := E) a 1 one_pos
      obtain ⟨_,p⟩ := h.ticket true (i+1) v x
      have eq : (T.ticket true (i+1) v x).L = L :=
        congrArg QRC.L e
      rw [← eq]
      exact p.fund full (sub (Set.mem_range_self x)))
  have upper v j x : (T.ticket true (i+1) v x).total (F v j) ≤
      Money.cast _ (b.nextPrice T x) :=
    ((h.ticket true _ _ x).choose_spec.accept ..).mp (ok v j _ (Set.mem_range_self x))
  let d : Band V z (i+1) := ⟨F, fun v j => ⟨hc _ _ _,step v j,
    b.respects h _ (fun a H hp => upper v j (.fixed a H hp))⟩⟩

  refine ⟨d,fun v j x => ?_⟩
  rw [← Money.cast_le (U := (V.spec (i+1) v j).u), ← d.total]
  exact upper ..

end Band

structure Sweep (T : Tour V A E) (k : Contact D) where
  z : Session V.cold k
  band (i : ℕ) : Band V z i
  step (i v j x) : (band (i+1)).price T true v j x ≤ (band i).nextPrice T x

lemma Sweep.make [SliceAPI] [FanBound] (hc : V.Common) (h : T.Ready)
    (k : Contact D) {a : ℝ} (ha : 0 < a) :
    ∃ g : Sweep T k, g.z.a = a := by
  let v := Classical.arbitrary P
  obtain ⟨j⟩ := (R.mean 0 v).nonempty
  obtain ⟨z,e⟩ := Session.make (hc 0 v j) k ha
  choose F hF using fun v j => z.first (hc 0 v j)
  choose next ok using fun (i) (b : Band V z i) => b.next hc h
  let g : ∀ i, Band V z i := Nat.rec ⟨F,hF⟩ next
  exact ⟨⟨z,g,fun i => ok i (g i)⟩,e⟩

omit [WidthAPI] [GetsAPI] in
lemma Sweep.adj (h : T.Ready) (g : Sweep T k) (i v j x) :
    (g.band (i+1)).adj T true v j x ≤
      avg R i (fun w j' => (g.band i).adj T false w j' x) + T.toll i x := by
  have p := g.step i v j x
  have e : ∀ w, (T.ticket false i w x).L = (T.ticket true (i+1) v x).L := by
    intro w; cases x with
    | fixed => rfl
    | move => exact h.same_layout ..
  unfold Band.nextPrice Band.price at p
  rw [avg_add] at p
  simp_rw [e] at p
  rwa [avg_const,add_right_comm (avg ..), add_le_add_iff_right] at p

end OAI.NumberTheory.BSD.RADCOM.Stamp
