module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Pass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Bins
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Bridge

/-!
# Comparing literal readings to explicit tag prices

For any Reader satisfying Law. This argument does not require knowing how the reader
was constructed or having scaling factors in the coefficient field.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal

open OC Filter

open Classical

variable {s : Scale}

structure Stencil (X : Space s) where
  Color : Type
  [finite : Finite Color]
  color : ∀ k, X.basis k → Color
  fee : Color → ℝ

attribute [instance] Stencil.finite

abbrev Pattern (A : Bundle s) := ∀ i, Stencil (A.wire i)

variable {F : Type} [CommRing F] {p : Budget s F}
variable {N L : Type} {T U : Tag N}
variable {D : ProbeData.{1}} {r : Reader s F N D}
variable {A B A' B' C : Bundle s}
variable [Finite L]

namespace Pattern

variable (x : Pattern A)

abbrev tag (N : Type) : Tag N :=
  .pi fun i => .single (0,A.time i) (x i).fee

def color (k) (a : A.Row k) (i) : (x i).Color :=
  (x i).color k (A.tuple k a i)

def Fine (ε : ℝ) : Prop :=
  ∀ i, ∀ᶠ k in s.U, ∀ a, |(x i).fee ((x i).color k a) - (A.scores i).val k a| ≤ ε

theorem exists_fine (A : Bundle s) {ε : ℝ} (h : 0 < ε) : ∃ x : Pattern A, x.Fine ε := by
  let b := fun i => (exists_bins (fun _ : Unit => A.scores i) h).some
  refine ⟨fun i => { (b i) with fee := (b i).lo () }, fun i =>
    ((b i).good ()).mono fun k hk a => ?_⟩
  obtain ⟨l,u⟩ := hk a
  rw [abs_le]
  dsimp
  constructor <;> linarith

theorem Fine_bound {ε : ℝ} (h : x.Fine ε) (N : Type) :
    ∀ᶠ k in s.U, ∀ a, |(x.tag N).score (x.color k a) - A.score k a| ≤
      Nat.card A.Slot * ε := by
  let := Fintype.ofFinite A.Slot
  filter_upwards [eventually_all.mpr h] with k hk a
  rw [Bundle.score, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun i _ => hk i _)).trans ?_)
  simp [Nat.card_eq_fintype_card]

abbrev blank (N : Type) : Tag N :=
  { x.tag N with score := fun _ => 0, ok := .const _ }

def stamp (N : Type) : (x.blank N).Val → Block F A A :=
  fun t k b a => if b = a ∧ t = x.color k b then 1 else 0

end Pattern

namespace Reader.Law

abbrev Cheap (p : Budget s F) (r : Reader s F N D) (A B : Bundle s) (T : Tag N)
    (f : Entries F L A B T) : Prop :=
  Valid p A B T f ∧ r.read A B T f ≤ 1

variable (h : r.Law p)
include h

theorem cheap_reindex {f : Entries F L A B T} (hf : Cheap p r A B T f)
    (i : Iso A' A) (j : Iso B' B) (e : U.Val ≃ T.Val)
    (fmt : ∀ x u v, T.fmt.eqAt x (e u) (e v) → U.fmt.eqAt x u v)
    (score : ∀ u, U.score u = T.score (e u))
    {g : Entries F L A' B' U}
    (hg : ∀ l u k b a, g l u k b a = f l (e u) k (j.row k b) (i.row k a)) :
    Cheap p r A' B' U g := by
  obtain ⟨v,E⟩ := h.squeeze_equiv hf.1 i.route j.route (U := U) (g := g) e fmt
    (fun l u => .of_forall (hg l u)) (fun _ u => .of_forall fun k b a _ => add_le_add
      (add_le_add (i.score k a).ge (j.score k b).ge) (score u).le)
  exact ⟨v,E.trans hf.2⟩

theorem stamp_at (x : Pattern A) {t} (ha : A.At t) :
    Cheap p r A.opp A (x.blank N) (fun _ : L => x.stamp N) := by
  refine h.cheap_reindex (U := x.blank N) (h.instant_cheap (A := A.opp) ha ha rfl
    (x.blank N).score (x.stamp N) ?_ ?_ L)
    (.refl _) (.refl _) (.refl _) ?_ (fun _ => rfl) (fun _ _ _ _ _ => rfl)
  · intro i k b a
    unfold Pattern.stamp
    split <;> simp
  · refine .of_forall fun k i b a ne => ?_
    obtain ⟨rfl,rfl⟩ : b = a ∧ i = x.color k b :=
      of_not_not fun e => ne (ite_eq_right e)
    rw [Bundle.score_opp,neg_add_cancel,zero_add]
  · intro y u v e i
    refine (Tags.single_eqAt ..).mpr fun hy => ?_
    rw [ha i] at hy
    have uv : u = v := (Tags.single_eqAt ..).mp e hy
    rw [uv]

theorem stamp_post (x : Pattern A) :
    Cheap p r A.opp A (x.blank N) (fun _ : L => x.stamp N) := by
  induction A using Bundle.fold with
  | one => exact h.stamp_at x (t := 0) fun i => Empty.elim i
  | leaf => exact h.stamp_at x fun _ => rfl
  | pair A B ih jh =>
    let y : Pattern A := fun i => x (.inl i)
    let z : Pattern B := fun j => x (.inr j)
    let e : (x.blank N).Val ≃ (y.blank N).Val × (z.blank N).Val :=
      Equiv.sumPiEquivProdPi (fun i => (x i).Color)
    obtain ⟨v,c⟩ := ih y
    obtain ⟨w,d⟩ := jh z
    refine h.cheap_reindex ⟨v.tensor w, (h.tensor v w).trans_le
      ((mul_le_mul' c d).trans (one_mul _).le)⟩
      (.oppPair ..) (.refl _) e ?_ (fun _ => (zero_add _).symm) ?_
    · rintro u v w E (i|j)
      · exact E.1 i
      · exact E.2 j
    · rintro l t k ⟨b,b'⟩ ⟨a,a'⟩
      have hc : e (x.color k (b,b')) = (y.color k b,z.color k b') := rfl
      change x.stamp N t k (b,b') (a,a') =
        y.stamp N (e t).1 k b a * z.stamp N (e t).2 k b' a'
      unfold Pattern.stamp
      rw [← e.injective.eq_iff, hc]
      simp only [Prod.ext_iff, ite_mul, zero_mul, one_mul, ← ite_and]
      refine if_congr ?_ (by simp) (by simp)
      tauto
  | iso A B i ih =>
    let y : Pattern B := fun j =>
      { Color := (x (i.slot j)).Color
        fee := (x (i.slot j)).fee
        color := fun k b => (x (i.slot j)).color k ((i.wire k j).symm b) }
    let e := (Equiv.piCongrLeft (fun j => (x j).Color) i.slot).symm
    refine h.cheap_reindex (ih y) i.opp i e ?_ (fun _ => rfl) ?_
    · intro u v w E a
      obtain ⟨j,rfl⟩ := i.slot.surjective a
      refine (Tags.single_eqAt ..).mpr fun eq => ?_
      rw [i.time] at eq
      exact (Tags.single_eqAt ..).mp (E j) eq
    · intro l t k b a
      have hc : y.color k (i.row k b) = e (x.color k b) := by
        funext j
        simp [Pattern.color, y, i.reads, e]
      unfold Pattern.stamp
      rw [hc]
      refine if_congr ?_ (by simp) (by simp)
      exact and_congr (i.row k).injective.eq_iff.symm e.injective.eq_iff.symm

theorem stamp_pre (x : Pattern A) :
    Cheap p r A A.opp (x.blank N) (fun _ : L => x.stamp N) :=
  h.cheap_reindex (h.stamp_post (A := A.opp) x) (.symm (.oppOpp _)) (.refl _)
    (.refl _) (fun _ _ _ => id) (fun _ => rfl) (fun _ _ _ _ _ => rfl)

end Reader.Law

open Pattern

/-- Add bin tags at each slot (parenthesized: (input tags, original tags),
output tags), keeping only the matching entries. -/
def sticker (x : Pattern A) (y : Pattern B) (T : Tag N) (f : Entries F L A B T) :
    Entries F L A B ((x.tag N ⊗ₜₛ T) ⊗ₜₛ y.tag N) :=
  fun l t k b a => if t.1.1 = x.color k a ∧ t.2 = y.color k b then f l t.1.2 k b a else 0

namespace Reader.Law

variable (h : r.Law p)
include h
variable {f : Entries F L A B T}

theorem sticker_blank (x : Pattern A) (y : Pattern B) (hf : Valid p A B T f) :
    let U := (x.blank N ⊗ₜₛ T) ⊗ₜₛ y.blank N
    Valid p A B U (sticker x y T f) ∧
      r.read A B U (sticker x y T f) = r.read A B T f := by
  intro U
  obtain ⟨v,c⟩ := h.stamp_pre (L := L) x
  obtain ⟨w,d⟩ := h.stamp_post (L := L) y
  obtain ⟨v',e⟩ := h.seqOpp v hf
  have cheap := (h.seq v' w).trans (mul_le_mul' (e.trans (mul_le_mul' c le_rfl)) d)
  rw [one_mul,mul_one] at cheap
  have e' : sticker x y T f = fun l t k b a =>
      ∑ᶠ b', y.stamp N t.2 k b b' *
        ∑ᶠ a', f l t.1.2 k b' a' * x.stamp N t.1.1 k a' a := by
    funext l t k b a
    rw [finsum_eq_single _ b, finsum_eq_single _ a]
    · by_cases h : t.1.1 = x.color k a <;> simp [sticker, stamp, h]
    · intro a' ne; simp [stamp, ne]
    · intro b' ne; simp [stamp, ne.symm]
  have vu : Valid p A B U (sticker x y T f) := e' ▸ v'.seq w
  refine ⟨vu, le_antisymm (e' ▸ cheap)
    (h.squeeze_tag vu (fun t => some t.1.2) (fun _ => True) ⟨?_,?_⟩
      (fun _ _ => .of_forall fun _ _ _ _ => trivial) ?_ ?_).2⟩
  · intros; contradiction
  · rintro _ _ _ _ _ _ ⟨⟩ ⟨⟩ _ e; exact e.1.2
  · rintro t _ _ ⟨⟩; change _ ≤ 0 + _ + 0; simp
  · intro l t
    refine .of_forall fun k b a => ?_
    rw [finsum_eq_single _ ((x.color k a,t),y.color k b)]
    · simp [sticker]
    · rintro ⟨⟨i,u⟩,j⟩ ne
      unfold sticker
      split_ifs with hu h
      · exact (ne (Prod.ext (Prod.ext h.1 (Option.some.inj hu)) h.2)).elim
      · rfl
      · rfl

end Reader.Law

abbrev Tags.reprice (T : Tag N) (c : {v // T.fmt.LocalSum v}) : Tag N :=
  { T with score := c.1, ok := c.2 }

namespace Reader.Law

variable (h : r.Law p)
include h
variable {f : Entries F L A B T}

theorem repriced (hf : Valid p A B T f) (a b c) (δ : ℝ)
    (score : ∀ l t, ∀ᶠ k in s.U, ∀ j i, f l t k j i ≠ 0 →
      (A.rescore a).score k i + (B.rescore b).score k j + (T.reprice c).score t ≤
        A.score k i + B.score k j + T.score t + δ) :
    r.read (A.rescore a) (B.rescore b) (T.reprice c) f ≤ (r.read A B T f).shift δ := by
  have := h.thin hf (.rescore A a) (.rescore B b) (U := T.reprice c)
    (fun t => some t) (fun _ => True) ⟨?_,?_⟩
    (fun _ _ => .of_forall fun _ _ _ _ => trivial) δ ?_
  · have E (u : T.Val) (g : T.Val → F) :
        (∑ᶠ t, if t = u then g t else 0) = g u := by
      rw [finsum_eq_single _ u (fun _ n => ite_eq_right n), ite_eq_left rfl]
    simp only [Option.some.injEq, E] at this
    exact this
  · intros; contradiction
  · rintro _ _ _ _ _ _ ⟨⟩ ⟨⟩ _ e; exact e
  · rintro _ hr l t _ ⟨⟩
    exact (score l t).mono fun _ h _ _ ne => (h _ _ ne).trans (add_le_add le_rfl hr.le)

end Reader.Law

abbrev arrayTag (x : Pattern A) (y : Pattern B) (T : Tag N) : Tag N :=
  (x.tag N ⊗ₜₛ T) ⊗ₜₛ y.tag N

theorem Reader.Law.price_sticker (h : r.Law p) (A B : Slots s) (c d)
    {f : Entries F L ((Bundle.ofSlots A).rescore c) ((Bundle.ofSlots B).rescore d) T}
    (hf : Valid p ((Bundle.ofSlots A).rescore c) ((Bundle.ofSlots B).rescore d) T f)
    (x : Pattern ((Bundle.ofSlots A).rescore c)) (y : Pattern ((Bundle.ofSlots B).rescore d))
    {ε : ℝ} (hx : x.Fine ε) (hy : y.Fine ε) :
    let U := arrayTag x y T
    let read := r.read ((Bundle.ofSlots A).rescore c) ((Bundle.ofSlots B).rescore d) T f
    let tk := r.read (.ofSlots A) (.ofSlots B) U (sticker x y T f)
    let δ := (Nat.card A.wire.pos + (Nat.card B.wire.pos : ℝ)) * ε
    Valid p (.ofSlots A) (.ofSlots B) U (sticker x y T f) ∧
      tk ≤ read.shift δ ∧ read ≤ tk.shift δ := by
  intro U read tk δ
  obtain ⟨v,e⟩ := h.sticker_blank x y hf
  have w : Valid p (.ofSlots A) (.ofSlots B) U (sticker x y T f) :=
    ⟨v.grade, fun l t => (v.runs l t).rescore _ _⟩
  unfold read
  rw [← e]
  let T' := (x.blank N ⊗ₜₛ T) ⊗ₜₛ y.blank N
  refine ⟨w, h.repriced v
    (Bundle.ofSlots A).scores (Bundle.ofSlots B).scores ⟨U.score,U.ok⟩ δ ?_,
    h.repriced w c d ⟨T'.score,T'.ok⟩ δ ?_⟩
  all_goals
    rintro l ⟨⟨a,t⟩,b⟩
    filter_upwards [x.Fine_bound hx N, y.Fine_bound hy N] with k x' y' j i ne
    obtain ⟨rfl,rfl⟩ : a = x.color k i ∧ b = y.color k j :=
      of_not_not fun e => ne (ite_eq_right e)
    obtain ⟨x₀,x₁⟩ := abs_le.mp (x' i)
    obtain ⟨y₀,y₁⟩ := abs_le.mp (y' j)
    let s := (Bundle.ofSlots A).score k i + (Bundle.ofSlots B).score k j +
      ((x.tag N).score (x.color k i) + T.score t + (y.tag N).score (y.color k j))
    let t' := ((Bundle.ofSlots A).rescore c).score k i +
      ((Bundle.ofSlots B).rescore d).score k j + (0 + T.score t + 0)
  · change s ≤ t' + δ
    unfold s t' δ
    rw [Bundle.score_ofSlots, Bundle.score_ofSlots]
    linarith
  · change t' ≤ s + δ
    unfold s t' δ
    rw [Bundle.score_ofSlots, Bundle.score_ofSlots]
    linarith

variable {R : Ac.{0}} [Tensor R] {g : R → Prop}
variable {q : Scene R (RayStar N) g} {I : Incarnation s R F} {r : Reader s F N q.data}

/-- The incarnated bin-tag projection. -/
def cutout (I : Incarnation s R F) {A B : Slots s} {c d}
    (x : Pattern ((Bundle.ofSlots A).rescore c)) (y : Pattern ((Bundle.ofSlots B).rescore d))
    (T : Tag N) (f : Entries F L (.ofSlots A) (.ofSlots B) T) :=
  fun l t => I.map A.wire B.wire (sticker x y T f l t)

/-- Any bridge identifies a literal reading up to (#slots)·ε with explicit tag
pricing, for *any* slot-wise binning eventually approximating scores within ε.
In particular exact at ε=0. Use `Pattern.exists_fine` for existence with ε>0. -/
theorem Bridge.cutout (h : Bridge q p I r) (A B : Slots s) (c d)
    {f : Entries F L ((Bundle.ofSlots A).rescore c) ((Bundle.ofSlots B).rescore d) T}
    (hf : Valid p ((Bundle.ofSlots A).rescore c) ((Bundle.ofSlots B).rescore d) T f)
    (x : Pattern ((Bundle.ofSlots A).rescore c)) (y : Pattern ((Bundle.ofSlots B).rescore d))
    {ε : ℝ} (hx : x.Fine ε) (hy : y.Fine ε) :
    let U := arrayTag x y T
    let cut := cutout I x y T f
    let read := r.read ((Bundle.ofSlots A).rescore c) ((Bundle.ofSlots B).rescore d) T f
    let tk := q.token (A.ports I.atom) (B.ports I.atom) U.fmt U.score cut
    let δ := (Nat.card A.wire.pos + (Nat.card B.wire.pos : ℝ)) * ε
    Legal g (A.ports I.atom) (B.ports I.atom) U.fmt U.score cut ∧
      tk ≤ read.shift δ ∧ read ≤ tk.shift δ := by
  intro U cut read tk δ
  obtain ⟨w,a,b⟩ := h.readerLaw.price_sticker _ _ _ _ hf x y hx hy
  rw [show tk = _ from (h.read_slots _ _ w).symm]
  exact ⟨h.legal _ _ w,a,b⟩

/-- Rebracket on an arbitrary tree. The new wire at each position is
definitionally the old wire there. Use `Reader.Law.rewire` both ways. -/
abbrev unfoldBracket (A : Bundle s) (t : Shape) (e : t.pos ≃ A.Slot) :
    let z : Slots s := ⟨⟨t,fun i => A.wire (e i)⟩, fun i => A.time (e i)⟩
    Iso A ((Bundle.ofSlots z).rescore (fun i => A.scores (e i))) :=
  .localMatch e (fun _ => rfl) (fun _ => rfl) (fun _ _ => .refl _) (fun _ _ _ => rfl)

theorem has_bracket (A : Bundle s) : ∃ t : Shape, Nonempty (t.pos ≃ A.Slot) := by
  induction A using Bundle.fold with
  | one => exact ⟨.one, ⟨.refl _⟩⟩
  | leaf => exact ⟨.leaf, ⟨.refl _⟩⟩
  | pair _ _ ih jh =>
    obtain ⟨t,⟨e⟩⟩ := ih
    obtain ⟨u,⟨f⟩⟩ := jh
    exact ⟨.pair t u, ⟨.sumCongr e f⟩⟩
  | iso _ _ e ih =>
    obtain ⟨t,⟨f⟩⟩ := ih
    exact ⟨t, ⟨f.trans e.slot⟩⟩

theorem Bundle.has_slots (A : Bundle s) :
    ∃ X : Slots s, ∃ c, Nonempty (Iso ((Bundle.ofSlots X).rescore c) A) := by
  obtain ⟨t,⟨e⟩⟩ := has_bracket A
  exact ⟨_,_,⟨(unfoldBracket A t e).symm⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal
