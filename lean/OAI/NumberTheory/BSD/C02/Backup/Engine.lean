module

public import OAI.NumberTheory.BSD.C02.Backup.Session
public import OAI.NumberTheory.BSD.C02.Backup.Game
public import OAI.NumberTheory.BSD.C02.Backup.Probed
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Amplification to grades

Given stability and closure laws, extends a comparison from base targets
to the closure of two-step grades of base targets.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02.Backup

open HeckeWeil.AR RowWeb Assign

variable {I Ω : Type*} {Site : Type} {C : Catalog Site}
variable {W : Ω → RowWeb I C}
variable {R S : Rack C}

/-! ## Slot grading -/

variable (slice : ∀ ω, Slice (W ω))

def fst (L M : Slot) (y : ∀ ω, W ω R (L+M).row) (ω : Ω) : W ω R L.row :=
  ((slice ω).slot R L M).first (y ω)

def snd (L M : Slot) (y : ∀ ω, W ω R (L+M).row) (ω : Ω) : W ω R M.row :=
  ((slice ω).slot R L M).last (y ω)

/-! ## Separating the test velocities -/

namespace Session
variable [∀ ω, (W ω).TrayData] (s : Session W)
variable {L M : Slot}

def blow (k : s.Aux L) (a : ℝ) : s.Aux L :=
  fun ω t => shift (k ω t) (a * max t 0)

lemma test_blow {k : s.Aux L} (hk : s.test k) (a : ℝ) :
    s.test (s.blow k a) := by
  have h := s.laws.tensor (s.aux_ok L) (s.roster.slot 1) hk
    (s.laws.scalar (s.roster.slot 1) a)
  have g := s.laws.reindex (s.roster.mul (s.aux_ok L) (s.roster.slot 1)) (s.aux_ok L)
    (Row.prodUnit _) h
  refine (congrArg s.test ?_).mp g
  funext ω t
  rw [ltensor_shift, reindex, move_shift]
  exact congrArg (fun z => shift z _) ((W ω).ltensor_unit (k ω t))

def blend (k : s.Aux L) (l : s.Aux M) (a b : ℝ) : s.Aux (L+M) :=
  fun ω t => (s.slice ω).paste (.const L M) (s.blow k a ω t) (s.blow l b ω t)

lemma test_blend {k : s.Aux L} {l : s.Aux M} (hk : s.test k) (hl : s.test l) (a b : ℝ) :
    s.test (s.blend k l a b) := by
  have t := s.heterogeneous (L := s.K * L) (M := s.K * M)
    (s.test_blow hk a) (s.test_blow hl b)
  exact s.laws.reindex (s.roster.slot _) (s.aux_ok (L+M))
    (Row.prodSum s.K.row L.row M.row).symm t

lemma dir_blend (R : Rack C) (k : s.Aux L) (l : s.Aux M) (a b : ℝ)
    (ω : Ω) (t : ℝ) (ht : 0 < t) :
    (W ω).reindex (Row.prodSum (s.A*s.K.row) L.row M.row) (s.dir R (s.blend k l a b) ω t) =
      ((s.slice ω).cut R ((Row.Match.const L M).mul_left (s.A*s.K.row))).add
        (shift (s.dir R k ω t) (a*t)) (shift (s.dir R l ω t) (b*t)) := by
  unfold dir blend blow
  rw [source_paste, max_eq_left ht.le, source_shift, source_shift]

private lemma rearr (p q f g h u v : ℝ) :
    (p * -f + q * -g + -(p * u + q * v)) - -h =
      h - (p * (f + u) + q * (g + v)) := by ring

/-- Crucial pointwise comparison. Corrections with `len` independent of
sample will be killed by the probe. -/
lemma obs_blend (y : ∀ ω, W ω R (L+M).row) (ω : Ω)
    {k : s.Aux L} {l : s.Aux M} (hk : s.test k) (hl : s.test l)
    (a b ε : ℝ) (hε : 0 ≤ ε)
    (kf : ∀ t : ℝ, 0 < t → ∃ x ≤ anchor (-(a*t)), dist (s.dir R k ω t) x ≤ ε*t)
    (lg : ∀ t : ℝ, 0 < t → ∃ x ≥ anchor (-(b*t)), dist (s.dir R l ω t) x ≤ ε*t) :
    let u := fst s.slice L M y
    let v := snd s.slice L M y
    let p := share L M
    let q := share M L
    |(p * s.obs u k ω + q * s.obs v l ω +
      -(p * (a * len (s.data u ω)) + q * (b * len (s.data v ω)))) -
      s.obs y (s.blend k l a b) ω| ≤ 2 * ε * size (s.data y ω) := by
  dsimp only [obs]
  rw [rearr]
  let iso := Row.prodSum (s.A*s.K.row) L.row M.row
  let H := s.ray R (s.test_blend hk hl a b) ω
  let H' : Tits _ :=
    { path := fun t => (W ω).move (.refl R) iso (H t)
      isRay := (W ω).isRay_move _ _ H.isRay
      nonpos := fun _ h => by rw [H.nonpos h, move_zero] }
  have est := ((s.slice ω).cut R ((Row.Match.const L M).mul_left (s.A*s.K.row))).pair_split
    (s.ray R hk ω) (s.ray R hl ω) H' ((W ω).move (.refl R) iso (s.data y ω))
    hε kf lg (s.dir_blend R k l a b ω)
  dsimp only [H'] at est
  rw [rayPair_move, size_move, Slice.p_eq, Slice.q_eq, Row.prop_mul_left, Row.prop_mul_left,
    prop_slot, prop_slot, ← reindex, data,
    Slice.ltensor_first (s.slice ω) (.const L M),
    Slice.ltensor_last (s.slice ω) (.const L M)] at est
  exact est

private lemma choose_error (S ε : ℝ) (hS : 0 ≤ S) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ 2 * (2 * δ * S) ≤ ε :=
  ⟨ε / (4 * S + 1), by cash, by cash⟩

/-- Average two scores into their parent up to error. Choose velocities
after the two tests are given; they work simultaneously on all samples. -/
lemma score_split [∀ ω, (W ω).Orthogonal]
    {y : ∀ ω, W ω R (L+M).row} (hy : Stable W y)
    (hL : Stable W (fst s.slice L M y)) (hM : Stable W (snd s.slice L M y))
    {r t : ℝ} (hr : r ∈ s.score (fst s.slice L M y))
    (ht : t ∈ s.score (snd s.slice L M y)) (ε : ℝ) (hε : 0 < ε) :
    ∃ j ∈ s.score y, share L M * r + share M L * t - ε ≤ j := by
  obtain ⟨k, hk, rfl⟩ := hr
  obtain ⟨l, hl, rfl⟩ := ht
  obtain ⟨δ, hδ, hδ'⟩ := choose_error (size (s.data y s.ref)) ε (size_nonneg _) hε
  obtain ⟨a, ha, kf⟩ := s.dir_tight R hk δ hδ
  obtain ⟨b, hb, lg⟩ := s.dir_tight R hl δ hδ
  refine ⟨_, ⟨_, s.test_blend hk hl (-a) b, rfl⟩, ?_⟩
  rw [sub_le_comm]
  apply le_trans _ hδ'
  refine s.p.test_split_sub_le _ _ _ _ _ _
    (-(share L M * (-a * len (s.data (fst s.slice L M y) s.ref)) +
       share M L * (b * len (s.data (snd s.slice L M y) s.ref)))) (fun ω => ?_)
  rw [(s.data_stable hy).size_eq s.ref ω, (s.data_stable hL).len_eq s.ref ω,
    (s.data_stable hM).len_eq s.ref ω]
  apply s.obs_blend y ω hk hl (-a) b δ hδ.le
  · intro t ht
    rw [neg_mul, neg_neg]
    exact ⟨_, clip_le_anchor _ (neg_le_self (mul_pos ha ht).le), kf ω t ht⟩
  · exact fun t ht => ⟨_, anchor_le_clip .., lg ω t ht⟩

end Session

/-! ## Stable targets as game vertices -/

structure Vertex (W : Ω → RowWeb I C) where
  layout : Rack C
  slots : Slot
  target : ∀ ω, W ω layout slots.row
  stable : Stable W target

/-- Binary grade of a target, after optional row permutation.
Siblings required stable (part of vertex data). -/
inductive Fork : Vertex W → Vertex W → Vertex W → ℝ → ℝ → Prop where
  | step {R : Rack C} {D L M : Slot}
      {y : ∀ ω, W ω R D.row}
      {u : ∀ ω, W ω R L.row}
      {v : ∀ ω, W ω R M.row}
      {hy : Stable W y} {hu : Stable W u} {hv : Stable W v}
      (a : Row.Iso D.row (L+M).row)
      (f : fst slice L M (fun ω => (W ω).reindex a (y ω)) = u)
      (g : snd slice L M (fun ω => (W ω).reindex a (y ω)) = v) :
    Fork ⟨R, D, y, hy⟩ ⟨R, L, u, hu⟩ ⟨R, M, v, hv⟩ (share L M) (share M L)

variable [∀ ω, (W ω).Orthogonal]

def Vertex.ten (x y : Vertex W) : Vertex W where
  layout := x.layout * y.layout
  slots := x.slots * y.slots
  target ω := (W ω).ten (x.target ω) (y.target ω)
  stable := x.stable.ten y.stable

open scoped RowWeb.Coh

private lemma reindex_ten (U : RowWeb I C) {A D L M : Row I}
    (a : D.Iso (L+M)) (x : U S A) (y : U R D) :
    U.reindex ((Row.Iso.prod (.refl A) a).trans (Row.prodSum A L M)) (U.ten x y) =
      U.reindex (Row.prodSum A L M) (U.ten x (U.reindex a y)) := by
  web_diagram

lemma fork_ten {y u v : Vertex W} {p q : ℝ} (h : Fork slice y u v p q)
    (x : Vertex W) :
    Fork slice (x.ten y) (x.ten u) (x.ten v) p q := by
  cases h with
  | @step R D L M y u v hy hu hv a f g =>
    subst u
    subst v
    rw [← share_mul x.slots L M, ← share_mul x.slots M L]
    apply Fork.step ((Row.Iso.prod (.refl x.slots.row) a).trans
      (Row.prodSum x.slots.row L.row M.row))
    · funext ω
      dsimp only [fst]
      rw [reindex_ten]
      exact (slice ω).ten_first (.const L M) _ _
    · funext ω
      dsimp only [snd]
      rw [reindex_ten]
      exact (slice ω).ten_last (.const L M) _ _

/-! ## Amplification input -/

/-- Input: base targets form a tensor system. They lie inside a larger
system closed under binary grades, in turn inside the common system
where size and length are stable across samples. Two-step grades of base
targets are dense in the latter. We do not require that either larger
system be tensor closed. -/
structure Ready (base graded common : CommonPred W) : Prop where
  base_ten {R S : Rack C} {L M : Slot}
    {x : ∀ ω, W ω R L.row} {y : ∀ ω, W ω S M.row} :
    base x → base y → base (K := L*M) (fun ω => (W ω).ten (x ω) (y ω))
  grade {R : Rack C} {D : Slot} {x : ∀ ω, W ω R D.row} :
    base x → graded x
  first (L M : Slot) {R : Rack C} {x : ∀ ω, W ω R (L+M).row} :
    graded x → graded (fst slice L M x)
  last (L M : Slot) {R : Rack C} {x : ∀ ω, W ω R (L+M).row} :
    graded x → graded (snd slice L M x)
  common_of_graded {R : Rack C} {D : Slot} {x : ∀ ω, W ω R D.row} :
    graded x → common x
  stable {R : Rack C} {D : Slot} {x : ∀ ω, W ω R D.row} :
    common x → Stable W x
  dense {R : Rack C} {D : Slot} {x : ∀ ω, W ω R D.row} :
    common x → ∀ δ : ℝ, 0 < δ →
      ∃ (L M : Slot) (y : ∀ ω, W ω R (L+(D+M)).row),
        base y ∧ ∀ ω, dist (x ω) (fst slice D M (snd slice L (D+M) y) ω) ≤ δ

/-! ## Instantiating the backup game -/

variable [∀ ω, (W ω).TrayData] {base graded common : CommonPred W}

namespace Session
variable (s : Session W)

def game (h : Ready s.slice base graded common)
    (seed : ∃ v : Vertex W, base v.target) : Game (Vertex W) where
  score v := s.score v.target
  base v := base v.target
  join x y := y.ten x
  fork := Fork s.slice
  seed := by
    obtain ⟨v, hv⟩ := seed
    exact ⟨v, hv, s.score_nonempty _⟩
  base_join hx hy := h.base_ten hy hx
  fork_join hf := fork_ten s.slice hf _
  weights hf := by cases hf; exact ⟨share_pos .., share_pos .., share_add ..⟩
  keepL t v := s.score_enlarge_left v.stable t.target
  keepR t v := s.score_enlarge_right v.target t.stable
  split hf hr ht ε hε := by
    cases hf with
    | @step R D L M y u v hy hu hv a f g =>
      subst u
      subst v
      obtain ⟨j, hj, hj'⟩ := s.score_split (hy.move (.refl R) a) hu hv hr ht ε hε
      exact ⟨_, s.score_move_rev (.refl R) a y hj, hj'⟩

omit [∀ ω, (W ω).Orthogonal] [∀ ω, (W ω).TrayData] in
lemma fork_direct (L M : Slot) (y : ∀ ω, W ω R (L+M).row)
    (hy : Stable W y)
    (hu : Stable W (fst slice L M y))
    (hv : Stable W (snd slice L M y)) :
    Fork slice ⟨R, L+M, y, hy⟩
      ⟨R, L, fst slice L M y, hu⟩ ⟨R, M, snd slice L M y, hv⟩
      (share L M) (share M L) :=
  .step (.refl _) (by simp only [reindex, move_refl]) (by simp only [reindex, move_refl])

lemma bound_step (h : Ready s.slice base graded common)
    (b : ℝ) (bound : ∀ v : Vertex W, base v.target → ∀ r ∈ s.score v.target, r ≤ b)
    (L D M : Slot) {y : ∀ ω, W ω R (L+(D+M)).row} (hy : base y) :
    ∀ r ∈ s.score (fst s.slice D M (snd s.slice L (D+M) y)), r ≤ b := by
  have st {A : Slot} {x : ∀ ω, W ω R A.row} (gx : graded x) : Stable W x :=
    h.stable (h.common_of_graded gx)
  have gy := h.grade hy
  have gv := h.last L (D+M) gy
  have f := fork_direct s.slice L (D+M) y
    (st gy) (st (h.first L (D+M) gy)) (st gv)
  have g := fork_direct s.slice D M _
    (st gv) (st (h.first D M gv)) (st (h.last D M gv))
  let v : Vertex W := ⟨R, L+(D+M), y, st gy⟩
  let G := s.game h ⟨v, hy⟩
  have start : G.Got 0 v := .start hy
  intro r hr
  exact G.backup bound (.fst (.snd start f) g) hr

lemma bound_full (h : Ready s.slice base graded common)
    (b : ℝ) (bound : ∀ v : Vertex W, base v.target → ∀ r ∈ s.score v.target, r ≤ b)
    {D : Slot} {x : ∀ ω, W ω R D.row} (hx : common x)
    {k : s.Aux D} (hk : s.test k) :
    s.p.test (s.obs x k) ≤ b := by
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  obtain ⟨δ, hδ, hδ'⟩ := choose_error (size (s.dir R k s.ref 1)) ε (size_nonneg _) hε
  obtain ⟨L, M, y, hy, close⟩ := h.dense hx δ hδ
  have a := s.bound_step h b bound L D M hy _ ⟨k, hk, rfl⟩
  have d := s.obs_close hk δ close
  cash [size_nonneg (s.dir R k s.ref 1)]

end Session

/-- Generic comparison extension (apply with the mesh probe separation
and any mean on its samples). -/
theorem amplifyProbed (h : Ready slice base graded common)
    {cmp : (Ω → ℝ) → ℝ → Prop} (probed : Probed cmp) (avg : RankCircuits.Mean Ω)
    {ρ : Roster I} {test : TestPred W} {vow : VowPred W}
    (laws : TestLaws W ρ test) (vowLaws : VowLaws W ρ test vow)
    (het : Heterogeneous W slice test)
    (baseCmp : Comparison W ρ base test vow cmp) :
    Comparison W ρ common test vow cmp := by
  intro R A ok K D x c m k y vx hm hk hy
  let session : Probe Ω → Session W := fun P =>
    ⟨slice, ρ, test, vow, laws, het, vowLaws, A, ok, K, x, c, vx, m, hm, P⟩
  let dummy := session ⟨avg, avg, fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩⟩
  refine probed _ _ (dummy.obs_bounded (h.stable hy) hk) ?_
  intro P b legal
  let s := session P
  refine s.bound_full h b ?_ hy hk
  rintro v hv _ ⟨l, hl, rfl⟩
  exact legal _ (s.obs_bounded v.stable hl)
    (baseCmp v.layout ok K v.slots x c m l v.target vx hm hl hv)

end OAI.NumberTheory.BSD.C02.Backup
