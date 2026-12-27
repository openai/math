module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands.Charge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.PacketBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Harvest

/-!
# Observing the differences: global accounting

Prepare each packet, merge in bulk (promote the whole tuple), observe,
harvest on the last copy (here also implemented by promotion).
Exact splitting; combine height and entropy for the arithmetic inequality.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands

open NumberField H
open Real (exp log)

variable {K : Type} [Field K] [NumberField K] [Places K]
  {b : Packet.Basis K} {e : Axis}
  {L : Plan K} {S s : Finset ℝ}
  {A I : Type} {N : ℕ}

@[expose] public section

/-- Error allowances D, B per lane on entropy shortfall and height excess,
at any requested width. -/
def Slot.Ready (u : Slot K) (e : Axis) (b : Packet.Basis K) (D B : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n →
    ∃ q, Packet.Possible b u.color.toAlgHom ⟨.full e, ⟨u.band, u.m⟩, n⟩ q ∧
      dg K * log n - u.ell - D ≤ q.E ∧
      q.h - (u.μ / dg K) * q.E ≤ B

omit [Places K] in
def Plan.rate (L : Plan K) (s : Finset ℝ) :=
  (∑ t ∈ s, (L t).μ) / dg K

omit [Places K] in
lemma Plan.rate_nn (L : Plan K) (s) : 0 ≤ L.rate s :=
  div_nonneg (Finset.sum_nonneg fun _ _ => (Slot.μ_pos _).le) dg_pos.le

omit [Places K] in
lemma Plan.le_rate (L : Plan K) {t} (ht : t ∈ s) : (L t).μ / dg K ≤ L.rate s :=
  div_le_div_of_nonneg_right (Finset.single_le_sum (f := fun t => (L t).μ)
    (fun _ _ => (Slot.μ_pos _).le) ht) dg_pos.le

def friction (t : ℝ) := if t = 0 then 0 else 3 * exp (-2*t)

def Slot.pole (u : Slot K) (c : ℝ) :=
  (c - u.μ / dg K) * u.ell

def Slot.excess (u : Slot K) (q : Packet.Quote) :=
  q.h - (u.μ / dg K) * q.E

/-- Error at one well-prepared slot, not including excess. -/
def Slot.error (u : Slot K) (t c D : ℝ) :=
  (c - u.μ / dg K) * D + u.μ * (2*t) + c * dg K * friction t

/-- Conditions for the bound. -/
structure Plan.Ready (L : Plan K) (S : Finset ℝ) (e : Axis) (b : Packet.Basis K)
    (D B : ℝ → ℝ) : Prop where
  zero : 0 ∈ S
  nn : ∀ t ∈ S, 0 ≤ t
  slot : ∀ t ∈ S, (L t).Ready e b (D t) (B t)
  pair : ∀ t ∈ S, ∀ t' ∈ S, t < t' →
    (L t).band.b ≤ (L t').band.a
  starts : ∀ t ∈ S, 0 < t → exp t / 2 ≤ (L t).band.a
  pay : ∀ t ∈ S, 0 < t →
    2 * (L t).m * exp (-t) * log (L t).band.b ≤ (L 0).μ / dg K

variable {D B : ℝ → ℝ}

lemma Plan.Ready.spaced (h : L.Ready S e b D B) : L.Spaced S := by
  intro t m t' m' ne
  refine Set.disjoint_left.mpr fun r rt rt' => ?_
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact rt'.1.not_ge (rt.2.le.trans (h.pair _ m _ m' lt))
  · exact rt.1.not_ge (rt'.2.le.trans (h.pair _ m' _ m gt))

end

namespace Stream

variable {D B : ℝ → ℝ}

/-! ## Width choice -/

@[expose] public def width (N : ℕ) (t : ℝ) := ⌈N * exp (2*t)⌉₊

lemma width_zero (N) : width N 0 = N := by simp [width]

lemma width_pos (pos : 0 < N) (t) : 0 < width N t :=
  Nat.ceil_pos.mpr (by positivity)

lemma width_log (pos : 0 < N) (t) : log N + 2*t ≤ log (width N t) := by
  have h := Real.log_le_log (by positivity) (Nat.le_ceil (N * exp (2*t)))
  rwa [Real.log_mul (by positivity) (by positivity), Real.log_exp] at h

def fee (N : ℕ) (t : ℝ) := log N + 2*t + friction t

lemma fee_zero (N) : fee N 0 = log N := by simp [fee, friction]

lemma le_fee (pos : 0 < N) {t : ℝ} (tp : 0 < t) {M : ℕ} (le : M ≤ N) :
    log (N + width N t + (M:ℝ)) ≤ fee N t := by
  have n : (1:ℝ) ≤ N := Nat.one_le_cast.mpr pos
  have fw : 0 ≤ friction t := by rw [friction, _root_.ite_eq_right tp.ne']; positivity
  have eq : N * exp (2*t) * friction t = 3 * N := by
    rw [friction, _root_.ite_eq_right tp.ne', neg_mul, Real.exp_neg]
    field_simp
  calc
    _ ≤ log (N * exp (2*t) * (1 + friction t)) := by
      apply Real.log_le_log (by positivity)
      rw [mul_add, mul_one, eq, width]
      linarith only [n, (Nat.cast_le (α := ℝ)).mpr le,
        Nat.ceil_lt_add_one (show 0 ≤ N * exp (2*t) from by positivity)]
    _ ≤ _ := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_exp, fee]
      linarith only [Real.log_le_sub_one_of_pos (show 0 < 1 + friction t from by positivity)]

def round (L : Plan K) (S : Finset ℝ) (t : ℝ) : Round K :=
  ⟨L, S.filter (· < t), t⟩

structure Wide (L : Plan K) (S : Finset ℝ) (N : ℕ) : Prop where
  pos : 0 < N
  enough : ∀ t ∈ S, (round L S t).modulus ≤ N

lemma wide (L : Plan K) (S) : ∃ N, Wide L S N :=
  ⟨S.sup (fun t => (round L S t).modulus) + 1, Nat.succ_pos _,
    fun _ m => Nat.le_succ_of_le (Finset.le_sup (f := fun t => (round L S t).modulus) m)⟩

/-! ## Bulk alignment and promotion -/

structure Bulk (L : Plan K) (S : Finset ℝ) (e : Axis) (b : Packet.Basis K)
    (N : ℕ) (q : ℝ → Packet.Quote)
    (X : Stock K A) (x : ℝ → A → I → 𝓞 K) : Prop where
  ready : X.Ready e
  knows {a a'} : (∀ t ∈ S, x t a = x t a') → a = a'
  tag : ∀ t ∈ S, ∀ i, (L t).Tag X e (fun a => x t a i)
  cube : ∀ t ∈ S, ∀ i, ∀ a ∈ X.values, InCube b (width N t) (x t a i)
  split : X.entropy e.val = Nat.card I * ∑ t ∈ S, (q t).E
  inputs : ∃ U, X = U.promote e ∧
    ∃ k r, Account k r (Nat.card I * (∑ t ∈ S, (q t).h) + total U) U

public structure Terms (L : Plan K) (S : Finset ℝ)
    (e : Axis) (b : Packet.Basis K) (D B : ℝ → ℝ)
    (N : ℕ) (q : ℝ → Packet.Quote) : Prop where
  elev : ∀ t ∈ S, dg K * log (width N t) - (L t).ell - D t ≤ (q t).E
  ht : ∀ t ∈ S, (L t).excess (q t) ≤ B t
  pos : 0 < N
  possible : ∀ t ∈ S, Packet.Possible b (L t).color.toAlgHom
    ⟨.full e, ⟨(L t).band, (L t).m⟩, width N t⟩ (q t)

lemma prepare (h : L.Ready S e b D B) (pos : 0 < N) :
    ∃ q, Terms L S e b D B N q ∧
    ∃ (A I : Type) (_ : Fintype I) (_ : Nonempty I)
      (X : Stock K A) (x : ℝ → A → I → 𝓞 K), Bulk L S e b N q X x := by
  have : Nonempty Packet.Quote := ⟨⟨0, 0⟩⟩
  choose! q possible elev ht using (fun t m => h.slot t m _ (width_pos pos t))
  refine ⟨q, ⟨elev, ht, pos, possible⟩, ?_⟩
  choose pack fits eq using (fun t : S => possible _ t.prop)
  -- Replicas indexed by the product of the OTHER lane sets.
  let lane (t : S) := (pack t).Lane
  let I := ∀ t, lane t
  let rep (t : S) := (t' : {t' // t' ≠ t}) → lane t'
  let cut (t : S) : I ≃ lane t × rep t := Equiv.piSplitAt t lane
  let inst t := Fintype.ofFinite (rep t)
  let Y := fun z : Sigma rep => (pack z.1).stock
  let X := (align Y).promote e
  let A := (z : Sigma rep) → lane z.1 → 𝓞 K
  let xt (t : S) (a : A) (i : I) := a ⟨t, (cut t i).2⟩ (cut t i).1
  let x (t : ℝ) := if m : t ∈ S then xt ⟨t, m⟩ else 0
  have cont z : (Y z).Continues e (X.map (fun a => a z)) :=
    (continues_align ..).trans (((align Y).continues_promote e).map _)
  have bill (f : S → ℝ) (g : ℝ → ℝ)
      (hg : ∀ t, f t / Nat.card (lane t) = g t) :
      (∑ z : Sigma rep, f z.1) = Nat.card I * (∑ t ∈ S, g t) := by
    rw [Fintype.sum_sigma, ← S.sum_attach g, ← Finset.attach_eq_univ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only
    rw [← hg t, Nat.card_congr (cut t), Nat.card_prod, Nat.cast_mul, Finset.sum_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
    have : (0:ℝ) < Nat.card (lane t) := Nat.cast_pos.mpr Nat.card_pos
    field_simp
  refine ⟨A, I, Fintype.ofFinite _, inferInstance, X, x,
    Stock.ready_promote .., ?_, ?_, ?_, ?_, ?_⟩
  · intro a a' eq
    funext ⟨t, r⟩ j
    have eq := congrFun (eq t t.prop) ((cut t).symm (j, r))
    change (fun w : lane t × rep t => a ⟨t, w.2⟩ w.1 = a' ⟨t, w.2⟩ w.1) (j, r)
    rw [← (cut t).apply_symm_apply (j, r)]
    simp only [x, _root_.dite_eq_left t.prop] at eq
    exact eq
  · intro t m i
    let u : S := ⟨t, m⟩
    have hi := ((fits u).tagged (cut u i).1).continues (cont ⟨u, (cut u i).2⟩)
    rw [Stock.tagged_map] at hi
    simp only [x, _root_.dite_eq_left m]
    exact hi
  · intro t m i a ha
    let u : S := ⟨t, m⟩
    have hz (z) : a z ∈ (Y z).values := by
      rw [← (cont z).values, Stock.values_map]
      exact ⟨a, ha, rfl⟩
    simp only [x, _root_.dite_eq_left m]
    exact (fits u).cube _ (hz ⟨u, (cut u i).2⟩) (cut u i).1
  · unfold X
    rw [Stock.entropy_promote, entropy_align]
    exact bill (fun t => (pack t).stock.entropy e.val) _ (fun t => congrArg Packet.Quote.E (eq t))
  · refine ⟨align Y, rfl, ?_⟩
    rw [← bill (fun t => (pack t).stock.height) (fun t => (q t).h)
      (fun t => congrArg Packet.Quote.h (eq t))]
    exact account_align Y

/-! ## Observe in order -/

variable [IsGalois ℚ K] [Fintype I] {X Y : Stock K A}
  {x : ℝ → A → I → 𝓞 K} {q : ℝ → Packet.Quote}
  (h : L.Ready S e b D B) (w : Wide L S N) (bulk : Bulk L S e b N q X x)

def score (L : Plan K) (s) := dg K * pSum K (cut K) (L.test s) (L.test s)

def allowance (N : ℕ) (s : Finset ℝ) := (∑ t ∈ s, fee N t) - log N

include h w bulk in
lemma accumulate (sub : s ⊆ S) (zero : 0 ∈ s)
    (low : ∀ t ∈ s, ∀ u ∈ S, u < t → u ∈ s) :
    ∃ Y R δsum, Path e X Y R ∧
      (∀ t ∈ s, t ≠ 0 → (Y.map (x 0 - x t)).entropy e.val = 0) ∧
      (∀ t ∈ s, ∀ i, (L t).Tag Y e (fun a => x 0 a i)) ∧
      0 ≤ δsum ∧
      R + δsum ≤ Fintype.card I * dg K * allowance N s ∧
      Fintype.card I * score L s - ((L 0).μ / dg K) * δsum ≤ total Y - total X := by
  induction s using Finset.induction_on_max with
  | empty => simp at zero
  | insert t s lt ih =>
    have mt := sub (Finset.mem_insert_self ..)
    have sub' := (Finset.subset_insert t s).trans sub
    rcases Finset.mem_insert.mp zero with rfl|zero
    · have eq : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        (fun t m => (lt t m).not_ge (h.nn _ (sub' m)))
      subst s
      refine ⟨X, 0, 0, .nil _, by simp, ?_, le_rfl, by simp [allowance, fee_zero], ?_⟩
      · simpa using bulk.tag 0 mt
      · rw [score, Finset.insert_empty, Plan.test_singleton, Slot.prime_down _ _ _ le_rfl]
        simp
    have prev u (m : u ∈ S) (hu : u < t) : u ∈ s :=
      (Finset.mem_insert.mp (low t (Finset.mem_insert_self ..) u m hu)).resolve_left hu.ne
    obtain ⟨Y, R, δsum, path, free, tag, nn, allow, gain⟩ :=
      ih sub' zero (fun v m u n l => prev u n (l.trans (lt v m)))
    let r : Round K := ⟨L, s, t⟩
    have tp := lt 0 zero
    have valid : r.Valid := ⟨h.spaced.subset sub', h.starts _ mt tp⟩
    have pay p (m : p ∈ r.pool) : r.α p ≤ (L 0).μ / dg K := by
      obtain ⟨_, _, meet⟩ := r.mem_pool.mp m
      exact (mul_le_mul_of_nonneg_left meet.log_le (by positivity)).trans (h.pay _ mt tp)
    have pair i : r.Pair e Y (fun a => x t a i) (fun a => x 0 a i) :=
      ⟨(bulk.tag t mt i).continues path.continues, fun u m => tag u m i⟩
    have cube u (m : u ∈ S) i : ∀ a ∈ Y.values, InCube b (width N u) (x u a i) := by
      rw [path.continues.values]; exact bulk.cube u m i
    obtain ⟨Z, T, δ, next, tfree, ttag, nn', allow', gain'⟩ :=
      Round.charge b valid pay pair (cube t mt) (cube 0 h.zero)
    have ni : t ∉ s := fun m => (lt t m).false
    refine ⟨Z, _, _, path.join next, ?_, ?_, add_nonneg nn nn', ?_, ?_⟩
    · intro u m ne
      rcases Finset.mem_insert.mp m with rfl|m
      · exact tfree
      exact (next.continues.map _).free (free u m ne)
    · intro u m i
      rcases Finset.mem_insert.mp m with rfl|m
      · exact ttag i
      exact (tag u m i).continues next.continues
    · have enough : r.modulus ≤ N := by
        have eq : S.filter (· < t) = s := by
          ext
          rw [Finset.mem_filter]
          exact ⟨fun ⟨m, l⟩ => prev _ m l, fun m => ⟨sub' m, lt _ m⟩⟩
        simpa [round, eq] using w.enough t mt
      rw [width_zero] at allow'
      rw [allowance, Finset.sum_insert ni, add_sub_assoc, ← allowance]
      have p : 0 ≤ Fintype.card I * dg K := mul_nonneg (by positivity) dg_pos.le
      linear_combination allow + allow' + (mul_le_mul_of_nonneg_left (le_fee w.pos tp enough) p)
    · rw [score, Plan.prime_insert _ _ ni (fun u m =>
        (L u).band.lt.le.trans (h.pair _ (sub' m) _ mt (lt _ m))), mul_add, ← score]
      linear_combination gain + gain'

/-! ## Last copy -/

def output (e : Axis) (Y : Stock K A) (f : A → I → 𝓞 K) :=
  (Y.map f).promote e

include bulk in
omit [Fintype I] [IsGalois ℚ K] in
lemma split {R} (path : Path e X Y R)
    (free : ∀ t ∈ S, t ≠ 0 → (Y.map (x 0 - x t)).entropy e.val = 0) :
    R + (output e Y (x 0)).entropy e.val =
      Nat.card I * (∑ t ∈ S, (q t).E) := by
  let Z := reveal e Y (x 0)
  have last : Path e Y Z ((Y.map (x 0)).entropy e.val) := .one ..
  have anchor : (Z.map (x 0)).entropy e.val = 0 :=
    Stock.entropy_zero_of_also _ (Y.also_record ..)
  let diff (a : A) (t : (S.erase 0 : Finset ℝ)) := (x 0 - x t) a
  have ds : (Z.map diff).entropy e.val = 0 := Z.free_tuple _ _ (fun t =>
    (last.continues.map (x 0 - x t)).free
      (free t (Finset.mem_erase.mp t.prop).2 (Finset.mem_erase.mp t.prop).1))
  have h := Z.entropy_pair (x 0) diff e.val
  rw [anchor, ds, add_zero, Z.entropy_map_eq] at h
  · rw [← bulk.split, ← (path.join last).split bulk.ready, le_antisymm h (Z.entropy_nonneg _),
      add_zero, output, Stock.entropy_promote]
  · intro a _ a' _ eq
    obtain ⟨same, diff⟩ := Prod.mk.inj eq
    refine bulk.knows (fun t m => ?_)
    rcases eq_or_ne t 0 with rfl|ne
    · exact same
    have eq : x 0 a - x t a = x 0 a' - x t a' :=
      congrFun diff ⟨t, Finset.mem_erase.mpr ⟨ne, m⟩⟩
    rwa [same, sub_right_inj] at eq

include h w bulk in
lemma accounting :
    ∃ R out δ, 0 ≤ δ ∧
      R + δ ≤ Fintype.card I * dg K * allowance N S ∧
      R + out = Fintype.card I * (∑ t ∈ S, (q t).E) ∧
      L.rate S * out ≤ Fintype.card I * (∑ t ∈ S, (q t).h) -
        Fintype.card I * score L S + ((L 0).μ / dg K) * δ := by
  obtain ⟨Y, R, δ, path, free, tag, nn, allow, gain⟩ :=
    accumulate h w bulk (Finset.Subset.refl _) h.zero (fun _ _ _ m _ => m)
  let f := x 0
  let Z := output e Y f
  refine ⟨R, Z.entropy e.val, δ, nn, allow,
    by rw [← Nat.card_eq_fintype_card]; exact split bulk path free, ?_⟩
  have lower : L.rate S * Z.entropy e.val ≤ Z.height :=
    Stock.harvest (X := Z) (e := e) (x := fun i a => a i) S (fun _ _ _ _ => id) h.spaced
      (g := fun t => (L t).color.toAlgHom) (m := fun t => (L t).m) (fun t m i =>
        ((Stock.tagged_map (X := Y) f (fun a => a i)).mpr (tag t m i)).continues
          ((Y.map f).continues_promote _))
  obtain ⟨U, eq, k, r, acc⟩ := bulk.inputs
  have toX : Link U X := eq.symm ▸ link_promote U e
  have toZ : Link Y Z := (link_map Y f).trans (link_promote ..)
  let Δ := total Z - total U
  have upper : Z.height ≤ Fintype.card I * (∑ t ∈ S, (q t).h) - Δ := by
    unfold Δ
    rw [sub_sub_eq_add_sub, ← Nat.card_eq_fintype_card]
    exact (((toX.trans path.link).trans toZ).carry acc).close
  have kept := gain.trans (sub_le_sub toZ.mono toX.mono)
  exact (lower.trans upper).trans (by unfold Δ; linear_combination kept)

/-! ## Comparison -/

include h w bulk in
lemma compare [Nonempty I] :
    score L S ≤
      (∑ t ∈ S, (q t).h) - L.rate S * (∑ t ∈ S, (q t).E) +
        L.rate S * dg K * allowance N S := by
  obtain ⟨R, out, δ, nn, allow, split, budget⟩ := accounting h w bulk
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card I : ℝ) by positivity)
  linear_combination budget - L.rate S * split
    + (mul_le_mul_of_nonneg_left allow (L.rate_nn _))
    + (mul_le_mul_of_nonneg_right (L.le_rate h.zero) nn)

omit [IsGalois ℚ K] in
lemma pointwise (tq : Terms L S e b D B N q) {t} (m : t ∈ S) :
    (q t).h - L.rate S * (q t).E + L.rate S * dg K * fee N t ≤
      (L t).μ * log N +
        (L t).pole (L.rate S) + (L t).excess (q t) + (L t).error t (L.rate S) (D t) := by
  have low :
      dg K * (log N + 2*t) - (L t).ell - D t ≤ (q t).E :=
    (sub_le_sub (sub_le_sub
      (mul_le_mul_of_nonneg_left (width_log tq.pos t) dg_pos.le) le_rfl) le_rfl).trans (tq.elev t m)
  rw [Slot.pole, Slot.excess, Slot.error, fee]
  linear_combination (mul_le_mul_of_nonneg_left low (sub_nonneg.mpr (L.le_rate m)))
    + (log N + 2*t) * (div_mul_cancel₀ (L t).μ (dg_pos (K := K)).ne')

end Stream

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands.Stream
variable [IsGalois ℚ K] {D B : ℝ → ℝ}

/-- Arithmetic inequality after dropping entropy shortfalls and substituting
the entropy guarantees of the individual packets. -/
public theorem Plan.Ready.bound (h : L.Ready S e b D B) :
    ∃ N q, Terms L S e b D B N q ∧
      dg K * pSum K (cut K) (L.test S) (L.test S) ≤
        (∑ t ∈ S, (L t).pole (L.rate S)) +
        (∑ t ∈ S, (L t).excess (q t)) +
        ∑ t ∈ S, (L t).error t (L.rate S) (D t) := by
  obtain ⟨N, w⟩ := wide L S
  obtain ⟨q, tq, A, I, _, _, X, x, bulk⟩ := prepare h w.pos
  refine ⟨N, q, tq, ?_⟩
  apply (Stream.compare h w bulk).trans
  have sum := Finset.sum_le_sum (fun _ m => pointwise tq m)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul] at sum
  unfold allowance
  have cancel : L.rate S * dg K = _ := div_mul_cancel₀ _ dg_pos.ne'
  linear_combination sum - log N * cancel

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands
