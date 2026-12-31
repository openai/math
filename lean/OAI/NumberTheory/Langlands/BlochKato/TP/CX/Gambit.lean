module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Roll
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envoy
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Panel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spin
public import OAI.NumberTheory.Langlands.BlochKato.TP.Wind

/-!
# Gambit

A triple of movement systems to be used in concert. We separately
specify the rules of winding traces and recurrence, and geometric
conditions for triangles and for valid movement.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Scale Studio Twist Fabric.Op

variable {I : Batch} {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [Ring R] {F : Fabric R (HD I K)}
variable {J D ι : Type}

/-- The three movements appearing in joint presentations.
Think: positive twist of v, positive Tate twist, original representation,
respectively. -/
structure Gambit (F : Fabric R (HD I K)) (J : Type) where
  r : Roll F J
  t : Roll F MonoT
  v : Roll F J

namespace Roll

def Stirs (M : Roll F J) (S : Finset (Place ℚ)) (p : F.Spin) : Prop :=
  ∀ ⦃x y E fee⦄, Envoy S x y E fee → ∀ ⦃f⦄, Laid f E → Laid f fee →
    ∀ i j, (M.move x y E fee i j).Stirs p p f

structure League [Fintype J] [DecidableEq J]
    (M : Roll F J) (S : Finset (Place ℚ)) (p : F.Spin) : Prop where
  glides : M.Glides (Envoy S)
  stirs : M.Stirs S p
  triangle {x y z E G H fee1 fee2 fee3} :
    Envoy S x y E fee1 → Envoy S y z G fee2 → Envoy S x z H fee3 →
    HTriad (turn E) G H → M.Triangle (Envoy S) x y z E G H

/-- Restriction set on which the partial trace identity is used. -/
abbrev traceCut (x y : ℕ) (E G : HS I K) (q : RowSeq I Nat.Primes) (h : HB I) :
    Set (HD I K) :=
  {mark x (HP.tagPrime q h), seam x y E, seam x y G}

/-- Restriction set on which the recurrence is used. -/
abbrev recurCut (x y : ℕ) {n : ℕ} (E : Fin (n+1) → HS I K) (q : RowSeq I Nat.Primes)
    (h : HB I) : Set (HD I K) :=
  insert (mark x (HP.tagPrime q h)) (Set.range (fun i ↦ seam x y (E i)))

abbrev traceRow (w : Wind ι) (q : RowSeq I Nat.Primes) (j : RowSeq I ℕ) (l k : ι) :
    RowSeq I ℤ :=
  fun n i ↦ w.trace (q n i) (j n i) l k

abbrev denomRow (w : Wind ι) (q : RowSeq I Nat.Primes) : RowSeq I ℤ :=
  fun n i ↦ ((q n i).val : ℤ) ^ w.k

abbrev coefRow (w : Wind ι) (q : RowSeq I Nat.Primes) (s : Fin w.n) : RowSeq I ℤ :=
  fun n i ↦ w.coef (q n i) s

variable [Fintype D] [Fintype ι]

structure Traverses (M : Roll F (D × ι)) (S : Finset (Place ℚ)) (p : F.Spin)
    (w : Wind ι) : Prop where
  trace {x y E G r s q j h} :
    Envoy S x y E r → Envoy S x y G s → Tick S q → Follows E G q j → 0 ≤ h →
    ∀ (ce : F.Covers {seam x y E} (traceCut x y E G q h)) cg
      (nz : 0 ≤ r+s) l k (hqp : Batch.QEntries (traceRow w q j l k)),
      ∑ d, mcomp (M.moveAt y x (turn G) s cg) (M.moveAt x y E r ce) (d,l) (d,k) =
        ((p.single _ hqp).cut (Set.empty_subset _)).pay nz

structure Turns (M : Roll F (D × ι)) (S : Finset (Place ℚ)) (p : F.Spin)
    (w : Wind ι) : Prop extends M.Traverses S p w where
  recur {x y} {E : Fin (w.n+1) → HS I K} {r c q h} :
    (∀ i, Envoy S x y (E i) r) → Tick S q →
    (∀ i, Notch (E i) c q (fun _ _ ↦ i.val)) → 0 ≤ h →
    ∀ (ce : ∀ i, F.Covers {seam x y (E i)} (recurCut x y E q h)) l k
      (hd : Batch.QEntries (denomRow w q)) (hc : ∀ i, Batch.QEntries (coefRow w q i)),
      (M.moveAt x y (E 0) r (ce 0) l k).comp ((p.single _ hd).cut (Set.empty_subset _)) =
      ∑ i : Fin w.n, (M.moveAt x y (E i.succ) r (ce _) l k).comp
        ((p.single _ (hc i)).cut (Set.empty_subset _))

def Calm (M : Roll F J) (S : Finset (Place ℚ)) {d} (op : F.Op F ∅ d) : Prop :=
  ∀ ⦃x y E r⦄, Envoy S x y E r → ∀ i j,
    (op.cut (Set.empty_subset _)).comp (M.move x y E r i j) =
      ((M.move x y E r i j).comp (op.cut (Set.empty_subset _))).pay (add_comm ..).le

end Roll

namespace Gambit

structure Right [Fintype D] [Fintype ι] [DecidableEq D] [DecidableEq ι]
    (g : Gambit F (D × ι)) (S : Finset (Place ℚ)) (p : F.Spin)
    (w : Wind ι) (wt : Wind Unit) : Prop where
  league_r : g.r.League S p
  league_t : g.t.League S p
  glides_v : g.v.Glides (Envoy S)
  stirs_v : g.v.Stirs S p
  turns_r : g.r.Turns S p w
  trace_t : g.t.Traverses S p wt
  pass : g.r.Pass g.t (Envoy S)
  pass_self : g.t.Pass g.t (Envoy S)
  factors : g.r.Factors g.t g.v (Envoy S)

structure Calm (g : Gambit F J) (S : Finset (Place ℚ)) {d}
    (op : F.Op F ∅ d) : Prop where
  calm_r : g.r.Calm S op
  calm_t : g.t.Calm S op
  calm_v : g.v.Calm S op

end Gambit

/-! ### Convenient forms at general cuts -/

namespace Roll

variable {S : Finset (Place ℚ)} {p : F.Spin}
  {x y : ℕ} {E G : HS I K} {r s d : HD I K} {A : Set (HD I K)}

private theorem restrict_cutEmpty {v} (op : F.Op F ∅ v) {A B}
    (h : F.Covers A B) :
    (op.cut (Set.empty_subset A)).restrict h = op.cut (Set.empty_subset B) :=
  restrict_restrict ..

theorem Calm.compAt {M : Roll F J} {op : F.Op F ∅ d} (calm : M.Calm S op)
    (env : Envoy S x y E r) (ce : F.Covers {seam x y E} A) (i j : J) :
    (op.cut (Set.empty_subset _)).comp (M.moveAt x y E r ce i j) =
      ((M.moveAt x y E r ce i j).comp (op.cut (Set.empty_subset _))).pay (add_comm ..).le := by
  have eq := congrArg (restrict · ce) (calm env i j)
  rw [restrict_comp _ _ ce ce, restrict_pay, restrict_comp _ _ ce ce, restrict_cutEmpty] at eq
  exact eq

theorem Stirs.at_cut {M : Roll F J} (stirs : M.Stirs S p) (env : Envoy S x y E r)
    {f : I.Mix} (he : Laid f E) (hr : Laid f r) (ce : F.Covers {seam x y E} A) (i j : J) :
    (M.moveAt x y E r ce i j).Stirs p p f :=
  (stirs env he hr i j).restrict (.singleton (he.seam x y)) ce

variable [Fintype D] [Fintype ι]
  {M : Roll F (D × ι)} {w : Wind ι} {q : RowSeq I Nat.Primes} {h : HB I}

theorem cover_all {B : Set (HD I K)} (hh : ∀ a ∈ B, F.Covers {a} A) :
    F.Covers B A := fun d =>
  F.den_le fun a ha pos => (F.le_den (Set.mem_singleton a) pos d).trans (hh a ha d)

theorem Traverses.traceAt (ok : M.Traverses S p w)
    (envE : Envoy S x y E r) (envG : Envoy S x y G s) (tick : Tick S q)
    {j : RowSeq I ℕ} (foll : Follows E G q j) (pos : 0 ≤ h)
    (pin : F.Covers {mark x (HP.tagPrime q h)} A)
    (ce : F.Covers {seam x y E} A) (cg : F.Covers {seam x y G} A)
    (nz : 0 ≤ r+s) (l k : ι) (hqp : Batch.QEntries (traceRow w q j l k)) :
    ∑ d, mcomp (M.moveAt y x (turn G) s (cover_flip cg)) (M.moveAt x y E r ce) (d,l) (d,k) =
      ((p.single _ hqp).cut (Set.empty_subset _)).pay nz := by
  have hc : F.Covers (traceCut x y E G q h) A :=
    cover_all <| by rintro _ (rfl|rfl|rfl) <;> assumption
  have eq := congrArg (restrict · hc) (ok.trace envE envG tick foll pos
    (F.covers_subset <| by simp [traceCut])
    (cover_flip (F.covers_subset <| by simp [traceCut])) nz l k hqp)
  rw [restrict_sum, restrict_pay, restrict_cutEmpty] at eq
  rw [← eq]
  apply Finset.sum_congr rfl
  intros
  rw [← mrestrict_apply, mrestrict_mcomp _ _ hc hc, mrestrict_moveAt, mrestrict_moveAt]

theorem Turns.recurAt (ok : M.Turns S p w)
    {E : Fin (w.n+1) → HS I K} {c : HT I}
    (env : ∀ i, Envoy S x y (E i) r) (tick : Tick S q)
    (notch : ∀ i, Notch (E i) c q (fun _ _ ↦ i.val)) (pos : 0 ≤ h)
    (pin : F.Covers {mark x (HP.tagPrime q h)} A)
    (ce : ∀ i, F.Covers {seam x y (E i)} A) (l k : D × ι)
    (hd : Batch.QEntries (denomRow w q)) (hc : ∀ i, Batch.QEntries (coefRow w q i)) :
    (M.moveAt x y (E 0) r (ce 0) l k).comp ((p.single _ hd).cut (Set.empty_subset _)) =
    ∑ i : Fin w.n, (M.moveAt x y (E i.succ) r (ce _) l k).comp
      ((p.single _ (hc i)).cut (Set.empty_subset _)) := by
  have ht : F.Covers (recurCut x y E q h) A := cover_all <| by
    rintro _ (rfl|⟨i,rfl⟩)
    · exact pin
    · exact ce i
  have eq := congrArg (restrict · ht) (ok.recur env tick notch pos
    (fun i ↦ F.covers_subset <| Set.singleton_subset_iff.mpr (.inr ⟨i,rfl⟩))
    l k hd hc)
  simpa only [restrict_sum, restrict_comp _ _ ht ht, restrict_moveAt, restrict_cutEmpty] using eq

end Roll

end OAI.NumberTheory.Langlands.BlochKato.TP.CX
