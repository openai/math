module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Dot
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Hydrate
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op.OpDelta
public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Cradle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Repeat

/-!
# Residue lift modulo row action

After paying the Feedback wage, on a PP-B slot.
This is on the U side only. It doesn't see Dock or the two fibers P, X.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen

open Filter Scale Studio Studio.Fabric DC

variable {R : Type} [Ring R]
variable {I : Batch}
variable {G : Type} [Group G] [TopologicalSpace G]

section Basic
variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {F : Fabric R (HD I G)} {s : F.Spin} {K : Set (HD I G)} {d : HD I G} {x : ℕ}
variable {A a : HP I G}

lemma chip_delta {b : I.Blocks} (h : s.Tuned) (c : Chop b A a)
    (crt : F.CRT (mark x a) (mark x A - mark x a))
    (hA : F.Monic K (mark x A)) (ha : F.Monic K (mark x a))
    (hs : Spread b.ν K) (hd : Laid b.ν d)
    (hi : (F.slot K (d + mark x A)).Van 1)
    {e : HD I G} (eq : d + mark x a = e)
    (w : (F.slot K d).H 1) :
    ∃ y, (s.act b.ν K d).H 1 w = (s.act b.ν K d).H 1
      (F.delta K (insert (mark x a) K) d e 0 1 y) := by
  let D := d + mark x A
  have hD : Laid b.ν D := hd.add (c.laid.mark _)
  have edge : e = D - (mark x A - mark x a) := by
    rw [← eq]
    unfold D; abel
  rw [edge] at eq ⊢
  have row := hA.pierce.add d
  have row' := ha.pierce.row eq
  have up := F.to_up K (sub_le_self D crt.right)
  obtain ⟨z, rfl⟩ := row.delta_surj (show (0:ℤ)+1=1 from rfl) hi w
  obtain ⟨y, hy⟩ := h.lift_piece c crt hs hD z
  refine ⟨y, ?_⟩

  rw [s.act_delta hs (.insert (c.laid.mark _) hs) hd hD, ← hy,
    ← s.act_delta hs (.insert (c.laid.mark _) hs) hd hD,
    row'.delta_to (show (0:ℤ)+1=1 from rfl) row (F.to_up K le_rfl) up (crt.spread K D) y]
  have id : (F.to_up K (le_refl d)).map = DC.id _ :=
    Hom.ext_apply (F.up_self K d)
  simp [id]
lemma chip_feedback {b : I.Blocks} (h : s.Tuned) (c : Chop b A a)
    (crt : F.CRT (mark x a) (mark x A - mark x a))
    (hA : F.Monic K (mark x A)) (ha : F.Monic K (mark x a))
    (hs : Spread I.all K) (hd : Laid I.all d)
    (hi : (F.slot K (d + mark x A)).Van 1)
    {f : HD I G} {m : F.Op F ∅ f}
    (st : m.Stirs s s I.τ)
    (w : (F.slot K d).H 1)
    {d' e : HD I G} (paid : d + f ≤ d') (eq' : d' + mark x a = e)
    (laid : Laid I.all d')
    (paid' : d + mark x a + f ≤ e)
    {z : F.Op F ∅ 0}
    (drip : Drip (m.cut (Set.empty_subset (insert (mark x a) K)))
      (z.cut (Set.empty_subset _)) paid') :
    ∃ y, (s.act I.τ K d').H 1 (((m.cut (Set.empty_subset _)).map paid).H 1 w) =
      (s.act I.τ K d').H 1 (F.delta K (insert (mark x a) K) d' e 0 1
        ((z.every _ _).H 0 y)) := by
  obtain ⟨v,hv⟩ := chip_delta h c crt hA ha (hs.of_all _) (hd.of_all _) hi rfl w
  obtain ⟨y,hy⟩ := drip v
  refine ⟨y, ?_⟩

  have eq :
      (s.act I.τ K d).H 1 w = (s.act I.τ K d).H 1 (F.delta _ _ _ _ 0 1 v) := by
    rw [← s.τ_factor b hs hd, hv, s.τ_factor b hs hd]
  have square := (st.cut (Set.empty_subset K)).H paid (hd.of_all _) (laid.of_all _) 1
  rw [square, eq, ← square,
    m.cut_delta (Set.empty_subset _) (ha.pierce.add _) (ha.pierce.row eq')
      paid paid' (show (0:ℤ)+1=1 from rfl) v, hy]


variable {p : Panel G} {f g : HD I G}

/-- Divisibility by `z` at slots with a particular chip. -/
def Melt (p : Panel G) (x : ℕ) (a : HP I G) (m : F.Op F ∅ f) (z : F.Op F ∅ 0) : Prop :=
  ∀ {T K d}, Seat (p.bed I) (hRoad I G) T K d → x ∈ T → mark x a ∈ K →
    Drip (m.cut (Set.empty_subset K)) (z.cut (Set.empty_subset K))
      (le_refl (d + f))

lemma Melt.pay {m : F.Op F ∅ f} {z : F.Op F ∅ 0}
    (h : Melt p x a m z) (fg : f ≤ g) : Melt p x a (m.pay fg) z :=
  fun seat hx ha => by
    unfold Op.cut
    rw [Op.restrict_pay]
    exact (h seat hx ha).raise (add_le_add_right fg _)

lemma Melt.loops {b : HP I G} {m : F.Op F ∅ (mark x b)} {z : F.Op F ∅ 0}
    (h : Melt p x a m z) (comm : z.Rhyme m m) (k : ℕ) :
    Melt p x a (m.loops k) (z ^ k) := by
  intro T L d seat hx ha
  let sub := Set.empty_subset L
  rw [m.cut_loops, show (z ^ k).cut sub = (z.cut sub)^k from
    map_pow (Op.restrictRing (F.covers_subset sub)) z k]
  refine drip_rep ?_ k (fun i _ => h ?_ hx ha) _
  · unfold Op.Rhyme at *
    rw [← Op.cut_comp, ← Op.cut_comp, comm]
    exact Op.restrict_pay ..
  · rw [← map_nsmul]
    exact seat.add_mark hx _

lemma single_diag (s : F.Spin) (v hv) (d : HD I G) :
    (s.single v hv).diag d = s.act (I.diag v hv) ∅ d := by
  simpa [Op.cut] using (s.act_single v hv ∅ d).symm

lemma single_rhyme {m : F.Op F ∅ f} (v hv)
    (st : m.Stirs s s (I.diag v hv)) : (s.single v hv).Rhyme m m := by
  apply Op.ext
  intro d e h
  have de : d + f ≤ e := by simpa using h
  rw [Op.pay_map, m.comp_map _ (add_zero d).le de,
    (s.single v hv).comp_map _ de (add_zero e).le]
  change (m.map de).comp ((s.single v hv).diag d) =
    ((s.single v hv).diag e).comp (m.map de)
  rw [single_diag, single_diag]
  exact Hom.ext_apply fun x => (st de (.diag ..) (.diag ..) x).symm

lemma act_one (s : F.Spin) (d : HD I G) : s.act 1 ∅ d = DC.id _ := by
  ext x
  obtain ⟨x,rfl⟩ := F.rf_surj ∅ d x
  have laid : Laid (1 : I.Mix) d := by
    rw [(draw d).laid]
    filter_upwards with n i j hij
    have : i = j := by simpa [Matrix.one_apply] using hij
    rw [this]
  rw [s.act_rf .empty laid]
  change (F.rf _ _).f _ = (F.rf _ _).f _
  congr 1
  exact Subtype.ext (by simp)

lemma single_mul (s : F.Spin) (v hv w hw u hu)
    (hm : ∀ n i, u n i = v n i * w n i) :
    s.single v hv * s.single w hw = s.single u hu := by
  apply Op.ext_diag
  intro d
  have diag : I.diag v hv * I.diag w hw = I.diag u hu := by
    apply Subtype.ext
    funext n
    simp only [Subring.coe_mul,Pi.mul_apply,Batch.diag_val,Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i => (hm n i).symm)
  rw [Op.mul_diag, single_diag, single_diag, single_diag, ← diag,
    s.act_mul .empty (.diag ..) .empty (.diag ..)]
  rfl

lemma entries_pow {v : ∀ n, I n → ℤ} (hv : Batch.QEntries v) (k : ℕ) :
    Batch.QEntries (fun n i => v n i ^ k) := by
  change RowQP (fun n i => ((v n i ^ k : ℤ) : ℝ))
  simp only [Int.cast_pow]
  exact RowQP.pow hv k

lemma single_pow (s : F.Spin) (v hv) (k : ℕ) :
    s.single v hv ^ k = s.single (fun n i => v n i ^ k) (entries_pow hv k) := by
  induction k with
  | zero =>
    have e : I.diag (fun n i => v n i ^ 0) (entries_pow hv 0) = 1 := by
      apply Subtype.ext
      funext n
      simp
    apply Op.ext_diag
    intro d
    rw [pow_zero, Op.one_eq, Op.id_diag, single_diag, e, act_one]
  | succ k ih =>
    rw [pow_succ,ih]
    exact single_mul s _ _ _ _ _ _ (fun n i => pow_succ _ k)

lemma Melt.loops_single {b : HP I G} {m : F.Op F ∅ (mark x b)} (v hv)
    (h : Melt p x a m (s.single v hv)) (st : m.Stirs s s (I.diag v hv)) (k : ℕ) :
    Melt p x a (m.loops k) (s.single (fun n i => v n i ^ k) (entries_pow hv k)) := by
  rw [← single_pow]
  exact h.loops (single_rhyme _ _ st) k

lemma Splinters.entries {π : I.Blocks} {q : RowSeq I Nat.Primes} {r : HB I}
    (h : Splinters π q r) :
    Batch.QEntries (fun n i => (q n i).val) := by
  change RowQP (fun n i => (((q n i).val : ℤ) : ℝ))
  simp only [Int.cast_natCast]
  exact h.qp

end Basic
variable [GalCompact G] [Stabilizers G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [HasContact G]
variable [PaletteAPI G] [ForestTheorem]
variable {p : Panel G} {x y : ℕ} {T : Finset ℕ} {K : Set (HD I G)}
variable {F : Fabric R (HD I G)} {s : F.Spin}

/-- The chip-slot residue return with Feedback. On cohomology.
No Gamma, Movement or Dock involved yet. -/
lemma return_chip (use : p.Use F) (tuned : s.Tuned)
    {k : HB I} (hk : k ≪ₙ 1)
    (hs : F.Steer (p.bed I) (hRoad I G) true x K 0 T k)
    (spread : Spread I.all K) (ne : x ≠ y) (hy : y ∉ T)
    {B : HS I G} {c : HT I} (hB : Broad p.P B c)
    {a : HP I G} (chop : Chop I.oneBlock (spool G I) a)
    {f : HD I G} {m : F.Op F ∅ f} (st : m.Stirs s s I.τ)
    {z : F.Op F ∅ 0} (melt : Melt p x a m z)
    {d e e' u : HD I G}
    (cr : Cradle p x y T d) (eq : d + seam x y B = e)
    (laid : Laid I.all e) (laid' : Laid I.all e')
    (paid : e + f ≤ e') (eq' : e' + mark x a = u)
    (w : (F.slot (insert (seam x y B) K) e).H 1) :
    let J := insert (seam x y B) K
    ∃ v, (s.act I.τ J e').H 1 (((m.cut (Set.empty_subset _)).map paid).H 1 w) =
      (s.act I.τ J e').H 1 (F.delta J (insert (mark x a) J) e' u 0 1
        ((z.every _ _).H 0 v)) := by
  intro J
  have ht : LoomTree (hRoad I G) (insert y (insert x T)) J :=
    hs.tree.insert_seam (by simp) (by simp [ne.symm,hy]) hB.nonneg hB.short hB.short.turn
  have paid' : e + mark x a + f ≤ u := by
    rw [add_right_comm, ← eq']; gcongr
  refine chip_feedback tuned chop ?_
    (ht.monic_mark use.loom x spool_nonneg) (ht.monic_mark use.loom x chop.nonneg)
    (.insert (Laid.seam hB.flat x y) spread) laid ?_ st w paid eq' laid' paid' ?_
  · rw [← map_sub]
    exact use.loom.covered x chop.apart
  · rw [← eq]
    exact cr.after_Q use hk hs hB ne hy _ (by decide)
  · have hx : x ∈ insert y (insert x T) := by simp
    have seat := cr.seat use.loom.ok ne ht B chop.nonneg
    rw [eq] at seat
    exact (melt (seat.add_mark hx a) hx (Set.mem_insert ..)).raise paid'

end OAI.NumberTheory.Langlands.BlochKato.TP.Regen
