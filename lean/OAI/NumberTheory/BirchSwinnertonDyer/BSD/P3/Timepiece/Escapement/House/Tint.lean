module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.House.Bill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.House.Tests
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Toll.Impl.Desk

/-!
# Tint: L¹ stability and approximation of synchronized ideals

On any finite product sectors, compare ordinary and/or synchronized
profiles, even piecewise. We prove the directed price estimate with
arbitrary pointwise budgets. We use existence of paints washing towards
the profile; at the call site, these are plateau approximants.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits MeasureTheory Filter
open scoped Topology ENNReal

namespace BSD.P3.Timepiece.Escapement.House
open P2 SharedCat
open scoped Cut
variable {p : Nat.Primes} {I : Type}

/-- Choice of profile. -/
inductive Chroma (p : Nat.Primes)
  | edge (E : Cut Seam) (h : E.val.Compact)
  | ink (f : Prof p) (h : 0 ≤ f)

def hue (X Y : Fob p) : Chroma p → Phase p → TimeAxis → ℝ
  | .edge E _ => fun _ z => E.val z
  | .ink f _ => raw X Y f

variable {R : Realization} [R.World] {z : ℝ} {c : Nat.Primes} {n : ℕ}
variable [Fintype I] [LinearOrder I]
variable (A : Drama R z c p n) (B : Block z I)

def image (i j : I) (X Y : Fob p) (s : State p I) : Chroma p → Subobject (A.obj B s)
  | .edge E _ => A.spec B i j E s
  | .ink f _ => A.sync B i j X Y f s

def heap (g : Grid p) (s : State p I) (i j : I) (X Y : Fob p) (a : g.Cell → Chroma p) :
    Subobject (A.obj B s) :=
  ⨆ k, (image A B i j X Y (g.pane s i j k) (a k)).push (A.arr B (s.pane_le ..))

variable {s : State p I} {i j : I} {U V : Set (Phase p)} {X Y : Fob p}

lemma heap_uniform (g : Grid p) (a : Chroma p) (hl : s.AllLive) :
    heap A B g s i j X Y (fun _ => a) = image A B i j X Y s a := by
  apply le_antisymm
  · refine iSup_le fun k => ?_
    have ht : (g.pane s i j k).AllLive := by simpa [Grid.pane]
    cases a with
    | edge E _ => exact A.spec_push B _ (ht i) (ht j) E
    | ink f _ => exact A.sync_push B _ (ht i) (ht j) ..
  cases a with
  | edge E _ =>
    rw [image, Drama.spec, ← Subobject.push_top, Subobject.push_le_iff_le_pull]
    refine A.pane_cover B (s := s.bend i j (-E.val)) (i := i) (j := j) (hl i) (hl j)
      g.west.curtain g.east.curtain fun a b => ?_
    rw [← Subobject.push_le_iff_le_pull, A.ran_push]
    refine le_iSup_of_le (a, b) ?_
    rw [image, Drama.spec, A.ran_push]
    exact A.ran_mono B _ _ (State.bend_pane ..).ge
  | ink f _ =>
    exact A.pane_sync B (hl i) (hl j) g.west.curtain g.east.curtain fun a b =>
      le_iSup_of_le (a, b) le_rfl

private lemma local_to_global (hs : Scene s i j U V) (g : Grid p)
    (a b : g.Cell → Chroma p) (h : Canvas p)
    (ha : ∀ k,
      Scene (g.pane s i j k) i j (U ∩ g.left k) (V ∩ g.right k) →
      ENNReal.ofReal (dirDist
        (image A B i j X Y (g.pane s i j k) (a k)) (image A B i j X Y (g.pane s i j k) (b k))) ≤
        bill R c n (g.pane s i j k) i j (U ∩ g.left k) (V ∩ g.right k) h) :
    ENNReal.ofReal (dirDist (heap A B g s i j X Y a) (heap A B g s i j X Y b)) ≤
      bill R c n s i j U V h := by
  rw [heap, heap, ← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  refine (ENNReal.ofReal_le_ofReal (dirDist_finset_sup_le ..)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => dirDist_nonneg ..)]
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) (bill_parts R c n hs g h)
  refine (ENNReal.ofReal_le_ofReal (dirDist_push_le ..)).trans (ha k ?_)
  have ht := s.scene hs.ne hs.live (g.west.curtain.measurable k.1) (g.east.curtain.measurable k.2)
  exact (hs.smaller ht.live (s.depth_pane_le i j _ _)).inter ht

attribute [local instance_reducible] Drama.obj in
private lemma edge_price (hs : Scene s i j U V) (E F : Cut Seam) (hF : F.val.Compact)
    (h : Canvas p)
    (bound : ∀ ψ ∈ V, ∀ z : TimeAxis, z • ψ ∈ U → ENNReal.ofReal (F.val z - E.val z) ≤ h ψ z) :
    ENNReal.ofReal (dirDist (A.spec B i j E s) (A.spec B i j F s)) ≤
      bill R c n s i j U V h := by
  rw [LengthInf.ofReal_dirDist, A.spec_ambient B _ (hs.live i) (hs.live j),
    A.spec_ambient B _ (hs.live i) (hs.live j)]
  have focus : Toll.Focus s.box i j U V :=
    ⟨eq_univ_of_forall hs.live, hs.ne, hs.mx, hs.my, hs.left, hs.right⟩
  refine (Toll.Impl.ideal_defect (A.eco B) focus hF).trans
    (mul_le_mul_right (setLIntegral_mono' hs.my fun ψ hψ => ?_) _)
  simp only [Toll.band]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_left (setLIntegral_mono' (hs.mx.preimage (by fun_prop)) (bound ψ hψ)) _

lemma Paint.cover_bounds {P : Paint p} {f : Prof p} {r : ℝ}
    (h : P.Covers X Y f r) (k : P.grid.Cell)
    (ψ) (hy : ψ ∈ P.grid.right k) (z : TimeAxis) (hx : z • ψ ∈ P.grid.left k) :
    (P.stain k f) z ∈ Icc (raw X Y f ψ z) (r * raw X Y f ψ z) := by
  generalize he : z • ψ = φ at hx
  obtain ⟨w, rfl⟩ := (X.smul_eq_iff Y _ _ _).mp he
  have t := h k _ hx _ hy w
  rw [← raw_strength X Y f φ ψ, mul_left_comm r, strength] at t
  exact ⟨le_of_mul_le_mul_left t.1 (TimeType.R_pos _),
    le_of_mul_le_mul_left t.2 (TimeType.R_pos _)⟩

private def spill : Chroma p → Prof p
  | .edge .. => 0
  | .ink f _ => f

private lemma spill_nonneg (a : Chroma p) : 0 ≤ spill a := by
  cases a
  · exact le_rfl
  · assumption

variable {series : ℕ → Paint p}

private lemma bracket (wash : Washes X Y series) (a : Chroma p) {δ : ℝ} (hδ : 0 < δ) (h₁ : δ < 1) :
    ∀ᶠ m in atTop, ∀ k : (series m).grid.Cell, ∀ t : State p I,
      Scene t i j (U ∩ (series m).grid.left k) (V ∩ (series m).grid.right k) →
      ∃ L H : Cut Seam, H.val.Compact ∧
        A.spec B i j H t ≤ image A B i j X Y t a ∧
        image A B i j X Y t a ≤ A.spec B i j L t ∧
        ∀ ψ ∈ (series m).grid.right k, ∀ z : TimeAxis, z • ψ ∈ (series m).grid.left k →
          hue X Y a ψ z - L.val z ≤ δ * raw X Y (spill a) ψ z ∧
          H.val z - hue X Y a ψ z ≤ δ * raw X Y (spill a) ψ z := by
  cases a with
  | edge E h =>
    exact .of_forall fun _ _ _ _ => ⟨E, E, h, le_rfl, le_rfl, by simp [hue, spill, raw_zero]⟩
  | ink f hf =>
    have hf' := smul_nonneg (sub_nonneg.mpr h₁.le) hf
    have hr : 1 < 1 + δ := lt_add_of_pos_right _ hδ
    filter_upwards [wash _ hf' _ hr, wash _ hf _ hr] with m hl hh k t ht
    refine ⟨(series m).cut k hf', (series m).cut k hf, (series m).compact ..,
      A.sync_of_high B ht ((series m).compact ..)
        (fun _ x _ y w => (hh k _ x.2 _ y.2 w).1),
      A.sync_of_low B ht ((series m).compact ..) ?_, ?_⟩
    · intro _ x _ y w
      apply (hl k _ x.2 _ y.2 w).2.trans
      rw [outProf_smul]
      linear_combination (mul_nonneg (sq_nonneg δ) (outProf_nonneg hf w))
    · intro ψ y z x
      have lo := (Paint.cover_bounds hl k _ y _ x).1
      rw [raw_smul] at lo
      simp only [hue, spill, Paint.cut]
      constructor
      · linear_combination lo
      · linear_combination (Paint.cover_bounds hh k _ y _ x).2

/-- L¹ estimate on a pair of phase sectors, all spectators live. -/
theorem tint (wash : Washes X Y series) (hs : Scene s i j U V)
    (a b : Chroma p) (h : Canvas p)
    (bound : ∀ ψ ∈ V, ∀ z : TimeAxis, z • ψ ∈ U →
      ENNReal.ofReal (hue X Y b ψ z - hue X Y a ψ z) ≤ h ψ z) :
    ENNReal.ofReal (dirDist (image A B i j X Y s a) (image A B i j X Y s b)) ≤
      bill R c n s i j U V h := by
  let err := spill a + spill b
  have tend : Tendsto (fun δ : ℝ => bill R c n s i j U V h +
      ENNReal.ofReal (weight X R c n s i j * (δ * wd err)))
      (𝓝[>] 0) (𝓝 (bill R c n s i j U V h)) := by
    simpa using tendsto_const_nhds (x := bill R c n s i j U V h) |>.add
      (ENNReal.tendsto_ofReal ((((continuous_id'.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))).mul_const (wd err)).const_mul (weight X R c n s i j)))
  refine ge_of_tendsto tend ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one)] with δ hδ
  rw [← smul_eq_mul δ, ← map_smul]
  have pos : 0 ≤ δ • err := smul_nonneg hδ.1.le (add_nonneg (spill_nonneg _) (spill_nonneg _))
  refine le_trans ?_ (bill_add_flood X Y R c n s i j U V h pos)
  have ap := bracket A B (i := i) (j := j) (U := U) (V := V) wash
  obtain ⟨m, lo, hi⟩ := ((ap a hδ.1 hδ.2).and (ap b hδ.1 hδ.2)).exists
  rw [← heap_uniform A B (series m).grid a hs.live, ← heap_uniform A B (series m).grid b hs.live]
  refine local_to_global A B hs _ _ _ _ fun k hk => ?_
  obtain ⟨L, _, _, _, la, ela⟩ := lo k _ hk
  obtain ⟨_, H, cH, hb, _, ehb⟩ := hi k _ hk
  refine (ENNReal.ofReal_le_ofReal (dirDist_mono la hb)).trans
    (edge_price A B hk L H cH _ fun ψ y z x => ?_)
  exact (ENNReal.ofReal_le_ofReal (show _ ≤ (hue X Y b ψ z - hue X Y a ψ z) +
      raw X Y (δ • err) ψ z from by
        rw [raw_smul, raw_add]
        linear_combination (ela _ y.2 _ x.2).1 + (ehb _ y.2 _ x.2).2)).trans
    ((ENNReal.ofReal_add_le).trans (add_le_add (bound _ y.1 _ x.1) le_rfl))

/-! ## Finite swatches -/

private lemma Buckets.hit (b : Buckets p) (φ : Phase p) : ∃! k, φ ∈ b.bin k := by
  obtain ⟨k, hk⟩ := mem_iUnion.mp (b.curtain.cover.ge (mem_univ φ))
  exact ⟨k, hk, fun l hl => by_contra fun h =>
    disjoint_left.mp (b.curtain.disjoint h) hl hk⟩

private lemma hit (g : Grid p) (φ ψ : Phase p) : ∃! k, φ ∈ g.left k ∧ ψ ∈ g.right k := by
  obtain ⟨a, ha, ua⟩ := g.west.hit φ
  obtain ⟨b, hb, ub⟩ := g.east.hit ψ
  exact ⟨(a, b), ⟨ha, hb⟩, fun k hk => Prod.ext (ua _ hk.1) (ub _ hk.2)⟩

/-- L¹ approximation, in subobject distance, including vs any ordinary product
grid approximants. -/
theorem tint_heap (wash : Washes X Y series) (hs : Scene s i j U V)
    (g : Grid p) (a b : g.Cell → Chroma p) (h : Canvas p)
    (bound : ∀ k, ∀ ψ ∈ V ∩ g.right k, ∀ z : TimeAxis, z • ψ ∈ U ∩ g.left k →
      ENNReal.ofReal |hue X Y (b k) ψ z - hue X Y (a k) ψ z| ≤ h ψ z) :
    ENNReal.ofReal (dist (heap A B g s i j X Y a) (heap A B g s i j X Y b)) ≤
      bill R c n s i j U V h := by
  choose cell mem uniq using hit g
  let cost (a b : g.Cell → Chroma p) : Canvas p := fun ψ z =>
    ENNReal.ofReal (hue X Y (b (cell (z • ψ) ψ)) ψ z - hue X Y (a (cell (z • ψ) ψ)) ψ z)
  have each (a b) :
      ENNReal.ofReal (dirDist (heap A B g s i j X Y a) (heap A B g s i j X Y b)) ≤
        bill R c n s i j U V (cost a b) :=
    local_to_global A B hs g a b (cost a b) fun k hk =>
      tint A B wash hk (a k) (b k) _ fun ψ hy z hx => by
        rw [uniq _ _ k ⟨hx.2, hy.2⟩]
  rw [dist_eq_dirDist_add]
  refine ENNReal.ofReal_add_le.trans ((add_le_add (each a b) (each b a)).trans
    (bill_joint R c n hs _ _ h fun ψ hy z hx => ?_))
  obtain ⟨hx', hy'⟩ := mem (z • ψ) ψ
  refine le_trans ?_ (bound _ ψ ⟨hy, hy'⟩ z ⟨hx, hx'⟩)
  dsimp only [cost]
  generalize hue X Y (a _) ψ z = x, hue X Y (b _) ψ z = y
  rcases le_total x y with H|H
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr H), add_zero, abs_of_nonneg (sub_nonneg.mpr H)]
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr H), zero_add,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr H)]

lemma tint_sync (wash : Washes X Y series) (hij : i ≠ j) (hl : s.AllLive)
    (g : Grid p) (a : g.Cell → Chroma p)
    {f} (hf : 0 ≤ f) {ε : ℝ} (he : 0 ≤ ε)
    (bound : ∀ k, ∀ ψ ∈ g.right k, ∀ z : TimeAxis, z • ψ ∈ g.left k →
      |raw X Y f ψ z - hue X Y (a k) ψ z| ≤ ε * raw X Y f ψ z) :
    dist (heap A B g s i j X Y a) (A.sync B i j X Y f s) ≤
      weight X R c n s i j * (ε * wd f) := by
  rw [← smul_eq_mul ε, ← map_smul]
  have pos := smul_nonneg he hf
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (weight_nonneg ..) (wd_nonneg pos))).mp ?_
  have e := bill_add_flood X Y R c n s i j univ univ 0 pos
  rw [bill_zero, zero_add, zero_add] at e
  have hs : Scene s i j univ univ :=
    ⟨hij, hl, .univ, .univ, by simp [Duration.Supported], by simp [Duration.Supported]⟩
  have est := tint_heap A B wash hs g a (fun _ => .ink f hf) (flood X Y (ε • f))
    fun k ψ hy z hx => ENNReal.ofReal_le_ofReal (by
      rw [raw_smul]
      exact bound k ψ hy.2 z hx.2)
  rw [heap_uniform _ _ _ _ hl] at est
  exact est.trans e

lemma scale_uniform (wash : Washes X Y series) (hij : i ≠ j) (hl : s.AllLive) {f} (hf : 0 ≤ f) :
    ∃ err : ℝ → ℝ, Tendsto err (𝓝 1) (𝓝 0) ∧
      ∀ᶠ r in 𝓝 1, ∀ A : Drama R z c p n,
        dist (A.sync B i j X Y (r • f) s) (A.sync B i j X Y f s) ≤ err r := by
  refine ⟨fun r => weight X R c n s i j * (|1-r| * wd f), ?_, ?_⟩
  · have cts : Continuous fun r : ℝ => weight X R c n s i j * (|1-r| * wd f) := by fun_prop
    simpa using cts.tendsto 1
  filter_upwards [eventually_ge_nhds zero_lt_one] with r hr A
  have h := tint_sync A B wash hij hl (series 0).grid (fun _ => .ink _ (smul_nonneg hr hf))
    hf (abs_nonneg (1-r)) fun _ ψ _ z _ => by
      rw [hue, raw_smul, ← one_sub_mul, abs_mul, abs_of_nonneg (raw_nonneg X Y hf ψ z)]
  rw [heap_uniform _ _ _ _ hl] at h
  exact h

open Ramp

namespace Paint

variable {f : Prof p}

/-- The piecewise approximant on the finite grid. -/
def swatch (P : Paint p) (hf : 0 ≤ f) (k : P.grid.Cell) : Chroma p :=
  .edge (P.cut k hf) (P.compact k f)

lemma mount_eq (G : Gate p I) (P : Paint p) (hf : 0 ≤ f) (Q) :
    ((P.room G A B).ink 0 f Q).push (P.mount G A B Q) =
      heap A B P.grid (G.s Q) G.i G.j G.X G.Y (P.swatch hf) := by
  apply eq_of_forall_ge_iff
  intro M
  rw [mounted_le_iff _ _ _ _ hf, heap, iSup_le_iff]
  refine forall_congr' fun k => ?_
  let piece (s : State p I) (h : s ≤ G.s Q) :=
    (A.spec B G.i G.j (P.cut k hf) s).push (A.arr B h) ≤ M
  have e {s t} {hs ht} (h : s = t) : piece s hs ↔ piece t ht := by subst t; rfl
  exact e (P.cabin_zero G Q k)

lemma tendsto_mount (G : Gate p I) (wash : Washes G.X G.Y series) (hf : 0 ≤ f) (Q) :
    Tendsto (fun m => (((series m).room G A B).ink 0 f Q).push ((series m).mount G A B Q))
      atTop (𝓝 (A.sync B G.i G.j G.X G.Y f (G.s Q))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have t : Tendsto (fun δ => weight G.X R c n (G.s Q) G.i G.j * (δ * wd f)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_id'.mpr nhdsWithin_le_nhds :
      Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0)).mul_const (wd f)).const_mul
        (weight G.X R c n (G.s Q) G.i G.j))
  obtain ⟨δ, hδ, hi⟩ := (eventually_mem_nhdsWithin.and (t.eventually (gt_mem_nhds hε))).exists
  change 0 < δ at hδ
  filter_upwards [wash _ hf _ (lt_add_of_pos_right 1 hδ)] with m hm
  rw [mount_eq _ _ _ _ hf]
  refine lt_of_le_of_lt (tint_sync A B wash G.board.ne (G.live Q) _ _ hf hδ.le ?_) hi
  intro k ψ y z x
  obtain ⟨lo, hi'⟩ := Paint.cover_bounds hm k ψ y z x
  simp only [swatch, hue, cut]
  rw [abs_of_nonpos (sub_nonpos.mpr lo)]
  linear_combination hi'

end Paint

end BSD.P3.Timepiece.Escapement.House

end OAI.NumberTheory.BirchSwinnertonDyer
