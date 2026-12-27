module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Moves
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Tuned
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Stereo
public import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Split
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
# Vanishing laws

We start at a tuned stack (real tests, well-scaled lengths via `bill`).
`raw` gives the specified cut for a finite family.
Vanishing and frequency subobjects, elementary operator laws,
crop systems and depth estimate: see `Tuned.laws` in `OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/Timepiece/Reed/Tuned/VanishingAPI.lean`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology _root_.CategoryTheory CategoryTheory BSD SharedCat FM
open BSD.Common.Hodge
open CategoryTheory.Limits

namespace BSDSpec.Timepiece.Reed

variable {C : Type 1} [SmallCategory C] [Abelian C] [Length C] [Length.Complete C]
  {p : Nat.Primes} {M : Type} {L : Levels} {W : Windows p (len : C → ℝ) L}

namespace Stack
variable (S : Stack (Cp p) M W)

/-- At fixed level: image of high intersections, shortened. -/
def raw (i : L.Index) (F : Finset (Test (Cp p) M)) : Subobject (W.V i) :=
  ⨅ j, ⨅ (h : i ≤ j), ⨅ (_ : i.m = j.m), (S.strict j F).push (W.lower h)

def steep (μ : M) (a : Center (Cp p)) (r s : ℝ) : Test (Cp p) M :=
  oneTest μ ⟨a, max r 0, le_max_right ..⟩ (max r 0 * s)

/-- Meet along an unbounded sequence of radii (depths). -/
def vanish (i : L.Index) (μ : M) (a : Center (Cp p)) (s : ℝ) :
    Subobject (W.V i) :=
  ⨅ n : ℕ, S.cut i (steep μ a n s)

def band (i : L.Index) (μ : M) (b : Bool) (J : Band) : Subobject (W.V i) :=
  S.vanish i μ (.zero b) J.fst ⊓ S.vanish i μ (.zero (!b)) (S.width μ - J.snd)

open Classical
def projected (i : L.Index) (μ : M) (b : Bool) (J : Band)
    (K : Subobject (W.V i)) : End (W.V i) :=
  epsilon fun f => Projects f (S.band i μ b J) K

def taylorAt (i : L.Index) (μ : M) (b : Bool) (J : Band) (c : Cp p) : End (W.V i) :=
  if h : ‖c‖ ≤ 1 then
    S.projected i μ b J (S.vanish i μ ⟨b, c, h⟩ J.length)
  else 0

def initial (i : L.Index) (μ : M) (b : Bool) (x : ℝ) : End (W.V i) :=
  S.taylorAt i μ b (left (S.width μ) x) 0

/-- Taylor rewrites on normalized data; frequencies from the differences of
initial (left-prefix) rewrites at zero. -/
def keys : Keys (Cp p) M W where
  width := S.width
  op i μ b t := match t.normalize (S.width μ) with
    | .freq J => S.initial i μ b J.snd - S.initial i μ b J.fst
    | .taylor J c => S.taylorAt i μ b J c

/-- Cropping to a prefix in a chosen orientation. -/
structure Crop (τ : Tuning) (μ : M) (b : Bool) (d : ℝ) where
  W' : Windows p (len : C → ℝ) L
  smaller : Stack (Cp p) M W'
  tuned : Tuned τ smaller
  weight : W'.weight = W.weight * (d / S.width μ)
  here : smaller.width μ = d
  other (ν) (h : μ ≠ ν) : smaller.width ν = S.width ν
  f (i) : W'.V i ⟶ W.V i
  mono (i) : Mono (f i)
  lower {i j} (h : j ≤ i) : f i ≫ W.lower h = W'.lower h ≫ f j
  image (i) : imageSubobject (f i) = S.keys.H i μ b (left (S.width μ) d)
  foreign (i T) (h : T.balls μ = .unit) :
    (smaller.cut i T).push (f i) = imageSubobject (f i) ⊓ S.cut i T
  remote (i ν rev t) (h : μ ≠ ν) :
    wire (f i) (smaller.keys.op i ν rev t) (S.keys.op i ν rev t)
  band (i J) (h : In d J) : (smaller.keys.H i μ b J).push (f i) = S.keys.H i μ b J
  van (i rev a t) (ha : ‖a‖ ≤ 1) :
    (smaller.keys.jet i μ rev a t).push (f i) ≤ S.keys.jet i μ rev a t
  taylor (i J a) (h : Taylor d J a) :
    wire (f i) (smaller.keys.op i μ b (.taylor J a)) (S.keys.op i μ b (.taylor J a))

def pitch (μ : M) : P3.Jump.Pitch := ⟨S.width μ, S.width_pos μ⟩

def stereo (i : L.Index) (μ : M) : P3.Jump.Stereo (Cp p) (End (W.V i)) where
  proj b J := S.keys.op i μ b (.freq J)
  repl b a J := S.keys.op i μ b (.taylor J a)

structure Laws (τ : Tuning) : Prop where
  raw_anti (i) : Antitone (S.raw i)
  raw_empty (i) : S.raw i ∅ = ⊤
  raw_single (i T) : S.raw i {T} = S.cut i T
  raw_eq (F) {i j} (h : i ≤ j) (same : i.m = j.m)
      (high : ∀ T ∈ F, T.cost ≤ j.dur) :
    S.raw i F = (S.strict j F).push (W.lower h)
  raw_short {i j} (h : j ≤ i) (same : j.m = i.m) (F) :
    (S.raw i F).push (W.lower h) = S.raw j F
  raw_lower {i j} (h : j ≤ i) (F) : (S.raw i F).push (W.lower h) ≤ S.raw j F
  size_raw (i F) :
    size (S.raw i F) = W.weight * i.m *
      (bill τ S.width (insert (.tail i.dur) F) - bill τ S.width F)
  raw_insert (i) (T) (h : T.cost ≤ i.dur) (F) :
    S.raw i (insert T F) = S.cut i T ⊓ S.raw i F
  raw_le {F G} (h : bill τ S.width (F ∪ G) ≤ bill τ S.width F) (i) :
    S.raw i F ≤ S.raw i G
  elementary : Elementary S S.keys
  stereo_laws (i μ) : (S.stereo i μ).Laws (S.pitch μ) (fun z => ‖z‖ = 1)
  van_le (i μ) (a : Center (Cp p)) (r s) :
    S.keys.jet i μ a.rev a.z s ≤ S.cut i (steep μ a r s)
  van_limit (i μ) (a : Center (Cp p)) (s) :
    Tendsto (fun r : ℝ => S.cut i (steep μ a r s)) atTop
      (𝓝 (S.keys.jet i μ a.rev a.z s))
  jet_size (i μ b a s) (ha : ‖a‖ ≤ 1) :
    size (S.keys.jet i μ b a s) =
      len (W.V i) * ((S.width μ - clip (S.width μ) s) / S.width μ)
  jet_anti (i μ b a) (ha : ‖a‖ ≤ 1) : Antitone (S.keys.jet i μ b a)
  jet_continuous (i μ b a) (ha : ‖a‖ ≤ 1) : Continuous (S.keys.jet i μ b a)
  raw_stable (i μ b t) (F) (h : ∀ T ∈ F, T.balls μ = .unit) :
    (S.raw i F).push (S.keys.op i μ b t) ≤ S.raw i F
  tail_stable (i μ b t d) :
    (W.tail i d).push (S.keys.op i μ b t) ≤ W.tail i d
  raw_steeper (i μ) (a : Center (Cp p)) {r t : ℝ} (h : t ≤ r) (s) :
    S.raw i {steep μ a r s} = S.raw i {steep μ a r s, steep μ a t s}
  crt {ι : Type} [Fintype ι] (i μ b) (c : ι → Cp p) (d : ι → ℝ)
      (hc : ∀ j, ‖c j‖ ≤ 1) (hsep : Pairwise (fun j k => ‖c j - c k‖ = 1))
      (hd : ∀ j, 0 ≤ d j) (hs : ∑ j, d j ≤ S.width μ)
      (x : El (W.V i)) (hx : x ∈ S.keys.H i μ b (left (S.width μ) (∑ j, d j)))
      (hk : ∀ j, x ∈ S.keys.jet i μ b (c j) (d j)) :
    x = 0
  repl_cont (i μ b c J) : Tendsto
    (fun a => rk (S.keys.op i μ b (.taylor J a) - S.keys.op i μ b (.taylor J c) :
      End (W.V i))) (𝓝 c) (𝓝 0)
  crop (μ b d) (h : 0 < d) (h' : d ≤ S.width μ) : Nonempty (S.Crop τ μ b d)

  depth_match (i μ b) (A B : Band) (c : Cp p) (v R : ℝ)
      (hA : In (S.width μ) A) (h0 : A.fst = 0) (hB : In (S.width μ) B)
      (hv : 0 ≤ v) (hc : valp p c = ↑v) (hR : max i.dur v < R)
      (hsA : A.length ≤ 1) (hsB : B.length ≤ 1)
      (x y : El (W.V i)) (hx : x ∈ S.keys.H i μ b A) (hy : y ∈ S.keys.H i μ b B)
      (hxy : x - y ∈ S.keys.jet i μ b c 1) (t : ℝ) (ht : t ≤ i.dur) :
    (y ∈ W.tail i t → x ∈ W.tail i (min i.dur (t + v * B.fst) - R * A.length)) ∧
    (x ∈ W.tail i t → y ∈ W.tail i (t - v * B.fst - R * B.length))

/-- Formula locality. -/
theorem op_eq {S T : Stack (Cp p) M W} (μ : M)
    (hw : S.width μ = T.width μ)
    (hc : ∀ i B d, S.cut i (oneTest μ B d) = T.cut i (oneTest μ B d))
    (i b t) :
    S.keys.op i μ b t = T.keys.op i μ b t := by
  have hv a s : S.vanish i μ a s = T.vanish i μ a s :=
    iInf_congr (fun _ => hc ..)
  have hp J K : S.projected i μ b J K = T.projected i μ b J K := by
    unfold projected band
    rw [hv, hv, hw]
  have ht J c : S.taylorAt i μ b J c = T.taylorAt i μ b J c := by
    simp only [taylorAt, hv, hp]
  simp only [keys, initial, hw, ht]

end Stack
end BSDSpec.Timepiece.Reed

namespace BSDSpec.Timepiece.Reed

/-! ## Density of algebraic integers in the closed unit ball -/

open Polynomial
variable {p : Nat.Primes}

/-- Replace coefficients by nearby integers, fixing 0 and 1. -/
private lemma monic_approx (f : Polynomial ℚ_[p]) (hf : f.Monic)
    (hc : ∀ n, ‖f.coeff n‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : Polynomial ℤ, g.Monic ∧ g.natDegree = f.natDegree ∧
      ∀ i, ‖(g.map (algebraMap ℤ ℚ_[p])).coeff i - f.coeff i‖ < δ := by
  have appr (x : ℚ_[p]) :
      ∃ k : ℤ, (x = 0 → k = 0) ∧ (x = 1 → k = 1) ∧
        (‖x‖ ≤ 1 → ‖(k : ℚ_[p]) - x‖ < δ) := by
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx, hδ]⟩
    by_cases hx' : x = 1
    · exact ⟨1, by simp [hx', hδ]⟩
    by_cases h : ‖x‖ ≤ 1
    · obtain ⟨k, hk⟩ :=
        PadicInt.denseRange_intCast.exists_dist_lt (⟨x, h⟩ : ℤ_[p]) hδ
      rw [dist_comm, dist_eq_norm] at hk
      refine ⟨k, ?_, ?_, fun _ => ?_⟩
      · simp [hx]
      · simp [hx']
      · rw [← PadicInt.coe_intCast]; exact hk
    · exact ⟨0, by simp [hx', h]⟩
  choose k kzero kone kapprox using appr
  let g : Polynomial ℤ :=
    ⟨.ofCoeff (Finsupp.mapRange k (kzero _ rfl) f.toFinsupp.coeff)⟩
  have hg : g.coeff f.natDegree = 1 := kone _ hf.coeff_natDegree
  have hd : g.natDegree ≤ f.natDegree :=
    natDegree_le_iff_coeff_eq_zero.mpr fun _ hn => kzero _ (coeff_eq_zero_of_natDegree_lt hn)
  refine ⟨g, monic_of_natDegree_le_of_coeff_eq_one _ hd hg,
      natDegree_eq_of_le_of_coeff_ne_zero hd (hg.symm ▸ one_ne_zero), fun i => ?_⟩
  rw [coeff_map, eq_intCast]
  exact kapprox _ (hc i)

private lemma integral_approx (x : PadicAlgCl p) (hx : ‖x‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y, IsIntegral ℤ y ∧ ‖x - y‖ < ε := by
  have hi : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  let f := minpoly ℚ_[p] x
  have hf : f.Monic := minpoly.monic hi
  have hdeg : f.natDegree ≠ 0 := (minpoly.natDegree_pos hi).ne'
  let d : ℝ := f.natDegree + 1
  have hd : 0 < d := by unfold d; positivity
  have hδ : 0 < (ε ^ f.natDegree) / d := by positivity
  obtain ⟨g, hg, heq, herr⟩ := monic_approx f hf ((spectralValue_le_one_iff hf).mp hx) hδ
  obtain ⟨y, hy, hy'⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt hδ
    (f := f) (minpoly.aeval ℚ_[p] x) hf (hg.map _) ((hg.natDegree_map _).trans heq)
    herr (IsAlgClosed.splits _)
  rw [max_eq_right hx, mul_one, mul_div_cancel₀ _ hd.ne',
    Real.pow_rpow_inv_natCast hε.le hdeg] at hy'
  have root := (mem_aroots'.mp hy).2
  rw [aeval_map_algebraMap] at root
  exact ⟨y, ⟨g, hg, root⟩, hy'⟩

theorem algebraic_dense (z : Cp p) (hz : ‖z‖ ≤ 1) : z ∈ closure {x | IsIntegral ℤ x} := by
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨x, hx⟩ := (Cp.denseRange p).exists_dist_lt z (lt_min hε one_pos)
  have hx₁ : ‖x‖ ≤ 1 := by
    rw [← norm_algebraMap' (Cp p), ← dist_zero_right]
    refine (dist_triangle_max _ z _).trans ?_
    rw [dist_zero_right, dist_comm _ z]
    exact max_le (hx.le.trans (min_le_right ..)) hz
  obtain ⟨y, hy, hy'⟩ := integral_approx x hx₁ hε
  refine ⟨_, hy.algebraMap, (dist_triangle_max _ _ _).trans_lt
    (max_lt (hx.trans_le (min_le_left ..)) ?_)⟩
  rw [dist_eq_norm, ← map_sub, norm_algebraMap']
  exact hy'

end BSDSpec.Timepiece.Reed

namespace BSDSpec.Timepiece.Reed

/-! ## Interval bookkeeping -/

variable {w : ℝ} {J : Band}

lemma clip_lb (w x) : 0 ≤ clip w x := le_max_left ..
lemma clip_ub (h : 0 ≤ w) (x) : clip w x ≤ w := max_le h (min_le_left ..)

lemma clip_fix {x} (h : 0 ≤ x) (h' : x ≤ w) : clip w x = x := by
  rw [clip, min_eq_right h', max_eq_right h]

lemma clipBand_in (h : 0 ≤ w) (J) : In w (clipBand w J) :=
  ⟨clip_lb .., clip_ub h _⟩

lemma In.fst_le (h : In w J) : J.fst ≤ w := J.fst_le_snd.trans h.2
lemma In.snd_nonneg (h : In w J) : 0 ≤ J.snd := h.1.trans J.fst_le_snd

lemma In.clip (h : In w J) : clipBand w J = J :=
  NonemptyInterval.ext (Prod.ext (clip_fix h.1 h.fst_le) (clip_fix h.snd_nonneg h.2))

lemma left_in (h : 0 ≤ w) (x) : In w (left w x) :=
  ⟨le_rfl, clip_ub h _⟩

lemma In.flip (h : In w J) : In w (flipBand w J) :=
  ⟨sub_nonneg.mpr h.2, sub_le_self w h.1⟩

lemma right_in (h : 0 ≤ w) (x) : In w (right w x) :=
  (left_in h _).flip

lemma In.length_le (h : In w J) : J.length ≤ w :=
  (sub_le_self J.snd h.1).trans h.2

lemma flipBand_twice (w J) : flipBand w (flipBand w J) = J :=
  NonemptyInterval.ext (Prod.ext (sub_sub_cancel w J.fst) (sub_sub_cancel w J.snd))

variable {K : Type} [NormedField K]

lemma Taylor.sanitize_eq {a : K} (h : Taylor w J a) : sanitize J a = a := by
  by_cases h' : J.fst = 0
  · simp [sanitize, h', h.2.1]
  · simp [sanitize, h', h.2.2.resolve_left h']

lemma In.taylor (h : In w J) (a : K) : Taylor w J (sanitize J a) := by
  refine ⟨h, ?_⟩
  unfold sanitize
  split_ifs <;> simp_all

/-! ## Respecting jets implies intertwining -/

variable {C : Type 1} [SmallCategory C] [Abelian C] {X Y : C}

lemma Projects.wire_of {e : End X} {e' : End Y} {A B : Subobject X} {A' B' : Subobject Y}
    (h : Projects e A B) (h' : Projects e' A' B') (f : X ⟶ Y)
    (ha : A.push f ≤ A') (hb : B.push f ≤ B') :
    wire f e e' := by
  rw [wire, Subobject.comm_idem_iff h.1 h'.1, h.2.1, h'.2.1, h.2.2, h'.2.2]
  exact ⟨ha, hb⟩

variable {p : Nat.Primes} {M N : Type} {L L' : Levels}

section Maps
variable {len : C → ℝ} {W : Windows p len L}
    {W' : Windows p len L'}

/-- Normalization and projection properties. -/
structure ProperKeys (k : Keys K M W) : Prop where
  pos (μ) : 0 < k.width μ
  norm (i μ b t) : k.op i μ b t = k.op i μ b (t.normalize (k.width μ))
  freq (i μ b J) (h : In (k.width μ) J) :
    Projects (k.op i μ b (.freq J))
      (k.H i μ b J)
      (k.H i μ b (left (k.width μ) J.fst) ⊔ k.H i μ b (right (k.width μ) J.snd))
  tay (i μ b J a) (h : Taylor (k.width μ) J a) :
    Projects (k.op i μ b (.taylor J a)) (k.H i μ b J) (k.jet i μ b a J.length)

variable {S : Stack K M W} {S' : Stack K N W'} {k : Keys K M W} {k' : Keys K N W'}
    {i : L.Index} {i' : L'.Index} {μ : M} {ν : N}

lemma Elementary.proper (hk : Elementary S k) : ProperKeys k :=
  ⟨by rw [hk.width]; exact S.width_pos, hk.normalize, hk.frequency, hk.taylor⟩

lemma ProperKeys.wire_of_jet (hk : ProperKeys k) (hk' : ProperKeys k')
    (f : W.V i ⟶ W'.V i') (hw : k.width μ = k'.width ν)
    (h : ∀ b a s, ‖a‖ ≤ 1 → 0 ≤ s → s ≤ k.width μ →
      (k.jet i μ b a s).push f ≤ k'.jet i' ν b a s)
    (b t) : wire f (k.op i μ b t) (k'.op i' ν b t) := by
  have onH (J) (hJ : In (k.width μ) J) :
      (k.H i μ b J).push f ≤ k'.H i' ν b J := by
    unfold Keys.H
    rw [← hw]
    refine le_inf ((Subobject.push_mono _ inf_le_left).trans
      (h _ _ _ (by simp) hJ.1 hJ.fst_le)) ((Subobject.push_mono _ inf_le_right).trans
      (h _ _ _ (by simp) (sub_nonneg.mpr hJ.2) (sub_le_self _ hJ.snd_nonneg)))
  rw [hk.norm, hk'.norm, ← hw]
  have pos := (hk.pos μ).le
  cases t with
  | freq J =>
    have v := clipBand_in pos J
    apply (hk.freq i μ b _ v).wire_of (hk'.freq _ _ _ _ (by rwa [← hw])) f (onH _ v)
    rw [Subobject.push_sup, ← hw]
    exact sup_le_sup (onH _ (left_in pos _)) (onH _ (right_in pos _))
  | taylor J a =>
    have v := (clipBand_in pos J).taylor a
    exact (hk.tay i μ b _ _ v).wire_of (hk'.tay _ _ _ _ _ (by rwa [← hw])) f (onH _ v.1)
      (h _ _ _ v.2.1 (NonemptyInterval.length_nonneg _) v.1.length_le)

lemma Elementary.wire_of_jet (hk : Elementary S k) (hk' : Elementary S' k')
    (f : W.V i ⟶ W'.V i') (hw : k.width μ = k'.width ν)
    (h : ∀ b a s, ‖a‖ ≤ 1 → 0 ≤ s → s ≤ k.width μ →
      (k.jet i μ b a s).push f ≤ k'.jet i' ν b a s)
    (b t) : wire f (k.op i μ b t) (k'.op i' ν b t) :=
  hk.proper.wire_of_jet hk'.proper f hw h b t

end Maps

variable [Length C] {W : Windows p (len : C → ℝ) L}
    {S : Stack K M W} {k k' : Keys K M W}

/-! ## Uniqueness -/

lemma Elementary.jet_limit (hk : Elementary S k)
    (i μ) (a : Center K) (s) (hs : 0 ≤ s) (hs' : s ≤ k.width μ) :
    Tendsto (fun r : ℚ≥0 => S.cut i (oneTest μ ⟨a, (r : ℝ), by positivity⟩ ((r : ℝ) * s)))
      atTop (𝓝 (k.jet i μ a.rev a.z s)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [LengthLattice.dist_eq]
  exact hk.limit i μ a s hs hs'

theorem Elementary.unique (hk : Elementary S k) (hk' : Elementary S k') : k = k' := by
  have hw := hk.width.trans hk'.width.symm
  have op : k.op = k'.op := by
    funext i μ b t
    suffices wire (𝟙 (W.V i)) (k.op i μ b t) (k'.op i μ b t) by simpa [wire]
    apply hk.wire_of_jet hk' _ (congrFun hw μ) _ b t
    intro b a s ha hs hs'
    rw [Subobject.push_id]
    exact le_of_eq (tendsto_nhds_unique (hk.jet_limit i μ ⟨b, a, ha⟩ s hs hs')
      (hk'.jet_limit _ _ _ _ hs (by rwa [← hw])))
  cases k
  cases k'
  exact congrArg₂ _ hw op

/-! ## Tail bookkeeping -/

namespace Levels.Index

lemma dur_zero_le (i : L.Index) : 0 ≤ i.dur := le_max_right ..

lemma D_le_dur (i : L.Index) : i.D ≤ i.dur := le_max_left ..

lemma dur_monotone : Monotone (dur (L := L)) :=
  fun _ _ h => max_le_max h.2 le_rfl

end Levels.Index

namespace Windows
variable (W) {i j : L.Index}

lemma tail_anti (i) : Antitone (W.tail i) := by
  intro d e h
  have he : i.atDepth (min i.D e) ≤ i := ⟨le_rfl, min_le_left ..⟩
  have hd : i.atDepth (min i.D d) ≤ i.atDepth (min i.D e) :=
    ⟨le_rfl, min_le_min le_rfl h⟩
  rw [tail, tail]
  refine FM.le_iff.mpr fun {x} hx => ?_
  rw [mem_kernelSubobject] at *
  rw [← W.lower_lower he hd, ap_comp, hx, map_zero]

lemma size_tail (i) (d) :
    size (W.tail i d) = W.weight * i.m * max (i.dur - max d 0) 0 := by
  have hd : i.atDepth (min i.D d) ≤ i := ⟨le_rfl, min_le_left ..⟩
  have := W.epi hd
  rw [tail, size_kernelSubobject, eq_sub_of_add_eq (len_kernel_add_len (W.lower hd)),
    W.length, W.length]
  change W.weight * i.m * _ - W.weight * i.m * max (min i.D d) 0 = _
  rw [← mul_sub]
  congr 1
  unfold Levels.Index.dur
  grind

lemma tail_zero (i) : W.tail i 0 = ⊤ := by
  apply eq_of_le_of_size_eq le_top
  rw [W.size_tail, size_top, W.length, max_self, sub_zero, max_eq_left i.dur_zero_le]

lemma tail_dur (i) : W.tail i i.dur = ⊥ := by
  rw [← size_eq_zero, W.size_tail, max_eq_left i.dur_zero_le, sub_self, max_self, mul_zero]

lemma tail_eq_kernel (h : i ≤ j) (same : i.m = j.m) :
    W.tail j i.dur = kernelSubobject (W.lower h) := by
  calc
    _ = W.tail j i.D := by
      apply eq_of_le_of_size_eq (W.tail_anti j i.D_le_dur)
      rw [W.size_tail, W.size_tail, max_eq_left i.dur_zero_le]; rfl
    _ = _ := by
      have e : j.atDepth (min j.D i.D) = i := by
        rw [min_eq_right h.2]
        cases i; cases j; cases same; rfl
      unfold tail
      exact (show ∀ (k) (hk : k ≤ j), k = i →
          kernelSubobject (W.lower hk) = kernelSubobject (W.lower h)
        by rintro _ _ rfl; rfl) _ _ e

end Windows
end BSDSpec.Timepiece.Reed

end OAI.NumberTheory.BirchSwinnertonDyer
