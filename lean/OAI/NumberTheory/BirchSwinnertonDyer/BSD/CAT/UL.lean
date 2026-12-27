module

public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT

/-! # Pointed metric ultralimits -/

open Filter Topology

variable {I : Type*} {X : I → Type*} [∀ i, PseudoMetricSpace (X i)]

/-- Family bounded relative to the basepoint along an ultrafilter. -/
def UL.Bd (l : Ultrafilter I) (o x : ∀ i, X i) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in (l : Filter I), dist (x i) (o i) ≤ C

namespace UL

variable {l : Ultrafilter I} {o x y z : ∀ i, X i}

theorem bd_self : Bd l x x :=
  ⟨0, Eventually.of_forall fun _ => by simp⟩

theorem Bd.symm (h : Bd l x y) : Bd l y x := by
  obtain ⟨C,h⟩ := h
  exact ⟨C,h.mono fun i h => (dist_comm ..).trans_le h⟩

theorem Bd.trans (h : Bd l x y) (g : Bd l y z) : Bd l x z := by
  obtain ⟨C,h⟩ := h
  obtain ⟨D,g⟩ := g
  refine ⟨D+C, ?_⟩
  filter_upwards [h,g] with i h g using (dist_triangle ..).trans (add_le_add g h)

theorem Bd.tendsto (h : Bd l y x) :
    Tendsto (fun i => dist (x i) (y i)) (l : Filter I)
      (𝓝 (limUnder l (fun i => dist (x i) (y i)))) := by
  obtain ⟨C,h⟩ := h
  obtain ⟨r,_,hr⟩ := isCompact_iff_ultrafilter_le_nhds.mp
    (isCompact_Icc (a:=0) (b:=C)) (l.map (fun i => dist (x i) (y i)))
      (le_principal_iff.mpr (show ∀ᶠ i in (l : Filter I), dist (x i) (y i) ∈ Set.Icc 0 C from
        h.mono (fun i h => ⟨dist_nonneg,h⟩)))
  exact tendsto_nhds_limUnder ⟨r,hr⟩

structure Pre (l : Ultrafilter I) (o : ∀ i, X i) where
  val : ∀ i, X i
  bd : Bd l o val

instance : PseudoMetricSpace (Pre l o) where
  dist x y := limUnder l fun i => dist (x.val i) (y.val i)
  dist_self x := by simpa using (tendsto_const_nhds (x:=0) (f:=(l : Filter I))).limUnder_eq
  dist_comm x y := by simp_rw [dist_comm (x.val _)]
  dist_triangle x y z := le_of_tendsto_of_tendsto'
    (z.bd.symm.trans x.bd).tendsto
    ((y.bd.symm.trans x.bd).tendsto.add (z.bd.symm.trans y.bd).tendsto)
      (fun _ => dist_triangle ..)

end UL

/-- Pointed ultralimit of a family of metric spaces. -/
def UL (l : Ultrafilter I) (o : ∀ i, X i) :=
  SeparationQuotient (UL.Pre l o)

namespace UL

variable {l : Ultrafilter I} {o x y z : ∀ i, X i}

instance : MetricSpace (UL l o) :=
  inferInstanceAs (MetricSpace (SeparationQuotient (Pre l o)))

open Classical in
/-- Point represented by a family (basepoint for unbounded families). -/
def mk (l : Ultrafilter I) (o x : ∀ i, X i) : UL l o :=
  SeparationQuotient.mk (if h : Bd l o x then ⟨x,h⟩ else ⟨o,bd_self⟩ : Pre l o)

instance : Zero (UL l o) := ⟨mk l o o⟩

@[simp] theorem mk_base : mk l o o = 0 := rfl

variable {a b : UL l o}

/-- Representation of a limit point by a bounded family. -/
def Rep (a : UL l o) (x : ∀ i, X i) : Prop :=
  Bd l o x ∧ mk l o x = a

theorem Rep.bd (h : a.Rep x) : Bd l o x := h.1
theorem Rep.mk (h : a.Rep x) : UL.mk l o x = a := h.2
theorem Bd.rep (h : Bd l o x) : (mk l o x).Rep x := ⟨h,rfl⟩

theorem rep_zero : (0 : UL l o).Rep o := bd_self.rep

theorem exists_rep (a : UL l o) : ∃ x, a.Rep x := by
  obtain ⟨⟨x,h⟩,rfl⟩ := SeparationQuotient.surjective_mk a
  exact ⟨x,h,by simp [mk,h]⟩

def repr (a : UL l o) : ∀ i, X i := (exists_rep a).choose

theorem rep (a : UL l o) : a.Rep a.repr := (exists_rep a).choose_spec

@[simp] theorem mk_repr (a : UL l o) : mk l o a.repr = a := a.rep.mk

theorem dist_mk (hx : Bd l o x) (hy : Bd l o y) :
    dist (mk l o x) (mk l o y) = limUnder l fun i => dist (x i) (y i) := by
  unfold mk
  rw [_root_.dite_eq_left hx, _root_.dite_eq_left hy]
  exact SeparationQuotient.dist_mk _ _

theorem tendsto_dist_mk (hx : Bd l o x) (hy : Bd l o y) :
    Tendsto (fun i => dist (x i) (y i)) (l : Filter I)
      (𝓝 (dist (mk l o x) (mk l o y))) := by
  rw [dist_mk hx hy]
  exact (hy.symm.trans hx).tendsto

theorem Rep.dist_lim (hx : a.Rep x) (hy : b.Rep y) :
    Tendsto (fun i => dist (x i) (y i)) (l : Filter I) (𝓝 (dist a b)) := by
  rw [← hx.mk, ← hy.mk]
  exact tendsto_dist_mk hx.bd hy.bd

theorem Rep.unique (hx : a.Rep x) (hy : b.Rep x) : a = b :=
  hx.mk.symm.trans hy.mk

theorem rep_iff (hx : a.Rep x) :
    a.Rep y ↔ Tendsto (fun i => dist (y i) (x i)) (l : Filter I) (𝓝 0) := by
  constructor
  · intro hy
    simpa using hy.dist_lim hx
  intro h
  have hy : Bd l o y :=
    hx.bd.trans ⟨1,h.eventually (ge_mem_nhds zero_lt_one)⟩
  exact ⟨hy,dist_eq_zero.mp (tendsto_nhds_unique (hy.rep.dist_lim hx) h)⟩

theorem eq_iff (hx : a.Rep x) (hy : b.Rep y) :
    a = b ↔ Tendsto (fun i => dist (x i) (y i)) (l : Filter I) (𝓝 0) := by
  rw [← rep_iff hy]
  exact ⟨by rintro rfl; exact hx, hx.unique⟩

theorem mk_eq_iff (hx : Bd l o x) (hy : Bd l o y) :
    mk l o x = mk l o y ↔ Tendsto (fun i => dist (x i) (y i)) (l : Filter I) (𝓝 0) :=
  eq_iff hx.rep hy.rep

theorem Rep.congr (hx : a.Rep x) (h : ∀ᶠ i in (l : Filter I), x i = y i) :
    a.Rep y := (rep_iff hx).mpr (tendsto_const_nhds.congr'
      (h.mono fun i h => by simp [h]))

section Diagonal

variable {A : I → Type*}

private theorem diagonal_aux (o : ∀ i, A i)
    (P : ℕ → ∀ i, A i → Prop)
    (hs : ∀ n, ∀ᶠ i in (l : Filter I), ∃ x, ∀ k < n, P k i x)
    (hlim : ∀ i, (∀ n, ∃ x, ∀ k < n, P k i x) → ∃ x, ∀ k, P k i x) :
    ∃ x : ∀ i, A i, ∀ n, ∀ᶠ i in (l : Filter I), P n i (x i) := by
  classical
  have local_choice (i : I) :
      ∃ x, ∀ n, (∃ y, ∀ k < n+1, P k i y) → P n i x := by
    by_cases h : ∃ n, ¬∃ x, ∀ k < n+1, P k i x
    · have hm : ∃ x, ∀ k < Nat.find h, P k i x := by
        cases he : Nat.find h with
        | zero => exact ⟨o i, by simp⟩
        | succ m => exact not_not.mp (Nat.find_min h (show m < Nat.find h by omega))
      obtain ⟨x,hx⟩ := hm
      refine ⟨x,fun n ⟨y,hy⟩ => hx n ?_⟩
      refine lt_of_not_ge fun hle => ?_
      exact Nat.find_spec h ⟨y,fun k hk => hy k (hk.trans_le (Nat.succ_le_succ hle))⟩
    push Not at h
    obtain ⟨x,hx⟩ := hlim i fun n => (h n).imp fun _ h k hk => h k (by omega)
    exact ⟨x,fun n _ => hx n⟩
  choose x hx using local_choice
  exact ⟨x,fun n => (hs (n+1)).mono fun i => hx i n⟩

/-- Countable diagonal selection along a countably incomplete ultrafilter. -/
theorem diagonal (hl : ∃ f : I → ℕ, Tendsto f (l : Filter I) atTop)
    (o : ∀ i, A i)
    (P : ℕ → ∀ i, A i → Prop)
    (hs : ∀ n, ∀ᶠ i in (l : Filter I), ∃ x, ∀ k < n, P k i x) :
    ∃ x : ∀ i, A i, ∀ n, ∀ᶠ i in (l : Filter I), P n i (x i) := by
  obtain ⟨f,hf⟩ := hl
  refine Exists.imp ?_ (diagonal_aux (l:=l) o (fun n i a => P n i a ∧ n < f i) ?_ ?_)
  · exact fun x hx n => (hx n).mono fun _ => And.left
  · intro n
    filter_upwards [hs n,hf.eventually (eventually_ge_atTop n)] with i hi h
    exact hi.imp fun _ g k hk => ⟨g k hk, hk.trans_le h⟩
  · intro i h
    obtain ⟨_,g⟩ := h (f i + 1)
    exact False.elim (lt_irrefl _ (g _ (Nat.lt_succ_self _)).2)

end Diagonal

private theorem local_complete {Y : Type*} [PseudoMetricSpace Y] [CompleteSpace Y]
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (a : ℕ → Y)
    (h : ∀ n, ∃ x, ∀ k < n, dist x (a k) ≤ r k) :
    ∃ x, ∀ k, dist x (a k) ≤ r k := by
  choose x hx using h
  have hc : CauchySeq x := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨k,hk⟩ := (hr.eventually (gt_mem_nhds (half_pos hε))).exists
    exact ⟨k+1,fun m hm n hn =>
      lt_of_le_of_lt (dist_triangle_right _ _ (a k)) ((add_lt_add
        ((hx _ _ hm).trans_lt hk) ((hx _ _ hn).trans_lt hk)).trans_eq (add_halves ε))⟩
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨y,fun k => le_of_tendsto (hy.dist tendsto_const_nhds)
    ((eventually_gt_atTop k).mono fun i hi => hx i k hi)⟩

theorem complete_of_or
    (h : (∀ i, CompleteSpace (X i)) ∨ ∃ f : I → ℕ, Tendsto f (l : Filter I) atTop) :
    CompleteSpace (UL l o) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨r,_,hpos,hr⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose N hN using fun k => Metric.cauchySeq_iff'.mp hu _ (hpos k)
  let a (k : ℕ) := u (N k)
  let P (n : ℕ) (i : I) (x : X i) := dist x ((a n).repr i) ≤ r n
  have hs : ∀ n, ∀ᶠ i in (l : Filter I), ∃ x, ∀ k < n, P k i x := by
    intro n
    obtain ⟨m,hm⟩ : ∃ m, ∀ k < n, N k ≤ m :=
      ((eventually_all_finite (Set.finite_Iio n)).mpr (fun k _ => eventually_ge_atTop (N k))).exists
    have : ∀ᶠ i in (l : Filter I), ∀ k < n, P k i ((u m).repr i) :=
      (eventually_all_finite (Set.finite_Iio n)).mpr fun k hk =>
        ((u m).rep.dist_lim (a k).rep).eventually (ge_mem_nhds (hN k m (hm k hk)))
    exact this.mono fun i hi => ⟨_,hi⟩
  obtain ⟨x,hx⟩ : ∃ x : ∀ i, X i, ∀ n, ∀ᶠ i in (l : Filter I), P n i (x i) := by
    rcases h with h|h
    · exact diagonal_aux o P hs fun i => local_complete hr (fun k => (a k).repr i)
    · exact diagonal h o P hs
  have hb : Bd l o x := ((a 0).rep.bd).trans ⟨r 0,hx 0⟩
  refine ⟨mk l o x,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨k,hk⟩ := (hr.eventually (gt_mem_nhds (half_pos hε))).exists
  have hk' : dist (mk l o x) (a k) < ε/2 :=
    (le_of_tendsto (hb.rep.dist_lim (a k).rep) (hx k)).trans_lt hk
  filter_upwards [eventually_ge_atTop (N k)] with m hm
  exact lt_of_le_of_lt (dist_triangle_right _ _ (a k)) ((add_lt_add
    ((hN k m hm).trans hk) hk').trans_eq (add_halves ε))

instance [∀ i, CompleteSpace (X i)] : CompleteSpace (UL l o) :=
  complete_of_or (.inl inferInstance)

theorem complete
    (h : ∃ f : I → ℕ, Tendsto f (l : Filter I) atTop) :
    CompleteSpace (UL l o) :=
  complete_of_or (.inr h)

theorem bd_of_le {r : I → ℝ} {s : ℝ} (hr : Tendsto r (l : Filter I) (𝓝 s))
    (h : ∀ᶠ i in (l : Filter I), dist (x i) (o i) ≤ r i) : Bd l o x := by
  refine ⟨s+1,?_⟩
  filter_upwards [h, hr.eventually (ge_mem_nhds (lt_add_one s))] with i hi hi'
  exact hi.trans hi'

theorem Rep.of_le (hx : a.Rep x) {r : I → ℝ}
    (hr : Tendsto r (l : Filter I) (𝓝 0))
    (h : ∀ᶠ i in (l : Filter I), dist (y i) (x i) ≤ r i) :
    a.Rep y :=
  (rep_iff hx).mpr (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) h hr)

section
variable {Y : I → Type*} [∀ i, PseudoMetricSpace (Y i)]
  {q : ∀ i, Y i} {f : ∀ i, X i → Y i} {K : ℝ}

/-- Descend representative-wise maps. -/
def map (q : ∀ i, Y i) (f : ∀ i, X i → Y i) (a : UL l o) : UL l q :=
  mk l q fun i => f i (a.repr i)

theorem Bd.map (hx : Bd l o x)
    (hf : ∀ᶠ i in (l : Filter I), ∀ u v, dist (f i u) (f i v) ≤ K * dist u v)
    (hb : Bd l q fun i => f i (o i)) :
    Bd l q fun i => f i (x i) :=
  hb.trans (bd_of_le (hx.tendsto.const_mul K) (hf.mono fun _ h => h _ _))

theorem Rep.map (hx : a.Rep x)
    (hf : ∀ᶠ i in (l : Filter I), ∀ u v, dist (f i u) (f i v) ≤ K * dist u v)
    (hb : Bd l q fun i => f i (o i)) :
    (UL.map q f a).Rep fun i => f i (x i) :=
  ((a.rep.bd.map hf hb).rep.of_le
    (by simpa using (hx.dist_lim a.rep).const_mul K)
    (hf.mono fun i h => h (x i) (a.repr i)))

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.UL
