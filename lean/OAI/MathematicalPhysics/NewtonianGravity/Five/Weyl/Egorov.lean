module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.Weyl.Ordinary
import OAI.MathematicalPhysics.NewtonianGravity.Five.Test
import OAI.MathematicalPhysics.NewtonianGravity.Five.Transport
import OAI.MathematicalPhysics.NewtonianGravity.Five.Weyl.Localization

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Five.Weyl

open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate FastNormed FastWave

open Asymptotics Lens ContinuousLinearMap

/-! ### Projections in the packet space -/

variable {ι : Type} {l : Filter ι}

section Projection

variable {X : Type} [MeasureSpace X]

variable {S : Set X}

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  {r : ι → ℝ} {B C : ι → Y →L[ℂ] Wave X}

private lemma projO {S T : ι → Set X}
    (hs : ∀ᶠ i in l, MeasurableSet (S i) ∧ MeasurableSet (T i) ∧ S i ⊆ T i)
    (ht : (fun i => onSet (T i) ∘L B i) =O[l] r) :
    (fun i => onSet (S i) ∘L B i) =O[l] r := by
  have b : (fun i => onSet (S i)) =O[l] (fun _ => (1 : ℝ)) :=
    boundO (.of_forall fun _ => norm_onSet _)
  refine (postO b ht).congr' ?_ .rfl
  filter_upwards [hs] with i hi
  exact ContinuousLinearMap.ext fun _ => onSet_mono hi.1 hi.2.1 hi.2.2 _

variable [CompleteSpace Y] {A : ι → Y →L[ℂ] Y}

private lemma adjointO (hb : B =O[l] r) :
    (fun i => (B i).adjoint) =O[l] r :=
  (isBigO_of_le l fun _ => (LinearIsometryEquiv.norm_map _ _).le).trans hb

private lemma splitO (ms : MeasurableSet S)
    (hb : B =O[l] (fun _ => (1 : ℝ))) (hc : C =O[l] (fun _ => (1 : ℝ)))
    (hb' : (fun i => onSet Sᶜ ∘L B i) =O[l] r)
    (hc' : (fun i => onSet S ∘L C i) =O[l] r)
    (e : ∀ᶠ i in l, ∀ v w, ⟪v, A i w⟫_ℂ = ⟪B i v, C i w⟫_ℂ) :
    A =O[l] r := by
  refine ((postO (adjointO hb) hc').add (preO (adjointO hb') hc)).congr' ?_ .rfl
  filter_upwards [e] with i he
  refine ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun v => ?_
  rw [add_apply, inner_add_right, comp_apply, comp_apply, comp_apply,
    adjoint_inner_right, adjoint_inner_right, comp_apply,
    onSet_inner ms.compl, ← inner_add_right, onSet_add ms, he]

end Projection

/-! ### Exclusion via a test -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {S : System E}

variable {h T : ι → ℝ} {s : Side}
variable {a : E × E → ℂ} {O N : Set (E × E)}

private def evolve (S : System E) (h t : ℝ) : OpSpace E :=
  asOp (Hamilton.evolution S.pot h t)

private def back (S : System E) (a : E × E → ℂ) (h t : ℝ) : OpSpace E :=
  rot (Hamilton.evolution S.pot h) (-t) (Op h a)

private lemma evolveO (S : System E) (h T : ι → ℝ) :
    (fun i => evolve S (h i) (T i)) =O[l] (fun _ => (1 : ℝ)) :=
  boundO (.of_forall fun _ => asOp_norm _)

/-- A moving test separates an open launch region N from an open terminal
region O, for a bounded set of observation times I on a single side. -/
private structure Barrier (S : System E) (s : Side) (N : Set (E × E))
    (I : Set ℝ) (O : Set (E × E)) : Prop where
  initial : IsOpen N
  target : IsOpen O
  bound : ∃ M, ∀ t ∈ I, s.time t ∈ Icc 0 M
  separates : ∃ q, IsTest S q ∧ N ⊆ {z | q (0, z) = 1} ∧
    ∀ t ∈ I, Subsolution S s q (s.time t) ∧ O ⊆ {z | q (s.time t, z) = 0}

variable {b g : E × E → ℂ} {I J : Set ℝ}

private lemma Barrier.terminal (H : Barrier S s N I O)
    (hb : Nice b) (hi : tsupport b ⊆ N) {χ : E → ℝ}
    (hx : Nice χ) (he : ∀ z ∈ tsupport b, ∀ᶠ x in 𝓝 z.1, χ x = 1)
    (hh : Tendsto h l (𝓝[>] 0)) (hT : ∀ᶠ i in l, T i ∈ I) (n : ℕ) :
    (fun i => onSet O ∘L packets s (basic E) (h i) (s.time (T i)) ∘L
      evolve S (h i) (T i) ∘L OpLocal (h i) b χ) =O[l] (fun i => h i ^ n) := by
  obtain ⟨q, hq, hp, cut⟩ := H.separates
  obtain ⟨M, hm⟩ := H.bound
  have pos : ∀ᶠ i in l, 0 < h i := hh.eventually self_mem_nhdsWithin
  have m (t c : ℝ) : MeasurableSet {z | q (t, z) = c} :=
    (hq.smooth.continuous.comp (continuous_const.prodMk continuous_id)).measurable
      (measurableSet_singleton c)
  refine projO (hT.mono fun i ht => ⟨H.target.measurableSet, m _ 0, (cut _ ht).2⟩) ?_
  suffices init : _ from by
    have done := allTransport S s q hq l h (fun i => s.time (T i)) hh
      (hT.mono fun _ ht => ⟨(hm _ ht).1, (cut _ ht).1⟩) _ (localO hb pos χ) init n
    simp only [s.time_time] at done
    simp only [packets, basic_win]
    exact done
  intro f k
  refine projO (.of_forall fun _ =>
    ⟨(m 0 1).compl, H.initial.measurableSet.compl, compl_subset_compl.mpr hp⟩) ?_
  have ht : ∃ K, ∀ᶠ _i in l, (0 : ℝ) ∈ Icc 0 K := ⟨0, .of_forall fun _ => ⟨le_rfl, le_rfl⟩⟩
  have base := localize hb H.initial hi hh ht s f k
  have err := postO (constO (onSet Nᶜ))
    (postO (packetsO s f h (fun _ => 0)) (local_sub hb hx he pos k))
  refine (err.add base).congr_left fun i => ?_
  rw [comp_sub, comp_sub, sub_add_cancel]
  rfl

/-- The symbol g is invisible after this launch and time, both classically
and to all orders quantum mechanically. -/
private structure Excluded (S : System E) (g : E × E → ℂ) (N : Set (E × E))
    (I : Set ℝ) : Prop where
  vanishes : ∀ t ∈ I, ∀ z ∈ N, z ∈ S.vf.source t → g (S.vf.flow t z) = 0
  rapid {ι : Type} {l : Filter ι} {h T : ι → ℝ} {b : E × E → ℂ}
    (hb : Nice b) (hi : tsupport b ⊆ N) {χ : E → ℝ}
    (hx : Nice χ) (he : ∀ z ∈ tsupport b, ∀ᶠ x in 𝓝 z.1, χ x = 1)
    (hh : Tendsto h l (𝓝[>] 0))
    (hT : ∀ᶠ i in l, T i ∈ I) (n : ℕ) :
    (fun i => back S g (h i) (T i) ∘L OpLocal (h i) b χ) =O[l] (fun i => h i ^ n)

variable {N' : Set (E × E)}

private lemma Excluded.union (h1 : Excluded S g N I) (h2 : Excluded S g N' J) :
    Excluded S g (N ∩ N') (I ∪ J) := by
  constructor
  · exact fun t ht z hz => ht.elim
      (fun hi => h1.vanishes t hi z hz.1) (fun hj => h2.vanishes t hj z hz.2)
  intro ι l h T b hb hi χ hx he hh hT n
  have ev K : ∀ᶠ i in l ⊓ 𝓟 (T ⁻¹' K), T i ∈ K :=
    mem_inf_of_right (mem_principal_self _)
  have eq : l ⊓ 𝓟 (T ⁻¹' I) ⊔ l ⊓ 𝓟 (T ⁻¹' J) = l := by
    rw [← inf_sup_left, sup_principal, ← preimage_union, inf_eq_left, le_principal_iff]
    exact hT
  rw [← eq]
  exact (h1.rapid hb (hi.trans inter_subset_left) hx he (hh.mono_left inf_le_left) (ev I) n).sup
    (h2.rapid hb (hi.trans inter_subset_right) hx he (hh.mono_left inf_le_left) (ev J) n)

private lemma Barrier.excludes (H : Barrier S s N I O)
    (hg : Nice g) (hgo : tsupport g ⊆ O) :
    Excluded S g N I := by
  obtain ⟨M, hm⟩ := H.bound
  constructor
  · intro t hi z hz hv
    obtain ⟨q, hq, hp, cut⟩ := H.separates
    obtain ⟨hs, he⟩ := cut t hi
    rw [← s.time_time t] at hv ⊢
    by_contra hne
    have e : q _ = 0 := he (hgo (subset_tsupport g hne))
    have le := hs.le_terminal hq (hm t hi).1 hv
    rw [show q (0, z) = 1 from hp hz, e] at le
    exact not_le.mpr one_pos le
  intro ι l h T b hb hi χ hx he hh hT n
  suffices endpt : (fun i => Op (h i) g ∘L evolve S (h i) (T i) ∘L
      OpLocal (h i) b χ) =O[l] (fun i => h i ^ n) by
    refine (postO (evolveO S h (fun i => -T i)) endpt).congr_left fun i => ?_
    rw [back, rot, neg_neg]
    rfl
  have hs : tsupport (fun z => conj (g z)) ⊆ O :=
    hgo.trans' (closure_mono (fun _ hn h => hn (by simp only [h, map_zero])))
  have pos : ∀ᶠ i in l, 0 < h i := hh.eventually self_mem_nhdsWithin
  have bnd := packetsO (l := l) s (basic E) h (fun i => s.time (T i))
  refine splitO H.target.measurableSet (preO bnd (opO hg.star pos))
    (preO bnd (preO (evolveO S h T) (localO hb pos χ)))
    (localize hg.star H.target hs hh ⟨M, hT.mono fun _ => hm _⟩ s (basic E) n)
    (H.terminal hb hi hx he hh hT n)
    (pos.mono fun i hi v w => ?_)
  simp only [comp_apply, packets_inner]
  exact Op_inner hg hi v _

variable {R : Set (E × E)} {t : ℝ} {D : Set (K E)}

omit [MeasurableSpace E] [BorelSpace E] in
private lemma barrier_side (ht : 0 ≤ s.time t)
    (hr : IsCompact R) (hd : IsOpen D) (ho : IsOpen O)
    (sep : Disjoint (K.emb ⁻¹' D) O)
    (good : R ⊆ S.good t ∩ S.F t ⁻¹' D) :
    ∃ N, R ⊆ N ∧ ∃ I, (∀ᶠ σ in 𝓝 t, 0 ≤ s.time σ → σ ∈ I) ∧ Barrier S s N I O := by
  obtain ⟨q, hq, hp, hev⟩ := S.testSupply s ht hr hd (by rwa [s.time_time])
  let P u := Subsolution S s q u ∧ ∀ z, q (u, z) ≠ 0 → K.emb z ∈ D
  have hp' : ∀ᶠ u in 𝓝 (s.time t), u ∈ Ici 0 → P u :=
    eventually_nhdsWithin_iff.mp hev
  obtain ⟨M, hM⟩ := exists_gt (s.time t)
  let I := {σ | s.time σ ∈ Icc 0 M ∧ P (s.time σ)}
  have he : ∀ᶠ σ in 𝓝 t, 0 ≤ s.time σ → σ ∈ I := by
    filter_upwards [s.continuous_time.continuousAt.eventually hp',
      s.continuous_time.continuousAt (Iic_mem_nhds hM)] with σ h1 h2 h3
    exact ⟨⟨h3, h2⟩, h1 h3⟩
  refine ⟨_, hp, I, he, isOpen_interior, ho, ⟨M, fun _ h => h.1⟩,
    q, hq, interior_subset, fun σ hσ => ⟨hσ.2.1, ?_⟩⟩
  intro z hz
  by_contra hn
  exact disjoint_left.mp sep (hσ.2.2 z hn) hz

omit [MeasurableSpace E] [BorelSpace E] in
private lemma barrier (ht : t ≠ 0)
    (hr : IsCompact R) (hd : IsOpen D) (ho : IsOpen O)
    (sep : Disjoint (K.emb ⁻¹' D) O)
    (good : R ⊆ S.good t ∩ S.F t ⁻¹' D) :
    ∃ s N, R ⊆ N ∧ ∃ I ∈ 𝓝 t, Barrier S s N I O := by
  obtain ⟨s, hs⟩ : ∃ s : Side, 0 < s.time t :=
    (lt_or_gt_of_ne ht).elim (fun h => ⟨.past, neg_pos.mpr h⟩) (fun h => ⟨.future, h⟩)
  obtain ⟨N, hn, I, hi, h⟩ := barrier_side hs.le hr hd ho sep good
  refine ⟨s, N, hn, I, ?_, h⟩
  filter_upwards [hi, s.continuous_time.continuousAt (Ici_mem_nhds hs)] with σ h hp using h hp

/-- If g misses the limiting targets, exclude it on one side at a time. -/
private lemma exclude
    (hr : IsCompact R) (good : R ⊆ S.good t) (hc : IsCompact (S.F t '' R))
    (hg : Nice g) (avoid : Disjoint (S.F t '' R) (K.emb '' tsupport g)) :
    ∃ N, IsOpen N ∧ R ⊆ N ∧ ∃ I ∈ 𝓝 t, Excluded S g N I := by
  obtain ⟨D, V, hd, hv, hs, hs', sep⟩ := normal_separation hc.isClosed
    (hg.compact.image K.continuous_emb).isClosed avoid
  have ho := hv.preimage K.continuous_emb
  have dis := sep.preimage K.emb
  have launch := subset_inter good (image_subset_iff.mp hs)
  have target := image_subset_iff.mp hs'
  by_cases ht : t = 0
  · subst t
    have side (s : Side) := barrier_side (s := s) (by simp) hr hd ho dis launch
    obtain ⟨N, hn, I, hi, plus⟩ := side .future
    obtain ⟨N', hn', J, hj, minus⟩ := side .past
    refine ⟨_, plus.initial.inter minus.initial, subset_inter hn hn', _, ?_,
      (plus.excludes hg target).union (minus.excludes hg target)⟩
    exact (hi.and hj).mono fun σ h => (le_total 0 σ).elim
      (fun hp => .inl (h.1 hp)) (fun hp => .inr (h.2 (neg_nonneg.mpr hp)))
  · obtain ⟨s, N, hn, I, hi, h⟩ := barrier ht hr hd ho dis launch
    exact ⟨N, h.initial, hn, I, hi, h.excludes hg target⟩

/-! ### Statement -/

@[expose] public section

omit [MeasurableSpace E] [BorelSpace E] in
/-- Existence of admissible spatial cutoffs for `OpLocal`, as in (2:C). -/
lemma exists_spatial (hb : Nice b) (hs : tsupport b ⊆ S.omega) :
    ∃ χ : E → ℝ, Nice χ ∧ tsupport χ ⊆ S.reg ∧
      ∀ z ∈ tsupport b, ∀ᶠ x in 𝓝 z.1, χ x = 1 := by
  obtain ⟨χ, h1, h2, h3⟩ := cutoff (hb.compact.image continuous_fst)
    S.isOpen_reg (image_subset_iff.mpr hs)
  exact ⟨χ, h1, h2, fun _ hz => h3 _ ⟨_, hz, rfl⟩⟩

/-- Error of the localized expansion. The operator norm bound is uniform in
s ∈ I; write U(-s) for the adjoint by the group law. `series` is the sum
of powers of h times quantizations; `OpLocal` is the paper's C_h(b).
Any smooth real compactly supported cutoff χ equal to one near the projected
support works, in particular the ones in `exists_spatial`. -/
def LocalError (S : System E) (a : E × E → ℂ)
    (N : Set (E × E)) (I : Set ℝ) (c : ℕ → ST E → ℂ) : Prop :=
  ∀ b : E × E → ℂ, Nice b → tsupport b ⊆ N →
  ∀ χ : E → ℝ, Nice χ → (∀ z ∈ tsupport b, ∀ᶠ x in 𝓝 z.1, χ x = 1) →
  ∀ m : ℕ, 0 < m →
    ∃ C : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ s ∈ I,
      ‖(rot (Hamilton.evolution S.pot h) (-s) (Op h a) - series h c m s) ∘L OpLocal h b χ‖ ≤
        C * h^(2*m)

open Classical in
/-- a ∘ F_s, with a interpreted as zero at the faces at infinity:
by definition F_s embeds the ordinary value on `source s`, and gives `K.star`
otherwise. -/
def read (S : System E) (a : E × E → ℂ) (s : ℝ) (z : E × E) : ℂ :=
  if z ∈ S.vf.source s then a (S.vf.flow s z) else 0

/-- Conclusion of Theorem (3:egorov). Coefficients are given on all
spacetime. We ask also that their common compact phase support P (over I)
is contained in the intersection of domains throughout I. In particular,
all coefficients vanish outside P, near any launch already exploded. -/
def LocalExpansion (S : System E) (t : ℝ) (a : E × E → ℂ) (R : Set (E × E)) : Prop :=
  ∃ N, IsOpen N ∧ R ⊆ N ∧ N ⊆ S.omega ∧
  ∃ I, IsOpen I ∧ t ∈ I ∧
  ∃ c : ℕ → ST E → ℂ,
    (∀ j, Nice (c j)) ∧
    (∃ P, IsCompact P ∧ P ⊆ S.omega ∧
      ∀ s ∈ I, P ⊆ S.vf.source s ∧ ∀ j, tsupport (slice (c j) s) ⊆ P) ∧
    (∀ s ∈ I, ∀ z ∈ N, c 0 (s, z) = read S a s z) ∧
    LocalError S a N I c

end

/-! ### The reachable cutoff -/

private lemma reachable_part
    (ha : Nice a) (hr : IsCompact R) (good : R ⊆ S.good t) :
    ∃ d : E × E → ℂ, Nice d ∧ tsupport d ⊆ S.vf.source (-t) ∧
      ∃ N, IsOpen N ∧ R ⊆ N ∧ ∃ I ∈ 𝓝 t, Excluded S (fun z => a z - d z) N I := by
  have hc : IsCompact (S.F t '' R) :=
    hr.image_of_continuousOn fun _ hz => ((S.continuousAt_F t _ (good hz)).comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  -- The intersection of the targets with supp(a) is compact and reachable.
  let W := tsupport a ∩ K.emb ⁻¹' (S.F t '' R)
  have hw : IsCompact W := ha.compact.inter_right (hc.isClosed.preimage K.continuous_emb)
  have hs : W ⊆ S.vf.source (-t) := by
    rintro z ⟨_, x, _, e⟩
    by_cases hx : t ∈ S.vf.times x
    · rw [S.F_of_mem hx] at e
      rw [← K.isOpenEmbedding_emb.injective e]
      exact (S.vf.neg_pair hx).1
    · rw [S.F_of_notMem hx] at e
      exact False.elim (K.emb_ne_star z e.symm)
  obtain ⟨f, hf, hsub, h1⟩ := cutoff hw (S.vf.isOpen_source _) hs
  let d z := (f z : ℂ) * a z
  have hd : Nice d := ha.mul_left (by cd [hf.smooth])
  refine ⟨d, hd, hsub.trans' (closure_mono ?_), exclude hr good hc (ha.sub hd) ?_⟩
  · exact fun _ hn => Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hn)
  · rw [disjoint_left]
    rintro _ h ⟨z, hz, rfl⟩
    have hnot : (fun x => a x - d x) =ᶠ[𝓝 z] 0 := by
      by_cases h' : z ∈ tsupport a
      · filter_upwards [h1 z ⟨h', h⟩] with x hx
        simp only [d, hx, Complex.ofReal_one, one_mul, sub_self, Pi.zero_apply]
      · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h'] with x hx
        simp only [d, hx, Pi.zero_apply, mul_zero, sub_self]
    exact notMem_tsupport_iff_eventuallyEq.mpr hnot hz

/-! ### Combining ordinary error and exclusion -/

variable {d : E × E → ℂ} {c : ℕ → ST E → ℂ}

private lemma uniform {X : Type} [Norm X] {f : ℝ → ℝ → X} {n : ℕ}
    (hf : ∀ {ι : Type} {l : Filter ι} {h T : ι → ℝ},
      Tendsto h l (𝓝[>] 0) → (∀ᶠ i in l, T i ∈ I) →
      (fun i => f (h i) (T i)) =O[l] (fun i => h i ^ n)) :
    ∃ C : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ s ∈ I, ‖f h s‖ ≤ C * h^n := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp (hf tendsto_fst
    (tendsto_snd.eventually (eventually_mem_set.mpr (mem_principal_self I))))
  refine ⟨C, ?_⟩
  filter_upwards [eventually_prod_principal_iff.mp hC, self_mem_nhdsWithin] with h he hp s hs
  have e := he s hs
  rwa [Real.norm_of_nonneg (pow_nonneg (show 0 < h from hp).le n)] at e

private lemma combine_error (ha : Nice a) (hd : Nice d)
    (ex : Excluded S (fun z => a z - d z) N I) (ord : OrdinaryError S.pot d J c)
    (hn : N' ⊆ N) {I' : Set ℝ} (hi : I' ⊆ I ∩ J) :
    LocalError S a N' I' c := by
  intro b hb hs χ hx he m hm
  apply uniform
  intro ι l h T hh ht
  have hp : ∀ᶠ i in l, 0 < h i := hh.eventually self_mem_nhdsWithin
  have rapid := ex.rapid hb (hs.trans hn) hx he hh
    (ht.mono fun _ hv => (hi hv).1) (2*m)
  have herr : (fun i => back S d (h i) (T i) - series (h i) c m (T i)) =O[l]
      (fun i => h i ^ (2*m)) := by
    obtain ⟨C, hC⟩ := ord m hm
    apply powO (M := C) hp
    filter_upwards [ht, hh.eventually (eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one))]
      with i hv hw using hC _ hw _ (hi hv).2
  refine (rapid.add (preO herr (localO hb hp χ))).congr' ?_ .rfl
  filter_upwards [hp] with i hi
  unfold back
  rw [Op_sub ha hd hi, rot_sub, ← add_comp, sub_add_sub_cancel]

/-! ### Assembly -/

variable {C : Set (ST E)}

open Metric in
/-- On a small enough interval the supports have common compact phase bound
which survives over that *whole* interval. -/
private lemma shrink (ord : Ordinary S d J c C) (hi : I ∈ 𝓝 t) :
    ∃ L, IsOpen L ∧ t ∈ L ∧ L ⊆ I ∧ ∃ P, IsCompact P ∧ P ⊆ S.omega ∧
      ∀ s ∈ L, P ⊆ S.vf.source s ∧ ∀ j, tsupport (slice (c j) s) ⊆ P := by
  obtain ⟨r, hr, h⟩ := ord.compact.exists_cthickening_subset_open S.vf.isOpen_domain ord.sub
  let K := closedBall t (r / 2)
  let P := Prod.snd '' (C ∩ Prod.fst ⁻¹' K)
  have hp : IsCompact P :=
    (ord.compact.inter_right (isClosed_closedBall.preimage continuous_fst)).image continuous_snd
  refine ⟨interior (I ∩ K), isOpen_interior,
    mem_interior_iff_mem_nhds.mpr (inter_mem hi (closedBall_mem_nhds _ (half_pos hr))),
    interior_subset.trans inter_subset_left, P, hp,
    image_subset_iff.mpr (fun _ hz => S.vf.mem_dom (ord.sub hz.1)), ?_⟩
  intro s he
  have hs := (interior_subset he).2
  constructor
  · rintro _ ⟨⟨u, z⟩, ⟨hz, hu⟩, rfl⟩
    refine h (mem_cthickening_of_dist_le (s, z) (u, z) _ _ hz ?_)
    rw [Prod.dist_eq, dist_self]
    exact max_le ((dist_triangle_right s u t).trans
      ((add_le_add hs hu).trans_eq (add_halves r))) hr.le
  · exact fun j => closure_minimal
      (fun z hn => ⟨(s, z), ⟨ord.supp j (subset_tsupport _ hn), hs⟩, rfl⟩)
      hp.isClosed

public theorem localized
    (ha : Nice a) (hr : IsCompact R) (good : R ⊆ S.good t) :
    LocalExpansion S t a R := by
  obtain ⟨d, hd, reach, N, hn, hsub, I, hi, ex⟩ :=
    reachable_part ha hr good
  obtain ⟨J, hj, c, C, ord⟩ := ordinary hd reach
  obtain ⟨L, hl, ht, hL, hp⟩ := shrink ord (inter_mem hi hj)
  have hω := good.trans (S.good_subset _)
  refine ⟨_, hn.inter S.isOpen_omega, subset_inter hsub hω, inter_subset_right,
    L, hl, ht, c, ord.nice, hp, ?_, combine_error ha hd ex ord.error inter_subset_left hL⟩
  intro s hs z hz
  by_cases h : z ∈ S.vf.source s
  · rw [ord.principal s (hL hs).2 z h, read, ite_eq_left h]
    exact (sub_eq_zero.mp (ex.vanishes s (hL hs).1 z hz.1 h)).symm
  · rw [read, ite_eq_right h]
    by_contra hn
    exact h (@ord.sub (s, z) (ord.supp 0 (subset_tsupport _ hn)))

/-! ### Sharp window estimates -/

private def win (J : ℝ) : OpSpace E :=
  onSet {x | ‖x‖ ≤ J}

private lemma proj_sq {X : Type} [MeasureSpace X] {D : Set X} (m : MeasurableSet D)
    (v : Wave X) {f : X → ℂ} (hf : v =ᵐ[volume] f) :
    ‖onSet D v‖ ^ 2 = ∫ x, D.indicator (fun y => ‖f y‖ ^ 2) x := by
  rw [onSet, norm_mult_sq (memLp_indicator_one m)]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  by_cases h : x ∈ D <;> simp [h, hx]

private lemma win_ae (v : Wave E) (J : ℝ) :
    win J v =ᵐ[volume] {x : E | ‖x‖ ≤ J}.indicator ⇑v :=
  onSet_ae (measurableSet_le measurable_norm measurable_const) v

open Packet in
/-- Marginal domination by any integrable majorant of the packet mass in
the enlarged window. Integrating in momentum produces a convolution.
In its double integral we only need pairs for which both arguments are small. -/
private lemma marginal_bound {h : ℝ} (hh : 0 < h)
    (w v : Wave E) (J : ℝ) {g : E → ℝ} (hi : Integrable g) (hg : ∀ x, 0 ≤ g x)
    (hb : ∀ x, ‖x‖ ≤ J + 1 → (∫ p, ‖amp h w v (x,p)‖ ^ 2) ≤ g x) :
    (‖win 1 w‖ * ‖win J v‖) ^ 2 ≤ ∫ x, g x := by
  rw [mul_pow, ← integral_posDensity]
  refine integral_mono_ae (integrable_posDensity ..) hi ?_
  filter_upwards [ae_memLp_localized w v, pos_marginal hh w v] with x hx he
  let u : Wave E := hx.toLp _
  let D := {y : E | ‖y-x‖ ≤ 1 ∧ ‖y‖ ≤ J}
  have m : MeasurableSet D := (measurableSet_le
    (measurable_id.sub_const x).norm measurable_const).inter
      (measurableSet_le measurable_norm measurable_const)
  have eq : ‖onSet D u‖ ^ 2 = posDensity (win 1 w) (win J v) x := by
    apply norm_sq_localized
    filter_upwards [onSet_ae m u, hx.coeFn_toLp,
      (measurePreserving_sub_right volume x).quasiMeasurePreserving.ae (win_ae w 1),
      win_ae v J] with y hy hu hw hv
    rw [hy, hw, hv]
    by_cases h : ‖y-x‖ ≤ 1 <;> by_cases h' : ‖y‖ ≤ J <;> simp [D, h, h', u, hu]
  rw [← eq]
  by_cases hD : D.Nonempty
  · obtain ⟨y, h1, h2⟩ := hD
    have hz := (norm_sub_le y (y-x)).trans (add_le_add h2 h1)
    rw [sub_sub_cancel] at hz
    apply le_trans _ (hb x hz)
    rw [he.2, ← norm_sq_localized hx.coeFn_toLp]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_onSet_le D u) _
  · rw [norm_onSet_sq m, not_nonempty_iff_eq_empty.mp hD, measureReal_empty]
    exact hg x

open Packet in
private lemma sharp_windows {h : ℝ} (hh : 0 < h) (w v : Wave E)
    {J : ℝ} {O : Set (E × E)} (ho : MeasurableSet O)
    (hO : ∀ x p, ‖x‖ ≤ J + 1 ∨ ‖p‖ ≤ J + 1 → (x,p) ∈ O) :
    ‖win 1 w‖ * ‖win J v‖ ≤ ‖onSet O (transform h w v)‖ ∧
      ‖win 1 (fourierH h w)‖ * ‖win J (fourierH h v)‖ ≤ ‖onSet O (transform h w v)‖ := by
  have e := proj_sq ho _ (transform_ae hh w v)
  let g := O.indicator (fun z => ‖amp h w v z‖ ^ 2)
  have hi : Integrable g (volume.prod volume) := (integrable_sq_amp hh w v).indicator ho
  have h0 (z) : 0 ≤ g z := indicator_nonneg (fun _ _ => sq_nonneg _) _
  constructor <;> rw [← sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _),
    e, Measure.volume_eq_prod]
  · rw [integral_prod _ hi]
    refine marginal_bound hh _ _ _ hi.integral_prod_left
      (fun _ => integral_nonneg fun _ => h0 _) ?_
    intro x hx
    simp only [g, indicator_of_mem (hO x _ (.inl hx))]
    exact le_rfl
  · rw [integral_prod_symm _ hi]
    refine marginal_bound hh _ _ _ hi.integral_prod_right
      (fun _ => integral_nonneg fun _ => h0 _) ?_
    intro p hp
    rw [← integral_neg_eq_self]
    simp only [g, indicator_of_mem (hO _ p (.inr hp)),
      amp_fourier hh w v, norm_mul, norm_cisH, one_mul]
    exact le_rfl

private lemma half_win {v : Wave E} (hv : ‖v‖ = 1)
    (ht : ‖Packet.tail v 1‖ ≤ 1/2) :
    1/2 ≤ ‖win 1 v‖ := by
  have e := onSet_add (measurableSet_le measurable_norm (measurable_const (a := 1))) v
  simp only [compl_ofPred, not_le] at e
  have h : 1 ≤ ‖win 1 v‖ + 1/2 :=
    ((congrArg norm e).trans hv).ge.trans
      ((norm_add_le ..).trans (add_le_add le_rfl ht))
  linarith only [h]

variable (E) in
private lemma lens_mass (s : Side) (M : ℝ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 M,
      1/2 ≤ ‖win 1 (lensWin (E := E) s h t)‖ ∧
      1/2 ≤ ‖win 1 (fourierH h (lensWin (E := E) s h t))‖ := by
  have small (c : ℝ) : ∀ᶠ h in 𝓝[>] (0 : ℝ), c * delta h ≤ 1/2 :=
    (delta_tendsto.const_mul c).eventually (eventually_le_nhds (by rw [mul_zero]; norm_num))
  obtain ⟨C, _, hC⟩ := concentration_mom E 1 one_pos
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, small (1+M), small C] with h hh h1 h2 t ht
  constructor
  · have hx : delta h * (1+t) ≤ 1 := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (by gcongr; exact ht.2) (delta_pos hh.1).le).trans
        (h1.trans (by norm_num))
    apply half_win (norm_lensWin ..)
    rw [concentration_pos E _ _ _ _ hh.1 ht.1 hx, norm_zero]
    positivity
  · exact half_win (by rw [LinearIsometryEquiv.norm_map, norm_lensWin])
      ((hC _ _ _ hh ht.1).trans h2)

private lemma window_bound (s : Side) (M J : ℝ)
    {O : Set (E × E)} (ho : MeasurableSet O)
    (hO : ∀ x p, ‖x‖ ≤ J + 1 ∨ ‖p‖ ≤ J + 1 → (x,p) ∈ O) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 M, ∀ B : OpSpace E,
      ‖win J ∘L B‖ + ‖win J ∘L asOp (fourierH h) ∘L B‖ ≤
        4 * ‖onSet O ∘L packets s (basic E) h t ∘L B‖ := by
  filter_upwards [self_mem_nhdsWithin, lens_mass E s M] with h hh hm t ht B
  let w : Wave E := lensWin s h t
  let P := onSet O ∘L Packet.transform h w ∘L B
  have bound (A : OpSpace E) {r : ℝ} (hr : 1/2 ≤ r)
      (ha : ∀ v, r * ‖A v‖ ≤ ‖P v‖) : ‖A‖ ≤ 2 * ‖P‖ := by
    apply opNorm_le_bound _ (by positivity)
    intro v
    have e := (mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans
      ((ha v).trans (P.le_opNorm v))
    linarith only [e]
  rw [packets, basic_win]
  apply le_trans _ (show (2 * ‖P‖ + 2 * ‖P‖) ≤ 4 * ‖P‖ by linarith only)
  exact add_le_add
    (bound _ (hm t ht).1 fun v => (sharp_windows hh w (B v) ho hO).1)
    (bound _ (hm t ht).2 fun v => (sharp_windows hh w (B v) ho hO).2)

public theorem window {z : E × E} (hω : z ∈ S.omega)
    {A : Set ℝ} (hc : IsCompact A)
    (he : ∀ t ∈ A, z ∈ S.good t ∧ t ∉ S.vf.times z) (J : ℝ) :
    ∃ N, IsOpen N ∧ z ∈ N ∧ N ⊆ S.omega ∧
    ∃ I, IsOpen I ∧ A ⊆ I ∧
      ∀ b : E × E → ℂ, Nice b → tsupport b ⊆ N →
      ∀ χ : E → ℝ, Nice χ → (∀ y ∈ tsupport b, ∀ᶠ x in 𝓝 y.1, χ x = 1) →
      ∀ n : ℕ, ∃ C : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ r ∈ I,
        let P := onSet {x : E | ‖x‖ ≤ J}
        let B := asOp (Hamilton.evolution S.pot h r) ∘L OpLocal h b χ
        ‖P ∘L B‖ + ‖P ∘L asOp (fourierH h) ∘L B‖ ≤ C * h ^ n := by
  refine hc.induction_on ?_ ?_ ?_ ?_
  · exact ⟨_, S.isOpen_omega, hω, subset_rfl, ∅, isOpen_empty, subset_rfl,
      fun _ _ _ _ _ _ _ => ⟨0, .of_forall fun _ _ h => h.elim⟩⟩
  · rintro _ _ h ⟨N, hn, hz, hω, I, hi, sub, est⟩
    exact ⟨N, hn, hz, hω, I, hi, h.trans sub, est⟩
  · rintro _ _ ⟨N, hn, hz, hω, I, hi, sub, est⟩ ⟨N', hn', hz', _, I', hi', sub', est'⟩
    refine ⟨_, hn.inter hn', ⟨hz, hz'⟩, inter_subset_left.trans hω, _, hi.union hi',
      union_subset_union sub sub', ?_⟩
    intro b hb hs χ hx he n
    obtain ⟨C, hC⟩ := est b hb (hs.trans inter_subset_left) χ hx he n
    obtain ⟨D, hD⟩ := est' b hb (hs.trans inter_subset_right) χ hx he n
    refine ⟨max C D, ?_⟩
    filter_upwards [hC, hD, self_mem_nhdsWithin] with h hc hd hp t ht
    have pos := pow_nonneg (show 0 < h from hp).le n
    exact ht.elim
      (fun hh => (hc t hh).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) pos))
      (fun hh => (hd t hh).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) pos))
  -- The local estimate.
  intro t ht
  obtain ⟨hz, hd⟩ := he t ht
  have ht : t ≠ 0 := fun e => hd (e.symm ▸ S.vf.zero_mem_times.mpr hω)
  obtain ⟨R, hR⟩ := exists_gt (J + 1)
  let V := (OnePoint.some '' Metric.closedBall (0 : E) R)ᶜ
  have hv : IsOpen V :=
    ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hF : S.F t z ∈ V ×ˢ V := by
    rw [S.F_of_notMem hd]
    exact ⟨OnePoint.infty_notMem_image_coe, OnePoint.infty_notMem_image_coe⟩
  let O := {y : E × E | ‖y.1‖ < R ∨ ‖y.2‖ < R}
  have ho : IsOpen O := (isOpen_lt continuous_fst.norm continuous_const).union
    (isOpen_lt continuous_snd.norm continuous_const)
  have sep : Disjoint (K.emb ⁻¹' (V ×ˢ V)) O := by
    rw [disjoint_left]
    rintro y hy (h | h)
    · exact hy.1 ⟨_, mem_closedBall_zero_iff.mpr h.le, rfl⟩
    · exact hy.2 ⟨_, mem_closedBall_zero_iff.mpr h.le, rfl⟩
  obtain ⟨s, N, hn, I, hi, H⟩ := barrier ht isCompact_singleton
    (hv.prod hv) ho sep (singleton_subset_iff.mpr ⟨hz, hF⟩)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr hi),
    _, H.initial.inter S.isOpen_omega, ⟨hn rfl, hω⟩, inter_subset_right,
    _, isOpen_interior, subset_rfl, ?_⟩
  intro b hb hi χ hx he n
  let B h r := evolve S h r ∘L OpLocal h b χ
  obtain ⟨C, hC⟩ := uniform (f := fun h r =>
    onSet O ∘L packets s (basic E) h (s.time r) ∘L B h r)
    (fun hh hr => H.terminal hb (hi.trans inter_subset_left) hx he hh hr n)
  obtain ⟨M, hm⟩ := H.bound
  have w := window_bound s M J ho.measurableSet fun _ _ h =>
    h.imp (fun a => a.trans_lt hR) (fun a => a.trans_lt hR)
  refine ⟨4*C, ?_⟩
  filter_upwards [w, hC] with h hw hh r hr
  rw [mul_assoc]
  exact (hw _ (hm r (interior_subset hr)) (B h r)).trans
    (mul_le_mul_of_nonneg_left (hh r (interior_subset hr)) (by norm_num))

end OAI.MathematicalPhysics.NewtonianGravity.Five.Weyl
