module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ApertureAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.LegPair
import OAI.NumberTheory.Langlands.FinPlace.ContactBasic
import OAI.NumberTheory.Langlands.FinPlace.Absolute
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Sector clusters (scalar claims)

* Orbit splits (cluster rule): finite independence.
  In particular period partitions and splits across inertia clusters.
* Cluster crossing criteria, also oriented with the thinner band
  second, as in Paper 1 `mixed:scalar` and `toric:clusters`.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

variable {F : GField} {w : ℝ}

section Sum

variable {S : Type*} [Lattice S] [OrderBot S] {v : FinPlace F} {U : Profile F.G → S}

@[expose] def OrbitSplit (v : FinPlace F) (w : ℝ) (U : Profile F.G → S) : Prop :=
  ∀ ⦃f g⦄, (f + g).mass ≤ w → Away v f g → Disjoint (U f) (U g) ∧ U f ⊔ U g = U (f + g)

lemma OrbitSplit.finset (h : OrbitSplit v w U)
    {ι : Type*} (f : ι → Profile F.G) (s : Finset ι)
    (ha : (s : Set ι).Pairwise fun i j => Away v (f i) (f j))
    (hm : (∑ i ∈ s, f i).mass ≤ w) :
    s.SupIndep (fun i => U (f i)) ∧ s.sup (fun i => U (f i)) = U (∑ i ∈ s, f i) := by
  classical
  have bound {t} (ht : t ⊆ s) : (∑ i ∈ t, f i).mass ≤ w := by
    rw [Profile.mass_sum] at *
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg ht (by simp)) hm
  have step {t} {i} (ht : insert i t ⊆ s) (hi : i ∉ t) :
      Disjoint (U (f i)) (U (∑ j ∈ t, f j)) ∧
      U (f i) ⊔ U (∑ j ∈ t, f j) = U (f i + ∑ j ∈ t, f j) := by
    apply h (by simpa [hi] using bound ht)
    intro x y ho
    rw [Profile.sum_apply, Finset.mul_sum]
    exact Finset.sum_eq_zero fun j hj =>
      ha (ht (Finset.mem_insert_self ..)) (ht (Finset.mem_insert_of_mem hj))
        (by rintro rfl; exact hi hj) x y ho
  have span (t) (ht : t ⊆ s) : t.sup (fun i => U (f i)) = U (∑ i ∈ t, f i) := by
    induction t using Finset.induction with
    | empty =>
      rw [Finset.sup_empty, Finset.sum_empty]
      exact (disjoint_self.mp (h (by simpa using bound ht) (fun _ _ _ => by simp)).1).symm
    | insert _ _ hi ih =>
      rw [Finset.sup_insert, Finset.sum_insert hi, ih ((Finset.subset_insert _ _).trans ht)]
      exact (step ht hi).2
  refine ⟨?_, span s (by rfl)⟩
  intro t ht i hi hit
  rw [span t ht]
  exact (step (Finset.insert_subset hi ht) hit).1

/-- Independence and span of partition bands through one pitch, including
at larger widths. -/
lemma OrbitSplit.partition (h : OrbitSplit v w U) {L : ℝ}
    {t : Finset (FBand L)} {x y d : ℝ} (hd : 0 < d)
    (hp : FBand.Partition t x y) (hs : y - x ≤ logPrime v.p) (hw : d * (y - x) ≤ w) :
    t.SupIndep (fun I => U (Box.profile ⟨I, d, hd⟩)) ∧
    t.sup (fun I => U (Box.profile ⟨I, d, hd⟩)) = U (Profile.slab x y d) := by
  classical
  let f (I : FBand L) : Profile F.G := Box.profile ⟨I, d, hd⟩
  have val (I) (z) : f I z = if z.1.toAdd ∈ I.region then d else 0 := by
    simp [f, Box.profile, Box.bar, Profile.coe_bar, Set.indicator, hd.le, FBand.region]

  have sub {I} (hI : I ∈ t) : I.region ⊆ Set.Ioc x y := by
    rw [← hp.union_eq]
    exact Set.subset_iUnion₂_of_subset I hI fun _ h => h
  have dj {I J} (hI : I ∈ t) (hJ : J ∈ t) (hne : I ≠ J) :=
    Set.disjoint_left.mp (hp.disjoint hI hJ hne)
  have he : ∑ I ∈ t, f I = Profile.slab x y d := by
    ext z
    rw [Profile.sum_apply, Profile.slab, Profile.coe_bar, Set.indicator_apply]
    split
    next hz =>
      have : z.1.toAdd ∈ Set.Ioc x y := hz.1
      rw [← hp.union_eq] at this
      obtain ⟨I, hI, hz⟩ := Set.mem_iUnion₂.mp this
      rw [Finset.sum_eq_single_of_mem I hI, val, ite_eq_left hz, max_eq_left hd.le]
      exact fun J hJ hne => (val J z).trans (ite_eq_right (dj hI hJ hne.symm hz))
    next hz =>
      exact Finset.sum_eq_zero fun I hI =>
        (val I z).trans (ite_eq_right fun hi => hz ⟨sub hI hi, trivial⟩)
  rw [← he]
  refine h.finset f t ?_ ?_
  · intro I hI J hJ hne z z' ho
    rw [val, val]
    split_ifs with hz hz' <;> try simp
    obtain ⟨_, _⟩ := sub hI hz
    obtain ⟨_, _⟩ := sub hJ hz'
    rw [(ho.close (abs_lt.mpr ⟨by linarith, by linarith⟩)).1] at hz
    exact (dj hI hJ hne hz hz').elim
  rw [he, Profile.mass_slab, max_eq_left (sub_nonneg.mpr hp.le), max_eq_left hd.le, mul_comm]
  exact hw

end Sum

variable {R : Arith} {A : Palette R F} {r : ℝ}
    {X : R.Bundle} {P : Profile F.G → X.Cut}

lemma ClusterLaw.orbitSplit {v : FinPlace F} (h : ClusterLaw A X w P v) (a b : ℝ) :
    OrbitSplit v w (fun f => A.sp v a b X (P f)) :=
  fun {_ _} => h.split _ _

section Colors

variable {S : Type*} [Lattice S] [OrderBot S] {v : FinPlace F} {U : Profile F.G → S}

/-- A split across inertia clusters, e.g. the split into all clusters in
one band. -/
lemma OrbitSplit.colors (h : OrbitSplit v w U) {ι : Type*} (s : Finset ι) (c : ι → Set F.G)
    {L : ℝ} (B : Box L) (hl : B.band.len ≤ logPrime v.p)
    (ha : (s : Set ι).Pairwise fun i j => ∀ g ∈ c i, ∀ k ∈ c j, g⁻¹ * k ∉ v.inertia ℚ)
    (hw : (B.colored (⋃ i ∈ s, c i)).mass ≤ w) :
    s.SupIndep (fun i => U (B.colored (c i))) ∧
    s.sup (fun i => U (B.colored (c i))) = U (B.colored (⋃ i ∈ s, c i)) := by
  classical
  have val (p : Set F.G) (z) : B.colored p z =
      if z.1.toAdd ∈ Set.Ioc B.band.lo B.band.hi ∧ z.2 ∈ p then B.age else 0 := by
    simp [Box.colored, Box.bar, Profile.coe_bar, Set.indicator, B.pos.le]
  have e : B.colored (⋃ i ∈ s, c i) = ∑ i ∈ s, B.colored (c i) := by
    ext z
    rw [val, Profile.sum_apply]
    split
    next hz =>
      obtain ⟨i,hi,hzi⟩ := Set.mem_iUnion₂.mp hz.2
      rw [Finset.sum_eq_single_of_mem i hi, val, ite_eq_left ⟨hz.1,hzi⟩]
      intro j hj hne
      rw [val, ite_eq_right]
      exact fun h' => ha hj hi hne _ h'.2 _ hzi (by simp)
    next hz =>
      symm
      exact Finset.sum_eq_zero fun i hi => (val _ _).trans (ite_eq_right fun h' =>
        hz ⟨h'.1, Set.mem_iUnion₂.mpr ⟨i,hi,h'.2⟩⟩)
  rw [e] at hw ⊢
  refine h.finset (fun i => B.colored (c i)) s ?_ hw
  intro i hi j hj hne z z' ho
  rw [val, val]
  split_ifs with hz hz' <;> try simp
  exfalso
  apply ha hi hj hne _ hz.2 _ hz'.2
  apply (ho.close ?_).2
  obtain ⟨_, _⟩ := hz.1
  obtain ⟨_, _⟩ := hz'.1
  unfold FBand.len at hl
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end Colors

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace Price

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {v : FinPlace K} {L D : ℝ} {B C : Box L}
  {j : ℤ} {g h : Gal(K/ℚ)} {s t : Set Gal(K/ℚ)}

lemma Matched.le_coeff (hm : Matched v j g h) (hne : j ≠ 0 ∨ g ≠ h) :
    logPrime v.p * min 1 (Real.exp (j * logPrime v.p)) / (v.ramIdx ℚ : ℝ) ≤ coeff v j g h := by
  by_cases hj : j = 0
  · subst j
    rw [hm.coeff_zero, ← v.contact_eq, v.ramIdx_rat]
    simpa using v.le_contact ((matched_zero ..).mp hm)
      (inv_mul_eq_one.not.mpr (hne.resolve_left (by simp)))
  · exact (hm.coeff_nonzero_shift hj).symm.le

lemma ClusterCross.mk_neg
    (hband : C.band = B.band.shift (j * logPrime v.p))
    (thin : C.age * t.ncard ≤ B.age * s.ncard)
    (depth : ∀ g ∈ s, ∀ h ∈ t, (j ≠ 0 ∨ g ≠ h) →
      D ≤ (B.age * s.ncard - C.age * t.ncard) * (B.band.lower * coeff v j g h)) :
    ClusterCross v (-j) C B t s D := by
  refine ⟨by rw [hband, ← FBand.shift_add]; push_cast; simp, thin, ?_⟩
  intro h hh g hg hne
  rw [hband, FBand.lower]
  change D ≤ _ * (Real.exp (_ + _) * _)
  rw [Real.exp_add, mul_assoc (Real.exp _), ← coeff_swap]
  exact depth g hg h hh (hne.imp (by simp) Ne.symm)

/-- Matched subsets crossing at the universal depth.
Here `C` is the thinner source, `B` the thicker target;
`j` measures displacement from target to source.
Use `ClusterCross.mk_neg` directly for sharper depths
(e.g., single colors and zero shift). -/
lemma ClusterCross.mk_clusters
    (hband : C.band = B.band.shift (j * logPrime v.p))
    (thin : C.age * t.ncard ≤ B.age * s.ncard)
    (match_all : ∀ g ∈ s, ∀ h ∈ t, Matched v j g h)
    (depth : D ≤ (B.age * s.ncard - C.age * t.ncard) * (B.band.lower *
      (logPrime v.p * min 1 (Real.exp (j * logPrime v.p)) / (v.ramIdx ℚ : ℝ)))) :
    ClusterCross v (-j) C B t s D :=
  .mk_neg hband thin fun g hg h hh hne =>
    depth.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((match_all g hg h hh).le_coeff hne) B.band.lower_pos.le) (sub_nonneg.mpr thin))

end Price
end OAI.NumberTheory.Langlands.ArithmeticIntersections
