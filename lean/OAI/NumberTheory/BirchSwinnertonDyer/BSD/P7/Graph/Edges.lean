module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph.Geom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Discrim


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph

open P2 Real

variable {F : Level} {I J Y Z : Type} [Fintype Y] [Fintype Z]
variable {S : Sides F I Y} {T : Sides F J Z} {R L X C : ℝ}

/-! ## Linking places -/

lemma conj_frob (v : FPlace F) (h : F.Unram v.p) :
    IsConj (F.res (ratPlace v.p).arithFrob) (v.frobOver ℚ) := by
  let i : F →ₐ[ℚ] AlgebraicClosure ℚ := F.toIntermediateField.val
  obtain ⟨j,hj⟩ := FPlace.exists_over _ v.below_rat
  have he (g) : F.res g = GalAbs.quotient i g :=
    AlgEquiv.ext fun x => i.injective
      ((F.coe_res g x).trans (GalAbs.quotient_apply i g x).symm)
  obtain ⟨σ,hσ⟩ := GalAbs.quotient_conj j i
  refine isConj_iff.mpr ⟨σ,?_⟩
  rw [he, ← hσ, FPlace.quotient_arithFrob_of_unramified, hj]
  rw [hj]
  exact (Level.unram_iff_ramificationIdx v).mp h

def above (F : Level) (v : Place ℚ) : Finset (Place F) :=
  Finset.univ.map (Function.Embedding.subtype (fun w : Place F => w.below ℚ = v))

lemma mem_above {v : Place ℚ} {w : Place F} : w ∈ above F v ↔ w.below ℚ = v := by
  simp [above]

lemma sum_above (F : Level) (v : Place ℚ) : ∑ w ∈ above F v, F.mass w = 1 := by
  simp only [above, Finset.sum_map, Function.Embedding.coe_subtype, Level.mass,
    ← Place.relDegree_rat, ← Finset.sum_div, ← Nat.cast_sum, Place.sum_relDegree]
  exact div_self (by exact_mod_cast F.degree_pos.ne')

namespace Cell

def ratio (y z : Cell F) : F.G := y.g⁻¹ * z.g

open scoped Classical in
def links (y z : Cell F) (q : Nat.Primes) : Finset (Place F) :=
  (above F (.finite (ratPlace q))).filter fun w =>
    y.Hit z (log (size q)) ∧ ∃ v : FPlace F, w = .finite v ∧ v.frobOver ℚ = y.ratio z

lemma mem_links {y z : Cell F} {q : Nat.Primes} {w : Place F} :
    w ∈ y.links z q ↔ y.Hit z (log (size q)) ∧
      ∃ v : FPlace F, w = .finite v ∧ v.p = q ∧ v.frobOver ℚ = y.ratio z := by
  classical
  rw [links, Finset.mem_filter, mem_above]
  constructor
  · rintro ⟨hp,h,v,rfl,hv⟩
    rw [Place.below_finite, v.below_rat] at hp
    exact ⟨h,v,rfl,Place.finite.inj hp,hv⟩
  · rintro ⟨h,v,rfl,rfl,hv⟩
    exact ⟨by rw [Place.below_finite, v.below_rat],h,v,rfl,hv⟩

open scoped Classical in
lemma links_subset (y z : Cell F) (q : Nat.Primes) :
    y.links z q ⊆ above F (.finite (ratPlace q)) :=
  Finset.filter_subset ..

end Cell

/-! ## Flow -/

namespace Geom

variable (g : Geom S T R L X C)
include g

variable {y : I × Y} {z : J × Z} {q : Nat.Primes}

lemma disjoint_links {z' : J × Z} (hn : z ≠ z') (q q' : Nat.Primes) (y) :
    Disjoint ((S.cell y).links (T.cell z) q) ((S.cell y).links (T.cell z') q') := by
  refine Finset.disjoint_left.mpr fun w h h' => ?_
  obtain ⟨ht,v,rfl,rfl,hv⟩ := Cell.mem_links.mp h
  obtain ⟨ht',v',he,rfl,hv'⟩ := Cell.mem_links.mp h'
  obtain rfl := Place.finite.inj he
  exact hn (g.hit_single ht ht' (mul_left_cancel (hv.symm.trans hv')))

/-- Link mass at a prime, not excluding any bad primes and not including
the logarithmic weight or the sink density. Subprobability from each
source to sinks. -/
def k (_ : Geom S T R L X C) (q : Nat.Primes) (y : I × Y) (z : J × Z) :=
  ∑ w ∈ (S.cell y).links (T.cell z) q, F.mass w

lemma k_nonneg (q y z) : 0 ≤ g.k q y z :=
  Finset.sum_nonneg fun _ _ => (F.mass_pos _).le

lemma k_le (q y z) : g.k q y z ≤ 1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Cell.links_subset ..)
    (fun _ _ _ => (F.mass_pos _).le)).trans (sum_above ..).le

lemma k_pos_of_mem {w} (h : w ∈ (S.cell y).links (T.cell z) q) : 0 < g.k q y z :=
  Finset.sum_pos (fun _ _ => F.mass_pos _) ⟨_,h⟩

lemma hit_of_pos (h : 0 < g.k q y z) :
    (S.cell y).Hit (T.cell z) (log (size q)) := by
  obtain ⟨w,hw,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  exact (Cell.mem_links.mp hw).1

lemma conj_of_pos (hu : F.Unram q) (h : 0 < g.k q y z) :
    IsConj (F.res (ratPlace q).arithFrob) ((S.cell y).ratio (T.cell z)) := by
  obtain ⟨w,hw,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  obtain ⟨_,v,_,rfl,hv⟩ := Cell.mem_links.mp hw
  exact hv ▸ conj_frob v hu

lemma k_sum (q y j) :
    (∑ z, g.k q y (j,z)) ≤ 1 ∧
      ((∀ g : F.G, ∃ z, (T.cell (j,z)).g = g ∧
        (S.cell y).Hit (T.cell (j,z)) (log (size q))) →
        (∑ z, g.k q y (j,z)) = 1) := by
  classical
  let L (z : Z) := (S.cell y).links (T.cell (j,z)) q
  have he : (∑ z, g.k q y (j,z)) = ∑ w ∈ Finset.univ.biUnion L, F.mass w :=
    (Finset.sum_biUnion (fun z _ z' _ hn =>
      g.disjoint_links (fun h => hn (congrArg Prod.snd h)) q q y)).symm
  have hs : Finset.univ.biUnion L ⊆ above F (.finite (ratPlace q)) :=
    Finset.biUnion_subset.mpr fun z _ => Cell.links_subset ..
  rw [he, ← sum_above F (.finite (ratPlace q))]
  refine ⟨Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => (F.mass_pos _).le),
    fun h => Finset.sum_congr (hs.antisymm ?_) (fun _ _ => rfl)⟩
  intro w hw
  have hp := mem_above.mp hw
  cases w with
  | infinite w => rw [Place.below_infinite] at hp; cases hp
  | finite w =>
    rw [Place.below_finite, w.below_rat] at hp
    obtain ⟨z,hg,ht⟩ := h ((S.cell y).g * w.frobOver ℚ)
    exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _, Cell.mem_links.mpr
      ⟨ht,w,rfl,Place.finite.inj hp,by rw [Cell.ratio,hg,inv_mul_cancel_left]⟩⟩

variable (bad : Finset Nat.Primes)

def step (y : I × Y) (z : J × Z) :=
  ∑ q ∈ primes (C*L) \ bad, weight q * g.k q y z

/-- Weight of the edge (`f_e`), or zero if not linked. -/
def flow (y : I × Y) (z : J × Z) :=
  T.ρ z * g.step bad y z

lemma step_nonneg (y z) : 0 ≤ g.step bad y z :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (weight_pos _).le (g.k_nonneg ..)

lemma flow_nonneg (y z) : 0 ≤ g.flow bad y z :=
  mul_nonneg (T.pos _).le (g.step_nonneg ..)

/-- A prime realizing a positive edge. -/
def Edge (y : I × Y) (z : J × Z) (q : Nat.Primes) : Prop :=
  q ∉ bad ∧ 0 < g.k q y z

variable {bad}

lemma edge_of_pos (h : 0 < g.flow bad y z) : ∃ q, g.Edge bad y z q := by
  have hs : g.step bad y z ≠ 0 := right_ne_zero_of_mul h.ne'
  obtain ⟨q,hq,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  exact ⟨q,(Finset.mem_sdiff.mp hq).2,
    lt_of_le_of_ne (g.k_nonneg ..) (Ne.symm (right_ne_zero_of_mul hk))⟩

variable {g}

namespace Edge

variable (h : g.Edge bad y z q)
include h

lemma hit : (S.cell y).Hit (T.cell z) (log (size q)) := g.hit_of_pos h.2

lemma conj (hu : F.Unram q) : IsConj (F.res (ratPlace q).arithFrob)
    ((S.cell y).g⁻¹ * (T.cell z).g) :=
  g.conj_of_pos hu h.2

lemma size_le : size q ≤ C*L := (g.hit_bounds h.hit).2

lemma step_eq : g.step bad y z = weight q * g.k q y z := by
  rw [step, Finset.sum_eq_single_of_mem q
    (Finset.mem_sdiff.mpr ⟨mem_primes.mpr h.size_le,h.1⟩)]
  intro p _ hp
  rcases (g.k_nonneg p y z).eq_or_lt with hk|hk
  · rw [← hk, mul_zero]
  exact (hp (g.hit_unique (g.hit_of_pos hk) h.hit)).elim

lemma flow_eq : g.flow bad y z = T.ρ z * weight q * g.k q y z := by
  rw [flow,h.step_eq,mul_assoc]

lemma pos : 0 < g.flow bad y z := by
  rw [h.flow_eq]
  exact mul_pos (mul_pos (T.pos _) (weight_pos q)) h.2

end Edge

end Geom

/-! ## Good places -/

/-- A place over a prime outside the exceptional set, large enough that
no higher power fits the scale. -/
def Good (bad : Finset Nat.Primes) (U : ℝ) (w : Place F) : Prop :=
  ∃ v : FPlace F, w = .finite v ∧ v.p ∉ bad ∧ √U < size v.p

lemma bad_cover (F : Level) (bad : Finset Nat.Primes) (U : ℝ) :
    ∃ t : Finset (Place F),
      (∑ w ∈ t, F.mass w) ≤ bad.card + √U + 1 ∧ ∀ w ∉ t, Good bad U w := by
  classical
  let v := insert (.infinite default) ((bad ∪ primes (√U)).image fun q => Place.finite (ratPlace q))
  refine ⟨v.biUnion (above F), ?_, ?_⟩
  · rw [Finset.sum_biUnion]
    · simp only [sum_above, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h : v.card ≤ bad.card + (primes (√U)).card + 1 :=
        (Finset.card_insert_le ..).trans (Nat.add_le_add_right
          (Finset.card_image_le.trans (Finset.card_union_le ..)) 1)
      exact le_trans (by exact_mod_cast h) (add_le_add_left
        (add_le_add_right (card_primes (sqrt_nonneg U)) _) 1)
    · intro a _ b _ hn
      exact Finset.disjoint_left.mpr fun _ ha hb =>
        hn ((mem_above.mp ha).symm.trans (mem_above.mp hb))
  · intro w h
    have hn : w.below ℚ ∉ v :=
      fun hw => h (Finset.mem_biUnion.mpr ⟨_,hw,mem_above.mpr rfl⟩)
    cases w with
    | infinite w =>
      exfalso
      apply hn
      rw [Place.below_infinite, Subsingleton.elim (w.below ℚ) default]
      exact Finset.mem_insert_self ..
    | finite w =>
      rw [Place.below_finite,w.below_rat] at hn
      have : w.p ∉ bad ∪ primes (√U) :=
        fun hw => hn (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw))
      rw [Finset.mem_union,mem_primes,not_or,not_le] at this
      exact ⟨w,rfl,this⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph
