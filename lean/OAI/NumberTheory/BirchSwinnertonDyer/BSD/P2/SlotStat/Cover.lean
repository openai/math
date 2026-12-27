module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat.Exterior


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat

open BSD.SharedCat Filter Finset Twist
open scoped Classical

variable {I P S : Type*}

-- Uniform blocks of assumptions in this proof.

/-- Remove active seams by individual changes. -/
lemma rectangle_of_closed [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {D : Twist I P S}
    (W : Twist I P S → Prop) (s : Finset I)
    (step : ∀ {i}, i ∈ s → ∀ {j}, j ∈ s → i ≠ j → ∀ y {D}, W D → W (D + pair i j y))
    (h : W D) :
    ∃ E, W E ∧ ∀ i ∈ s, ∀ j ∈ s, E.seam i j = 0 := by
  suffices ∀ u ⊆ s ×ˢ s, ∃ E, W E ∧ ∀ i j, (i,j) ∈ u → E.seam i j = 0 by
    obtain ⟨E,hE,he⟩ := this _ Subset.rfl
    exact ⟨E,hE,fun i hi j hj => he i j (mem_product.mpr ⟨hi,hj⟩)⟩
  intro u
  induction u using Finset.induction_on with
  | empty => exact fun _ => ⟨_, h, by simp⟩
  | @insert ij u _ ih =>
    obtain ⟨i,j⟩ := ij
    intro hu
    obtain ⟨hi,hu⟩ := insert_subset_iff.mp hu
    obtain ⟨hi,hj⟩ := mem_product.mp hi
    obtain ⟨E,hE,he⟩ := ih hu
    rcases eq_or_ne i j with rfl|ne
    · refine ⟨E,hE,fun a b hab => ?_⟩
      rcases mem_insert.mp hab with h|h
      · cases h; simp
      · exact he _ _ h
    let E' := E + pair i j (-E.seam i j)
    have h0 : E'.seam i j = 0 := by simp [E',ne]
    refine ⟨E',step hi hj ne _ hE,fun a b hab => ?_⟩
    by_cases h₁ : a = i ∧ b = j
    · obtain ⟨rfl,rfl⟩ := h₁; exact h0
    by_cases h₂ : a = j ∧ b = i
    · obtain ⟨rfl,rfl⟩ := h₂
      rw [← E'.seam.symm,h0]
      simp
    simp [h₁] at hab
    simp [E', he _ _ hab, SeamTuple.pair_outside _ h₁ h₂]

lemma mixed_union [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {s t : Finset I} (hd : Disjoint s t) (x : I → P) (f : Twist I P S → ℝ) :
    mixed (s ∪ t) x f = mixed s x (mixed t x f) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hit,hd⟩ := disjoint_insert_left.mp hd
    ext D
    rw [insert_union,mixed_insert (by simp [hi,hit]),mixed_insert hi,ih hd]

variable [Fintype I]
  [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
  [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
variable {b : SlotStat (Twist I P S)} {s t v : Finset I} {q k : ℤ} {c : ℝ}
variable {Ω : Set (Twist I P S)} {D E : Twist I P S} {i j : I}
variable {ps qs : List (Cut (Twist I P S))} {A : Cut (Twist I P S)}

local notation "T" => Twist I P S
variable {K : b.Kit} {x : I → P}

/-- Realize effective differences by a further Koszul slot, inheriting
strict numerical inertia. -/
lemma Stage.mixed_slot (h : Stage K Ω s ps q) (hv : v ⊆ s)
    (hx : ∀ i ∈ v, 0 ≤ x i) :
    ∃ qs, Stage K Ω (s \ v) qs q ∧
      mixed v x (b.signed q ps) = b.signed q qs := by
  suffices ∃ qs, qs.length = v.card ∧ Supported qs v ∧
      (∀ i ∈ v, ∃ a : Cut P, unaryCut i a ∈ qs) ∧
      mixed v x (b.signed q ps) = b.signed q (qs ++ ps) by
    obtain ⟨qs,hc,hs,hu,he⟩ := this
    exact ⟨_,h.erase hv hs hc (K.pliable_append (K.pliable_unary hu) ps),he⟩
  clear h hv
  induction v using Finset.induction_on with
  | empty => exact ⟨[],by simp [Supported]⟩
  | @insert i v hi ih =>
    obtain ⟨hxi,hx⟩ := (forall_mem_insert ..).mp hx
    obtain ⟨qs,hc,hs,hu,he⟩ := ih hx
    let a : Cut P := ⟨x i,hxi⟩
    refine ⟨unaryCut i a :: qs,by simp [hi,hc],?_,?_,?_⟩
    · exact List.forall_mem_cons.mpr
        ⟨(support_unary ..).trans (by simp), fun _ hA =>
          (hs _ hA).trans (by simp)⟩
    · refine (forall_mem_insert ..).mpr ⟨⟨a,List.mem_cons_self⟩,fun j hj => ?_⟩
      obtain ⟨a',ha⟩ := hu _ hj
      exact ⟨a',List.mem_cons_of_mem _ ha⟩
    · ext D
      rw [mixed_insert hi,he,List.cons_append,K.signed_cons]
      rfl

/-- The full difference evaluated at units via grid invariance. -/
lemma Canvas.grid (h : Canvas K Ω s ps q c) (hD : D ∈ Ω) :
    ∃ x : I → P, (∀ i, 0 ≤ x i) ∧ (∀ i, mass (x i) = 1) ∧
      mixed s x (b.signed q ps) D = c := by
  let n (i) := (Fintype.equivFin I i).val
  have inj : Function.Injective n :=
    Fin.val_injective.comp (Fintype.equivFin I).injective
  choose p hp hm using fun i => K.exists_pin (n i) zero_le_one
  let x (i) := (p i).val
  let f := mixed s x (b.signed q ps)
  refine ⟨x,fun i => (p i).2,hm,?_⟩
  have step {i} (hi : i ∈ s) {j} (hj : j ∈ s) (ne : i ≠ j) (y) (E) :
      f (E + pair i j y) = f E := by
    obtain ⟨qs,-,he⟩ := h.mixed_slot ((erase_subset j _).trans (erase_subset i s))
      (x := x) (fun k _ => (p k).2)
    have eq (Z) :
        f Z = b.signed q (unaryCut i (p i) :: unaryCut j (p j) :: qs) Z := by
      unfold f
      rw [mixed_erase hi]
      simp only [mixed_erase (mem_erase.mpr ⟨ne.symm,hj⟩), he, K.signed_cons]
      rfl
    rw [eq,eq]
    exact Kit.grid_signed (hp i) (hp j) (inj.ne ne) ne y
  obtain ⟨E,⟨hE,hf⟩,hr⟩ := rectangle_of_closed (fun E => E ∈ Ω ∧ f D = f E) s
    (fun hi _ hj ne y _ h' => ⟨h.bridge h'.1 hi hj y, h'.2.trans (step hi hj ne y _).symm⟩)
    ⟨hD,rfl⟩
  have he (Z) (hb : Band s E Z) : b.signed q ps Z = c * volume s Z :=
    h.rectangle (h.band hE hb) (by rwa [hb.seam])
  apply hf.trans
  unfold f
  rw [mixed_congr_band he,mixed_volume]
  simp [x, hm, volume]

/-- Changing one increment in the full difference. Leave that
axis as the sole exterior axis. -/
lemma Stage.one_axis (h : Stage K Ω s ps q) (hD : D ∈ Ω)
    (hi : i ∈ s) (hx : ∀ i ∈ s, 0 ≤ x i) (p : P) (hp : mass p = 1) :
    mixed s x (b.signed q ps) D =
      mixed s (Function.update x i p) (b.signed q ps) D * mass (x i) := by
  obtain ⟨qs,hs,he⟩ := h.mixed_slot (erase_subset i s) (fun j hj => hx _ (mem_erase.mp hj).2)
  have he' : mixed (s.erase i) (Function.update x i p) (b.signed q ps) = b.signed q qs :=
    (mixed_congr (fun _ hj => Function.update_of_ne (mem_erase.mp hj).1 _ _)).trans he
  rw [show s \ s.erase i = {i} by ext; simp; grind] at hs
  obtain ⟨z,-,hz⟩ := hs.exterior hD (by simp)
  rw [mixed_erase hi, mixed_erase hi,he,he',Function.update_self,
    hz _ .refl,hz _ (.sub .refl (by simp) _),hz _ (.sub .refl (by simp) _)]
  simp [volume,hp]
  ring

namespace Canvas

variable (h : Canvas K Ω s ps q c)
include h

/-- The full difference. -/
lemma full (hD : D ∈ Ω) (hx : ∀ i ∈ s, 0 ≤ x i) :
    mixed s x (b.signed q ps) D = c * ∏ i ∈ s, mass (x i) := by
  obtain ⟨y,hy,hm,he⟩ := h.grid hD
  suffices ∀ t ⊆ s, (∀ i ∈ s, i ∉ t → x i = y i) →
      mixed s x (b.signed q ps) D = c * ∏ i ∈ t, mass (x i) from
    this s Subset.rfl (fun _ hi hn => (hn hi).elim)
  intro t
  induction t using Finset.induction_on generalizing x with
  | empty =>
    intro _ hh
    rw [mixed_congr (fun i hi => hh i hi (by simp)),he,prod_empty,mul_one]
  | @insert i t hi ih =>
    intro ht hh
    obtain ⟨hi',ht⟩ := insert_subset_iff.mp ht
    rw [h.one_axis hD hi' hx (y i) (hm i),ih _ ht, prod_insert hi,
      prod_congr rfl (fun j hj => congrArg mass
        (Function.update_of_ne (ne_of_mem_of_not_mem hj hi) (y i) x))]
    · ring
    · intro j hj hj'
      rcases eq_or_ne j i with rfl | ne
      · simp
      rw [Function.update_of_ne ne, hh j hj (by simp [ne,hj'])]
    · intro j hj
      rcases eq_or_ne j i with rfl | ne
      · simpa using hy j
      rw [Function.update_of_ne ne]
      exact hx _ hj

/-- Cover difference calculation for effective increments. -/
lemma effective (hD : D ∈ Ω) (hv : v ⊆ s)
    (hn : D.seam.NullOn (↑(s \ v : Finset I)))
    (hx : ∀ i ∈ v, 0 ≤ x i) :
    mixed v x (b.signed q ps) D =
      c * (∏ i ∈ v, mass (x i)) * volume (s \ v) D := by
  -- Use units everywhere else.
  obtain ⟨p,-,hp⟩ := K.exists_pin 0 zero_le_one
  let y i := if i ∈ v then x i else p.val
  have hy (i) : 0 ≤ y i := by
    unfold y; split; exact hx i ‹_›; exact p.prop
  have hm (i) (hi : i ∈ s \ v) : mass (y i) = 1 := by simp [y,(mem_sdiff.mp hi).2,hp]
  have he (i) (hi : i ∈ v) : x i = y i := by simp [y,hi]
  obtain ⟨qs,hs,hq⟩ := h.mixed_slot hv (fun i _ => hy i)
  have hd : Disjoint (s \ v) v := disjoint_sdiff_self_left
  rw [mixed_congr he,hq,hs.fill hD hn y hm,← hq,
    ← mixed_union hd,sdiff_union_of_subset hv,h.full hD (fun i _ => hy i),
    ← prod_sdiff hv, prod_eq_one hm, one_mul]
  rw [prod_congr rfl (fun i hi => congrArg mass (he i hi))]

theorem cover_zero (hD : D ∈ Ω) (hv : v ⊆ s)
    (hn : D.seam.NullOn (↑(s \ v : Finset I))) (x) :
    mixed v x (fun E => c * volume s E - b.signed q ps E) D = 0 := by
  apply mixed_zero
  intro y hy E hb
  rw [mixed_sub,mixed_volume,_root_.ite_eq_left hv,
    h.effective (h.band hD (hb.mono hv)) hv (by rwa [hb.seam]) hy, sub_self]

/-- If v meets every nonnull active seam, its mixed difference
reads the rectangular answer (also for signed increments). -/
theorem cover (hD : D ∈ Ω) (hv : v ⊆ s)
    (hn : D.seam.NullOn (↑(s \ v : Finset I))) (x) :
    mixed v x (b.signed q ps) D =
      c * (∏ i ∈ v, mass (x i)) * volume (s \ v) D := by
  have he := h.cover_zero hD hv hn x
  rw [mixed_sub,mixed_volume,_root_.ite_eq_left hv,sub_eq_zero] at he
  exact he.symm

lemma null (hD : D ∈ Ω) (hn : D.seam.NullOn s) :
    b.signed q ps D = c * volume s D := by
  simpa using h.cover hD (empty_subset s) (by simpa) 0

end Canvas

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat
