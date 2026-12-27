module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat.Star

/-!
# Leading coefficients and double-slot comparison
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat

open BSD.SharedCat Filter Finset Twist
open scoped Classical

variable {I P S : Type*} [Fintype I]
  [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
  [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
variable {b : SlotStat (Twist I P S)} {s t v : Finset I} {q k : ℤ} {c : ℝ}
variable {Ω : Set (Twist I P S)} {D E : Twist I P S} {i j : I}
variable {ps qs : List (Cut (Twist I P S))} {A : Cut (Twist I P S)}

local notation "T" => Twist I P S

-- Uniform blocks of assumptions in this proof.

variable {K : b.Kit} {Y : ℝ → Twist I P S} {u z : ℝ}

/-- Top corners on a ray through a band of stars, holding one arm's
widths fixed. -/
structure Ray (s : Finset I) (i j : I) (D : T) (u z : ℝ) (Y : ℝ → T) : Prop where
  band (M) : Band (insert i s) D (Y M)
  one (M) : (Y M).width i = u
  two (M) : (Y M).width j = z
  rest (M) : ∀ k ∈ s.erase j, (Y M).width k = M

/-- Such rays can pay the wide budget at all corners. -/
lemma Kit.ray (K : b.Kit) (D : T) (hi : i ∉ s) (hj : j ∈ s) (qs) :
    ∃ r Y, Ray s i j D r r Y ∧
      ∀ᶠ M in atTop, Corners qs (Y M) (Room · (insert i s)) := by
  let t := insert i s
  obtain ⟨m,hm⟩ := ((Room.empty (D := D)).upper (ps := qs)
    (by simp [Avoids]) K.cheap t).exists
  have : ∀ᶠ r in atTop, ∀ k, D.width k + m ≤ r :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨r,hr⟩ := this.exists
  let w (M : ℝ) k := if k ∈ s.erase j then M else r
  choose Y hb hw using fun M => Band.exists_widths K.mass_surj D t (w M)
  refine ⟨r,Y,⟨hb,fun M => ?_,fun M => ?_,fun M k hk => ?_⟩,?_⟩
  · rw [hw M i (mem_insert_self ..)]; simp [w,hi]
  · rw [hw M j (mem_insert_of_mem hj)]; simp [w]
  · rw [hw M k (mem_insert_of_mem (mem_erase.mp hk).2)]; exact _root_.ite_eq_left hk
  filter_upwards [eventually_ge_atTop r] with M hM
  have hc : Clears ∅ t m ((Y M).width - D.width) := by
    refine ⟨by simp,fun k hk => ?_⟩
    rw [Pi.sub_apply,hw M k hk, le_sub_iff_add_le']
    exact (hr k).trans (by unfold w; split <;> [exact hM;exact le_rfl])
  intro as has
  simpa [Room,(hb M).seam,t, sub_add_eq_add_sub] using hm as has _ hc

lemma Ray.sub_pair {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {s : Finset I} {D : Twist I P S} {i j : I} {Y : ℝ → Twist I P S} {u z : ℝ}
    {x : S} (h : Ray s i j (D + pair i j x) u z Y)
    (hi : i ∉ s) (hj : j ∈ s) (y : S) :
    Ray s i j (D + pair i j (x-y)) (u - mass y) (z - mass (rev y))
      (fun M => Y M - pair i j y) := by
  have ne := ne_of_mem_of_not_mem hj hi
  rw [pair_sub, ← add_sub_assoc]
  refine ⟨fun M => ⟨by simp [(h.band M).seam], fun k hk => ?_⟩,
    fun M => by simp [h.one, ne.symm], fun M => by simp [h.two, ne.symm],
    fun M k hk => ?_⟩
  · have he := (h.band M).pole _ hk
    simpa using he
  simp [h.rest M k hk, ne_of_mem_of_not_mem (mem_erase.mp hk).2 hi, (mem_erase.mp hk).1]

lemma Ray.sub_pin {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {s : Finset I} {D : Twist I P S} {i j : I} {Y : ℝ → Twist I P S} {u z : ℝ}
    (h : Ray s i j D u z Y) (hi : i ∉ s) (hj : j ∈ s) (p : P) :
    Ray s i j D u (z - mass p) (fun M => Y M - unary j p) :=
  ⟨fun M => (h.band M).sub (mem_insert_of_mem hj) p,
    fun M => by simp [h.one,(ne_of_mem_of_not_mem hj hi).symm],
    fun M => by simp [h.two],
    fun M k hk => by simp [h.rest M k hk,(mem_erase.mp hk).1]⟩

open scoped Topology

/-- Leading coefficient in one parameter. -/
def Lead (n : ℕ) (g : ℝ → ℝ) (r : ℝ) : Prop :=
  Tendsto (fun M => g M / M^n) atTop (𝓝 r)

namespace Lead

variable {n : ℕ} {g g' : ℝ → ℝ} {r r' : ℝ}

lemma sub (h : Lead n g r) (h' : Lead n g' r') :
    Lead n (fun M => g M - g' M) (r-r') := by
  simpa only [Lead,sub_div] using Tendsto.sub h h'

lemma le (h : Lead n g r) (h' : Lead n g' r') (he : ∀ᶠ M in atTop, g M ≤ g' M) :
    r ≤ r' :=
  le_of_tendsto_of_tendsto h h' ((he.and (eventually_ge_atTop 0)).mono
    fun _ ⟨ha,h0⟩ => div_le_div_of_nonneg_right ha (pow_nonneg h0 _))

end Lead

/-- Leading coefficient on the ray. Terms from any other arm
are lower-order. -/
lemma Script.lead {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {s : Finset I} {c : ℝ} {D : Twist I P S} {i j : I} {Y : ℝ → Twist I P S} {u z : ℝ}
    {f : Twist I P S → ℝ} {a : I → ℝ} (ha : Script f s i c D a)
    (hi : i ∉ s) (hj : j ∈ s) (h : Ray s i j D u z Y) :
    Lead (s.erase j).card (fun M => f (Y M)) (c*u*z - a j) := by
  have hl : Tendsto (fun M : ℝ => c*u*z - a j -
        (∑ k ∈ s.erase j, a k) * z * M⁻¹)
      atTop (𝓝 (c*u*z - a j)) := by
    simpa using (tendsto_const_nhds (x := c*u*z - a j)).sub
      (tendsto_inv_atTop_zero.const_mul ((∑ k ∈ s.erase j, a k) * z))
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hv : volume (s.erase j) (Y M) = M ^ (s.erase j).card := by
    rw [← prod_const]
    exact prod_congr rfl (h.rest M)
  have term k (hk : k ∈ s.erase j) :
      volume (s.erase k) (Y M) = z * M⁻¹ * volume (s.erase j) (Y M) := by
    rw [volume_erase hk,h.rest _ _ hk,
      volume_erase (mem_erase.mpr ⟨(mem_erase.mp hk).1.symm,hj⟩),h.two,
      erase_right_comm, mul_assoc z M⁻¹, inv_mul_cancel_left₀ hM.ne']
  rw [eq_div_iff (pow_ne_zero _ hM.ne'),ha.eq (h.band M),
    volume_insert hi,h.one,volume_erase hj,h.two,
    ← sum_erase_add _ (fun k => a k * _) hj]
  rw [sum_congr rfl (fun k hk => congrArg (a k * ·) (term k hk)), ← sum_mul,hv]
  ring

/-- Take a leading coefficient for a slot via the Euler recurrence. -/
lemma Kit.lead_cons (K : b.Kit) {n : ℕ} {r r' : ℝ}
    (h : Lead n (fun M => b.signed q ps (Y M)) r)
    (h' : Lead n (fun M => b.signed q ps (Y M - A)) r') :
    Lead n (fun M => b.signed q (A :: ps) (Y M)) (r-r') := by
  simpa only [K.signed_cons] using h.sub h'

namespace Stage

variable (h : Stage K Ω s ps q)
include h

/-- Slot concentration via totalizing (upper) and pliability (lower). -/
lemma slot_at (hv : v ⊆ s) (hD : D ∈ Ω) (hs : Supported qs v)
    (hc : qs.length = v.card) (hp : b.Pliable qs v)
    (hw : Corners qs D (Room · s)) :
    b.At (qs ++ ps) D q (b.signed q (qs ++ ps) D) :=
  at_signed ((h.erase hv hs hc (K.pliable_append hp _)).low hD)
    (h.tot_wide hD (fun _ hx => (hs _ hx).trans hv) hw)

/-- Double-slot estimate when corners are wide. -/
lemma compare {B G : Cut T}
    (hv : v ⊆ s) (hc : v.card = 2)
    (hA : A.val.support ⊆ (v : Set I)) (hB : B.val.support ⊆ (v : Set I))
    (hG : G.val.support ⊆ (v : Set I))
    (hb : b.BoundsDouble A B G) (hp : b.Pliable [B,A] v) (hp' : b.Pliable [G,A] v)
    (hD : D ∈ Ω) (hw : Corners [B,G,A] D (Room · s)) :
    b.signed q (B :: A :: ps) D ≤ b.signed q (G :: A :: ps) D := by
  obtain ⟨hwG,hwG'⟩ := (Corners.cons _).mp hw
  have hwA := ((Corners.cons _).mp hwG').1
  have hwB := (Corners.cons B).mpr ⟨((Corners.cons _).mp hwG).1, hwA⟩
  have ht := h.slot_at hv hD (by simp [Supported,hA,hB]) (by simp [hc]) hp hwB
  have ht' := h.slot_at hv hD (by simp [Supported,hA,hG]) (by simp [hc]) hp' hwG
  simp only [List.cons_append,List.nil_append] at ht ht'
  rw [← ht.betti, ← ht'.betti]
  apply (hb ps D q).trans
  have up := h.tot_wide (h.minus hD (hB.trans hv))
    (by simpa [Supported] using hA.trans (show (v : Set I) ⊆ s from hv)) hwA
  exact add_le_of_nonpos_right (up (lt_add_one q)).le

end Stage

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat
