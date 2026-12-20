module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.GraphAux
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Generated
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Twist

/-!
# Pair diagonal

`Probe` consists of coordinate tests at all spectators, factoring through
the thinnest corner. `Probe.map` uses these tests and restricts the remaining
(slots 0 and j) to the pair diagonal.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Detection

open Module
open scoped TensorProduct

variable {k C ι : Type} [Field k] [CommRing C] [Algebra k C] {q : ℕ}


/-- Spectators for the pair diagonal of 0 and j. -/
abbrev SpecSlot (j : NegSlot q) := {i : Pos q // i ≠ 0 ∧ i ≠ j.1}

namespace SpecSlot

variable (j : NegSlot q) {A : Type}

/-- Fill active slots and spectators. -/
def fill (x y : A) (f : SpecSlot j → A) (i : Pos q) : A :=
  if h : i = 0 then x else if h' : i = j.1 then y else f ⟨i,h,h'⟩

@[simp] lemma fill_pos (x y : A) (f) : fill j x y f 0 = x := by simp [fill]
@[simp] lemma fill_neg (x y : A) (f) : fill j x y f j.1 = y := by simp [fill, j.property]
@[simp] lemma fill_other (x y : A) (f) (i : SpecSlot j) : fill j x y f i.1 = f i := by
  simp [fill, i.property]

lemma all (p : Pos q → Prop) :
    (∀ i, p i) ↔ p 0 ∧ p j.1 ∧ ∀ i : SpecSlot j, p i.1 := by
  simp [SpecSlot]
  grind

@[to_additive]
lemma prod [CommMonoid A] (f : Pos q → A) :
    ∏ i, f i = (f 0 * f j.1) * ∏ i : SpecSlot j, f i.1 := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Pos q)),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩),
    ← mul_assoc]
  refine congrArg _ (Finset.prod_subtype _ (p := fun i => i ≠ 0 ∧ i ≠ j.1) ?_ f)
  simp [and_comm]

lemma card_add : Fintype.card (SpecSlot j) + 2 = q + 1 := by
  have h := sum j (fun _ => 1 : Pos q → ℕ)
  simp [Pos] at h
  omega

end SpecSlot

lemma pair_mem {P Q : Submodule k (ι → C)} {x y}
    (hx : x ∈ P) (hy : y ∈ Q) : pair x y ∈ pairSpan P Q :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

lemma pair_scale (a b : C) (x y : ι → C) :
    pair (a • x) (b • y) = (a*b) • pair x y := by
  funext
  exact mul_mul_mul_comm ..

namespace Stage

structure Probe (s : Stage k C q) (j : NegSlot q) (ι : Type) where
  see : SpecSlot j → (ι → C) →ₗ[k] k
  thin : ∀ i, ∀ x ∈ s.fil 1, see i x = 0

variable {s : Stage k C q} {j : NegSlot q}
namespace Probe

variable (p : Probe s j ι)

def coeff (v : Pos q → ι → C) : k := ∏ i : SpecSlot j, p.see i (v i)

lemma see_ne {v} (h : p.coeff v ≠ 0) (i : SpecSlot j) : p.see i (v i) ≠ 0 := by
  rw [coeff, Finset.prod_ne_zero_iff] at h
  exact h i (Finset.mem_univ _)

/-- Projection to the pair diagonal with these spectator coordinates. -/
def map : U k C q ι →ₗ[k] (ι × ι → C) :=
  LinearMap.pi (fun a =>
    via (SpecSlot.fill j (LinearMap.proj a.1) (LinearMap.proj a.2)
      (fun i => (Algebra.linearMap k C).comp (p.see i))))

lemma map_word (v) :
    p.map (word k v) = p.coeff v • pair (v 0) (v j.1) := by
  funext
  rw [map, LinearMap.pi_apply, via_word, SpecSlot.prod j]
  simp [coeff, pair, Algebra.smul_def, mul_comm]

lemma map_scale (c : Pos q → C) (h : ∀ i : SpecSlot j, c i = 1) (x : U k C q ι) :
    p.map (scale c x) = (c 0 * c j.1) • p.map x := by
  induction x using word_induction with
  | word_case v =>
    rw [scale_word, map_word, map_word, pair_scale, smul_comm]
    simp [coeff, h]
  | add _ _ hx hy => simp [hx, hy, smul_add]

lemma map_factor_spectator (i : SpecSlot j) (z) (x : U k C q ι) :
    p.map (scale (s.factor i z) x) = 0 := by
  induction x using word_induction with
  | word_case v =>
    rw [scale_word, map_word]
    have h : p.coeff (fun l => s.factor i z l • v l) = 0 := by
      by_contra hn
      apply p.see_ne hn i
      apply p.thin
      simpa [factor] using s.fil_anti (s.wt_pos z) (s.zeta_fil z (v i))
    rw [h, zero_smul]
  | add _ _ hx hy => simp [hx, hy]

lemma map_twist (w : s.W ι) (a) :
    p.map (s.twist Finset.univ w a) = p.map (w a) := by
  apply s.twist_cancel _ (fun i => i = 0 ∨ i = j.1) 0
  · rintro i (rfl | rfl) z x
    · rfl
    rw [p.map_scale _ (by intro i; simp [factor, i.property.2]),
      p.map_scale _ (by intro i; simp [factor, i.property.1])]
    simp [factor, j.property, j.property.symm]
  · intro i hi
    push Not at hi
    exact p.map_factor_spectator ⟨i, hi⟩
  · rw [SpecSlot.sum j, Finset.sum_eq_zero, add_zero]
    · simp [twPol, j.property, Nat.sub_add_cancel s.pos]
    · intro i _
      simp [i.property]

lemma map_tail : s.tail q ≤ LinearMap.ker p.map := by
  apply s.tail_le
  intro m hm v hv
  rw [LinearMap.mem_ker, map_word]
  by_cases hz : p.coeff v = 0
  · rw [hz, zero_smul]
  have thin (i : SpecSlot j) : m i = 0 := by
    by_contra he
    exact p.see_ne hz i (p.thin i _ (s.fil_anti (Nat.pos_of_ne_zero he) (hv i)))
  rw [SpecSlot.sum j, Finset.sum_eq_zero (fun i _ => thin i), add_zero] at hm
  have h : pair (v 0) (v j.1) = 0 := by
    funext a
    have he : v 0 a.1 * v j.1 a.2 ∈ s.J^q := by
      apply s.J_anti hm
      rw [pow_add]
      exact Ideal.mul_mem_mul (s.mem_fil.mp (hv 0) _) (s.mem_fil.mp (hv j.1) _)
    rw [s.J_pow] at he
    exact he
  rw [h, smul_zero]

end Probe

variable (s) (j)

/-- Kernel common to all probes. -/
def pairKer : Submodule k (U k C q ι) := ⨅ p : Probe s j ι, LinearMap.ker p.map

lemma mem_pairKer {x} :
    x ∈ s.pairKer j ↔ ∀ p : Probe s j ι, p.map x = 0 := by
  simp [pairKer, Submodule.mem_iInf]

lemma pairKer_generated :
    Generated (fun _ : Scene k C q => s.pairKer j) := by
  apply Generated.of_scalar (s.pairKer j)
  · intro t x hx a
    apply (s.mem_pairKer j).mpr
    intro p
    let p' : Probe s j t.ι :=
      ⟨fun i => (p.see i).comp (pickLeg (a i)),
       fun i _ hz => p.thin i _ (s.pickLeg_fil _ hz)⟩
    funext b
    have he (z) : p.map (pick a z) b = p'.map z (a 0, a j.1) := by
      induction z using word_induction with
      | word_case v =>
        rw [pick_word, p.map_word, p'.map_word]
        rfl
      | add _ _ h₁ h₂ => simp [h₁, h₂]
    rw [he, (s.mem_pairKer j).mp hx]; rfl
  · intro x hx t v
    apply (s.mem_pairKer j).mpr
    intro p
    let p' : Probe s j Unit :=
      ⟨fun i => (p.see i).comp (plugLeg (v i)),
       fun i _ hz => p.thin i _ (s.plugLeg_fil _ hz)⟩
    let y := pair (v 0) (v j.1)
    have he (z) : p.map (plug v z) = p'.map z ((),()) • y := by
      induction z using word_induction with
      | word_case w =>
        rw [plug_word, p.map_word, p'.map_word, pair_scale]
        exact (smul_assoc (p'.coeff w) _ y).symm
      | add _ _ h₁ h₂ => simp [h₁, h₂, add_smul]
    rw [he, (s.mem_pairKer j).mp hx, Pi.zero_apply, zero_smul]

/-- Box with constraints only on the two active slots. -/
def active (P Q : Submodule k (ι → C)) :=
  box (SpecSlot.fill j P Q (fun _ => ⊤))

/-- Pair probe relation. -/
def pairR (S : Slots k C q ι) : Submodule k (U k C q ι) :=
  active j (S 0).Hplus (S j).Hplus ⊔ active j (S 0).V (S j).V ⊔ s.pairKer j

lemma active_generated (τ : Tag) :
    Generated (fun t : Scene k C q => active j ((t.S 0).space τ) ((t.S j).space τ)) := by
  apply (Generated.tags (SpecSlot.fill j τ τ (fun _ => .full))).congr
  intro t
  unfold active
  congr 1
  funext i
  unfold SpecSlot.fill
  split
  · subst i; rfl
  split
  · subst i; rfl
  · rfl

lemma pairR_generated :
    Generated (fun t : Scene k C q => s.pairR j t.S) :=
  ((active_generated _ .Hplus).sup (active_generated _ .V)).sup (s.pairKer_generated _)

variable {s} {j} {P Q : Submodule k (ι → C)}

lemma active_mem {v : Pos q → ι → C} (hp : v 0 ∈ P) (hq : v j.1 ∈ Q) :
    word k v ∈ active j P Q := by
  apply box_mem
  rw [SpecSlot.all j]
  simp [hp, hq]

lemma Probe.map_active (p : Probe s j ι) {x} (hx : x ∈ active j P Q) :
    p.map x ∈ pairSpan P Q := by
  apply box_send _ hx
  intro v hv
  rw [p.map_word]
  exact Submodule.smul_mem _ _ (pair_mem (by simpa using hv 0) (by simpa using hv j.1))

lemma Probe.map_pairR (p : Probe s j ι) {S : Slots k C q ι} {x} (hx : x ∈ s.pairR j S) :
    p.map x ∈ pairRel (S 0) (S j) := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add, (s.mem_pairKer j).mp hz, add_zero, map_add]
  exact Submodule.add_mem_sup (p.map_active ha) (p.map_active hb)

variable (s) (j)

def pairScale (t u : s.Twist) : Pos q → C :=
  SpecSlot.fill j (s.mu t) (s.mu u) (fun _ => 1)

variable {s} {j} in
lemma Probe.map_pairScale (p : Probe s j ι) (t u) (x) :
    p.map (scale (s.pairScale j t u) x) = (s.mu t * s.mu u) • p.map x := by
  rw [p.map_scale _ (by simp [pairScale])]; simp [pairScale]

lemma pair_good {S : Slots k C q ι} (ok : ∀ i, TwistsOK s (S i)) (t u) {x}
    (hx : x ∈ (box (fun i => (S i).H) ⊔ box (fun i => (S i).V)) ⊔ s.tail q) :
    scale (s.pairScale j t u) x ∈ s.pairR j S := by
  suffices (box (fun i => (S i).H) ⊔ box (fun i => (S i).V)) ⊔ s.tail q ≤
      (s.pairR j S).comap (scale (s.pairScale j t u)) from this hx
  refine sup_le (sup_le (box_le ?_) (box_le ?_)) ?_
  · intro v hv
    rw [Submodule.mem_comap, scale_word]
    apply Submodule.mem_sup_left
    apply Submodule.mem_sup_left
    apply active_mem
    · simpa [pairScale] using (ok 0).hor t _ (hv 0)
    · simpa [pairScale] using (ok j.1).hor u _ (hv j.1)
  · intro v hv
    rw [Submodule.mem_comap, scale_word]
    apply Submodule.mem_sup_left
    apply Submodule.mem_sup_right
    apply active_mem
    · simpa [pairScale] using (ok 0).ver t _ (hv 0)
    · simpa [pairScale] using (ok j.1).ver u _ (hv j.1)
  · intro y hy
    rw [Submodule.mem_comap]
    exact Submodule.mem_sup_right
      ((s.mem_pairKer j).mpr fun p => p.map_tail (s.scale_tail _ hy))

lemma pair_twist {S : Slots k C q ι} (t u) (w : s.W ι)
    (h : scale (s.pairScale j t u) (w 0) ∈ s.pairR j S) :
    scale (s.pairScale j t u) (s.twist Finset.univ w 0) ∈ s.pairR j S := by
  rw [← sub_add_cancel (scale _ (s.twist Finset.univ w 0)) (scale (s.pairScale j t u) (w 0))]
  refine (s.pairR j S).add_mem (Submodule.mem_sup_right ((s.mem_pairKer j).mpr ?_)) h
  intro p
  rw [map_sub, p.map_pairScale, p.map_pairScale, p.map_twist, sub_self]

end Stage
end OAI.AlgebraicGeometry.FunctionFieldBSD.Detection
