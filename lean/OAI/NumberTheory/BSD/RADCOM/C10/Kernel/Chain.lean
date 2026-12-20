module
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Product

@[expose] public noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Sheet OAI.NumberTheory.HeckeWeil.AR Function

namespace Kernel

variable (s : Kit)

lemma map_cylinder {U V : s.N.Cut} {X : s.N.Ob}
    (f : s.N.Arr) (hv : V ≤ X.full) (hu : U ≤ V * f.src.full) :
    (X.id * f).map U ≤ V * f.tgt.full := by
  apply ((X.id * f).map_mono hu).trans
  rw [Arr.map_id_mul hv le_rfl]
  exact mul_le_mul' le_rfl (f.map_le_full _)

/-- One-step chain inequality with smaller section V. -/
lemma loss_cylinder {U V : s.N.Cut}
    (h f : s.N.Arr) (hv : V ≤ h.src.full) (hu : U ≤ V * f.src.full) :
    len ((h.src.id * f).map U) - len ((h * f).map U) ≤ len (V ⊓ h.ker) * f.tgt.rk := by
  let P := h * f.tgt.id
  let W := (h.src.id * f).map U
  have he : (h * f).map U = P.map W := by
    unfold P W
    rw [← Arr.map_comp, ← Arr.comp_mul_comp (by simp) (by simp)]
    simp
  have hw : W ≤ P.src.full := by
    simpa [P] using (h.src.id * f).map_le_full U
  rw [he, show _ - _ = _ from sub_eq_of_eq_add' (P.len_map_add hw).symm,
    ← Ob.len_full, ← Cut.len_mul (inf_le_left.trans hv) le_rfl]
  rw [Cut.inf_mul_cut hv h.ker_le_full le_rfl, ← Arr.ker_mul_id]
  exact len_mono (inf_le_inf (map_cylinder s f hv hu) le_rfl)

lemma saturate_cylinder {U V : s.N.Cut} {X : s.N.Ob}
    (f : s.N.Arr) (hv : V ≤ X.full) (hu : U ≤ V * f.src.full)
    (hk : len (U ⊓ (X.id * f).ker) ≤ 0)
    (hlen : len U = len V * f.tgt.rk) :
    U ⊓ (X.id * f).ker = ⊥ ∧ (X.id * f).map U = V * f.tgt.full := by
  have hz := hk.antisymm (Cut.len_nonneg _)
  refine ⟨Cut.len_eq_zero.mp hz, eq_of_len_eq (map_cylinder s f hv hu) ?_⟩
  have h : U ≤ (X.id * f).src.full := by
    rw [Arr.src_mul, Ob.src_id, Ob.full_mul]
    exact hu.trans (mul_le_mul' hv le_rfl)
  rw [Cut.len_mul hv le_rfl, Ob.len_full, ← hlen]
  simpa only [hz, add_zero] using Arr.len_map_add _ h

/-- At step j, S is the set of slots already exited. -/
structure Step {J : Type} (v : J → ℕ) (S : Finset J) (j : J) : Prop where
  fresh : j ∉ S
  before : ∀ i ∈ S, v j ≤ v i
  after : ∀ i ∉ S, v i ≤ v j

variable {J : Type} [Fintype J]

lemma loss_sum [DecidableEq J] (v : J → ℕ) (F : Finset J → ℝ)
    (cost : J → ℝ)
    (hstep : ∀ S j, Step v S j → F S - F (insert j S) ≤ cost j) :
    F ∅ - F Finset.univ ≤ ∑ j, cost j := by
  suffices ∀ S, (∀ i ∈ S, ∀ j ∉ S, v j ≤ v i) → F ∅ - F S ≤ ∑ j ∈ S, cost j from
    this _ (by simp)
  intro S
  induction S using Finset.induction_on_min_value v with
  | empty => simp
  | insert j S hj hmin ih =>
    intro hp
    have ha i (hi : i ∉ S) : v i ≤ v j := by
      rcases eq_or_ne i j with rfl|hne
      · exact le_rfl
      · exact hp j (Finset.mem_insert_self ..) i (by simp [hne, hi])
    specialize ih (fun i hi k hk => (ha k hk).trans (hmin i hi))
    rw [Finset.sum_insert hj]
    linarith [hstep S j ⟨hj, hmin, ha⟩]

open scoped Classical

variable [DecidableEq J]

def stage (r₀ r : J → ℝ) (S : Finset J) : J → ℝ :=
  fun j => if j ∈ S then r j else r₀ j

lemma ker_sum (v : J → ℕ) (r₀ r : J → ℝ) (g : (J → ℝ) → s.N.Arr)
    (U : s.N.Cut) (cost : J → ℝ)
    (hU : U ≤ (g r).src.full) (he : g r₀ = (g r).src.id)
    (hstep : ∀ S j, Step v S j →
      len ((g (stage r₀ r S)).map U) - len ((g (stage r₀ r (insert j S))).map U) ≤ cost j) :
    len (U ⊓ (g r).ker) ≤ ∑ j, cost j := by
  have h := loss_sum v (fun S => len ((g (stage r₀ r S)).map U)) cost hstep
  rw [show stage r₀ r ∅ = r₀ by funext; simp [stage],
    show stage r₀ r Finset.univ = r by funext; simp [stage],
    he, Ob.map_id, inf_of_le_left hU] at h
  linarith [(g r).len_map_add hU]

/-- At step j, slots retained by embedding e (including j) exclude S. -/
structure Keep {L : Type} (S : Finset J) (j : J) (e : L ↪ J) (l : L) : Prop where
  here : e l = j
  survives : ∀ k, e k ∉ S

variable {L : Type} {S : Finset J} {j : J} {e : L ↪ J} {l : L} (r₀ r : J → ℝ)

omit [Fintype J] in
lemma Keep.old (h : Keep S j e l) :
    stage r₀ r S ∘ e = r₀ ∘ e := by
  funext; simp [stage, h.survives]

omit [Fintype J] in
lemma Keep.new [DecidableEq L] (h : Keep S j e l) (k : L) :
    stage r₀ r (insert j S) (e k) = if k = l then r j else r₀ (e k) := by
  rw [← h.here]
  rcases eq_or_ne k l with rfl|hne
  · simp [stage]
  · simp [stage, h.survives, hne]

omit [Fintype J] in
lemma Keep.off (h : Keep S j e l) (k : J) (hk : k ∉ Set.range e) :
    stage r₀ r (insert j S) k = stage r₀ r S k := by
  have : k ≠ j := fun hkj => hk ⟨l, h.here.trans hkj.symm⟩
  simp [stage, this]

end Kernel

end OAI.NumberTheory.BSD.RADCOM.C10
