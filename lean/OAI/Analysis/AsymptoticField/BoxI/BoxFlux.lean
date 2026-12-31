module

public import OAI.Analysis.AsymptoticField.VectorIdentities
public import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.DirectionalDerivative

/-!
# Divergence theorem on a box

We formulate in a form keeping **column integrals** (direction 2):
if $f-\operatorname{div} F=g$, then the column work
$\int g \,+\, [F_2]$
integrates to the bulk integral of $f$ minus the fluxes through
the sides. Each integral runs **from** 0 to a specified endpoint
of either sign.

We use the case of cancelling flux through the sides in direction 1
(`balance`), typically parametrizing an angle. For application after
pulling back by Piola. Used for thin layer and cylinder fluxes (Paper II).
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField.BoxI

open Set
open scoped FastCol

variable [Scale]

abbrev prism (a b c : 𝓡) :=
  {p : AsymptoticVector3 | p 0 ∈ uIcc 0 a ∧ p 1 ∈ uIcc 0 b ∧ p 2 ∈ uIcc 0 c}

variable {a b c : 𝓡} {f g : AsymptoticVector3 → 𝓡}

abbrev bulk (a b c : 𝓡) (f : AsymptoticVector3 → 𝓡) :=
  intervalIntegral 0 a fun x => intervalIntegral 0 b
    fun y => intervalIntegral 0 c fun z => f ![x, y, z]

theorem line_x (y z x t : 𝓡) : ![x + t, y, z] = ![x, y, z] + t • asymptoticUnitVec 0 := by
  ext i; fin_cases i <;> simp [asymptoticUnitVec]

theorem line_y (x z y t : 𝓡) : ![x, y + t, z] = ![x, y, z] + t • asymptoticUnitVec 1 := by
  ext i; fin_cases i <;> simp [asymptoticUnitVec]

theorem line_z (x y z t : 𝓡) : ![x, y, z + t] = ![x, y, z] + t • asymptoticUnitVec 2 := by
  ext i; fin_cases i <;> simp [asymptoticUnitVec]

private theorem slice (hf : NearlyInternalOn f (prism a b c))
    {x y} (hx : x ∈ uIcc 0 a) (hy : y ∈ uIcc 0 b) :
    NearlyInternalOn (fun z => f ![x, y, z]) (uIcc 0 c) :=
  hf.comp (NearlyInternalOn.vec3 (.const _) (.const _) .id) (fun _ hz => ⟨hx, hy, hz⟩)

private theorem base (hf : NearlyInternalOn f (prism a b c)) :
    NearlyInternalOn (fun p => intervalIntegral 0 c fun z => f ![p.1, p.2, z])
      (uIcc 0 a ×ˢ uIcc 0 b) :=
  NearlyInternalOn.intervalIntegral_const (hf.comp
    (NearlyInternalOn.vec3 NearlyInternalOn.id.fst.fst NearlyInternalOn.id.fst.snd
      NearlyInternalOn.id.snd)
    (fun _ h => ⟨h.1.1, h.1.2, h.2⟩))

theorem bulk_sub (hf : NearlyInternalOn f (prism a b c)) (hg : NearlyInternalOn g (prism a b c)) :
    bulk a b c (f - g) = bulk a b c f - bulk a b c g := by
  unfold bulk
  rw [← intervalIntegral_sub (base hf).intervalIntegral_const (base hg).intervalIntegral_const]
  refine intervalIntegral_congr fun _ hx => ?_
  rw [← intervalIntegral_sub ((base hf).holdLeft hx) ((base hg).holdLeft hx)]
  exact intervalIntegral_congr fun _ hy => intervalIntegral_sub (slice hf hx hy) (slice hg hx hy)

/-- Column balance on a box with cancelling direction-1 flux. -/
theorem balance {S : Set AsymptoticVector3} (ho : IsOpen S) (hs : prism a b c ⊆ S)
    {F : AsymptoticVector3 → AsymptoticVector3} (hF : RegularOn F S)
    (per : ∀ x ∈ uIcc 0 a, ∀ z ∈ uIcc 0 c, F ![x, b, z] 1 = F ![x, 0, z] 1)
    (hf : NearlyInternalOn f (prism a b c)) (e : EqOn (f - cdiv univ F) g (prism a b c)) :
    intervalIntegral 0 a (fun x => intervalIntegral 0 b fun y =>
      intervalIntegral 0 c (fun z => g ![x, y, z]) + (F ![x, y, c] 2 - F ![x, y, 0] 2)) =
    bulk a b c f - intervalIntegral 0 b
      (fun y => intervalIntegral 0 c (fun z => F ![a, y, z] 0 - F ![0, y, z] 0)) := by
  let d i p := dirDerivWithin univ (asymptoticUnitVec i) F p i
  have n i : NearlyInternalOn (d i) (prism a b c) :=
    ((hF.cds_univ ho [asymptoticUnitVec i]).apply i).ni.mono hs
  -- FTC for each direction; use the other directions as parameters.
  have line {r i} {l : 𝓡 → AsymptoticVector3} (he : ∀ x t, l (x + t) = l x + t • asymptoticUnitVec i)
      (hl : MapsTo l (uIcc 0 r) (prism a b c)) :
      intervalIntegral 0 r (fun t => d i (l t)) = F (l r) i - F (l 0) i := by
    have eq : l = fun t => l 0 + t • asymptoticUnitVec i := funext fun t => by simpa using he 0 t
    refine intervalIntegral_eq_sub ((hF.apply i).ni.comp (by rw [eq]; fun_prop) (hl.mono_right hs)) ?_
    intro t ht
    have hl' : HasRegularDerivAlongAt t 1 l (asymptoticUnitVec i) := by
      rw [eq]
      exact ((HasRegularDerivAlongAt.const _).add
        (HasRegularDerivAlongAt.id.smul (.const _))).of_eq (by simp)
    exact ((hl'.after F (hF.regAt (ho.mem_nhds (hs (hl ht))))).apply i).hasDerivAt.hasDerivWithinAt
  have x : bulk a b c (d 0) = intervalIntegral 0 b (fun y =>
      intervalIntegral 0 c (fun z => F ![a, y, z] 0 - F ![0, y, z] 0)) := by
    refine (intervalIntegral_swap (base (n 0))).trans (intervalIntegral_congr fun y hy => ?_)
    rw [intervalIntegral_swap
      ((n 0).comp (NearlyInternalOn.vec3 NearlyInternalOn.id.fst (.const y) NearlyInternalOn.id.snd)
      (fun _ h => ⟨h.1, hy, h.2⟩))]
    exact intervalIntegral_congr fun z hz => line (line_x y z) (fun _ hx => ⟨hx, hy, hz⟩)
  have y : bulk a b c (d 1) = 0 := by
    refine intervalIntegral_eq_zero_of_uIcc fun x hx => ?_
    rw [intervalIntegral_swap
      ((n 1).comp (NearlyInternalOn.vec3 (.const x) NearlyInternalOn.id.fst NearlyInternalOn.id.snd)
      (fun _ h => ⟨hx, h⟩))]
    exact intervalIntegral_eq_zero_of_uIcc fun z hz =>
      (line (line_y x z) (fun _ hy => ⟨hx, hy, hz⟩)).trans (sub_eq_zero.mpr (per x hx z hz))
  -- Both sides integrate f - d₀ - d₁: on the left we put d₂ back
  -- into g (by column FTC), while on the right use the two fluxes.
  have n₀ : NearlyInternalOn (f - d 0) _ := hf.sub (n 0)
  have n' : NearlyInternalOn (f - d 0 - d 1) _ := n₀.sub (n 1)
  refine Eq.trans (b := bulk a b c (f - d 0 - d 1)) ?_ ?_
  · refine intervalIntegral_congr fun x hx => intervalIntegral_congr fun y hy => ?_
    rw [← line (l := fun z => ![x, y, z]) (i := 2) (r := c)
          (line_z x y) (fun _ hz => ⟨hx, hy, hz⟩),
      ← eq_sub_iff_add_eq,
      ← intervalIntegral_sub (slice n' hx hy) (slice (n 2) hx hy)]
    refine intervalIntegral_congr fun z hz => ?_
    rw [← e ⟨hx, hy, hz⟩, Pi.sub_apply, cdiv, Fin.sum_univ_three, sub_add_eq_sub_sub,
      sub_add_eq_sub_sub]
    rfl
  · rw [bulk_sub n₀ (n 1), bulk_sub hf (n 0), x, y, sub_zero]

/-- In a (possibly long) tube of unit cross-section, integrate the
flux difference on the sides in direction 2. If direction-1 flux
cancels exactly, the integral is bounded simply by a cap bound, even
at large length. -/
theorem price {S : Set AsymptoticVector3} (ho : IsOpen S) (hs : prism a 1 1 ⊆ S)
    {F : AsymptoticVector3 → AsymptoticVector3} (hF : RegularOn F S)
    (div : EqOn (cdiv univ F) 0 (prism a 1 1))
    (per : ∀ x ∈ uIcc 0 a, ∀ z ∈ uIcc 0 1, F ![x, 1, z] 1 = F ![x, 0, z] 1)
    {M : ℝ} (h : ∀ p ∈ prism a 1 1, ‖F p 0‖ ≤ M) :
    ‖intervalIntegral 0 a
      (fun x => intervalIntegral 0 1 fun y => F ![x, y, 1] 2 - F ![x, y, 0] 2)‖ ≤ M := by
  have e := balance ho hs hF per (NearlyInternalOn.const 0) (g := fun _ => 0)
    (fun _ hp => sub_eq_zero.mpr (div hp).symm)
  simp [bulk] at e
  rw [e, norm_neg]
  have n {x} (hx : x ∈ uIcc 0 a) : NearlyInternalOn (fun p => F ![x, p.1, p.2] 0)
      (uIcc 0 1 ×ˢ uIcc 0 1) :=
    (hF.apply 0).ni.comp
      (NearlyInternalOn.vec3 (.const _) NearlyInternalOn.id.fst NearlyInternalOn.id.snd)
      (fun _ hp => hs ⟨hx, hp⟩)
  have n₀ := (n right_mem_uIcc).sub (n left_mem_uIcc)
  refine norm_intervalIntegral_le_unit n₀.intervalIntegral_const fun y hy =>
    norm_intervalIntegral_le_unit (n₀.holdLeft hy) fun z hz => ?_
  exact um_sub (h _ ⟨right_mem_uIcc, hy, hz⟩) (h _ ⟨left_mem_uIcc, hy, hz⟩)

end AsymptoticField.BoxI

end

end OAI.Analysis
