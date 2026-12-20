module

public import OAI.NumberTheory.BSD.C07.Trial.Euler.Cream
public import OAI.NumberTheory.BSD.C07.Trial.Ctx
public import OAI.NumberTheory.BSD.C06.Poly.TestAPI
import OAI.NumberTheory.BSD.AG.Widths.Add

/-!
One- and two-cup results under the shift identities `Infuse` and XP.
Internal to EulerBridge.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial.EulerProof

open EP
open scoped RealInnerProductSpace

/-- Can always infuse over old factors, including previously adjoined probes. -/
def Infused (s : Scope) (P : Family) : Prop :=
  ∀ {U : Finset Test}, EP.OK Set.univ s U →
    ∀ {r : Rig}, r.base ⊆ s → Disjoint (s ∪ axes U) r.probe → ∀ q : Fin 4,
      Infuse (s ∪ axes U) r (P U) (P (U ∪ {r.test q}))

namespace Infused

variable {s : Scope} {P : Family}
variable {r r' : Rig}
variable (h : Infused s P)
include h

lemma sub {Q : Family} (h' : Infused s Q) : Infused s (P - Q) :=
  fun hU _ hbase hfresh q => (h hU hbase hfresh q).sub (h' hU hbase hfresh q)

lemma first (hs : r.base ⊆ s) (hd : Disjoint s r.probe) (q : Fin 4) :
    Infuse s r (P ∅) (P {r.test q}) := by
  simpa using h .empty hs (by simpa) q

lemma cal (hs : s = r.base) {G : QPair}
    (hr : ReadsOn s s (fun t => P {t}) 0 G)
    (d : Dial) (q : Fin 4) :
    ∑ σ, sign σ * P {r.test q} (r.diag d.a d.c + r.step d σ) =
      (4 * (δ : ℝ)^2 * d.r * d.s) * ⟪qb q, G.entry r.y r.z⟫ := by
  subst s
  have hread := hr.spec (r.test q) r.disj (x := r.z.row) (y := r.y.row)
    (by rw [Rig.test_a, Rig.color_u]; exact r.good_z.toRealRowIn)
    (by rw [Rig.test_b, Rig.color_v]; exact r.good_y.toRealRowIn)
  rw [Axis.toQ_row, Axis.toQ_row, Rig.test_q, FMat.On.zero.restrict_eq] at hread
  have hcup : (cup r • P {r.test q}) 0 = -2 * ⟪qb q, G.entry r.y r.z⟫ := by
    rw [Quaternion.inner_def, QPair.entry, QPair.herm]
    exact hread.symm
  rw [(h.first (Finset.Subset.refl _) r.disj q).diff d (r.diag_in ..),
    ← zero_add (r.diag ..), cup_diag, hcup, coef]
  ring

end Infused

structure Beds (s : Scope) (r r' : Rig) : Prop where
  sub : r.base ⊆ s
  fresh : Disjoint s r.probe
  sub' : r'.base ⊆ s
  fresh' : Disjoint s r'.probe
  apart : Disjoint r.probe r'.probe

namespace Beds

variable {s : Scope} {r r' : Rig} {W : Width} {P : Family}

lemma of_disjoint (hs : s = r.base ∪ r'.base) (hd : Disjoint r.scope r'.scope) : Beds s r r' := by
  subst s
  rw [Rig.scope, Rig.scope, Finset.disjoint_union_left, Finset.disjoint_union_right,
    Finset.disjoint_union_right] at hd
  exact {
    sub := Finset.subset_union_left
    fresh := Finset.disjoint_union_left.mpr ⟨r.disj, hd.2.1.symm⟩
    sub' := Finset.subset_union_right
    fresh' := Finset.disjoint_union_left.mpr ⟨hd.1.2, r'.disj⟩
    apart := hd.2.2
  }

variable (b : Beds s r r')
include b

lemma swap : Beds s r' r := ⟨b.sub', b.fresh', b.sub, b.fresh, b.apart.symm⟩

lemma scope : r.scope ⊆ s ∪ r.probe :=
  Finset.union_subset_union b.sub (Finset.Subset.refl _)

lemma right (h : Infused s P) (q q' : Fin 4) :
    Infuse (s ∪ r.probe) r' (P {r.test q}) (P {r.test q, r'.test q'}) := by
  have hT := (ok_singleton (t := r.test q)).mpr ⟨b.fresh, .univ _⟩
  simpa using h hT b.sub' (by simp [b.fresh', b.apart]) q'

lemma left (h : Infused s P) (q q' : Fin 4) :
    Infuse (s ∪ r'.probe) r (P {r'.test q'}) (P {r.test q, r'.test q'}) := by
  rw [Finset.pair_comm]
  exact b.swap.right h q' q

lemma sum (h : Infused s P) (hW : W.In s) (d d' : Dial) (q q' : Fin 4) :
    ∑ σ, ∑ σ', P {r.test q, r'.test q'} (W + r.step d σ + r'.step d' σ') =
      4 * ((brew r d * brew r' d') • P ∅) W :=
  (h.first b.sub b.fresh q).pair_sum (b.right h q q') b.scope b.sub'
    hW (hW.mono Finset.subset_union_left) d d'

lemma diff (h : Infused s P) (hW : W.In s) (d d' : Dial) (q q' : Fin 4) :
    ∑ σ, ∑ σ', (sign σ * sign σ' * P {r.test q, r'.test q'} (W + r.step d σ + r'.step d' σ')) =
      (4 * coef d * coef d') * ((cup r * cup r') • P {r.test q, r'.test q'}) W :=
  (b.left h q q').pair_diff (b.right h q q') b.scope b.swap.scope
    (hW.mono Finset.subset_union_left) (hW.mono Finset.subset_union_left) d d'

lemma test_is (q : Fin 4) : (r.test q).Is Set.univ s .E .E (qb q) where
  ok := ok_singleton.mpr ⟨b.fresh, .univ _⟩
  src := r.color_u
  dst := r.color_v
  label := rfl

omit b in
lemma test_op (r : Rig) (q : Fin 4) : (r.test q).op r.z.row r.y.row = cup r := rfl

variable {τ : Family} [TestAPI]

lemma contract (xp : XP τ s P) (hW : W.In s) :
    ∑ q, ((cup r * cup r') • P {r.test q, r'.test q}) W =
      -2 * (bracket r r' • P ∅) W := by
  have he : (bracket r r' • P ∅) W =
      -1 / 2 * ∑ q, ((cup r * cup r') • P {r.test q, r'.test q}) W := by
    simpa only [test_op, bracket] using xp.contraction (r.good_z.toRealRowIn.mono b.sub)
      (r'.good_z.toRealRowIn.mono b.sub')
      (r.good_y.toRealRowIn.mono b.sub)
      (r'.good_y.toRealRowIn.mono b.sub') hW b.test_is b.swap.test_is (fun _ => b.apart)
  rw [he, ← mul_assoc]
  norm_num

lemma pair {K : ℝ} {d d' : Dial} {e e' : ℝ} {B : Box}
    (h : Infused s P) (xp : XP τ s P) (hW : W.In s)
    (hm : Mix (P ∅) r r') (ht : TwoLaw B.vol K (P ∅) W r r' d d' e e') :
    PairEq d e d' e' (K * d.a * d'.a * d.c * d'.c * 64 * 64) B
      (fun s s' => P {r.test s.1, r'.test s'.1} (W + r.step d s.2 + r'.step d' s'.2)) where
  J q q' := by rw [b.sum h hW, ht.brew_pair, ← mul_assoc]
  V := by
    simp_rw [b.diff h hW]
    rw [← Finset.mul_sum, b.contract xp hW, ht.scaleV hm]

end Beds
end OAI.NumberTheory.BSD.C07.Trial.EulerProof
