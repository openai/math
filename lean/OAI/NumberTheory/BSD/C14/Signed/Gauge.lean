module

public import OAI.NumberTheory.BSD.C14.Register.Bank
public import OAI.NumberTheory.ShaFiniteness.Flags.Reading

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C14
open ShaFiniteness HeckeWeil.AR ProbabilityTheory
universe u

structure Gauge {σ : Type u} (B : Bank σ) extends Meter B.X where
  action_eq : action = B.gate
  dial_on (a : Vec) : B.On (bits a.support) (dial a)
  dial_neutral (a : Vec) : B.Neutral (dial a)
  dial_displ (s : Finset ℕ) (g : Gate) :
    displ (dial (ones s)) (B.act g (dial (ones s))) =
      gaussianReal 0 (dist (dial (ones s)) (B.act g (dial (ones s))) ^ 2).toNNReal

namespace Gauge

variable {σ : Type u} {B : Bank σ} (m : Gauge B)

lemma act_eq (g : Gate) (x : B.X) : m.act g x = B.act g x := by
  rw [Meter.act, m.action_eq]
  rfl

lemma eval_neutral (z : Chamber) : B.Neutral (m.eval z) := by
  rw [Meter.eval, m.act_eq]
  exact (m.dial_neutral _).act _

lemma eval_over {I : Set ℕ} {z : Chamber} (hz : z.On I) :
    B.Over (Addr.bit '' I) (m.eval z) := by
  rw [Meter.eval, m.act_eq]
  have h := (m.dial_on z.vec).over
  rw [coe_bits] at h
  exact (h.mono (Set.image_mono hz.support)).act hz.gate (by rfl)

lemma tensor : m.Tensor := by
  intro I J hd x x' y y' hx hx' hy hy'
  have d : Disjoint (Addr.bit (σ := σ) '' I) (Addr.bit '' J) :=
    Set.disjoint_left.mpr (by
      rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, he⟩
      cases he
      exact Set.disjoint_left.mp hd hi hj)
  exact B.dist_sq_add_over d (m.eval_over hx) (m.eval_over hy)
    (m.eval_over hx') (m.eval_over hy') (by simp)

variable {α β : Type*} {r : TapeBits → α}

lemma read_neutral (r : TapeBits → α) : B.Neutral (m.read r) :=
  m.eval_neutral _

lemma read_on {I : Finset ℕ} (hr : Balanced r) (d : DependsOn r I) :
    B.On (bits I) (m.read r) := by
  have h := m.eval_over (hr.reading_on d)
  rw [← coe_bits] at h
  exact h

lemma bank_act_read {s : TapeBits → β} (g : Gate) (hr : Balanced r) (hs : Balanced s)
    (h : ∀ x y, r x = r y ↔ s (g x) = s (g y)) :
    B.act g (m.read r) = m.read s := by
  rw [← m.act_eq]
  exact m.act_read g hr hs h

lemma act_read_comp (hr : Balanced r) (g : Gate) :
    B.act g (m.read r) = m.read (fun w => r (g⁻¹ w)) := by
  rw [← m.act_eq]
  exact m.act_read_eq hr g

lemma act_read_fix (hr : Balanced r) {g : Gate} (h : ∀ w, r (g w) = r w) :
    B.act g (m.read r) = m.read r :=
  m.bank_act_read g hr hr (fun x y => by rw [h, h])

lemma move_read (hr : Balanced r) (e : Rename σ) :
    B.move e (m.read r) = m.read (fun w => r (w ∘ e.bit)) := by
  obtain ⟨I, d⟩ := hr.isLocal
  obtain ⟨g, _, p, hg, hp⟩ :=
    Gate.exists_addr_between (.refl _) e.bit.toEmbedding I.finite_toSet
  change ∀ i ∈ I, p i = e.bit i at hp
  have eq : Set.EqOn e (Rename.ofBit p) (bits (σ := σ) I) := by
    rw [coe_bits]
    rintro _ ⟨i, hi, rfl⟩
    rw [Rename.apply_bit, Rename.apply_bit, Rename.bit_ofBit, hp i hi]
  rw [(m.read_on hr d).move_congr eq, ← B.act_addr hg]
  have he (x) : r (g x ∘ e.bit) = r x :=
    d (fun i hi => by rw [Function.comp_apply, ← hp i hi, hg])
  exact m.bank_act_read g hr (hr.rename e.bit.toEmbedding) (fun x y => by
    rw [he, he])

lemma displ_read {s : TapeBits → α} (hr : Balanced r) (hs : Balanced s) :
    displ (m.read r) (m.read s) =
      gaussianReal 0 (dist (m.read r) (m.read s) ^ 2).toNNReal := by
  obtain ⟨q, _⟩ := hr.exists_reg (dependsOn_univ _)
  obtain ⟨g, hg⟩ := hr.exists_gate q.balanced
  obtain ⟨h, hh⟩ := hs.exists_gate q.balanced
  rw [m.read_eq hr (q.presents hg), m.read_eq hs (q.presents hh),
    m.act_eq, m.act_eq, ← B.displ_act g⁻¹, ← B.dist_act g⁻¹,
    B.act_inv_act, ← B.act_mul]
  exact m.dial_displ _ _

end Gauge
end OAI.NumberTheory.BSD.C14
