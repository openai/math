module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Winder.Inspector

/-!
Auditing the motion cables via inspection.
No hypotheses about comparison between two regular visits — the
test on *each* one follows by comparison with generic.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {s : Stage g.d.N} {S : Finset Nat.Primes}

open Micron Supply

variable {P Q : Script}

variable {W : Winder g K s P Q} {G : Bureau g Unit P} {R : Bureau g (Acre g K) Q} {r : Micron}

namespace Winder

omit [Evaluators K] in
private lemma cancel {b : U.Branch V} {p : I → s.Packet → TimeGroup K} {h n}
    (hw : g.WindNear s b h ((p ∘ b.base) * n)) :
    g.WindNear s b ((p⁻¹ ∘ b.base) * h) n := by
  filter_upwards [hw] with i hi
  have u := ((tendsto_const_nhds (x := (p i)⁻¹)).mul hi).mul (tendsto_const_nhds (x := p i))
  rw [mul_one, inv_mul_cancel] at u
  refine u.congr' ?_
  filter_upwards [b.back i] with j hj
  simp [hj, mul_assoc]

lemma Inspected.audit {D}
    (h : W.Inspected S G R r D)
    (hr : r.Pullable) (l : W.Low) (t : W.Preflight S) :
    W.Audit S G R r where
  toLow := l
  paired {_ _ _ _ _ _ b c _ x y a m n e e' _ _} hw ha hm hE hF hd hn := by
    obtain ⟨_, h₁⟩ := h.probe hE
    have h₂ := h.probe hF
    rw [← hd] at h₂
    obtain ⟨m, hl⟩ := liftBranch h₂.1 (a ∘ b.base) n
    refine (h₁ ha ((h.turn hw hE hF hd hn).link hm hl)).trans (h₂.2 ?_ hl).symm
    rw [show y.shape = x.shape from hF.redo.shape.trans hE.redo.shape.symm]
    exact hr b ha
  lands {_ _ _ _ b u _ y a _ n c} hf ht _ hy ha hm rc :=
    h.visit hy (hr b (by rwa [← ht.shape])) fun v hv => by
      obtain ⟨q, rfl, hq⟩ := hf.visits _ hv
      obtain ⟨p, k, m, hk, hp, hl, he, hw, hg⟩ := rc _ hv
      have : k = q.k := funext fun j => (Function.Surjective.injective_comp_right s.pack_surjective) (hk j)
      subst k
      obtain ⟨_, h₁⟩ := h.probe he
      have eq : (Excursion.straight g s _ q.visit.d).drives b q.k = q.motion :=
        funext fun _ => one_mul _
      rw [eq] at h₁ hw
      have t' := t hp.inv (hf.flyable hy.ok) hq.soars.flyable (cancel hw)
      have hm' : Link b (W.flight b q.motion) a m n :=
        t'.link (l.flip hp hl) hm
      exact fun _ hv => (h₁ ha ((h.spot hq.soars).link hm' hv)).mp hg

end Winder
end OAI.NumberTheory.Langlands.ArithmeticShtukas
