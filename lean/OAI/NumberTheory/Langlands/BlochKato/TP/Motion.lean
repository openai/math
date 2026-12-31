module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Challenge
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Parse

/-! # Motion from script rules -/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {U R : Type} [AddCommGroup U] [Lattice U] [CommRing R]

namespace Pad
variable {B : Budget R U} {E : Point} [Module E.R R] [B.toSpectrum.Resonates E]

public theorem Stamp.mul {x y p q} (hx : Stamp B E p x) (hy : Stamp B E q y) :
    Stamp B E (p + q) (x * y) :=
  ⟨hx.1.mul hy.1, fun _ => by rw [B.toSpectrum.smul_mul E, hx.2.1, hy.2.1],
   B.mul_mem hx.2.2 hy.2.2⟩

public theorem Stamp.one : Stamp B E 0 1 :=
  ⟨B.static_one, B.toSpectrum.smul_one E, B.one_mem⟩

end Pad

namespace Script.Registry

open Pad Poles ED

def paths (B : Budget R U) (E : Point) [Module E.R R] [B.toSpectrum.Resonates E] :
    AddSubmonoid U where
  carrier := {p | ∃ x y, x * y = 1 ∧ Stamp B E p x ∧ Stamp B E (-p) y}
  zero_mem' := ⟨1,1,mul_one _,Stamp.one,by rw [neg_zero]; exact Stamp.one⟩
  add_mem' := by
    rintro p q ⟨x,y,h,hx,hy⟩ ⟨z,w,k,hz,hw⟩
    exact ⟨_,_,by rw [mul_mul_mul_comm,h,k,mul_one],
      hx.mul hz, (neg_add p q).symm ▸ hy.mul hw⟩

variable {P V : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
  [Division] [TorsionData]

theorem travel [Algebra K0 R] (s : Setup P V)
    (B : Budget R U) (E : Point) [Module E.R R] [B.toSpectrum.Resonates E]
    (f : Cost P → U) (hf : ∀ c, f (-c) = -f c)
    (r : Token P V → R) {I : Set ℕ} (hr : Rules s I r)
    (hs : ∀ t, Stamp B E (f (charge s.h t)) (r t)) :
    (∀ i ∈ I, ∀ p, width p = 0 → f (poi i p) ∈ paths B E) ∧
    (∀ q : ℕ × ℕ, q.1 ∈ I → q.2 ∈ I → ∀ w : ℝ × ℝ, w.1 + w.2 = 0 →
      f (mark P q w) ∈ paths B E) := by
  constructor
  · intro i hi p hp
    have ho : offset p = p := by simp [offset_eq, hp]
    refine ⟨_,_,hr.move_inv hi p, ?_, ?_⟩
    · simpa [charge, ho] using hs (.move i p)
    · simpa [charge, ho, hf] using hs (.move i (-p))
  · rintro ⟨i,j⟩ hi hj ⟨x,y⟩ (hxy : x + y = 0)
    obtain rfl : y = -x := by linarith
    refine ⟨_,_,hr.marker_inv hi hj x, hs _, ?_⟩
    rw [← hf, ← map_neg]
    exact hs _

omit [Lattice P] [Poles P] [Division] [TorsionData] in
theorem cost_eq (c : Cost P) :
    c = (∑ i ∈ c.1.support, poi i (c.1 i)) + ∑ q ∈ c.2.support, mark P q (c.2 q) := by
  apply cost_ext <;> intro i
  · by_cases hi : c.1 i = 0 <;>
      simp [Prod.fst_sum, Finsupp.finsetSum_apply, Finsupp.single_apply, hi]
  · by_cases hi : c.2 i = 0 <;>
      simp [Prod.snd_sum, Finsupp.finsetSum_apply, Finsupp.single_apply, hi]

public theorem Rules.motion [Algebra K0 R] {s : Setup P V} {r : Token P V → R}
    (hr : Rules s Set.univ r)
    (B : Budget R (Cost P)) (E : Point) [Module E.R R] [B.toSpectrum.Resonates E]
    (hs : ∀ t, Stamp B E (charge s.h t) (r t))
    (c : Cost P) (hc : ∀ i, (Chart.ofPoles P).gw i c = 0) :
    ∃ x y, x * y = 1 ∧ Stamp B E c x ∧ Stamp B E (-c) y := by
  obtain ⟨h,k⟩ := travel s B E id (fun _ => rfl) r hr hs
  change c ∈ paths B E
  rw [cost_eq c]
  refine add_mem (sum_mem ?_) (sum_mem ?_)
  · exact fun i _ => h i trivial _ (hc (.inl i))
  · exact fun q _ => k q trivial trivial _ (hc (.inr q))

omit [Lattice P] [Poles P] [Division] [TorsionData] in
theorem local_eq {n} (c : Local P n) :
    c = (∑ i : Fin n, restrict n (poi i (c.1 i))) +
      ∑ q : Fin n × Fin n, restrict n (mark P (q.1,q.2) (c.2 q)) := by
  have hk (q t : Fin n × Fin n) :
      ((q.1 : ℕ), (q.2 : ℕ)) = ((t.1 : ℕ), (t.2 : ℕ)) ↔ q = t := by
    simp [Prod.ext_iff, Fin.val_inj]
  refine Prod.ext (funext fun i => ?_) (funext fun q => ?_)
  · simp [Prod.fst_sum, Finset.sum_apply, Finsupp.single_apply, Fin.val_inj]
  · simp only [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply,
      restrict_snd, poi_snd, mark_snd, Finsupp.single_apply, hk]
    simp

public theorem output_motion [AddCommGroup V] (s : Setup P V) (n : ℕ)
    (O : Spec.Output (frame P n) (chargeAt s.h n) (s.eqnAt n) True) :
    O.Motion := by
  obtain ⟨a,hr⟩ := rules_at O.valid.solves
  let : O.M.B.toSpectrum.Resonates O.E := ⟨O.one, O.mul, O.cut_equivar⟩
  obtain ⟨h,k⟩ := travel s O.M.B O.E (restrict n) (fun _ => rfl) _ hr
    (fun t => ⟨O.valid.static t, fun _ => O.actor_fixed _ _, O.valid.actor_mem _⟩)
  intro c hc
  have hx : c ∈ paths O.M.B O.E := by
    rw [local_eq c]
    exact add_mem
      (sum_mem fun i _ => h i i.isLt _ (hc (.inl i)))
      (sum_mem fun q _ => k (q.1,q.2) q.1.isLt q.2.isLt _ (hc (.inr q)))
  obtain ⟨x,y,hxy,hx,_⟩ := hx
  exact ⟨x,hx.2.2,IsUnit.of_mul_eq_one y hxy,hx.1,hx.2.1⟩
