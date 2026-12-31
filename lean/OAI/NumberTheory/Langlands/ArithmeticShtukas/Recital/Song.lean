module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Tone
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cantabile

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Cable
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.Cyc.CycloBasic

/-! Through high turns, a packet plays the cyclotomic row song,
up to any given time on any domain of positive lower depth. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
open Cyc Digit Fr LatticeModifications.Period EN Lab ArithmeticIntersections.Meters

variable {p : Nat.Primes} {G : Geo finiteKit} {m : ℕ}


variable [Observation] [Fr.API p] {M : PhysicalModel p G} {w : ℝ}

/-- At matching precision, the observed state is a packet digit
with a cold bit. -/
lemma Tone.matched (r : Tone p m) (k : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Player M w) {z : K p} (hz : Good z)
    {t : ℝ} (ht : 0 ≤ t) (h : Clear m r.I z t) :
    r.Z M z t = M.read (pair p m)
      (project (rel p m) (path 1 (mesh p m) (r.frame z) t)) ⊗ₑ
        (0 : State G bit) := by
  let P := pick M m
  let b := mesh p m
  let e : P.D b ≃+ pair p m := rel p m
  let g := (isoGate e).prod (Gate.refl bit)
  have he (a : leaf p m) : (g.symm a).1 = P.view b a := by
    apply e.injective
    change e (e.symm _) = _
    exact (e.apply_symm_apply _).trans (view_pair M a).symm
  have hl := h.packet r.β r.n hz.disk
  have : PPower p (P.D b) := meshPPower p m
  have read := k.model.project _ _ e ((path_ray hl).window ⟨ht, le_rfl⟩).valid
  calc
    _ = push g (P.X (r.frame z) b t ⊗ₑ (0 : State G bit)) :=
      (push_eq_iff g.symm).mp ((laws k m).push (r.receives k hz) ht hl g.symm he)
    _ = _ := by
      unfold g; rw [push_prod, push_zero]; exact congrArg (· ⊗ₑ _) read.symm

lemma Tone.song (r : Tone p m) (k : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Player M w) {z : K p} (hz : Good z)
    {t : ℝ} (ht : 0 ≤ t) (hc : r.I.card = m)
    (h : ∀ i ∈ r.I, t * (p:ℕ) ≤ ((p:ℕ):ℝ)^i * v z) :
    r.Z M z t = Cantabile.song M r.n m r.β.a r.β.b t z := by
  obtain ⟨hl,he⟩ := Band.cable_packet p m r.β r.n r.I hz hc ht h
  rw [r.matched k hz ht hl, Tone.frame, he]
  rfl

theorem plays_song (k : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Player M w) (n : ℕ) (hm : 0 < m) (β : Band p)
    {t ω : ℝ} (ht : 0 ≤ t) (hw : 0 < ω) :
    ∃ r : Tone p m, r.I.Nonempty ∧ ∀ z, Good z → ω ≤ v z →
      r.Z M z t = Cantabile.song M n m β.a β.b t z := by
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (t*(p:ℕ)/ω) (one_lt_p p)
  let I := Finset.Ico l (l+m)
  have hc : I.card = m := by simp [I]
  let r : Tone p m := ⟨β,n,I,hc.le⟩
  refine ⟨r,Finset.card_pos.mp (hc.symm ▸ hm),fun z hz hw' => r.song k hz ht hc
    (fun i hi => ?_)⟩
  exact ((div_lt_iff₀ hw).mp hl).le.trans (mul_le_mul
    (pow_le_pow_right₀ (one_lt_p p).le (Finset.mem_Ico.mp hi).1) hw' hw.le
    (pow_nonneg (ppos p).le _))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
