module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Grip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Palettes

/-!
# Engine at artificial tones
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Config

open LatticeModifications FieldSetup Scope.Quake Cyc

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {p : Nat.Primes} {l : g.setup.Scope p}

variable {J : g.d.Leg → Bool} {f r : Fold g.d.Leg}

lemma Shield.concord (h : g.Shield J f r) :
    (g.shape l f r).Concord {i | J i = false} := by
  rcases h with rfl | ⟨-,u,i,j,v,hf,hr,-,hi,hj⟩
  · apply QuakeShape.Ordinary.concord; rfl
  exact QuakeShape.Adjacent.concord (i := i) (j := j) ⟨_,_,hf,hr⟩ hi hj

namespace Artificial

variable (J) (k : g.d.Leg → ℤ)

/-- Artificial turn increments; additive on active legs. -/
def turn (n : ℤ) (i : g.d.Leg) : ℤ := k i + if J i then n else 0

lemma turn_zero : turn J k 0 = k :=
  funext fun _ => by simp [turn]

variable (p)

/-- Artificial tones. Shape remains fixed along this deformation. -/
def tones (n : ℤ) := g.tags p (turn J k n)

lemma tones_zero : tones p J k 0 = g.tags p k :=
  congrArg (g.tags p) (turn_zero ..)

def motif : g.setup.clock.Panel → Motif p :=
  Sum.elim (fun i => if J i then .moving (k i) else .fixed (g.tags p k (.inl i)))
    Fin.elim0

lemma motif_base (n) (i) :
    (motif p J k i).base n = tones p J k n i := by
  cases i with
  | inr i => exact Fin.elim0 i
  | inl i =>
    erw [tones,tags_inl,turn,motif,Sum.elim_inl]
    split
    · rfl
    · rw [add_zero]
      rfl

variable {J} {a : g.setup.QuakeShape}

private def engine {c dc : ℝ} (hc : 0 < c)
    (hs : ∀ i, (motif p J k i).Supports c) (hd : dc ≤ c * v (Cyc.base p 0))
    (ha : a.Concord {i | J i = false}) : Engine a (tones p J k) dc where
  motif := motif p J k
  assoc n i := by rw [← motif_base]; exact Motif.assoc ..
  frozen := _
  concord := ha
  freeze x y i hi := by
    erw [motif, Sum.elim_inl, ite_eq_right (by simpa using hi)]
    rfl
  c := c
  positive := hc
  supports := hs
  retains := hd

lemma engine_exists (ha : a.Concord {i | J i = false}) :
    Nonempty (Engine a (tones p J k) 0) := by
  obtain ⟨_,hc,hs⟩ := Motif.supports_family (motif p J k)
  refine ⟨engine _ _ hc hs (mul_pos hc ?_).le ha⟩
  exact (good_base p 0).vpos

lemma engine_available {L : ℤ} (hk : ∀ i, J i = true → L ≤ k i)
    (ha : a.Concord {i | J i = false}) :
    Nonempty (Engine a (tones p J k) (p.val ^ L * v (Cyc.base p 0))) := by
  refine ⟨engine _ _ ?_ ?_ le_rfl ha⟩
  · exact zpow_pos (by exact_mod_cast p.2.pos) _
  rintro (i|i)
  · erw [motif, Sum.elim_inl]
    split
    · exact zpow_le_zpow_right₀ (by exact_mod_cast p.2.one_lt.le) (hk i ‹_›)
    · trivial
  · exact Fin.elim0 i

end Artificial
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Config
