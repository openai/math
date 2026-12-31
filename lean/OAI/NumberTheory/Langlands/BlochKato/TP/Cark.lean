module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Braid.Motif.Crescendo
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Scion

/-! # Lift a finite comparison to an archimedean comparison -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP


open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {R : Rates K}
variable {D : Cadre K} {dye : D.Pigment} (B : Braid D dye) (T : TanShift D.E)

section
variable {z n A : ℕ} [NeZero n] (s : D.Scion z n A dye B.sm)
variable {d : ℕ →₀ Pole K}

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private def part (d) (i : Bool) (m) [NeZero m] :
    (D.piano d).V m →ₗ[D.E.R] (D.tower d).V m :=
  s.beta d m ∘ₗ (cond i (LinearMap.inr ..) (LinearMap.inl ..))

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma compat (hd : d z = 0) (i) : BellTower.Compat _ _ (part B s d i) where
  sq h x := by
    cases i <;> simp [part, s.red hd h]


private def motif (he : D.Equipped R) (hn : 2 ≤ n) (hen : 2 ∣ n) : B.Motif z n A where
  base := hn
  even := hen
  note d i := BellTower.map _ _ (part B s d i)
  residue {d} hd k := by
    refine ⟨.ofBijective _ (s.basis_powers he.vertical hd k), fun x y => ?_⟩
    rw [map_add, (compat B s hd false).proj_map, (compat B s hd true).proj_map]
    simp [part, ← map_add]
  sound {d} hd i H hH := by
    refine (B.alto_ok d).bound (B.bass_ok d) (compat B s hd i)
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) (by exact_mod_cast NeZero.one_le))) ?_
    intro m _ r hr x hx
    have h0 := (B.alto_ok d).proj m hr ((B.alto d).zero_mem hr)
    rw [map_zero] at h0
    cases i
    · exact s.force hd m hH hr _ _ hx h0
    · exact s.force hd m hH hr _ _ h0 hx
  boost {d v} hd hv l i x := by
    refine (D.tower v).ext (fun m _ => Subtype.ext ?_)
    rw [he.boost_val .elliptic l,
      (compat B s hd i).proj_map,(compat B s hv i).proj_map]
    refine s.wider hd hv l m _ _ ?_ ?_
    · cases i
      · exact (he.boost_val .simple l m x).symm
      · rfl
    · cases i
      · rfl
      · exact (he.boost_val .simple l m x).symm

end


/-- Finite comparisons on reserved axes yield the portfolio of
archimedean comparisons. -/
theorem Braid.crossed (he : D.Equipped R) (ok : dye.OK) (sg : D.ScalarGood B.sm)
    (sc : D.Scions dye B.sm) : B.Crossed T := by
  obtain ⟨A,-,h⟩ := sc
  intro n hn hen
  have : NeZero n := ⟨by omega⟩
  refine ⟨_, B.two_le.trans ((B.C_pre n A).trans (B.pre_vol n A)), ?_⟩
  intro z hz
  obtain ⟨s⟩ := h z hz n hn
  exact (motif B s he hn hen).liftFugue T he ok sg

end OAI.NumberTheory.Langlands.BlochKato.TP
