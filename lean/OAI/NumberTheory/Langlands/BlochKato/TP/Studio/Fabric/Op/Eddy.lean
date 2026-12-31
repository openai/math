module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Matches

/-!
# Comparing roundtrips

A return along a different edge may only be composable on a restrictive
slot. We cannot assume *all* unary fees float there.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Studio.Fabric.Op

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {P Q T J : Fabric R D} {a b c r s u v : D} {L : Set D}

theorem nsmul_comp (n : ℕ) (g : Q.Op T L s) (f : P.Op Q L r) :
    (n • g).comp f = n • g.comp f :=
  map_nsmul (compAdd.flip f) _ _

theorem comp_nsmul (g : Q.Op T L s) (n : ℕ) (f : P.Op Q L r) :
    g.comp (n • f) = n • g.comp f :=
  map_nsmul (compAdd g) _ _

namespace Matches

theorem nsmul {f : P.Op Q L r} {g : P.Op Q L s} (h : f.Matches g) (n : ℕ) :
    (n • f).Matches (n • g) := by
  simpa only [natCast_zsmul] using h.zsmul n

theorem adjust_iff (f : P.Op Q L r) (h : r = s) (g : P.Op Q L u) :
    (f.pay h.le).Matches g ↔ f.Matches g := by
  subst s; simp

theorem of_putR {g : Q.Op T L s} {f : P.Op Q L 0} {k : P.Op T L r}
    (h : (g.putR f).Matches k) : (g.comp f).Matches k :=
  (adjust_iff _ (zero_add _) _).mp h

theorem reassoc {h : T.Op J L u} {g : Q.Op T L s} {f : P.Op Q L r} {k : P.Op J L v}
    (m : ((h.comp g).comp f).Matches k) : (h.comp (g.comp f)).Matches k := by
  rw [comp_assoc] at m
  exact (adjust_iff _ (add_assoc ..) _).mp m

/-- Lift an ordinary n-fold return through peek maps. We need control of
the second fee from below; the first fee is arbitrary. -/
theorem roundtrip
    {f : P.Op Q L r} {g : Q.Op T L s} {x : P.Op J L a} {y : Q.Op J L b} {z : T.Op J L c}
    {F : J.Op J L u} {G : J.Op J L v} {w : P.Op T L 0} {n : ℕ}
    (hf : (y.comp f).Matches (F.comp x)) (hg : (z.comp g).Matches (G.comp y))
    (hw : (z.comp w).Matches x) (e : (G.comp F).Matches (n • Op.id _ _))
    (mono : ∀ d, Function.Injective (z.map (le_refl (d+c))).f)
    (xa : J.Floating L a) (yb : J.Floating L b) (cz : 0 ≤ c)
    (fu : J.Floating L u) (gv : J.Floating L v) (gs : J.Floating L (-s)) :
    (g.comp f).Matches (n • w) := by
  have L₁ : (z.comp (g.comp f)).Matches (G.comp (F.comp x)) := by
    refine (hg.compRight f).reassoc.symm.reassoc.symm.trans (hf.compLeft G) ?_
    apply ((yb.add gv).add gs).mono
    rw [add_assoc r, add_assoc r, add_sub_add_left_eq_sub,← sub_eq_add_neg]
    exact sub_le_sub_left (le_add_of_nonneg_right cz) _

  have L₂ : (G.comp (F.comp x)).Matches (n • x) := by
    refine (e.compRight x).reassoc.trans' ?_ ?_
    · rw [nsmul_comp]
      exact (id_comp_match x).nsmul n
    · rw [add_zero, sub_self]
      exact .zero
  apply cancelLeft z mono
  rw [comp_nsmul]
  refine L₁.trans' (L₂.trans' (hw.nsmul n).symm ?_) ?_
  · exact xa.mono (sub_le_self _ (by simpa))
  · exact ((xa.add fu).add gv).mono (sub_le_self _ (by simpa))

end Matches
end Studio.Fabric.Op
end OAI.NumberTheory.Langlands.BlochKato.TP
