module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.PowerPair
public import OAI.NumberTheory.Langlands.BlochKato.TP.RadAux.DelaySize
public import OAI.NumberTheory.Langlands.BlochKato.TP.RadAux.StripSize
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Tidy

/-!
# Power protection for sound strips
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace RadAux

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {B : Budget R U} {E : Point} [Module E.R R]
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {S : Type} [AddCommGroup S] [Lattice S] [Module ℝ S]
variable [IsOrderedAddMonoid S] [PosSMulMono ℝ S]

variable {X : Shape B S} (h : X.Sound E)
variable {I : Band} (hi : I.Pos)

variable (a b : U) (s t : S)
variable {d : U} {e : S} (hd : 0 ≤ d) (he : 0 ≤ e)

def spend (hi : I.Pos) (hd : 0 ≤ d) (he : 0 ≤ e) : Delay R where
  entry n hn i := X.strip (I.stretch n hn) a (n • b + i • d) s (n • t - i • e)
  mono {_ _ _ _} hij :=
    strip_mono h _ (add_le_add le_rfl (nsmul_le_nsmul_left hd hij)) _
      (sub_le_sub le_rfl (nsmul_le_nsmul_left he hij))
  mul {m n hm hn i j _ _} hx hy := by
    rw [Band.stretch_add _ _ _ hm hn]
    simp only [add_smul]
    rw [add_add_add_comm, add_sub_add_comm]
    exact h.mul_mem_strip (.inl (hi.stretch ..)) (.inl (hi.stretch ..)) hx hy

theorem spend_first :
    (spend h a b s t hi hd he).entry 1 one_pos 0 = X.strip I a b s t := by
  simp [spend, Band.stretch_one]

include h in
theorem relax_covers (I : Band) (p : U) :
    ∃ d e, 0 ≤ d ∧ 0 ≤ e ∧ B.wire I p ≤ X.strip I a (b+d) s (t-e) := by
  obtain ⟨q,hq⟩ := (Shape.lip_neg (I.lip_affine a b)).exists_bound
  obtain ⟨v,hv⟩ := (I.lip_affine s t).exists_bound
  refine ⟨(p+q)⁺,v⁺,posPart_nonneg _,posPart_nonneg _,?_⟩
  rw [← h.zero]
  apply h.level_le_family
  · intro r hr
    rw [← add_assoc, add_comm, ← sub_le_iff_le_add, sub_eq_add_neg]
    exact (add_le_add le_rfl (hq r hr)).trans (le_posPart _)
  · intro r hr
    rw [posPart_zero, ← add_sub_assoc, sub_nonpos]
    exact (hv r hr).trans (le_posPart _)

include h in
theorem covers_strip (I : Band) :
    ∃ p, X.strip I a b s t ≤ B.wire I p := by
  obtain ⟨p,hp⟩ := (I.lip_affine a b).exists_bound
  use p
  rw [← h.zero]
  exact h.family_le_level hp (fun _ _ => posPart_nonneg _)

variable [B.toSpectrum.Resonates E] [B.FiniteLength E] [IsReduced R]

theorem spend_lag : (spend h a b s t hi hd he).lag = X.strip I a b s t := by
  rw [← spend_first h hi a b s t hd he]
  refine Delay.no_lag _ (B.smul_pow E) (fun _ _ _ => h.tidy_strip (hi.stretch ..) ..) ?_
  intro i
  rw [spend_first]
  refine le_strip_size h hi _ _ _ _ hd he ?_
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt ((i:ℝ)/ε)
  have pos : 0 < n := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hn)
  have m := ((div_lt_iff₀ hε).mp hn).le
  rw [← strip_size h hi _ _ _ _ n pos, smul_add, smul_sub]
  refine iInf₂_le_of_le n pos (E.size_mono (strip_mono h _ (add_le_add le_rfl ?_) _
    (sub_le_sub le_rfl ?_)))
  · simpa only [mul_smul, Nat.cast_smul_eq_nsmul] using smul_le_smul_of_nonneg_right m hd
  · simpa only [mul_smul, Nat.cast_smul_eq_nsmul] using smul_le_smul_of_nonneg_right m he

include h hi

theorem protect (n : ℕ) (hn : 0 < n) :
    B.PowerPair E I n hn (X.strip I a b s t)
      (X.strip (I.stretch n hn) a (n • b) s (n • t)) where
  left := (h.tidy_strip hi ..).compact
  right := (h.tidy_strip (hi.stretch ..) ..).compact
  le := by
    obtain ⟨p,hp⟩ := covers_strip h a b s t I
    obtain ⟨q,hq⟩ := covers_strip h a (n • b) s (n • t) (I.stretch n hn)
    have le : q⁺ ≤ p ⊔ q⁺ := le_sup_right
    refine ⟨p ⊔ q⁺,hp.trans (B.wire_mono le_rfl le_sup_left),
      hq.trans (B.wire_mono le_rfl ((le_posPart q).trans (le.trans ?_)))⟩
    simpa only [one_smul] using nsmul_le_nsmul_left
      ((posPart_nonneg q).trans le) (show 1 ≤ n from hn)
  pow_mem {p x} hx := by
    obtain ⟨d,e,hd,he,hp⟩ := relax_covers h a b s t I p
    constructor
    · intro f
      rw [← spend_lag h hi a b s t hd he]
      refine Delay.bounded_of_pow _ (hk := hn) (i := 1) ?_ ?_
      · simpa [spend, Band.stretch_one] using hp hx
      · simpa [spend] using f
    · rw [← spend_first h hi a b s t hd he]
      intro f
      simpa [spend] using Delay.pow_mem _ f n hn

end RadAux
end OAI.NumberTheory.Langlands.BlochKato.TP
