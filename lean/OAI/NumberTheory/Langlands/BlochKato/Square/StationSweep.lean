module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Station.StationScene
public import OAI.NumberTheory.Langlands.BlochKato.Section.SquareSweep
public import OAI.NumberTheory.Langlands.BlochKato.Square.Generate

/-!
# Sweeping installed from a count on crowns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section

open ArithmeticIntersections.Packet

variable {C : Canopy} {D : DivSys} {O : Orchard C D}

def diagonalLen {B : Bouquet} (p : ℝ) (x : B.Crown) := rk (x (fun _ => p))

def Orchard.spread (O : Orchard C D) (i) (x) (u) :=
  O.A.gen (below i u) x

variable [MulAction Sym C.Crown]

/-- Raw pair-sweep count. -/
def Orchard.Count (O : Orchard C D) : Prop :=
  ∀ i, ∀ {x y z : C.Crown}, O.R.Natural x → O.R.Natural y → O.R.Natural z →
  x ⊓ y ≤ z → Apart x y →
  ∀ {p q : ℝ}, 0 < p → 0 < q → ∀ (n : ℕ) (t : ℝ) (u : ℕ → ℝ), Monotone u →
    ∑ k ∈ Finset.range n,
      (diagonalLen p (O.spread i x (u (k+1))) - diagonalLen p (O.spread i x (u k))) *
        diagonalLen q (O.spread i y (t - u (k+1))) ≤
    diagonalLen (p+q) (O.spread i z t) * q ^ 2

namespace Station

variable {G : Grove O} {F : Fam D} [Scene F] (S : Station G F)

theorem swept (h : S.Nominal) (k : O.Count) : F.Swept := by
  let gen i x u := S.make (O.spread i (S.view x) u) (G.gen (room_below i u) (S.mem _))
  have hview i x u : S.view (gen i x u) = O.spread i (S.view x) u :=
    S.view_make ..
  have hb i x u : gen i x u ≤ F.scalar 0 := S.make_le ..
  have hlen p i x u :
      sweepLen F.ell p (gen i x u) = diagonalLen p (O.spread i (S.view x) u) := by
    rw [sweepLen, S.length _ (hb ..), hview, ENNReal.toReal_ofReal (rk_nonneg _)]
    rfl
  refine ⟨⟨gen, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i x _ u
    rw [← S.le_iff (hb ..), hview]
    exact O.A.gen_le _ (S.nat _)
  · intro i x _ u w a ha hw
    obtain ⟨p,q,hp,hq,wp,wq,split⟩ := O.rich i ha
    refine ⟨_,_,hp,hq,wp,wq,?_⟩
    have ht := hb i x u
    have hpt := (F.cut_le hp _).trans ht
    have hqt := (F.cut_le hq _).trans ht
    rw [S.ell_zero _ ht (sup_le hpt hqt), S.view_sup hpt hqt,
      S.view_cut hp ht, S.view_cut hq ht, hview]
    apply O.A.gen_span _ ha split
    · intro v hv
      exact lt_trans (add_lt_add_left (show v i < u from hv) _) hw
    · exact O.A.natural_gen O.rich (room_below i u) (S.nat _)
  · intro i x hx u w hw
    rw [S.ell_zero _ hx (hb ..), hview]
    exact O.A.gen_full (show w ∈ below i u from hw) _
  · intro i x _
    apply S.eq_of_view (hb ..) bot_le
    rw [hview, S.view_bot]
    apply O.A.gen_zero i
    exact fun w hw => (show w i < 0 from hw).le
  · intro i x y z hx _ _ hl ha p q hp hq n t u hu
    simp only [hlen]
    refine k i (S.nat _) (S.nat _) (S.nat _) ?_ (S.apart h ha) hp hq n t u hu
    rw [← S.view_inf, S.le_iff (inf_le_left.trans hx)]
    exact hl

end Station

end OAI.NumberTheory.Langlands.BlochKato.Square
