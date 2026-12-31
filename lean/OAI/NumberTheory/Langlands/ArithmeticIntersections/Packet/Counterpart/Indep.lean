module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Counterpart.Treaty
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Counterpart.SpanBasic

/-!
# Passive ordinary words
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Counterpart
open Filter
open scoped Ac Topology

variable {K : WordKit} {X Y H : Word} {a : Mat} {M : Mill}

private theorem rect_repeats {S : RankPP Mat} (x : S.pred a) (y : S.pred Mat.one) :
    S.len (x ⊓ rep a y) = S.len (S.rect x y) := by
  have e : S.rows a y = S.cols Mat.one (rep a y) := by
    have r (i : Idx a) : Mat.row (b := Mat.one) i =
        Mat.col (b := Mat.one) () ≫ₐ Mat.pr i := by
      erw [Mat.col_pr]; rfl
    suffices ∀ p, p ≤ S.rows a y ↔ p ≤ S.cols Mat.one (rep a y) by
      exact le_antisymm ((this _).mp le_rfl) ((this _).mpr le_rfl)
    intro p
    rw [S.le_rows, S.le_cols]
    simp only [r, S.map_seq, le_rep]
    exact ⟨fun h => by rintro ⟨⟩; exact h, fun h => h ()⟩
  rw [RawPP.rect, e, ← S.cols_inf, S.len.cols]
  have c : Fintype.card (Idx Mat.one) = 1 := Fintype.card_unit
  rw [c, one_smul]

theorem indep (f : X.Ar H) (g : Y.Ar H) (s : ∀ i j, f i ≠ g j)
    (x : (K.sys X).pred a) (y : (K.sys Y).pred Mat.one) :
    (K.sys H).len (K.cyl f x ⊓ rep a (K.cyl g y)) = (K.sys X).len x * (K.sys Y).len y := by
  let e : (X.pair Y).Ar H := {
    toFun := Sum.elim f g
    injective := by
      rintro (i|i) (j|j) w
      · exact congrArg _ (f.injective w)
      · exact (s i j w).elim
      · exact (s j i w.symm).elim
      · exact congrArg _ (g.injective w)
    lab := by
      rintro (i|i)
      · exact f.lab i
      · exact g.lab i
  }
  rw [show f = (X.inl Y).seq e from rfl, show g = (X.inr Y).seq e from rfl,
    K.cyl_seq, K.cyl_seq, ← hom_rep, ← (K.cyl e).app_inf, K.len_cyl,
    rect_repeats, K.len_rect]

theorem cyl_dist (f : X.Ar H) (x y : (K.sys X).pred a) :
    dist (K.cyl f x) (K.cyl f y) = dist x y := by
  rw [pdist, pdist, ← (K.cyl f).app_inf, ← (K.cyl f).app_sup,
    K.len_cyl, K.len_cyl]

theorem Mill.Close.cyl (f : X.Ar H) {x y : M.α → (K.sys X).pred a} (h : M.Close x y) :
    M.Close (fun i => K.cyl f (x i)) (fun i => K.cyl f (y i)) :=
  h.of_bound (.of_forall fun _ => (cyl_dist ..).le)

theorem dist_passive (f : X.Ar H) (g : Y.Ar H) (s : ∀ i j, f i ≠ g j)
    (z : (K.sys X).pred a) (x y : (K.sys Y).pred Mat.one) :
    rep a (K.cyl g x) ⊓ (K.cyl f z ⊔ rep a (K.cyl g y)) =
      (rep a (K.cyl g x) ⊓ K.cyl f z) ⊔ rep a (K.cyl g x ⊓ K.cyl g y) := by
  rw [rep_inf]
  apply distributes
  rw [← rep_sup, ← rep_inf, ← (K.cyl g).app_sup, ← (K.cyl g).app_inf,
    indep f g s, indep f g s, indep f g s, indep f g s, ← mul_add, ← mul_add,
    (K.sys Y).len.sup_add_inf]

namespace Arm

variable (u : Arm K M X Y H)

def Rate : Prop := ∀ᶠ i in M.l, 1 - (K.sys Y).len (u.aux i) = u.rate * M.m i

theorem fit {D} (r : u.Rate)
    (dense : M.Close (fun i => D i ⊔ u.raw.hem i) (fun _ => ⊤)) :
    u.raw.Fit D where
  dense := dense
  pass := by
    filter_upwards [r] with i e
    intro a x
    change (K.sys H).len (K.cyl u.f x ⊔ rep a (K.cyl u.g (u.aux i))) -
      (K.sys H).len (rep a (K.cyl u.g (u.aux i))) = u.rate * M.m i * (K.sys X).len x
    have s := (K.sys H).len.sup_add_inf (K.cyl u.f x) (rep a (K.cyl u.g (u.aux i)))
    rw [indep _ _ u.sep, K.len_cyl] at s
    rw [← e]
    linarith

end Arm

namespace Arm

/-- Pulling an external predicate to D. -/
theorem external (u : Arm K M X Y H)
    {Z W : Word} (j : W.Ar H) (k : Z.Ar X)
    (s : ∀ i p, k.seq u.f i ≠ j p) (z : (K.sys Z).pred a)
    (c : (K.sys W).pred Mat.one) {D : M.α → (K.sys H).pred Mat.one}
    (i : M.α) {d : (K.sys W).pred Mat.one}
    (hc : u.raw.hem i = K.cyl j c) (hd : D i = K.cyl j d) :
    u.raw.grab D (K.cyl k z ⊔ rep a u.base) i =
      (rep a (D i) ⊓ K.cyl (k.seq u.f) z) ⊔ rep a (D i ⊓ u.raw.hem i) := by
  rw [Sleeve.grab, show u.raw.amp (K.cyl k z ⊔ rep a u.base) i =
    K.cyl (k.seq u.f) z ⊔ rep a (u.raw.hem i) by
      simp [Sleeve.amp, Sleeve.hem, raw, K.cyl_seq, sup_assoc]]
  rw [hc, hd, dist_passive _ _ s]

end Arm

end Counterpart
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
