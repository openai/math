module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Recital
import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Worn

/-!
Contact-slot Wind identities from a recital.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

namespace Kin

open Studio Pixel Studio.Fabric Filter CX Scale

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {Λ : Type} [Ring Λ] {F : Fabric Λ (HD I K)}

open Fabric.Op

variable {S : Finset (Place ℚ)} {q : Bells I} {l : LieQuotient K}
  {p : ℕ} [Fact p.Prime] {D L : Type} [Fintype D]
  {R : Rotor K p (D × L)} {w : Wind L}
  {coef : Aqp I → F.Op F ∅ 0} {M : Roll F (D × L)}
  {A : Set (HD I K)} {x y : ℕ}

private lemma pin {E r} (H : Hall F) (tick : Tick S q) (e : Envoy S x y E r)
    (h : F.Covers {seam x y E} A) {a} (k : F.Covers {mark x (ink K q a)} A) :
    ∃ b, F.Covers (pinPair K q x y a b) A := by
  obtain ⟨b,w⟩ := H.cross tick.qp e.ne e.nonneg e.short a
  exact ⟨b,w.trans (Roll.cover_pair h k)⟩

namespace Recital

variable (H : Hall F) (recital : Recital S l coef R M)
    (tick : Tick S q)
    (xat : ∀ᶠ n in uf.f, ∀ i, w.XAt R (q n i) (Wind.Hit l (q n i)))
include H recital tick xat

theorem trace [DecidableEq D] [Fintype L] [DecidableEq L] (sound : R.Sound)
    {E G r s} (e : Envoy S x y E r) (g : Envoy S x y G s)
    {j} (gap : Follows E G q j)
    (h : F.Covers {seam x y E} A) (k : F.Covers {seam x y G} A)
    {a} (pinned : F.Covers {mark x (ink K q a)} A)
    (u v : L) (tr : Aqp I) (ht : ∀ n i, tr.1 n i = (w.trace (q n i) (j n i) u v : ℝ)) :
    ∑ d : D, mcomp (M.moveAt y x (turn G) s (Roll.cover_flip k))
      (M.moveAt x y E r h) (d,u) (d,v) =
    ((coef tr).cut (Set.empty_subset _)).pay (add_nonneg e.fee_nonneg g.fee_nonneg) := by
  obtain ⟨b,pin⟩ := pin H tick e h pinned
  obtain ⟨c,cg,d,ce,gap⟩ := gap
  obtain ⟨t,true',cash,f⟩ := recital tick (beat_pair gap) e.ne a b pin
  have pe := f true e ce h
  have pg := f false g cg k
  have z := true'.trace (u := false) (v := true) sound xat gap u v tr ht
  rw [pg.pulse, pe.pulse, one_mul, one_mul, cash] at z
  rw [← z]
  simp only [pay_sum, mcomp_apply, ← pe.play, ← pg.echo, fee_mul]

theorem recurs
    {E : Fin (w.n+1) → HS I K} {r} (e : ∀ j, Envoy S x y (E j) r)
    {d} (notch : ∀ j, Notch (E j) d q (fun _ _ => j.val))
    (h : ∀ j, F.Covers {seam x y (E j)} A)
    {a} (pinned : F.Covers {mark x (ink K q a)} A)
    (u v : D × L) (z : Aqp I) (zc : Fin w.n → Aqp I)
    (hz : ∀ n i, z.1 n i = ((q n i).val : ℝ) ^ w.k)
    (hc : ∀ j n i, (zc j).1 n i = (w.coef (q n i) j : ℝ)) :
    (M.moveAt x y (E 0) r (h 0) u v).comp ((coef z).cut (Set.empty_subset _)) =
      ∑ j : Fin w.n, (M.moveAt x y (E j.succ) r (h j.succ) u v).comp
        ((coef (zc j)).cut (Set.empty_subset _)) := by
  obtain ⟨b,pin⟩ := pin H tick (e 0) (h 0) pinned
  choose c cue gap using notch
  obtain ⟨t,true',cash,f⟩ := recital tick (beat_grid gap) (e 0).ne a b pin
  have nn : 0 ≤ 0 + r := add_nonneg le_rfl (e 0).fee_nonneg
  have pay j z :
      (M.moveAt x y (E j) r (h j) u v).comp ((coef z).cut (Set.empty_subset _)) =
        (t.play j u v * t.cash z).pay nn := by
    rw [← (f j (e j) (cue j) (h j)).play, ← cash]
    exact fee_mul _ _ (e j).fee_nonneg le_rfl
  rw [pay, true'.recurs xat gap u v z zc hz hc, pay_sum]
  simp only [pay]

end Recital

end Kin
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
