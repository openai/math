module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Oar
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Feedback
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Braces
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pitchfork

/-!
# Making the row and feedback wands
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio
open Scale Filter DC
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

namespace Raw.Clear

variable {E : ℕ → Point} {w : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E uf.ultra w κ}
variable {U : Raw P b T} {p : HR → Grid.Gauge U.system}
variable {I : Batch}

variable (hb : (U.dust I p).OK)
include hb

theorem build_wand {m : (U.F I).A.End}
    (whole : U.fold I U.full ≤ (U.fold I U.full).comap m)
    (low : ∀ r, 1 ≤ r → U.fold I (p r) ≤ (U.fold I (p r)).comap m)
    (comm : ∀ z y, m.f ((U.spindle I z).f y) = (U.spindle I z).f (m.f y)) :
    (U.dust I p).Wand m where
  toOK := hb
  whole := whole
  low r := by
    have e : (U.dust I p).b (max r 1) = (U.dust I p).b r :=
      Sub.ext (hb.ruler.clip r)
    rw [← e]
    exact low _ (le_max_right ..)
  comm z _ _ := comm z _

variable [Grid.Theory] (c : U.Clear I) (hv : ∀ r, (p r).RectRule)
include c hv

omit hv in
theorem build_shadow {V : Raw P b T} {v : U.Nib V} {q : ℕ}
    (hq : 1 < q) (h : U.Pierces V v (level q))
    (surj : ∀ d, ((U.F I).w d).map (U.spigot V I v) = (V.F I).w d) :
    (U.dust I p).Shadow q (V.F I) (U.spigot V I v) where
  toOK := hb
  hp := hq
  reduction := h.goes I
  epi t y := by
    have hy : y.val ∈ (((U.F I).w t).map (U.spigot V I v)).space := by
      rw [surj]; exact y.2
    obtain ⟨x, hx, hy⟩ := hy
    exact ⟨⟨x, hx⟩, Subtype.ext hy⟩
  ker {x} hx := by
    have k : (U.dust I p).parent ⊓ DC.Sub.comap ⊥ (U.spigot V I v) =
        (U.dust I p).zone q := by
      refine c.fold_kernel (U.jib V I v) (Level q) (fun d hd => ?_)
      exact (h.ker hd.1).trans (congrArg (fun g => (U.w d).map g)
        (U.flock_number I (fun n => level q n)))
    rw [← k]
    exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩

theorem build_row (he : Grid.Heave p) : (U.dust I p).Row (U.diag I) where
  toOK := hb
  whole z := c.fold_diag_full z
  acts := U.diag_goes I
  uniform := U.diag_uniform I
  small hr hs _ hz _ h := c.fold_diag hv he _ hr hs hz h
  ae := U.diag_ae I

theorem build_stroke {x} {t : Toll K x} {m : U.Pen} (s : U.Stroke t m)
    (o : ∀ r, 1 ≤ r → U.Oars t m (p r)) :
    (U.dust I p).Wand (U.strokeRaw I m) := by
  refine build_wand hb (c.fold_stroke s U.full_rectRule (oars_full ..))
    (fun r hr => c.fold_stroke s (hv r) (o r hr)) (fun z y => ?_)
  rw [← U.diag_uniform]
  exact (congrArg (fun r => r.f y)
    (U.diag_flock U I _ (fun n _ => m n))).symm

theorem build_stir (u : U.OK) (he : Grid.Heave p) :
    (U.dust I p).Stir (U.spin I u) where
  toOK := hb
  wand f := by
    refine build_wand hb ?_ ?_ (spin_spindle I u f)
    · rw [spin_mix]
      exact c.fold_mix f _ (T.rep_mix I U.M f) U.full_rectRule (fun k _ => U.full_sums k)
    · intro r hr
      rw [spin_mix]
      exact c.fold_mix f _ (T.rep_mix I U.M f) (hv r) (fun k hk => he.sums hr k hk)

end Raw.Clear

namespace Aura
variable {A : Aura K}

theorem Braces.returns_of [Grid.Theory] (b : A.Braces)
    (c : ∀ I : Batch, A.ink.Clear I) (hv : ∀ r, (A.veil r).RectRule)
    {p : ℕ} [Fact p.Prime] {x : ℕ} {u : A.Feedback p x} (h : u.OK) :
    u.Returns where
  toOK := h
  ink_ok := b.ink_ok
  shade_ok := b.shade_ok p
  wand I := Raw.Clear.build_stroke (b.stir I).toOK (c I) hv h.dark
    (fun r hr => ⟨h.rows r hr⟩)

/-- Producer for Alloy (once Veil has been checked). -/
theorem alloy_of [Grid.Theory]
    (u : A.ink.OK) (c : ∀ I : Batch, A.ink.Clear I)
    (hb : ∀ I, (A.salt I).OK) (hv : ∀ r, (A.veil r).RectRule)
    (he : Grid.Heave A.veil) : A.Alloy where
  ink_ok := u
  heave := he
  stir I := Raw.Clear.build_stir (hb I) (c I) hv u he
  row I := Raw.Clear.build_row (hb I) (c I) hv he
  diag I := Raw.spin_diag I u

end Aura
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
end
