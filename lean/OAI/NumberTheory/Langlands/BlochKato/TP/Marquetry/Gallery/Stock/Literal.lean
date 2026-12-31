module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.PanelBook
public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Gap

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry

section Literal
/-! Wood and strict testimony. -/

open FIN CMP Studio
open scoped NNReal

open Layer Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

open Bench

namespace Gallery.Stock

variable {Y : Yard A p I} {T : Tablet K A.E.R} {g : Gallery Y T}
  (h : g.Stock)
  {w : VPlace} (hne : w ≠ arch) (D t : ℝ≥0) (n : ℕ)

def roll :
    Book (Y.q D) w t n ≃ Sheets (g.veneer n) (Y.r D) w t :=
  Equiv.piCongrRight fun x =>
    (h.press n x wood ((Y.r D).wide w t)).toEquiv

theorem value (u) (x : ↥Y.J) :
    (h.roll D t n u x).val = g.entry D w t n x (u x) := rfl

include h in
theorem written {d} (k : (Y.r D).wide w t ≤ d)
    (x : ↥Y.J) (a) :
    g.entry D w t n x a ∈ etch (g.veneer n) x wood d ↔
      ∃ b, (((Y.q D).vx x).up k).Γ.f n b = a := by
  rw [← g.pen_range n x]
  constructor
  · rintro ⟨b,p⟩
    exact ⟨b,h.pen_inj n x wood _ ((g.pen_up n x wood k b).trans p)⟩
  · rintro ⟨b,rfl⟩
    exact ⟨b,(g.pen_up n x wood k b).symm⟩

theorem dawn (u) :
    (∀ x : ↥Y.J, (h.roll D t n u x).val ∈ etch (g.veneer n) x wood ((Y.r D).sunStake w t)) ↔
      ∃ v, widen (Y.q D) w t n v = u := by
  have k := h.written D t n ((Y.r D).wide_le_sunStake (w := w))
  constructor
  · intro d
    choose v hv using fun x => (k x _).mp (d x)
    exact ⟨v,funext hv⟩
  · rintro ⟨v,rfl⟩ x
    exact (k x _).mpr ⟨v x,rfl⟩

variable {D t n} {t' : ℝ≥0} {le : t ≤ t'} {ok} (r : Ribbon (Y.q D) w t t' le n ok)
  {s} (f : g.StampLaw D w t t' le n s)

include hne in
theorem mark (u) :
    (h.tags hne n).mark D t (h.roll D t n u) =
      (Y.q D).address n ((Y.q D).pole t) (r.film u) := by
  funext x
  rw [r.tag]
  have a := h.tag_press hne n D t wood x (r.cart x) (u x)
  exact a

include f

theorem tests (u) :
    Tests (g.veneer n) (T.j n) (Y.r D) w t t' s (h.roll D t n u) ↔
      (Y.q D).Suffix n ((Y.q D).reach le) (r.film u) :=
  (forall_congr' (fun e => (f e (u e.x) (u e.y)).1.symm)).trans (r.passes u)

theorem zeroes (u) :
    Zeroes (g.veneer n) (T.j n) (Y.r D) w t t' s (h.roll D t n u) ↔
      ∀ e, (Y.q D).gap n ((Y.q D).reach le) e (r.film u) = 0 :=
  (forall_congr' (fun e => (f e (u e.x) (u e.y)).2.symm)).trans (r.even u)

include r

theorem literal :
    (h.tags hne n).Literal (T.j n) D t t' ((Y.q D).band w t t' le n) s where
  day x := by
    rw [← g.pen_range n x]
    refine bot_unique ?_
    rintro _ ⟨z,rfl⟩
    have e : z = 0 := (r.cool.held.vx x).Γzero (r.cool.day.vx x) n z
    rw [e,map_zero]
    exact Submodule.zero_mem _
  stable u v he := by
    obtain ⟨u,rfl⟩ := (h.roll D t n).surjective u
    obtain ⟨v,rfl⟩ := (h.roll D t n).surjective v
    have z : r.film u = r.film v := by
      apply r.stable
      intro x
      refine (h.written D t n ((Y.r D).wide_le_stake) x (u x - v x)).mp ?_
      have z := map_sub (g.entry D w t n x) (u x) (v x)
      exact (congrArg (· ∈ etch (g.veneer n) x wood _) z).mpr (he x)
    rw [h.tests r f, h.tests r f, h.zeroes r f, h.zeroes r f,z]
    exact ⟨Iff.rfl,Iff.rfl⟩
  all v := by
    refine (r.manifest.witness v).trans ?_
    constructor
    · rintro ⟨z,a,b⟩
      obtain ⟨u,rfl⟩ := r.full z
      exact ⟨_,(h.mark hne r u).trans a,(h.tests r f u).mpr b⟩
    · rintro ⟨u,a,b⟩
      obtain ⟨u,rfl⟩ := (h.roll D t n).surjective u
      rw [h.mark hne r] at a
      exact ⟨_,a,(h.tests r f u).mp b⟩
  split v := by
    refine (r.manifest.split v).trans ?_
    constructor
    · rintro ⟨z,hz,e⟩
      obtain ⟨u,rfl⟩ := r.onto z
      refine ⟨h.roll D t n (widen (Y.q D) w t n u), ?_,
        (h.dawn D t n _).mpr ⟨u,rfl⟩, ?_⟩
      · rw [h.mark hne r, r.film_widen, r.manifest.longer,hz]
      · rw [h.zeroes r f, r.film_widen]; exact e
    · rintro ⟨u,hu,d,e⟩
      obtain ⟨u,rfl⟩ := (h.roll D t n).surjective u
      obtain ⟨u,rfl⟩ := (h.dawn D t n _).mp d
      rw [h.zeroes r f, r.film_widen] at e
      rw [h.mark hne r, r.film_widen, r.manifest.longer] at hu
      exact ⟨_,hu,e⟩

end Gallery.Stock

end Literal

end OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry
