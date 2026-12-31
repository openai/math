module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Rally
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Paying for relative slots
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

namespace Screen

open Analysis.Langlands

variable {Y Z C : ALab finiteKit} {i : T.I}

theorem face (o : Bool) (f : Age B.C.base.G) :
    (T.view o i).face (T.pull i f) Z.lab = T.inkRate i Z * T.music.cost f := by
  rw [mul_comm]
  unfold Engine.face
  congr 1
  unfold Spectrum.cost
  congr 1
  exact (B.C.compatible S _).I f f

theorem moment_h (f : Age B.C.base.G) :
    Surface.moment (T.pull i f) false = Age.H f :=
  Age.H_pull (hq := B.C.tr_surjective _) ..

namespace Leased

variable (hl : T.Leased) (o : Bool) {v : Bool}

include hl

theorem yield (i) : (T.view o i).YieldLaw (T.stencil i) := by
  obtain ⟨_,_,h⟩ := hl
  exact (h.permit o i).toYieldLaw

variable (free : WordFree B.D.ℓ (T.k i) Z)
include free

theorem shaded {J : Type} [Fintype J] {f} (b : Rally T f)
    (p : J → T.Ribbon i (T.Y i) Z) (ν : J → C →+ Z)
    (onto : Function.Surjective (fun c j => ν j c))
    (cp : ∀ j, (p j).Code v T.top) (thin : ∀ j, Thin T v (f j)) :
    ∑ j, T.inkRate i Z * T.music.cost (f j) ≤
      (T.view o i).pay ⟨postal f (fun j => (p j).shade (ν j)),
        (T.view o i).remote.tens (A' := C.lab) (T.refs o i) 0⟩ := by
  have hy := hl.yield o i
  obtain ⟨_,_,h⟩ := hl
  have q := h.grant o i
  refine b.shade p ν hy onto v q.positive fun j => ?_
  rewrite [← face o]
  exact q.priceMask (p := (p j).pulse (f j)) (N := T.top) (i := v) ((p j).eligible _ ((b.patch j).slot i)
    (fun z => le_trans (thin j (T.blur i z)) h.thick) free (cp j))

variable (payload : WordFree B.D.ℓ (T.k i) Y)
include payload

private theorem masked (p : T.Ribbon i Y Z)
    (cp : p.Code true B.d) {f} (patch : Patch T f)
    {L} (hL : ∀ z, f.sig z ≤ L) :
    T.inkRate i Z * T.music.cost f - T.price * T.inkRate i Y * L^2 ≤
      (T.view o i).priceMask (T.stencil i) (p.pulse f) 0 := by
  obtain ⟨r,_,h⟩ := hl
  have pmt := h.permit o i
  obtain ⟨D,d,thd,fee⟩ := aperture patch.nonneg patch.short hL
  have rad := pmt.radius_pos B.d
  obtain ⟨q,hq⟩ := pmt.grants (h.positive i) (div_pos d rad) payload
  have slot := patch.slot i
  have take : Stencil.Thickness true (T.pull i f) (r B.d * (D / r B.d)) := by
    rw [mul_div_cancel₀ _ rad.ne']
    exact fun z => thd (T.blur i z)
  rw [← face o, sub_le_iff_le_add]
  refine ((hq.priceMask (p.eligible f slot take free cp)).trans
    (pmt.fee slot true hq.positive)).trans ?_
  refine add_le_add le_rfl ?_
  change Surface.moment (T.pull i f) false * _ ≤ _
  rw [moment_h]
  apply (mul_le_mul_of_nonneg_left (hq.bill true) (Age.H_nonneg patch.nonneg)).trans
  have hr : 0 ≤ T.inkRate i Y := rate_nonneg (T.E i).X Y.lab
  calc
    _ = (Age.H f * D) / r B.d * T.inkRate i Y := by
      change _ * (_ * T.inkRate i Y) = _
      ring
    _ ≤ (100*L^2) / r B.d * T.inkRate i Y := by gcongr
    _ = 100 / r B.d * T.inkRate i Y * L^2 := by ring
    _ ≤ _ := by gcongr; exact h.cheap

variable (zpos : (T.view o i).remote.Positive Y 0)
include zpos

theorem billed {J : Type} [Fintype J] {f} (b : Rally T f)
    (p : J → T.Ribbon i Y Z) (full : ∀ j, (p j).Full)
    (cp : ∀ j, (p j).Code true B.d) {L} (hL : ∀ j z, (f j).sig z ≤ L) :
    ∑ j, (T.inkRate i Z * T.music.cost (f j) - T.price * T.inkRate i Y * L^2) ≤
      (T.view o i).pay ⟨postal f p, 0⟩ := by
  refine b.naked p (hl.yield o i) full true zpos fun j => ?_
  have e : (T.view o i).remote.slice (A := Y.lab) true 0 = 0 := by
    funext v; cases v <;> rfl
  rewrite [e]
  exact hl.masked o free payload _ (cp j) (b.patch j) (hL j)

theorem rebate (p : T.Ribbon i Y Z) (full : p.Full)
    (cp : p.Code true B.d) {f : Age B.C.base.G}
    (hp : 0 ≤ f) (hf : T.music.Narrow f) {L} (hL : ∀ z, f.sig z ≤ L) :
    T.inkRate i Z * T.music.cost f - T.price * T.inkRate i Y * L^2 ≤
      (T.view o i).pay ⟨T.ink i f p.tone, 0⟩ := by
  obtain ⟨g,pg,le,hg⟩ := patch_sup hp hf hL
  have b : Rally T (fun _ : Unit => g) :=
    ⟨fun _ => pg, fun _ _ ne => (ne (Subsingleton.elim ..)).elim⟩
  have high := hl.billed o free payload zpos b (fun _ => p) (fun _ => full)
    (fun _ => cp) (fun _ => hg)
  simp only [postal,Fintype.sum_unique] at high
  have d := (hl.yield o i).diminish (p := p.pulse g) (pg.slot i)
    (fun _ => full _) (T.pull_pos i hp) (fun z => le (T.blur i z))
  change (T.view o i).pay ⟨(T.stencil i).ink _ (p.pulse g),0⟩ -
    (T.view o i).face (T.pull i g) Z.lab ≤
      (T.view o i).pay ⟨(T.stencil i).ink _ (p.pulse f),0⟩ - _ at d
  rewrite [p.ink,p.ink,face,face] at d
  linarith only [d,high]

end Leased
end Screen
end OAI.NumberTheory.Langlands.BlochKato.SR
