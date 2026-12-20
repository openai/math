module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Scene
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.SheetDefs
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Stable
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Joint
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Proj
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Stack
import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos

/-!
# Aligning labels on a centered scene

An aligned label splits every flat; its own event cuts are all flat.
Aligned labels combine freely (countable joint laws).
-/

namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum

open Energy Sheet OAI.NumberTheory.HeckeWeil.AR C11EC

variable {C : Sheet} [C.Ab] [C.Length] [C.Complete] [C.Linear KB]
variable {S : Shell C} {β : Beta} {I : Type} [Fintype I] [DecidableEq I]
variable {D : Scene S β I}

namespace Scene

variable {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]

public structure Aligned (D : Scene S β I) (L : Label D.W.End α) : Prop where
  flat (E) : D.Flat (L.cut E)
  stable {x} : D.Flat x → L.Stable x

variable {L : Label D.W.End α} {M : Label D.W.End γ}

public theorem Aligned.map (h : D.Aligned L) (f : α → γ) : D.Aligned (L.map f) where
  flat E := by
    obtain ⟨s,eq⟩ := L.event_map_mem f E
    rw [Label.cut, Label.proj, ← eq]
    exact h.flat s
  stable hx := (h.stable hx).map _

public theorem Aligned.commutes (h : D.Aligned L) (k : D.Aligned M) : L.Commutes M :=
  Label.commutes_iff_stable.mpr (fun _ => h.stable (k.flat _))

private theorem projector (E) : (L.proj E).Proj (S.η D.base) :=
  D.eta.symm ▸ L.isProj E

variable {X : β.Form (I × Fin 2)}

private theorem testTotal (hc : D.Centered) (q X) : (D.test q X).d D.base = 0 := by
  rw [Chart.d, D.eta, hc.full.test]

public theorem Aligned.integral (h : D.Aligned L) (hc : D.Centered) (q) (hX : 0 ≤ X) (E) :
    (D.test q X).Integral D.base D.base (L.proj E) := by
  by_cases m : MeasurableSet E
  · have ker : D.Flat (L.proj E).ker := (L.ker_proj m).symm ▸ h.flat _
    have im : D.Flat (L.proj E).im := h.flat _
    exact (D.law q hX).integral_proj_of_eq (projector E) im.reg ker.reg
      (by rw [ker.test, im.test, testTotal hc, add_zero])
  · rw [L.proj_nonmeas m, ← D.eta]
    exact (D.law q hX).integral_zero D.ok D.ok

/-- Integrality of a projector forces zero degree of its cut at that test. -/
public theorem Centered.event_zero (hc : D.Centered) (q) (hX : 0 ≤ X) {E}
    (h : (D.test q X).Integral D.base D.base (L.proj E)) :
    (D.test q X).deg D.base (L.cut E) = 0 := by
  have law := D.law q hX
  have z := (h.tight_proj law (projector E)).deg_ker_im.trans (testTotal hc q X)
  exact le_antisymm (hc.test_nonpos q hX (h.im law)) (z.ge.trans
    (add_le_of_nonpos_left (hc.test_nonpos q hX (h.ker law))))

private theorem Aligned.inter (h : D.Aligned L) (k) :
    L.Intertwines L (D.op.act k).arr :=
  Label.of_map_cut_le (D.op.act k).on (fun s _ => (h.flat s).stable k)

public theorem Aligned.centralizes (h : D.Aligned L) (E) :
    D.op.Centralizes (L.event E) :=
  fun k => Ob.Hom.ext ((h.inter k).comm E).symm

private def fits (D : Scene S β I) (z : D.W.End) : Prop :=
  (D.test 1 1).Integral D.base D.base z.arr

private theorem Aligned.fits (h : D.Aligned L) (hc : D.Centered) (E) :
    fits D (L.event E) :=
  h.integral hc 1 Form.pd_one.nonneg _

private theorem flat_of_fits (hc : D.Centered) {E}
    (h : fits D (L.event E)) (k : ∀ a, L.Intertwines L (D.op.act a).arr) :
    D.Flat (L.cut E) :=
  hc.flat 1 Form.pd_one
    ⟨Chart.Rational.im h.toRational (D.law 1 Form.pd_one.nonneg),
      fun a => (k a).map_cut_le E⟩
    (hc.event_zero 1 Form.pd_one.nonneg h).ge

private theorem fits_closed (D : Scene S β I) : IsClosed {z | fits D z} := by
  let c := D.test 1 1
  have h : Continuous (fun z : D.W.End => (z.arr.graph, c.d D.base)) :=
    (Arr.continuous_graph.comp Ob.Hom.continuous_arr).prodMk continuous_const
  have ok := S.ok_plus D.ok D.ok
  refine Eq.mp (congrArg IsClosed ?_) (((D.setup 1).closed Form.pd_one ok).closed.preimage h)
  ext z
  constructor
  · rintro ⟨r,le⟩
    have rat : c.Rational D.base D.base z.arr :=
      ⟨D.ok, D.ok, by rw [D.eta]; exact z.on, r⟩
    exact rat.integral_of_nonpos (D.law 1 Form.pd_one.nonneg) (sub_nonpos.mpr le)
  · intro (g : c.Integral D.base D.base z.arr)
    exact ⟨g.reg, sub_nonpos.mp g.pole_eq.le⟩

private theorem fits_zero (D : Scene S β I) : fits D 0 := by
  rw [fits, Ob.Hom.arr_zero, ← D.eta]
  exact (D.law 1 Form.pd_one.nonneg).integral_zero D.ok D.ok

private theorem fits_sub (z) (g : fits D z) : fits D (1-z) := by
  have law := D.law 1 Form.pd_one.nonneg
  have i := law.integral_id D.ok
  rw [D.eta] at i
  exact i.sub law g

private theorem fits_mul (w z) (f : fits D w) (g : fits D z) : fits D (w*z) :=
  Chart.Integral.comp f (D.law 1 Form.pd_one.nonneg) g

public theorem Centered.pair [StandardBorelSpace α] [StandardBorelSpace γ]
    (hc : D.Centered) (h : D.Aligned L) (k : D.Aligned M) :
    ∃ J : Label D.W.End (α × γ), D.Aligned J ∧ J.fst = L ∧ J.snd = M := by
  have e := h.commutes k
  obtain ⟨J,rfl,rfl⟩ : ∃ J : Label D.W.End (α × γ), J.fst = L ∧ J.snd = M :=
    ⟨_,Label.fst_pair e,Label.snd_pair e⟩
  refine ⟨J, ⟨?_, fun g => Label.stable_prod (h.stable g) (k.stable g)⟩, rfl, rfl⟩
  exact fun _ => flat_of_fits hc
    (J.event_induction_prod _ (fits_closed D) fits_sub fits_mul (h.fits hc) (k.fits hc) _)
    (fun _ => Label.intertwines_prod (h.inter _) (k.inter _))

public theorem Centered.pi [StandardBorelSpace α] {ι : Type*} (hc : D.Centered)
    (L : ι → Label D.W.End α) (h : ∀ i, D.Aligned (L i)) :
    ∃ J : Label D.W.End (ι → α), D.Aligned J ∧ ∀ i, J.coord i = L i := by
  let J := Label.pi L
  have e (i) : J.coord i = L i :=
    Label.coord_pi (fun _ _ _ => (h _).commutes (h _)) i
  have g (i) : D.Aligned (J.coord i) := (e i).symm ▸ h i
  refine ⟨J, ⟨?_, fun b => Label.stable_pi b.le (fun i => (g i).stable b)⟩, e⟩
  exact fun _ => flat_of_fits hc
    (J.event_induction_pi _ (fits_closed D) (fits_zero D) fits_sub fits_mul
      (fun i => (g i).fits hc) _)
    (fun _ => Label.intertwines_pi (D.op.act _).on (fun i => (g i).inter _))

end Scene
end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
