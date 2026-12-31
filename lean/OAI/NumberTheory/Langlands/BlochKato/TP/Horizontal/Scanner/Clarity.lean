module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Scanner
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Era
import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Ridge

/-!
# Aiming the scanner
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio Scale Filter Pixel Light

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {J : Type} [Fintype J]
    {R : Rates K} {S : Finset (Place ℚ)} {e : Seam K} {f : J → TimeGroup K → ℝ}

namespace Scanner

variable {I : ℕ → Type} {s : Scanner K I J}

omit [Fintype J] in
lemma Scans.profile (h : s.Scans R S e f) (first : ∀ n, I n) : ∃ F, Gentle F ∧ ∀ z, F z = e z := by
  obtain ⟨n,ok,eq⟩ := (h.etches.ok.and (HS.draw_const (I := I) e).eventually).exists
  let i := first n
  exact ⟨(s.b.c n i).P, (ok i).1.large.gentle,
    fun z => by rw [(ok i).2.1 z,eq i]⟩

/-- Sharp and deep enough for printing. -/
structure Exposure (s : Scanner K I J) (R : Rates K) (F : Profile K)
    (f : J → TimeGroup K → ℝ) (p : Floorplan K I) (n : ℕ) (i : I n) : Prop
    extends s.Sharp R p.S F f n i where
  width : (s.b.c n i).r ≤ Pole.width (p.row n i).P
  moment : F.moment = p.M
  shape : (p.row n i).Adequate
  cover (t) (v) (hv : v ∈ p.S) :
    Covered ((s.b.c n i).F t) (coin K v (p.row n i).α) (coin K v (p.row n i).β)

structure Aimed (s : Scanner K I J) (R : Rates K) (F : Profile K)
    (f : J → TimeGroup K → ℝ) (p : Floorplan K I) : Prop where
  safe : p.Safe
  exposure : ∀ᶠ n in uf.f, ∀ i, s.Exposure R F f p n i

theorem Scans.aim (h : s.Scans R S e f)
    (api : EraAPI K) (ne : S.Nonempty) {x y : ℕ} (xy : x ≠ y) (first : ∀ n, I n) :
    ∃ F : Profile K, ∀ᶠ H in atTop, ∀ᶠ A in atTop, ∀ᶠ B in atTop,
      s.Aimed R F f ⟨S,x,y,H,A,B,F.moment⟩ := by
  obtain ⟨F,hF,eq⟩ := h.profile first
  obtain ⟨C,-,cov⟩ := api.table hF S
  let depth : HB I := HB.mk _ h.etches.qp
  have drawD : Draw depth (fun n i => (s.b.c n i).r) :=
    HB.draw_mk _ _
  use F
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop depth] with H ht hd
  filter_upwards [eventually_ge_atTop 1] with A ha
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (HB.const I C * A)] with B hb le
  let p : Floorplan K I := ⟨S,x,y,H,A,B,F.moment⟩
  have safe : p.Safe := ⟨ha,hb,ht,Ridge.moment_nonneg _,xy⟩
  refine ⟨safe, ?_⟩
  filter_upwards [safe.row, h.sharp F eq, (drawD.le (draw H)).mp hd,
      (((HB.draw_const C).mul (draw A)).le (draw B)).mp le]
    with n shape sharp ht le i
  have k := sharp i
  refine ⟨k, ?_,rfl,shape i,?_⟩
  · change _ ≤ Pole.width (postage (K := K) S (reps H n i))
    rw [postage_width]
    exact (ht i).trans (le_mul_of_one_le_left (k.ok.nonneg.trans (ht i))
      (by exact_mod_cast Finset.card_pos.mpr ne))
  · intro t v hv
    exact cov _ (k.ok.small t).gentle ((k.ok.le t).trans k.eq.le) v hv _ _ (shape i).α (le i)

end Scanner

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
