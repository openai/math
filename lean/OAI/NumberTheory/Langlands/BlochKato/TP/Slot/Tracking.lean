module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Pass.Stamp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Trend
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Regular.Sampling
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Excellent.Sampling

/-!
# Tracking seams and walls
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Slot

open scoped NNReal
open Pad ED ED.Torsion ED.Code

variable {R D P V : Type} [CommRing R] [Algebra K0 R]
variable [Division] [TorsionData] [Phases]
variable [AddCommMonoid D] [Module ℝ≥0 D]
variable [AddCommGroup P] [Module ℝ P] [Lattice P] [IsOrderedAddMonoid P] [PosSMulMono ℝ P]

variable {A : Chart P} {w : Widths} {B : Budget R (Cost P)}
variable {E : Point} [Module E.R R] [B.Resonates E] [B.FiniteLength E]
variable {c : Catalog D P} {m : Mix D V} {h : V → ℝ} {g : Turn V} {wall : Wall R}

variable (k : Pass A w B E c m h g wall)
variable {I : Band} {s : Cost P}

open Aspect

omit [Algebra K0 R] [Division] [TorsionData] [Phases] in
theorem Transit.clear (j : Transit A w B E c h g)
    (hi : I.Pos) (s : Cost P) :
    c.Clear (B.ribbon I s) (E.gauge R).d (ribbon A w I s) :=
  fun i ha _ he => j.panes i hi ha (fun l => he _ (seat_mem_row i l))

omit [Algebra K0 R] [Division] [TorsionData] [Phases] in
theorem Transit.pull (j : Transit A w B E c h g)
    (hi : I.Pos) (hf : A.Flat w g.axes s)
    {d : D} (hd : c.Good d)
    (p : Cost P) {e : Fin 3 → P} (he : 0 ≤ e) :
    B.ribbon I s p ⊓ c.seam (B.ribbon I s) g.x g.y d (p + seat g.placed e) =
      c.seam (B.ribbon I s) g.x g.y d p :=
  (j.clear hi s).pull_placed (j.excellent.solid_ribbon hi s)
    j.triangular j.twins hf hd p he

variable [RadAPI] [IsReduced R] [Edges.IntegralAPI]

include k

theorem Pass.ribbon_wall (hi : I.Pos) (hf : A.Flat w g.axes s)
    (p : Cost P) (η : DeckMod) {t : ℝ} (ht : 0 ≤ t) :
    E.dime ((wall.shape B η).strip I s p 0 t) =
    ((ribbon A w I s).rim g h p).retained t := by
  simpa using (k.prices_ribbon hi hf p).sectors
    (η := fun _ : Unit => η) (fun _ _ _ => Subsingleton.elim ..) (t := fun _ => t) (fun _ => ht)

theorem Pass.tracks_wall (hi : I.Pos) (hf : A.Flat w g.axes s)
    {p : Cost P} (hp : On g.axes p)
    (η : DeckMod) {t : ℝ} (ht : 0 ≤ t) :
    B.Tracks E I ((wall.shape B η).cone I (s+p) t)
      (fun J => (wall.shape B η).strip J s (J.lo • p) 0 (J.lo • t)) := by
  have wη := k.ground.sound η
  refine wη.tracks_cont wη.measured_layer hi ht (abs_nonneg p) (le_abs_self p)
    3 _ ((g.continuous_retained A w k.nn k.hz (s+p) hp.abs ht).continuousAt.continuousWithinAt) ?_
  intro δ _ J hj
  have hj := hi.mono hj
  rw [k.ribbon_wall hj hf _ _ (smul_nonneg hj.le ht),add_assoc]
  exact (g.zoom_flat h J hf (hp.add (hp.abs.smul _)) J.lo hj).retained _

omit [RadAPI] [IsReduced R] [Edges.IntegralAPI] in
theorem Pass.tracks_seam (hi : I.Pos) (hf : A.Flat w g.axes s)
    (p : Fin 3 → P) {d : D} (hd : c.Good d) :
    B.Tracks E I (c.seam (B.ray I) g.x g.y d (s + seat g.placed p))
      (fun J => c.seam (B.ribbon J s) g.x g.y (J.lo.toNNReal • d)
        (J.lo • seat g.placed p)) := by
  have sh := k.gallery.sound g.x g.y hd
  have on : On g.axes (seat g.placed p) := by rw [g.axes_placed]; exact on_seat ..
  have he := abs_nonneg p
  simp only [← k.gallery.cone_one _ _ hd, ← k.gallery.strip _ _ hd]
  have e := sh.tracks_pull sh.measured_layer hi zero_le_one (k.excellent.tracks hi hf on)
    ((seat_nonneg g.placed).mpr he) ((seat_le_seat _).mpr (le_abs_self _)) (by
      intro J hj
      rw [k.gallery.strip _ _ hd,k.gallery.strip _ _ hd, ← map_smul _ J.span,
          k.pull (hi.mono hj) hf (k.triangular.scale hd _) _ (smul_nonneg J.span_nonneg he)])
  simpa using e

theorem Pass.prices_ray (hi : I.Pos) (c₀ : Cost P) :
    Prices c m h g E.dime (g.rim A w h (I.mass 0) c₀)
      (fun d => c.seam (B.ray I) g.x g.y d c₀)
      (fun η => (wall.shape B η).cone I c₀) := by
  obtain ⟨s,p,hf,rfl⟩ := A.exists_flat_row w g.placed c₀
  rw [← g.axes_placed] at hf
  have hp : On g.axes (seat g.placed p) := by rw [g.axes_placed]; exact on_seat ..
  have z := g.zoom_standard A w h (s+seat g.placed p) (one_mul (I.mass 0)).symm
  constructor
  · intro ι _ _ η t he ht
    have mesh := Spectrum.Tracks.finite_iInf fun i => k.tracks_wall hi hf hp (η i) (ht i)
    refine (mesh.dime_eq hi 3 ((g.rim A w h 1 (s+seat g.placed p)).retained (∑ i, t i)) ?_).trans
      (by simpa using (z.retained (∑ i, t i)).symm)
    intro J hj
    have j := hi.mono hj
    rw [(k.prices_ribbon j hf _).sectors he (fun i => smul_nonneg J.lo_nonneg (ht i)),
        ← Finset.smul_sum]
    exact (g.zoom_flat h J hf hp J.lo j).retained _
  intro d ρ hr η t ht ha
  have mesh := (k.tracks_wall hi hf hp η ht).inf (k.tracks_seam hi hf p hr.good)
  refine (mesh.dime_eq hi 3 (ρ.joint (g.rim A w h 1 (s+seat g.placed p)) t) ?_).trans
    (by simpa only [Rate.scale_one,one_mul] using (z.joint ρ t).symm)
  intro J hj
  have j := hi.mono hj
  have z' := g.zoom_flat h J hf hp J.lo j
  have hr' := hr.scale k.triangular _ (Real.toNNReal_pos.mpr j)
  rw [Real.coe_toNNReal _ J.lo_nonneg] at hr'
  rw [(k.prices_ribbon j hf _).joint hr' η (smul_nonneg J.lo_nonneg ht)]
  · exact z'.joint _ _
  · exact (z'.admits ..).mpr ((z.admits ..).mp (by simpa only [one_mul]))

end OAI.NumberTheory.Langlands.BlochKato.TP.Slot
