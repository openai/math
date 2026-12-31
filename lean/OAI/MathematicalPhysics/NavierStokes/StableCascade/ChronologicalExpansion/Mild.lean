module

public import OAI.Analysis.AsymptoticField.Vector
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ChronologicalExpansion.Flue
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Gauge
public import OAI.Analysis.AsymptoticField.ValuationHistory.Prim
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketJourneySegments

/-!
# Mild weather

Bridge sharp packet payloads on one leg (Trip's trajectory interface)
to the sharp flue calculus. The adapter, including some NI and norm comparisons.

* In Galley: a through-all-orders class of payloads (`Gazette`)
  is isometrically equivalent to the wicks. `printField` packet → field,
  `wrap` field → packet, and likewise `publish`/`issue` on dual data.
* `Adapter`: under `Mild` weather, the sharp flue is `Steady` and we can
  send these payloads either by Trip or by sharp propagation.

Paper IV §CA.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ChronologicalExpansion
open Analysis.AsymptoticField Set Function CascadeTransport CapsuleExposure RegularStages
open scoped FastCol FastVector FastMatrix Matrix Matrix.Norms.Elementwise

-- Factor the NI compositions through generic helpers: avoid reducing
-- concrete maps to check definitional equalities with uncurrying.
section
variable {α β γ δ E : Type} {α₀ β₀ γ₀ δ₀ E₀ : RepresentativeSequence Type}
  [Model α α₀] [Model β β₀] [Model γ γ₀] [Model δ δ₀] [Model E E₀] {S : Set α}
  {x : α → β} {y : α → γ} {z : α → δ}

lemma ni_two {g : β → γ → E} (hg : NearlyInternal (uncurry g))
    (hx : NearlyInternalOn x S) (hy : NearlyInternalOn y S) :
    NearlyInternalOn (fun i => g (x i) (y i)) S :=
  hg.after (hx.prod hy)

lemma ni_three {g : β → γ → δ → E}
    (hg : NearlyInternal (fun p : β × γ × δ => g p.1 p.2.1 p.2.2))
    (hx : NearlyInternalOn x S) (hy : NearlyInternalOn y S) (hz : NearlyInternalOn z S) :
    NearlyInternalOn (fun i => g (x i) (y i) (z i)) S :=
  hg.after (hx.prod (hy.prod hz))

end

/-! ## Packets ↔ wicks -/

section
variable [Scale] [p : Params]

def outlay (d : Dock) := d.power * p.S 146

lemma dock_radius_eq (d : Dock) : radius d = scalePower (outlay d) := by
  rw [outlay, mul_comm]
  exact funext fun _ => (Real.rpow_mul (Scale.pos _).le ..).symm

lemma dock_radius_poly (d : Dock) : PolyGrowth (radius d) := by
  rw [dock_radius_eq]; exact polyGrowth_scalePower _

variable {d : Dock}

/-- Field of values. -/
def printField (x : Parcel d) : Plume :=
  peek (Pkt.view ParabolicEvolution.grade x)

/-- Dual field of values. -/
def publish (x : Dot (Parcel d)) : Flame :=
  light (printField x.1) (printField x.2)

/-- Payload with a unit-pitch representative and tight sharp support. -/
structure Gazette (x : Parcel d) : Prop where
  fine : ∃ X, Represents X x ∧ ∃ a : ℝ, ∀ k, (fun i => (X i).atOrder k) ≼ scalePower a
  out : ∀ ⦃u⦄, u ∉ tight → printField x u = 0

/-- Through-all-orders sharp packets (dual data). -/
def Journal (x : Dot (Parcel d)) : Prop := Gazette x.1 ∧ Gazette x.2

/-- On wicks: the corresponding packet at the given trim order. -/
def wrap (d : Dock) (f : Plume) : Parcel d :=
  Classical.epsilon fun x => Gazette x ∧ printField x = f

/-- Dual `wrap`. -/
def issue (d : Dock) (F : Flame) : Dot (Parcel d) :=
  (wrap d (stem F), wrap d (tip F))

lemma printField_represents {x : Parcel d} {X v u} (hx : Represents X x) (hu : VRep v u) :
    VRep (fun i => X i (v i)) (printField x u) :=
  peek_represents ((Pkt.tracks_view le_rfl).rep hx) hu

lemma printField_le (x : Parcel d) (u : AsymptoticVector3) : ‖printField x u‖ ≤ ‖x‖ :=
  (peek_le ..).trans (Pkt.view_le ..)

lemma printField_zero : printField (d := d) 0 = 0 := by
  funext u; simp [printField]

lemma printField_add (x y : Parcel d) : printField (x + y) = printField x + printField y := by
  funext u; simp [printField, peek_add]

lemma printField_smul (a : 𝓡) (x : Parcel d) : printField (a • x) = a • printField x := by
  funext u; simp [printField, peek_smul]

lemma printField_sub (x y : Parcel d) : printField (x - y) = printField x - printField y :=
  eq_sub_iff_add_eq.mpr (by rw [← printField_add, sub_add_cancel])

lemma publish_sub (x y : Dot (Parcel d)) : publish (x - y) = publish x - publish y := by
  simp only [publish, Prod.fst_sub, Prod.snd_sub, printField_sub]; rfl

namespace Gazette

lemma zero : Gazette (d := d) 0 :=
  ⟨⟨0, Represents.zero, 0, fun k => by
    simp only [Pi.zero_apply, Sm.zero_atOrder]; exact Growth.zero⟩, by simp [printField_zero]⟩

variable {x y : Parcel d}

lemma add (h : Gazette x) (g : Gazette y) : Gazette (x + y) where
  fine := by
    obtain ⟨X, hx, a, ha⟩ := h.fine
    obtain ⟨Y, hy, b, hb⟩ := g.fine
    refine ⟨_, hx.add hy, max a b, fun k => ?_⟩
    simp only [Sm.add_atOrder]
    exact ((ha k).mono_scalePower (le_max_left a b)).add ((hb k).mono_scalePower (le_max_right a b))
  out u hu := by rw [printField_add, Pi.add_apply, h.out hu, g.out hu, add_zero]

lemma smul (h : Gazette x) (r : 𝓡) : Gazette (r • x) where
  fine := by
    obtain ⟨X, hx, a, ha⟩ := h.fine
    obtain ⟨s, hs⟩ := exists_represents r
    obtain ⟨b, hb⟩ := hs.poly
    refine ⟨_, hs.smul hx, b + a, fun k => ?_⟩
    simp only [Sm.smul_atOrder]
    exact hb.smul_scalePower (ha k)
  out u hu := by rw [printField_smul, Pi.smul_apply, h.out hu, smul_zero]

lemma neg (h : Gazette x) : Gazette (-x) := by simpa using h.smul (-1)

lemma sub (h : Gazette x) (g : Gazette y) : Gazette (x - y) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

end Gazette

lemma Journal.sub {x y : Dot (Parcel d)} (h : Journal x) (g : Journal y) :
    Journal (x - y) := ⟨h.1.sub g.1, h.2.sub g.2⟩

end

/-! ## Agreement in mild weather -/

section
variable [Scale]

abbrev leg (l : Leg) : Set 𝓡 :=
  Icc (fixed l.start) (fixed l.stop)

abbrev watch (l : Leg) : Set (Hyper ℝ) :=
  Icc (Hyper.std l.start) (Hyper.std l.stop)

/-- Flue primitives: sharp integral of a dual motor. -/
def flue (w : Dot Motor) : Flue where
  b t u := (MCad.ii 0 t (gust w.1.1 u), MCad.ii 0 t (gust w.2.1 u))
  a t := (MCad.ii 0 t (CascadeTransport.matrix w.1), MCad.ii 0 t (CascadeTransport.matrix w.2))

lemma flue_drift (w : Dot Motor) (s t u) :
    (flue w).drift s t u = (MCad.ii s t (gust w.1.1 u), MCad.ii s t (gust w.2.1 u)) :=
  Prod.ext (MCad.ii_sub ..) (MCad.ii_sub ..)

lemma flue_covar (w : Dot Motor) (s t) :
    (flue w).covar s t = (MCad.ii s t (CascadeTransport.matrix w.1),
      MCad.ii s t (CascadeTransport.matrix w.2)) :=
  Prod.ext (MCad.ii_sub ..) (MCad.ii_sub ..)

variable [Params]

/-- Conditions for passing from Trip to the flue: small and positive
in the right sense (room), drift through all orders.
`d` weights the tangent; `e` is the small price budget. -/
structure Mild (l : Leg) (w : Dot Motor) (d e : ℝ) : Prop where
  weight : 0 < d
  small : e < 1
  bound : dm d w ≤ e
  roomy : Roomy l w.1
  fine : Fine w.1.1
  fine_vel : Fine w.2.1

def see {l : Leg} (t : Hyper ℝ) (x : Dot (Stream l)) : Dot (Parcel (lands l)) :=
  (PktStream.trace t x.1, PktStream.trace t x.2)

end

/-- In mild weather we can do sharp flue calculus, and a stamp transports journals
by sharp propagation. Watch times retain their Hyper resolution (Trip). -/
class Adapter : Prop where
  steady : ∀ [Scale] [Params] {l w d e}, Mild l w d e → (flue w).Steady d e (leg l)
  delivery : ∀ [Scale] [Params] {l w d e z x}, Mild l w d e → Stamp l w z x →
    Journal z → ∀ ⦃t⦄, t ∈ watch l →
    Journal (see t x) ∧ publish (see t x) = (flue w).run (fixed l.start) t.col (publish z)

variable [Scale] {l : Leg}

lemma leg_sub : leg l ⊆ Icc 0 1 := by
  rw [← fixed_zero, ← fixed_one]
  exact Icc_subset_Icc (fixed_le.mpr l.start_nonneg) (fixed_le.mpr l.stop_le_one)

lemma leg_le (l : Leg) : fixed l.start ≤ fixed l.stop :=
  fixed_le.mpr l.start_lt_stop.le

lemma leg_start : fixed l.start ∈ leg l := left_mem_Icc.mpr (leg_le _)

lemma leg_stop : fixed l.stop ∈ leg l := right_mem_Icc.mpr (leg_le _)

omit [Scale] in
lemma watch_le (l : Leg) : Hyper.std l.start ≤ Hyper.std l.stop :=
  holds_of_all fun _ => l.start_lt_stop.le

omit [Scale] in
lemma watch_stop : Hyper.std l.stop ∈ watch l := right_mem_Icc.mpr (watch_le _)

lemma watch_leg {t} (ht : t ∈ watch l) : t.col ∈ leg l := by
  have h := Hyper.Moderate.col_mem_uIcc (Hyper.moderate_std _) (Hyper.moderate_std _)
    (Icc_subset_uIcc ht)
  rwa [Hyper.col_std, Hyper.col_std, uIcc_of_le (leg_le _)] at h

section
variable [Params] {w : Dot Motor} {d e : ℝ} [Adapter]

lemma Mild.steady (h : Mild l w d e) : (flue w).Steady d e (leg l) :=
  Adapter.steady h

lemma Mild.delivery (h : Mild l w d e) {z x} (hx : Stamp l w z x)
    (hz : Journal z) {t} (ht : t ∈ watch l) :
    Journal (see t x) ∧ publish (see t x) = (flue w).run (fixed l.start) t.col (publish z) :=
  Adapter.delivery h hx hz ht

end

/-! ## Joint NI -/

section
variable {α : Type} {α₀ : RepresentativeSequence Type} [Model α α₀] {S : Set α} {w : α → Dot Motor}
  {t : α → 𝓡} {u : α → AsymptoticVector3}

lemma ni_flue_b (hw : NearlyInternalOn w S) (ht : NearlyInternalOn t S) (hu : NearlyInternalOn u S) :
    NearlyInternalOn (fun i => (flue (w i)).b (t i) (u i)) S :=
  (MCad.niOn_ii (.const 0) ht (ni_two gust_ni hw.fst.fst hu)).prod
    (MCad.niOn_ii (.const 0) ht (ni_two gust_ni hw.snd.fst hu))

lemma ni_flue_a (hw : NearlyInternalOn w S) (ht : NearlyInternalOn t S) :
    NearlyInternalOn (fun i => (flue (w i)).a (t i)) S :=
  (MCad.niOn_ii (.const 0) ht (matrix_ni.after hw.fst)).prod
    (MCad.niOn_ii (.const 0) ht (matrix_ni.after hw.snd))

lemma flue_bank [Params] [Adapter] {d e} (hw : NearlyInternalOn w S)
    (h : ∀ i ∈ S, Mild l (w i) d e) :
    Flue.Bank (fun i => flue (w i)) d e (fun _ => leg l) S where
  steady i hi := (h i hi).steady
  ni_b := ni_flue_b (hw.comp NearlyInternalOn.id.fst.fst fun _ hp => hp.1.1)
    NearlyInternalOn.id.fst.snd NearlyInternalOn.id.snd
  ni_a := ni_flue_a (hw.comp NearlyInternalOn.id.fst fun _ hp => hp.1) NearlyInternalOn.id.snd

end

/-! ## Comparing flues -/

section
variable {E : Type} {E₀ : RepresentativeSequence Type} [Model E E₀]
  [∀ i, NormedAddCommGroup (E₀ i)] [∀ i, NormedSpace ℝ (E₀ i)]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelNorm E E₀] {f g : MCad E}

lemma dm_ii_le
    {d B : ℝ} {a b : Hyper ℝ} (ha : a.Moderate) (hb : b.Moderate) (hd : 0 < d)
    (h : ∀ t ∈ uIoo a b, dm d (f t, g t) ≤ B)
    {s t} (hs : s ∈ uIcc a.col b.col) (ht : t ∈ uIcc a.col b.col) :
    dm d (MCad.ii s t f, MCad.ii s t g) ≤ B * ‖t - s‖ := by
  obtain ⟨x, hx, rfl⟩ := (ha.image_col_uIcc hb).symm.subset hs
  obtain ⟨y, hy, rfl⟩ := (ha.image_col_uIcc hb).symm.subset ht
  have hs := ha.of_mem_uIcc hb hx
  have ht := ha.of_mem_uIcc hb hy
  have hs' : uIoo x y ⊆ uIoo a b := Ioo_subset_Ioo (le_min hx.1 hy.1) (max_le hx.2 hy.2)
  rw [dm_le_iff hd, mul_comm B, mul_div_assoc]
  exact ⟨MCad.norm_ii_le_of_hyper hs ht fun _ hz => ((dm_le_iff hd).mp (h _ (hs' hz))).1,
    MCad.norm_ii_le_of_hyper hs ht fun _ hz => ((dm_le_iff hd).mp (h _ (hs' hz))).2⟩

lemma dm_ii_le_global
    {d B : ℝ} (hd : 0 < d) (hf : ‖f‖ ≤ B) (hg : ‖g‖ ≤ B / d)
    (s t : 𝓡) :
    dm d (MCad.ii s t f, MCad.ii s t g) ≤ B * ‖t - s‖ := by
  rw [dm_le_iff hd, mul_comm B, mul_div_assoc]
  exact ⟨MCad.norm_ii_le fun _ _ => (MCad.norm_apply_le ..).trans hf,
    MCad.norm_ii_le fun _ _ => (MCad.norm_apply_le ..).trans hg⟩

end

lemma sym_le (x : Col ParabolicEvolution.Mat3) : ‖CascadeTransport.sym x‖ ≤ ‖x‖ := by
  rw [CascadeTransport.sym, norm_smul, norm_inv]
  simp
  exact (IsUltrametricDist.norm_add_le_max ..).trans (by simp)

lemma matrix_le (w : Motor) : ‖CascadeTransport.matrix w‖ ≤ ‖w‖ :=
  MCad.norm_le_iff.mpr fun t => by
    rw [matrix_apply]
    exact (sym_le _).trans ((MCad.norm_apply_le ..).trans (le_max_right ..))

lemma gust_sub (x y : Col ParabolicEvolution.Lane) (u) :
    gust (x - y) u = gust x u - gust y u :=
  MCad.ext fun t => by
    rw [MCad.sub_apply, gust_apply, gust_apply, gust_apply, eq_sub_iff_add_eq, ← peek_add,
      ← MCad.add_apply, ← map_add, sub_add_cancel]

lemma matrix_sub (w v : Motor) :
    CascadeTransport.matrix (w - v) = CascadeTransport.matrix w - CascadeTransport.matrix v :=
  MCad.ext fun t => by
    rw [MCad.sub_apply, matrix_apply, matrix_apply, matrix_apply, Prod.snd_sub, MCad.sub_apply]
    unfold CascadeTransport.sym
    rw [map_sub, Matrix.transpose_sub, sub_add_sub_comm, smul_sub]

lemma flue_drift_sub (w v : Dot Motor) (s t) :
    (flue (w - v)).drift s t = (flue w).drift s t - (flue v).drift s t := by
  funext u
  simp only [Pi.sub_apply, flue_drift, Prod.fst_sub, Prod.snd_sub, gust_sub, map_sub,
    Prod.mk_sub_mk]

lemma flue_covar_sub (w v : Dot Motor) (s t) :
    (flue (w - v)).covar s t = (flue w).covar s t - (flue v).covar s t := by
  simp only [flue_covar, Prod.fst_sub, Prod.snd_sub, matrix_sub, map_sub, Prod.mk_sub_mk]

lemma dm_flue_drift {w : Dot Motor} {d B} (hd : 0 < d) (h : dm d w ≤ B) (s t u) :
    dm d ((flue w).drift s t u) ≤ B * ‖t - s‖ := by
  rw [flue_drift]
  rw [dm_le_iff hd] at h
  exact dm_ii_le_global hd ((gust_le ..).trans ((le_max_left ..).trans h.1))
    ((gust_le ..).trans ((le_max_left ..).trans h.2)) s t

lemma dm_flue_covar {w : Dot Motor} {d B} (hd : 0 < d) (h : dm d w ≤ B) (s t) :
    dm d ((flue w).covar s t) ≤ B * ‖t - s‖ := by
  rw [flue_covar]
  rw [dm_le_iff hd] at h
  exact dm_ii_le_global hd ((matrix_le ..).trans h.1) ((matrix_le ..).trans h.2) s t

lemma flue_near_of_dm [Params] {w v : Dot Motor} {d B} (hd : 0 < d)
    (h : dm d (w - v) ≤ B) {I} :
    (flue w).Near (flue v) d B I where
  nonneg := (dm_nonneg ..).trans h
  drift s _ t _ := by
    rw [← flue_drift_sub]
    exact fun u _ => dm_flue_drift hd h s t u
  covar s _ t _ := by
    rw [← flue_covar_sub]; exact dm_flue_covar hd h s t

end StableCascade.ChronologicalExpansion

end

end OAI.MathematicalPhysics.NavierStokes
