module

public import OAI.NumberTheory.Langlands.BlochKato.Wobble
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Ladle
public import OAI.NumberTheory.Langlands.BlochKato.Cutting
public import OAI.NumberTheory.Langlands.BlochKato.Forge

/-! # Drift error in the raw space -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Section Mark _root_.MeasureTheory _root_.Filter _root_.Topology TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {A : Lab finiteKit} {K : Kit F}

namespace Kit

variable {i : Bool}

omit [Scene F] [Gates F] in
private lemma wobble_term [F.Sound] [Fam.OrdinaryAPI] [Scope.SunAPI]
    {d} (hd : 0 ≤ d) {y : (F.axisScope d F.free i).Room} {v : ℕ → _}
    (h : 0 < B.D.deg d i → Tendsto v atTop (𝓝 y)) (s) :
    Wobble s
      (fun x => B.D.deg d i * (F.axisScope d F.free i).J x y)
      (fun n x => B.D.deg d i * (F.axisScope d F.free i).J x (v n)) := by
  rcases (show 0 ≤ B.D.deg d i from B.D.deg_nonneg hd i).eq_or_lt with z|p
  · simp only [← z,zero_mul]; exact Wobble.refl ..
  refine Wobble.mul ⟨_, tendsto_iff_dist_tendsto_zero.mp (h p), fun n x _ => ?_⟩ p.le
  exact ((F.valid_axisScope hd F.free p).sf.abs_J_right ..).trans_eq (mul_comm ..)

@[expose]
def sheet (K : Kit F) (w : Place A) (i : Bool) (C : Script.Chart B A) :=
  K.stack w i C.d (K.engine.refs i C.d C.t)

section

variable [F.Sound] [Fam.OrdinaryAPI]

lemma Snap.Valid.deep_axis {S : K.Snap A} (h : S.Valid)
    (z) {x} (hx : x ∈ (F.free.pot i).dom) :
    letI := K.finite
    letI := Fintype.ofFinite B.Bad
    (S.deep z).drift i x = ∑ p : B.Bad, B.D.deg (B.far i p) i *
      (F.farScope i p).J x ((F.farScope i p).pt (S.out i p (z i p))) := by
  let := K.finite
  let := Fintype.ofFinite B.Bad
  rw [h.drift_deep hx, Kit.farSet, Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact Finset.sum_congr rfl fun p _ =>
      Fam.Model.drift_J hx (B.far_nonneg ..) (h.out ..).near
  · intro j _ ne
    refine Finset.sum_eq_zero fun p _ => ?_
    change (S.out j p _).drift .. = _
    rw [Fam.Model.drift_J hx (B.far_nonneg ..) (h.out ..).near,
      show B.D.deg (B.far j p) i = 0 from by
        cases i <;> cases j <;> first | contradiction | simp; rfl, zero_mul]

end

namespace Job.Valid

variable [Fam.OrdinaryAPI] [Scope.SunAPI] {w : Place A}
    {J : K.Job A} (h : J.Valid w) (k : K.Valid)
include h k

lemma pit (z : K.remote.Refs A) (i) :
    Wobble (F.free.pot i).dom (K.pit w i (z i))
      (fun n => ((J n).deep z).drift i) := by
  have := k.cart.sound
  let := K.finite
  let := Fintype.ofFinite B.Bad
  refine Wobble.congr ?_ (fun _ _ => rfl)
    (fun n _ hx => ((h.valid n).deep_axis z hx).symm)
  unfold Kit.pit
  exact Wobble.sum fun p _ => wobble_term (B.far_nonneg ..) (fun _ => h.out i p (z i p)) _

variable [SiteAPI] [Fam.PaintAPI] [StabilizeAPI] [Fam.SweepAPI]

private lemma coat {d} (hd : B.Slot d) {t : Tone A} (ht : t.Good)
    (p : 0 < B.D.deg d i) :
    Tendsto (fun n => (F.axisScope d F.free i).pt ((J n).coat d t))
      atTop (𝓝 (K.hall i d w (t.state _))) := by
  have := k.cart.sound
  have l : Tendsto (fun n => (J n).fuel d t) atTop (𝓝 (K.draw w (t.state K.X))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [Snap.dist_fuel k] using tendsto_iff_dist_tendsto_zero.mp (h.clip hd ht)
  rw [hall, ((k.site i d).pos hd.nonneg p).tone]
  apply (((F.valid_axisScope hd.nonneg F.free p).sf.lip_sun.continuous.tendsto _).comp l).congr
  intro n
  exact (F.pf.pt_paint (F.ord.isHeight hd.nonneg _ p)
    ((h.valid n).fuel_step hd ht).bounded ((J n).fuel_actual d t)).symm

lemma ink {C : Script.Chart B A} (hc : C.Good) (i s) :
    Wobble s (K.sheet w i C) (fun n => (J n).ink i C) := by
  have := k.cart.sound
  unfold sheet stack Snap.ink
  exact Wobble.sum fun j _ =>
    wobble_term (hc.slot j).nonneg (coat h k (hc.slot j) (hc.tone j)) _

end Job.Valid
end Kit
end OAI.NumberTheory.Langlands.BlochKato
