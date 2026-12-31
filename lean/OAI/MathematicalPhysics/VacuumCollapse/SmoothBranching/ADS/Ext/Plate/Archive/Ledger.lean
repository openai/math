module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive.Masks

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Payment for amendments

For the plate that passes through one step of the exterior iteration:

* maintenance of the stock invariant (`Account`), including the
  tight cap on low jets with a margin for successive increments;
* the combined edit (near and far) and other amendments;
* production of an outgoing specification for writing a new archive.

Note the manuscripts' principle that successive increments come
with high powers relative to the **next** scale, while the computation
of each step has its own natural width budgets. The increments and
the caps can thus be maintained with margin, even with a change of
regime like the initial tidal gap. Everything here is in the zoom.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

variable [Request] [Design] [Forecast] [Block] [Zoom]

structure Funded (a : Hall K) (y : Slip) : Prop where
  small : tight a ≤ 1 / 10^6
  margin : 2 * y.X⁻¹ ≤ tight a
  seed : a.d ^ s 350 ≤ 1

variable {d d' : Date} {a : Hall K} {y y' : Slip} {P Q : Suite K}

/-- The amount we need to keep from the incoming plate. -/
structure Account [Rules] (d : Date) (a : Hall K) (y : Slip) (P : Suite K) : Prop where
  ready : Ready a y P
  cap : Neat belt (cap a y.X) (P 0).S
  reservoir : Reservoir d a y (P 0).H

omit [Request] [Design] [Forecast] [Block] in
theorem neat_paid [Theory] {w e d : ℝ} {f g : Fn K} {η δ : K}
    (r : Regular w f) (t : Regular w g) (p : Paid e (g-f))
    (n : Neat belt η f) (s : Low d δ) (b : 0 < δ) (cost : d < e - 2*w) :
    Neat belt (η+δ) g :=
  Theory.special_neat t.joint (Theory.neat_price r.joint t.joint (fun _ => p)
    ⟨_, s, cost⟩ b (Theory.neat_const r n)) 0

theorem account_warm [Rules] [Theory] (s : Season d a y) (f : Funded a y)
    (m : Warm Rules.vortex d a y P) : Account d a y P where
  ready := m.toReady
  reservoir := Reservoir.debut s m.debut
  cap := by
    have r := m.works.mix.regular 0
    have z := Regular.zero r.nonneg
    have n : Neat belt 0 0 := Theory.special_neat z.joint Theory.neat_zero 0
    have v : Paid (width y 180) ((P 0).S - 0) := by rw [sub_zero]; exact m.paid 0
    refine (neat_paid z r v n s.exact.inv.low (inv_pos.mpr s.pos) ?_).mono ?_
    · unfold width; price [y.pos]
    · unfold cap
      linarith only [f.margin]

omit [Block] in
theorem Paint.periods {w} {b} (r : Paint a y w b) :
    Periods a y (fun _ => b) :=
  ⟨fun _ _ t _ _ hz => r.time _ t.fast _ hz, fun _ => r.spin⟩

/-- A decoded incoming plate in a non-start year. -/
structure Credit [Rules] (d : Date) (a : Hall K) (y : Slip) (k : Hy Cache)
    (u : Grounds K) (g : Graft K) : Prop where
  palette : Palette a y u
  mosaic : Mosaic a y g
  shard : Shard d a y k.roll g
  account : Account d a y (fun _ => plate a y.X u g)
  tagged : Tagged a y (plate a y.X u g) u.far u.sky
  photo : Photograph d k (plate a y.X u g) u.far u.sky

abbrev Current [Rules] (d : Date) (k : Hy Cache) : Prop :=
  Ev (Licensed d.site d.hall d.slip k)

theorem credit [Rules] [Theory] [TransferTheory] [FilterTheory]
    [GenericAPI.SizeTheory] [ArcTheory] [ElemTheory]
    (h : Weather d a y) (f : Funded a y) {k : Hy Cache} (c : Current d k)
    {u} (b : Palette a y u) (r : Fired u (paper d k)) :
    ∃ g, Credit d a y k u g := by

  obtain ⟨g, s, m⟩ := h.toSeason.retrieve (S := k.roll) (c.mono (fun e => e.roll)) f.seed
  let p := plate a y.X u g
  have s1 : Paint a y (W y) p.S :=
    (b.phase_panel h.masks).mono (by linarith only [gauge_small y, gauge_nn y])
  have s2 : Paint a y (W y) p.H := (b.graph_panel h.masks m).mono (gauge_small y)
  have compact := mix_confined (a := a) h.pos u
  have read := h.models s r
  have t := inv_pos.mpr h.pos
  have n : Neat belt (cap a y.X) p.S :=
    (h.snap s1.regular read).ingress h.pos compact s1.time
      (by unfold cap; linarith only [f.margin, t]) (c.mono (fun e => e.jets))
  have n' : Neat belt (tight a) p.S := n.mono (sub_le_self _ t.le)
  have v : Valid (W y) p :=
    ⟨s1.regular, s2.regular, fun _ e _ => n'.mono (f.small.trans (le_add_of_nonneg_right e.le))⟩
  refine ⟨g, b, m, s, ⟨?_, n, b.reservoir h.masks h.pos s m⟩,
    b.tag s h.pos ?_, h.photograph r v read⟩
  · exact {
      works := v.const
      mix_periods := s1.periods
      graph_periods := s2.periods
      compact := fun _ => compact
      neat := fun _ => n'
      axial := fun _ _ => (b.keep s h.pos).axial h.toSeason
      near := fun _ => mix_near h.pos u
    }
  · change gauge y ≤ W y
    linarith only [gauge_small y, gauge_nn y]

/-! ## Combining the two reference edits -/

structure Fabric (a : Hall K) (y : Slip) (P Q : Suite K) : Prop where
  clad : Clad (width y 99.95) a y Q
  axial (v) : ∀ z ∈ slit, a.R z.1 ≤ 11/100 → AxialAt (P v).H z → AxialAt (Q v).H z
  zone (v) : ∀ z ∈ slit, Zone a y.X z.1 → (Q v).H z = (P v).H z
  phase (v) : (Q v).S = (P v).S

omit [Block] in
theorem periods_add {b c} (r : Periods a y b) (s : Periods a y c) :
    Periods a y (b+c) :=
  ⟨fun _ _ t _ _ hz => congrArg₂ (· + ·) (r.round _ _ t _ hz) (s.round _ _ t _ hz),
   fun _ _ t _ hz => congrArg₂ (· + ·) (r.spin _ _ t _ hz) (s.spin _ _ t _ hz)⟩

theorem fabric (r : Ready a y P) {near far}
    (n : Edit a y P near) (f : Edit a y P far) (l : line y.X ≤ 11/100) :
    Fabric a y P (blend P near far) := by
  have ax (v) : ∀ z ∈ slit, a.R z.1 ≤ 11/100 → AxialAt (P v).H z →
      AxialAt (blend P near far v).H z := fun _ hz u g θ =>
    congrArg₂ (· + ·) (congrArg₂ (· + ·) (g θ) (n.axial v _ hz u g θ)) (f.axial v _ hz u g θ)
  have w : Works (width y 99.95) P := r.works.mono (by unfold width; price [y.pos])
  refine ⟨?_, ax, ?_, fun _ => rfl⟩

  · exact {
      works := ⟨w.mix, (w.graph.add n.joint).add f.joint, w.safe⟩
      mix_periods := r.mix_periods
      graph_periods := periods_add (periods_add r.graph_periods n.periods) f.periods
      compact := r.compact
      neat := r.neat
      axial := fun v _ hz i e => ax v _ hz (i.trans l) (r.axial v _ hz i e)
    }
  · intro v z hz e
    change (P v).H z + near v z + far v z = _
    rw [n.zero v z hz e, f.zero v z hz e, add_zero, add_zero]

theorem line_le [Rules] (s : Season d a y) : line y.X ≤ 11/100 := by
  have v := s.exact.inv.price.high (show 0 < _ by simpa using y.pos)
  have t : High 0 (1000 * y.X⁻¹) := by simpa using (Price.ofNat 1000).mul_high v
  unfold line
  linarith only [(abs_lt.mp (small t)).2]

/-! ## Outgoing description -/

/-- Edits, then high polishing, then peeling through the passes,
then final handover with births of patches. Also the markers that
come in the course of these amendments. -/
structure Trail [Rules] (d' : Date) (a : Hall K) (y y' : Slip)
    (P Q R T : Suite K) (e : Plate K) (far sky : Fn K) : Prop where
  edits : Fabric a y P Q
  polish : Polished a y y' Q R
  peel : Peeled a y R T
  handover : Handover Rules.island d' a y y' (T 0) e
  far_tag : FarTag a y' e far
  sky_tag : SkyTag a y' (R 0) sky

/-- Instructions sufficient for encoding the outgoing plate and markers.
We use a new strict cap on the outgoing jets for transfer to real
bounds. -/
structure ReadyToWrite [Rules] (d : Date) (a : Hall K) (y : Slip)
    (p : Plate K) (far sky : Fn K) : Prop where
  valid : Valid (W y) p
  strict : ∃ η < cap a y.X, Neat belt η p.S
  caption : Caption d a y p far sky

/-- Just what we need for the account following a trail. With room to
spare on the width. -/
structure Upgrade [Rules] (d d' : Date) (a : Hall K) (y y' : Slip) : Prop
    extends Advance d d' a y y' where
  wide : W y ≤ y'.x
  next : y.f = y'.x

namespace Trail

variable [Rules] {R T : Suite K} {e : Plate K} {far sky : Fn K}
  (h : Trail d' a y y' P Q R T e far sky)
include h

theorem paid (i : Upgrade d d' a y y') : Paid (width y' 180) (e.S - (P 0).S) := by
  have tail := h.peel.paid 0
  rw [h.polish.mix, h.edits.phase, i.next] at tail
  simpa only [sub_add_sub_cancel] using h.handover.paid.add tail

theorem zone : ∀ z ∈ slit, Zone a y.X z.1 → e.H z = (P 0).H z := by
  intro z hz b
  rw [h.handover.zone z hz b, h.peel.graph, h.polish.zone 0 z hz b, h.edits.zone 0 z hz b]

theorem high (z) (hz : z ∈ slit) (r : 92/1000 ≤ a.R z.1) :
    e.H z = (R 0).H z := by
  rw [h.handover.high z hz (le_trans (by norm_num) r), h.peel.graph]

theorem sky_tag_final : SkyTag a y' e sky where
  toMarker := h.sky_tag.toMarker
  tag := by
    intro z hz m
    obtain ⟨l, r, ax⟩ := h.sky_tag.tag z hz m
    exact ⟨l, r, fun θ => by rw [h.high z hz l, h.high _ (slit_rot hz θ) (by rwa [R_rot]), ax θ]⟩

theorem strict [Theory] (i : Upgrade d d' a y y') (g : Account d a y P) :
    ∃ η < cap a y'.X, Neat belt η e.S := by
  have up : W y ≤ width y' 79 := i.wide.trans (by unfold width; price [y'.pos])
  refine ⟨_, ?_, neat_paid ((g.ready.works.valid 0).mix.mono up)
    h.handover.valid.mix (h.paid i) g.cap i.second.exact.inv.low
    (inv_pos.mpr i.second.pos) ?_⟩
  · unfold cap; linarith only [i.toAdvance.double]
  · unfold width; price [y'.pos]

theorem settle [Theory] [IntegrationTheory]
    [GenericAPI.FubiniTheory] [GenericAPI.BoundTheory]
    (i : Upgrade d d' a y y') (g : Account d a y P) :
    ReadyToWrite d' a y' e far sky where
  valid := h.handover.valid.mono (by unfold W width; price [y'.pos])
  strict := h.strict i g
  caption := by
    have w : 3*gauge y ≤ width y' 80 :=
      (gauge_small y).trans (i.wide.trans (by unfold width; price [y'.pos]))
    have v : Valid (width y' 80) e :=
      h.handover.valid.mono (by unfold width; price [y'.pos])
    exact g.reservoir.caption i.toAdvance w h.zone h.handover.finale
      ⟨v.graph, h.handover.graph_time, h.handover.graph_spin⟩
      ⟨v.mix, h.handover.mix_time, h.handover.mix_spin⟩
      h.handover.compact h.handover.near h.far_tag h.sky_tag_final

end Trail

/-! ## Writing the checkpoint

We just need the filing operation on shelves (used also backwards
to get credit on ingress). Its specification depends only on the
year and brick parameters.
-/

abbrev rawShelf (d : Date) (x : Hy (Grounds ℝ)) :=
  Ev (Bricks (limit d.slip.X) d.slip.time.inherited d.hall.mz x)

structure Store (d : Date) (a : Hall K) (y : Slip) : Prop where
  read {x : Hy (Grounds ℝ)} : rawShelf d x → ∃ u, Palette a y u ∧ Fired u (fields d.slip.X x)
  write {u} : Shelf (width y 80) y.time.inherited a.mz u →
    ∃ x : Hy (Grounds ℝ), rawShelf d x ∧ Fired u (fields d.slip.X x)

variable [Rules] [Theory] [TransferTheory] [FilterTheory] [GenericAPI.SizeTheory]

theorem Store.collect [ArcTheory] [ElemTheory]
    (s : Store d a y) (h : Weather d a y) (f : Funded a y)
    {k : Hy Cache} (c : Current d k) :
    ∃ u g, Credit d a y k u g := by
  obtain ⟨u, b, r⟩ := s.read (x := k.draft) (c.mono (fun e => e.bricks))
  exact ⟨_, credit h f c b r⟩

theorem Store.record (s : Store d a y) (h : Weather d a y)
    {p far sky} (t : ReadyToWrite d a y p far sky) :
    ∃ k : Hy Cache, Current d k ∧ Photograph d k p far sky := by
  obtain ⟨S, g, u, r, b, rfl, rfl, e1, e2⟩ := t.caption
  obtain ⟨x, br, read⟩ := s.write b
  let k : Hy Cache := ⟨x, S⟩
  have m := h.models (c := k) r read
  have m' : Plate.Models p (showPlate d.hall d.slip.X k) :=
    ⟨fun _ hz _ e => (e1 (band_subset_slit hz)) ▸ m.mix hz e,
     fun _ hz _ e => (e2 (band_subset_slit hz)) ▸ m.graph hz e⟩
  refine ⟨k, ?_, h.photograph read t.valid m'⟩
  obtain ⟨_, lt, n⟩ := t.strict
  filter_upwards [r.roll, br, (h.snap t.valid.mix m').egress n lt] with i roll bricks jets
  exact ⟨roll, bricks, jets⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive
