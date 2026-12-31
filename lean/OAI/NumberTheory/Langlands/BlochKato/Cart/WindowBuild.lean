module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Tracks
public import OAI.NumberTheory.Langlands.BlochKato.Section.TransferSharp
import OAI.NumberTheory.Langlands.BlochKato.Section.External.ExteriorColor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartBasic
import OAI.NumberTheory.Langlands.ScoreTensorSpace

/-!
# Ordinary beams and windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section ArithmeticIntersections.Packet Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]

namespace Cart

variable [Scope.RoomAPI] [Scope.ActionAPI] [Scope.SunAPI]

section

variable {W : Type} [Lattice W] [MulAction Sym W] [MulAction Circuit W]
  {C : Cart F} {R : Scope F.Generic W}

theorem beam (h : R.Valid) (r : R.Covariant Sym) (g : R.Covariant Circuit)
    (ext : ∀ x y, R.Sharp (C.hom x) (C.hom y)) : C.Beam R where
  valid := h
  ren := h.tracks r
  gate := h.tracks g
  sun_ext := isometry_iff_dist_eq.mpr fun x y => by
    rw [Function.comp_apply, Function.comp_apply, h.dist_sun]
    · rw [RankHom.dist_mapScore2, C.hom_scale, Real.sqrt_one, one_mul]
    · intro s t
      simpa using ext (x.gt s) (y.gt t)
  view_ext w := isometry_iff_dist_eq.mpr fun x y => by
    rw [Function.comp_apply, Function.comp_apply, h.dist_view]
    · rw [RankHom.dist_mapScore2, C.hom_scale, Real.sqrt_one, one_mul]
    · intro s t
      exact ext (x.ge s) (y.ge t)

omit [Gates F] [Scope.RoomAPI] [Scope.ActionAPI] [Scope.SunAPI] in
private theorem gt_eq (x : Score2 F.Generic) (t : ℝ) (g : Sym) :
    (g • x).gt t = g • x.gt t := by
  rw [Score2.smul_eq, RankMono.toScore_mapScore2, RankMono.gt_mapScore]
  rfl

omit [Scope.ActionAPI] in
theorem Beam.window (b : C.Beam R) (sharp : ∀ {x y}, Apart x y → R.Sharp x y) :
    C.Window R where
  toBeam := b
  sun_apart h := b.valid.dist_sun _ _ fun s t => sharp <|
    (h.symm.map (fun z => z.gt s) (gt_eq _ _)).symm.map (fun z => z.gt t) (gt_eq _ _)
  view_apart w _ _ h := b.valid.dist_view _ _ (fun s t => sharp <|
    (h.symm.map (fun z => z.ge s) (fun _ => rfl)).symm.map (fun z => z.ge t) (fun _ => rfl)) w

end

variable [Fam.SweepAPI] [Fam.BasicAPI] [Fam.OrdinaryAPI] [Fam.UnfoldAPI]

theorem axis_window {C : Cart F} (h : C.Valid) {d i}
    (hd : 0 ≤ d) (hm : 0 < B.D.deg d i) : C.Window (F.axisScope d F.free i) := by
  have := h.sound
  have v := F.valid_axisScope hd F.free hm
  exact (beam v (F.axis_ren d i) (F.axis_gate d i) (fun x y w =>
    C.ext.ordinary_color_inf C.exact h.localized v w x y)).window
      ((Fam.UnfoldAPI.axis h.sweep hd hm).sharp v)

theorem total_window {C : Cart F} (h : C.Valid) {d} (hd : 0 ≤ d) {H}
    (v : (F.totalScope d F.free H).Valid) (i)
    (dom : ∀ {M N : F.Model}, M ≤ N → M.charges i = N.charges i → H M = H N)
    (sym : ∀ (g : Sym) M, H (g • M) = H M)
    (gate : ∀ (g : Circuit) M, H (g • M) = H M) :
    C.Window (F.totalScope d F.free H) := by
  have := h.sound
  exact (beam v (fun g => (F.ren g).totalLaw d H (sym g))
    (fun g => (F.gate g).totalLaw d H (gate g))
    (fun x y w => C.ext.totalScope_color_inf C.exact h.localized v w x y)).window
      (Fam.sharp_total h.sweep h.localized hd v i dom)

theorem windowAPI : WindowAPI where
  window h _ _ hd hm := axis_window h hd hm

end Cart

end OAI.NumberTheory.Langlands.BlochKato
