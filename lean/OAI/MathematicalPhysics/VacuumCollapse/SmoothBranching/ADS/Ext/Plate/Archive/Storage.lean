module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive.Ledger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Prism
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# The brick store

Complete the decoding rules for supporting fields. After reading
the continuous, bounded and periodic data from the archive and
filtering, we rehang to the appropriate degree in momentum.
Also the reverse operation: how to put fields in the store
so that immediately decoding will give exactly what we began
with. There is a little room in widths in both directions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

variable [Zoom]

structure Tile (n : ℕ) (w : ℝ) (ν m : K) (f : Fn K) : Prop where
  nonneg : 0 ≤ w
  degree : Degree n f
  hol : ∀ z ∈ band, Hol f (disc w z)
  lifts : LiftsOn f band
  paid : Paid (-w) f
  time : Time ν f
  spin : Spin m f

variable {w : ℝ} {ν m : K} {f : Fn K}

theorem Tile.panel (h : Tile 1 w ν m f) : Panel w ν m f :=
  ⟨⟨h.nonneg, degree_one.mp h.degree, h.hol, h.lifts, h.paid⟩, h.time, h.spin⟩

theorem Tile.shade (h : Tile 0 w ν m f) : Shade w ν m f :=
  ⟨⟨h.nonneg, degree_zero.mp h.degree, h.hol, h.lifts, h.paid⟩, h.time, h.spin⟩

theorem Panel.tile (h : Panel w ν m f) : Tile 1 w ν m f :=
  ⟨h.regular.nonneg, degree_one.mpr h.regular.conic, h.regular.hol,
    h.regular.lifts, h.regular.paid, h.time, h.spin⟩

theorem Shade.tile (h : Shade w ν m f) : Tile 0 w ν m f :=
  ⟨h.regular.nonneg, degree_zero.mpr h.regular.conic, h.regular.hol,
    h.regular.lifts, h.regular.paid, h.time, h.spin⟩

theorem tile_from [ArcTheory] [ElemTheory] (h : Result ν m w f)
    (hw : 0 ≤ w) (l : LiftsOn f sphere) (n : ℕ) :
    Tile n w ν m (rehang n f) where
  nonneg := hw
  degree := degree_rehang _ _
  hol _ hz := hol_rehang n hz hw (h.hol _)
  lifts := (lifts_rehang n l).mono band_subset_slit
  paid := paid_rehang n fun _ _ => h.price _
  time t ht z _ := by
    rw [rehang, snapUnit_shift, len_shift, h.time _ ht]
    rfl
  spin t ht z _ := by
    rw [rehang, rehang, snapUnit, snapUnit, len_rot, ← rot_zoom, h.spin _ ht]

theorem model_tile {r : Hy (Fn ℝ)} (e : ModelsOn f r sphere) (n : ℕ) :
    ModelsOn (rehang n f) (conify n r) band :=
  (models_rehang e n).mono band_subset_slit

namespace Season

variable [Request] [Design] [Forecast] [Block] [Rules] {d : Date} {a : Hall K} {y : Slip}
  (s : Season d a y)
include s

abbrev warehouse (d : Date) (y : Slip) (m : K) (M : Hy ℝ) :=
  Stock (limit y.X) y.time.inherited m (limit d.slip.X) d.slip.time.inherited M

theorem main_stock (i : Ev (Integral d.hall.mz)) : warehouse d y a.mz d.hall.mz :=
  ⟨pow_pos s.pos _, s.time_pos, s.X.pow _, s.nu,
    ⟨s.mz, fun e => (s.mz_pos.ne' e).elim⟩, i⟩

theorem axis_stock : warehouse d y 0 (fun [UIdx] => 0) :=
  ⟨pow_pos s.pos _, s.time_pos, s.X.pow _, s.nu,
    ⟨Reads.zero, fun _ => .of_forall rfl⟩, .of_forall ⟨0, by simp⟩⟩

theorem shelves : Refining (width y 82) (limit y.X) (limit d.slip.X) d.slip.X (mesh d.slip.X) where
  price := (s.power 81).price.mono (by unfold width; price [y.pos])
  bound := s.X.pow _
  moderate := s.X.moderate
  large c := by
    apply (Reads.real c).ev_lt s.X
    have h := ((Price.real c).high (neg_lt_zero.mpr y.pos)).abs_lt s.exact.low
    exact (le_abs_self _).trans_lt (by rwa [abs_of_pos s.pos] at h)
  mesh := ⟨mesh y.X, inv_pos.mpr (pow_pos s.pos _),
    (s.X.pow _).inv (pow_ne_zero _ s.pos.ne'), neg_neg (width y 82) ▸ (s.power 82).inv⟩

variable {M : Hy ℝ} [FilterTheory]

abbrev raw (d : Date) (M : Hy ℝ) (g : Hy (Fn ℝ)) :=
  Ev (Brick (limit d.slip.X) d.slip.time.inherited M g)

theorem write {n : ℕ} (k : warehouse d y m M) (b : Tile n (width y 80) y.time.inherited m f) :
    ∃ g : Hy (Fn ℝ), raw d M g ∧ ModelsOn f (rinse n d.slip.X g) band := by
  have v (z) (hz : z ∈ band) : |f z| ≤ limit y.X := by
    rw [← abs_of_pos k.pos]
    exact (((b.paid z hz).high (by unfold width; price [y.pos])).abs_lt (s.power 81).low).le
  obtain ⟨g, r, j⟩ := k.file ⟨v, b.lifts, b.time, b.spin⟩
  have e := s.shelves.recover j r b.nonneg (by unfold width; price [y.pos]) b.hol
  refine ⟨g, j, fun z hz _ hr => ?_⟩
  rw [← b.degree.rehang_eq (band_subset_slit hz)]
  exact model_tile (e.mono sphere_subset_band) n hz hr

variable [TransferTheory] [ArcTheory] [ElemTheory]

theorem read (k : warehouse d y m M) {g : Hy (Fn ℝ)} (j : raw d M g) (n : ℕ) :
    ∃ f, Tile n (width y 82) y.time.inherited m f ∧ ModelsOn f (rinse n d.slip.X g) band := by
  obtain ⟨_, e, r⟩ := s.shelves.ingress k j
  have e' := e.mono (Set.subset_univ sphere)
  exact ⟨_, tile_from r (mul_nonneg y.pos.le (Nat.cast_nonneg _)) e'.lifts n, model_tile e' n⟩

theorem store (i : Ev (Integral d.hall.mz)) : Store d a y where
  read {x} h := by
    have k := s.main_stock i
    obtain ⟨f0, h0, e0⟩ := s.read k (g := x.far) (h.mono (fun b => b.far)) 0
    obtain ⟨f1, h1, e1⟩ := s.read k (g := x.sky) (h.mono (fun b => b.sky)) 0
    obtain ⟨f2, h2, e2⟩ := s.read k (g := x.phase) (h.mono (fun b => b.phase)) 1
    obtain ⟨f3, h3, e3⟩ := s.read k (g := x.graph) (h.mono (fun b => b.graph)) 1
    obtain ⟨f4, h4, e4⟩ := s.read s.axis_stock (g := x.axis) (h.mono (fun b => b.axis)) 1
    exact ⟨⟨f0, f1, f2, f3, f4⟩, Shelf.mono ⟨h0.shade, h1.shade, h2.panel, h3.panel, h4.panel⟩
      (by unfold gauge width; price [y.pos]), e0, e1, e2, e3, e4⟩
  write h := by
    have k := s.main_stock i
    obtain ⟨f0, b0, e0⟩ := s.write k h.far.tile
    obtain ⟨f1, b1, e1⟩ := s.write k h.sky.tile
    obtain ⟨f2, b2, e2⟩ := s.write k h.phase.tile
    obtain ⟨f3, b3, e3⟩ := s.write k h.graph.tile
    obtain ⟨f4, b4, e4⟩ := s.write s.axis_stock h.axis.tile
    refine ⟨⟨f0, f1, f2, f3, f4⟩, ?_, e0, e1, e2, e3, e4⟩
    filter_upwards [b0, b1, b2, b3, b4] with _ r0 r1 r2 r3 r4 using ⟨r0, r1, r2, r3, r4⟩

end Season

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive
