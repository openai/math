module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.RetKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentToneKit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Ret.Energy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Ret.API
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Compare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Force
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Palette
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice

/-!
# Actual conormal waves

The `Undercoat` milestone on one shot.

* Use synthesis of the actual emission channel to obtain an approximate
  solution for the mesh source. Retarded estimates: on the required slab;
  with demodulation on the outgoing side; plots varying low data;
  plots tuning mode and payload.
* Stability in mesh representation gives shift covariance and
  (by linearity in drive) sharper cost and transfer bounds.

We start with some operations and bounds, in particular those at
the individual pixel level, then use the full geometry starting in
"Retarded launch".
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen

set_option autoImplicit false

public section
noncomputable section

open scoped Dominance Price VDom

open Ep (K l RefTime tplDrive lineScene PrintKit BurstKit ToneKit)
open Canon
open scoped Accelerate

variable [Epoch] {c : Tint} {q : ℋ (Seat c)} {k : ℋ (X 3)} {b : ℋ Glyph}
variable {i : ℋ ℤ} {v : ℋ Low} {m : ℋ Pixel} {x : ℋ (X 4)}

/-! ## Two representations of the forcing -/

@[expose] section
variable [Cur]

/-- Wave operator data; among low inputs, depend on LF only. -/
abbrev air (c : Tint) (v : Low) (i : ℤ) := Ep.printBase c.sender i v.lf

/-- Mesh index with sign. -/
abbrev Dab := Bool × ℕ

def dabs : Finset Dab := Finset.univ ×ˢ mesh

namespace Seat

variable (q : Seat c) (k : X 3) (b : Glyph) (v : Low) (i : ℤ)

/-- Mesh force. -/
abbrev load := q.blend k b (actual c v i)

/-- Conormal density; synthesizes the mesh force. -/
abbrev paint := q.density k b (actual c v i)

/-- Force from this density. -/
abbrev paintLoad := Ret.forcing (q.front k) (q.paint k b v i)

abbrev touch (b : Glyph) (j : Dab) := q.sample k b j.1 j.2

def fee (j : Dab) : ℝ := ell k ^ 3 * q.weight j.2

theorem blend_sum {ι : Type} (b : Glyph) (f : Forces ι) (x : X 4) :
    q.blend k b f x = ∑ j ∈ dabs, q.fee k j • f (q.touch k b j) x := by
  simp only [blend, Finset.smul_sum, smul_smul, dabs, Finset.sum_product]
  rfl

end Seat
end

omit [Epoch] in
theorem dabs_card : K.Bd 1 (dabs.card : ℋ ℝ) := by
  simp only [dabs, Finset.card_product, Finset.card_univ, Fintype.card_bool, Nat.cast_mul,
    Nat.cast_ofNat]
  simpa only [zero_add] using (K.const_bd (2 : ℝ)).mul mesh_card

theorem Shot.fee [Ladder] (s : Shot q k b) (j : ℋ Dab) : K.Bd 1 (q.fee k j) := by
  unfold Seat.fee
  dominance only [s.wide.ell_mag, s.seated.weight_bd j.2, gaps c]

/-! ## Operations on retarded solutions -/

section Solutions

open ShortWave (P)
variable {ι : Type} [Fintype ι] {p p' : ℋ (Wave.LinearEq ι)}
  {u u' f g : ℋ (Ret.WaveField ι)} {d : ℝ}

private theorem sol_sub (hu : Ret.Sol d p f u) (hv : Ret.Sol d p g u') :
    Ret.Sol d p (f - g) (u - u') := by
  obtain ⟨_, a⟩ := hu.reg
  obtain ⟨_, b⟩ := hv.reg
  refine ⟨hu.comp.sub hv.comp, ⟨_, a.sub b⟩, fun x hx => ?_⟩
  refine ((hu.wave x hx).sub (hv.wave x hx)).congr ?_
  evt [Ret.P_sub p (a x hx).uc (b x hx).uc] with h
  rw [sub_sub_sub_comm, ← h]
  rfl

private theorem sol_smul (hu : Ret.Sol d p f u) {r : ℋ ℝ} {a : ℝ} (hr : K.Bd a r) :
    Ret.Sol d p (r • f) (r • u) := by
  obtain ⟨_, h⟩ := hu.reg
  refine ⟨?_, ⟨_, fun x hx => (Gauge.Sym.kconst hr).ksmul (h x hx)⟩, ?_⟩
  · intro x hx hn
    exact hu.comp x hx (fun hz => hn (show K.Negl (r • u x) from by dominance only [hr, hz]))
  intro x hx
  have hz : K.Negl (r • (P p u x - f x)) := by dominance only [hr, hu.wave x hx]
  refine hz.congr ?_
  evt [(h x hx).uc 2 le_top] with reg
  rw [smul_sub, Pi.smul_apply]
  congr 1
  unfold P
  rw [smul_sub, (p x).acc_smul r reg]
  congr 1
  exact (pds_clm (r • ContinuousLinearMap.id ℝ _) [0, 0] reg).symm

private theorem sol_rebase (hu : Ret.Sol d p f u) (hd : 0 ≤ d)
    (hp : ∀ y : ℋ (X 4), Here y → K.Negl (p y - p' y)) :
    Ret.Sol d p' f u := by
  refine ⟨hu.comp, hu.reg, fun x hx => ?_⟩
  obtain ⟨b, h⟩ := hu.reg
  have z : K.Negl ((p x - p' x).acc u x) := by
    intro a
    exact (Ret.acc_sym (Gauge.Sym.kconst (hp x hx.1 (a-b-d-d))) (h x hx) hd).kval.mono (by price)
  refine ((hu.wave x hx).add z).congr (.all ?_)
  intro
  unfold P
  rw [Wave.Coeff.sub_acc]
  abel

end Solutions

/-! ## Air estimates -/

section
variable [PrintKit]

theorem reference_regular (c : Tint) : Base.Regular (Ep.nom c.sender) :=
  (PrintKit.clean_nom c.sender).regular

theorem air_regular (c : Tint) (hv : Low.Good v) (i : ℋ ℤ) :
    Base.Regular (air c v i) :=
  PrintKit.regular _ i hv.lf

theorem line_arc {l : ℋ LF} (hl : Ep.PrintDir l) : LowArc (lineScene l) where
  good _ ht := ⟨PrintKit.line hl ht, fun _ _ _ => Scale.Rapid.zero⟩
  plot := ⟨PrintKit.line_plot hl, fun _ _ _ => Scale.Plots.zero⟩

variable {v : ℋ (ℝ → Low)}

theorem LowArc.air_arc (hv : LowArc v) (c : Tint) (i : ℋ ℤ) (hx : Here x) :
    K.Plot .arc (fun t => (air c (v t) i).pack x) :=
  PrintKit.plot _ i (fun t ht => (hv.good t ht).lf) hv.plot.lf hx

private theorem LowArc.p_arc [Ladder] (hv : LowArc v) (c : Tint) (i : ℋ ℤ) (hx : Here x) :
    K.Plot .arc (fun t => (air c (v t) i).p x) := by
  refine Base.p_plot (fun t ht => air_regular c (hv.good t ht) i) ?_
    (fun _ hy => hv.air_arc c i hy) hx
  intro t ht y hy
  vdom +defeq [PrintKit.close c.sender i (hv.good t ht).lf hy,
    PrintKit.close c.sender i (hv.good 0 Scale.Bd.zero).lf hy]

end

/-! ## Channel estimates -/

section Kernel

variable {ι : Type} [Fintype ι] {f : ℋ (Forces ι)}

private theorem Exhibit.freq (hm : Exhibit q m) : K.Mag c.x m.L :=
  (hm.valid.ok).freq

theorem Exhibit.kernel_sym (hm : Exhibit q m) {d a : ℝ}
    (h : K.Sym c.h d (m.polar.strip (f m)) x) (ha : d + 2*c.x ≤ a) :
    K.Sym c.h a (kernel f m) x :=
  let p : K.Bd (2*c.x) (m.L ^ 2) := by dominance only [hm.freq]
  ((Gauge.Sym.kconst p).ksmul h).kmono (by rwa [add_comm])

theorem Exhibit.kernel_mute (hm : Exhibit q m) (h : K.Negl (f m x)) :
    K.Negl (kernel f m x) := by
  unfold kernel Polar.strip
  dominance only [h, hm.freq, ex_mag (-m.polar.total x)]

theorem kernel_plot {s : PlotKind} {m : ℋ (ℝ → Pixel)} (hp : Pixel.Path s m)
    (h : K.Plot s (fun t => (m t).polar.strip (f (m t)) x)) :
    K.Plot s (fun t => kernel f (m t) x) :=
  (hp.polar.freq.pow 2).smul h

end Kernel

private theorem Exhibit.kernel_arc [ToneKit] {v : ℋ (ℝ → Low)} (hm : Exhibit q m)
    (hv : LowArc v) (i : ℋ ℤ) (hx : Here x) :
    K.Plot .arc (fun t => kernel (actual c (v t) i) m x) :=
  ((Scale.Plot.const_bd hm.freq.1).pow 2).smul
    ((Scale.Plot.const_bd (ex_mag (-m.polar.total x)).1).smul
      ((ToneKit.law hm.valid.ready i m.sign).plot hv.good hv.plot hx))

section
variable [BurstKit]

theorem scene_ok (c : Tint) : Low.Good (scene c) := (BurstKit.scene c.sender).1

theorem standard_drive : LowDrive.Good (-1) tplDrive := (BurstKit.scene true).2

private theorem template : LowDrive.Good (-1000) tplDrive :=
  fun j hj i => (standard_drive j hj i).mono le_rfl (by norm_num)

theorem actual_channel [Ladder] (q : ℋ (Seat c)) (hv : Low.Good v) (i : ℋ ℤ) :
    Channel q 4040 (actual c v i) where
  sym hm _ hx := hm.kernel_sym ((BurstKit.dirty i hm.valid hv).force_sym hx)
    (by price only [gaps c])
  plot hm hp _ hx := kernel_plot hp (Valid.force_plot
    (fun t ht => BurstKit.dirty i (hm t ht).valid hv)
    hp.polar (BurstKit.path i (fun t ht => (hm t ht).valid) hp hv) hx)
  mute hm _ hx no := by
    obtain ⟨_, h⟩ := BurstKit.mute i hm.valid hv hx no
    exact hm.kernel_mute ((BurstKit.dirty i hm.valid hv).force_mute hx h)

end

/-! ## Cheaper tone prices

For late: we use real linearity conditional on the value at one
drive address (determined by the loom). `late_cost`: if drive
growth d, pay d plus a constant (rescale to small drive and use
`cheap`). Then `transfer`: control discrepancy of output by
discrepancy of drive at that address.
-/

private abbrev address (m : Pixel) := (m.base.loom.beam true).spout

namespace Exhibit

variable (hm : Exhibit q m)
include hm

private theorem address_ok (hc : c = .act) (hq : Seated q) :
    Ev (address m ∈ Ep.drives ∧ ∃ s ∈ q.aim.slots, q.aim.loom s = .late (address m)) := by
  subst c
  evt [hm.base, hq.mem, hq.member, hq.sender] with h hj hl hsender
  unfold address
  rw [h]
  rcases Finset.mem_union.mp hl with early | late
  · obtain ⟨_, _, he⟩ := Finset.mem_image.mp early
    rw [← he] at hsender
    contradiction
  · obtain ⟨a, ha, he⟩ := Finset.mem_image.mp late
    rw [show q.blank.loom = .late a from he.symm]
    exact ⟨ha, q.j, hj, he.symm⟩

private theorem real_law [ToneKit] (hc : c = .act) (hv : Low.Good v) (i : ℋ ℤ)
    {a b : ℋ LowDrive} (ha : LowDrive.Good (-1000) a) (hb : LowDrive.Good (-1000) b)
    {r : ℋ ℝ} (hr : K.Modt r)
    (h : Ev (v.drive (address m) i = a (address m) i + r • b (address m) i)) (hx : Here x) :
    K.Negl (actual c v i m x -
      (actual c (v.lf, a) i m x + r • actual c (v.lf, b) i m x)) := by
  have ha' : Low.Good (v.lf, a) := ⟨hv.lf, ha⟩
  have hb' : Low.Good (v.lf, b) := ⟨hv.lf, hb⟩
  have z : K.Modt (Complex.ofReal r) := by dominance only [hr]
  have h' : K.Similar (v.drive (address m) i)
      (a (address m) i + (r : ℂ) • b (address m) i) := by
    simpa only [Complex.coe_smul] using Scale.Similar.of_eq h
  have e := (ToneKit.law hm.valid.ready i m.sign).drive hc ha' hb' hv
    (.all (by intro; rfl)) (.all (by intro; rfl)) z h' hx
  simpa only [Complex.star_def, Complex.conj_ofReal, Complex.coe_smul] using! e

variable [Ladder] [BurstKit]

private theorem cheap (hv : Low.Good v) (hd : c = .act → LowDrive.Good (-2) v.drive)
    (i : ℋ ℤ) (hx : Here x) :
    K.Bd 34 (actual c v i m x) := by
  have h : K.Bd (2+4*8) (ex (-m.polar.total x) • actual c v i m x) :=
    ((BurstKit.dirty_cheap i hm.valid hv hd).force_sym hx).kval
  dominance only [h, ex_mag (-m.polar.total x)]

variable [ToneKit]

private theorem late_cost (hc : c = .act) (hv : Low.Good v) (i : ℋ ℤ)
    {d : ℝ} (h : LowDrive.Good (-d) v.drive) (hx : Here x) :
    K.Bd (d + 34) (actual c v i m x) := by
  let t : ℋ ℝ := K.val ^ d
  have tmag : K.Mag d t := K.pow_mag d
  let a : ℋ LowDrive := t⁻¹ • v.drive
  have ha : LowDrive.Good (-2) a := fun j hj n =>
    ((h j hj n).smul (show K.Bd (-d) (t⁻¹) from by dominance only [tmag])).mono
      le_rfl (by price)
  have ha' : LowDrive.Good (-1000) a :=
    fun j hj n => (ha j hj n).mono le_rfl (by norm_num)

  -- Apply the real drive law with both drives equal to a, scalar t−1.
  have e := hm.real_law hc hv i ha' ha' (r := t - 1) (by dominance only [tmag]) (by
    apply Ev.all
    intro
    rw [sub_smul, one_smul, add_sub_cancel]
    exact (smul_inv_smul₀ (Real.rpow_pos_of_pos K.pos _).ne' _).symm) hx
  simp only [sub_smul, one_smul, add_sub_cancel] at e
  dominance only [e, tmag, hm.cheap (v := (v.lf, a)) ⟨hv.lf, ha'⟩ (fun _ => ha) i hx]

private theorem transfer (hc : c = .act) (hq : Seated q)
    (hv : Low.Good v) (i : ℋ ℤ) {r : ℋ ℝ} (hr : K.Bd 500 r)
    (p : ℝ) (hp : 0 ≤ p)
    (close : ∀ j : ℋ Spout, Ev (∃ s ∈ q.aim.slots, q.aim.loom s = .late j) →
      K.Pays p (v.drive j i - r • tplDrive j i))
    (hx : Here x) :
    K.Bd (34-p) (actual c v i m x - r • actual c (v.lf, tplDrive) i m x) := by
  -- Use a constant drive equal to the address discrepancy.
  let j : ℋ Spout := address m
  have ok := hm.address_ok hc hq
  have hj : Ev (j ∈ Ep.drives) := by evt [ok]; exact ok.1
  let a : ℋ LowDrive := fun _ _ => v.drive j i - r • tplDrive j i
  have ha : LowDrive.Good p a := fun _ _ _ =>
    ((hv.drive j hj i).sub (((standard_drive j hj i).smul hr).mono le_rfl (by norm_num))).renew
      (close j (by evt [ok]; exact ok.2))
  have ha' : LowDrive.Good (-1000) a :=
    fun j hj n => (ha j hj n).mono le_rfl (by price)
  have e := hm.real_law hc hv i ha' template hr.modt
    (.all (by intro; exact (sub_add_cancel _ _).symm)) hx
  vdom [e, hm.late_cost hc (v := (v.lf, a)) ⟨hv.lf, ha'⟩ i (d := -p) (by rwa [neg_neg]) hx]

end Exhibit

/-! ## Retarded launch -/

variable [Ladder] [ShortRoutes] [Ep.Photo] [Anchor] [Ep.TiltKit] [Ep.SightKit]
  [PrintKit]

namespace Shot

variable (s : Shot q k b)
include s

theorem touch {j : ℋ Dab} (hj : Ev (j ∈ dabs)) : Exhibit q (q.touch k b j) :=
  s.sample _ (by evt [hj]; exact (Finset.mem_product.mp hj).2)

theorem setup_nom : Ret.Setup c.x c.h (Ep.nom c.sender).p (q.front k) :=
  let g := (reference_regular c).good
  s.seated.setup s.wide g g (fun _ _ => by simp only [Wave.LinearEq.prin, sub_self]; dominance)

theorem setup (hv : Low.Good v) (i : ℋ ℤ) :
    Ret.Setup c.x c.h (air c v i).p (q.front k) := by
  have a := air_regular c hv i
  have n := reference_regular c
  exact s.seated.setup s.wide a.good n.good (fun _ hx =>
    Base.p_close a n hx ((PrintKit.close _ i hv.lf hx).mono (by norm_num)))

variable [BurstKit] (hv : Low.Good v) (i : ℋ ℤ)
include hv

theorem paint : Ret.Density c.h 4040 (q.front k) (q.paint k b v i) :=
  (actual_channel q hv i).density s

theorem solution : Ret.Sol c.x (air c v i).p (q.paintLoad k b v i) (q.U k b v i) :=
  let f := s.paint hv i
  (s.setup hv i).sol ⟨fun x hx η hη => (f.sym x hx η hη).kmono (by norm_num), f.support⟩

theorem synthesis (hx : Here x) :
    K.Negl (q.paintLoad k b v i x - q.load k b v i x) :=
  (actual_channel q hv i).synth s hx

theorem loaded : Ret.Sol c.x (air c v i).p (q.load k b v i) (q.U k b v i) :=
  {s.solution hv i with
    wave := fun x hx => by vdom [(s.solution hv i).wave x hx, s.synthesis hv i hx.1]}

theorem load_bd (hx : Ret.Slab x) : K.Bd 4041 (q.load k b v i x) := by
  have hp : K.Bd (4040 + 2*c.x) (q.paintLoad k b v i x) :=
    ((s.setup hv i).forcing_priced (s.paint hv i) x hx).kval
  vdom [hp, s.synthesis hv i hx.1, gaps c]

private theorem priced : Ret.Priced c.x 5000 (q.U k b v i) :=
  fun x hx => ((s.setup hv i).toGood.price (by price only [gaps c]) (s.loaded hv i)
    (fun _ hy => s.load_bd hv i hy) x hx).kmono (by price only [gaps c])

private theorem free (hx : Ret.Out x) :
    K.Negl (ShortWave.P (air c v i).p (q.U k b v i) x) := by
  have e : K.Negl (q.paintLoad k b v i x) := (s.setup hv i).forcing_out (s.paint hv i) hx
  vdom [(s.solution hv i).wave x hx.slab, e]

private theorem outgoing (hx : Ret.Out x) : K.Sym c.h 5000 (q.H k b v i) x :=
  ((s.setup hv i).outgoing (s.paint hv i) (s.solution hv i) hx
    ((actual_channel q hv i).density_cap s ((s.setup hv i).patch_screen hx.1))).1.kmono
    (by norm_num)

end Shot

/-! ## Plots -/

variable [BurstKit]

/-- Simultaneously vary wavelength, direction and payload. Only density
values near resonance come into play here, so the plot hypotheses for
density don't have to negotiate moving cutoffs. -/
theorem Seated.tune_out (hq : Seated q)
    {m : PlotKind} {k : ℋ (ℝ → X 3)} (hk : Tune q.page m k)
    {b : ℋ (ℝ → Glyph)} (hb : InkPath c m b)
    (hv : Low.Good v) (i : ℋ ℤ) (hx : Ret.Out x) :
    K.Plot m (fun t => q.H (k t) (b t) v i x) := by
  have s (t : ℋ ℝ) (ht : K.PlotDom m t) : Shot q (k t) (b t) :=
    ⟨hq, hk.wide t ht, hb.unit t ht⟩
  obtain ⟨_, hd, shift⟩ := hq.ray_shift hk
  exact Ret.outgoing_plot (u := fun t => q.U (k t) (b t) v i)
    (fun t ht => ⟨(s t ht).setup hv i, (s t ht).paint hv i, (s t ht).solution hv i⟩)
    (fun _ hx _ hη =>
      (actual_channel q hv i).density_plot hq hk hb hx (hη.fine (by price only [gaps c])))
    (fun x hx => .const_bd ((air_regular c hv i).good.sym x hx).kval)
    (fun _ _ => Ev.all ⟨rfl, rfl⟩)
    hk.ell_plot hk.inv_plot (fun _ hx => hk.phase_plot hx) (fun _ hx => hq.b_inv_plot hk hx)
    (fun _ hx _ ha => hq.ray_plot hk hx ha) hd shift hx

section
variable [ToneKit] {v : ℋ (ℝ → Low)}

private theorem Shot.paint_arc (s : Shot q k b) (hv : LowArc v) (i : ℋ ℤ)
    {p : ℋ (X 4 × ℝ)} (hp : Here p.1) :
    K.Plot .arc (fun t => q.paint k b (v t) i p) := by
  have step (σ : ℋ Bool) : K.Plot .arc (fun t => q.strip k b (actual c (v t) i) σ p) := by
    have raw : K.Plot .arc (fun t => q.seed k b (actual c (v t) i) σ p) := by
      simp only [Seat.seed]
      by_cases h : Ev (window (q.slider k σ p) = 0)
      · exact Scale.Plot.zero.congr (fun _ _ => by evt [h]; rw [h, zero_smul])
      exact (Scale.Plot.const_bd (window_bd _)).smul
        ((s.pix σ (s.inside (Ev.not_iff.mpr h))).kernel_arc hv i hp)
    refine raw.congr_negl (fun t ht => ?_)
    vdom [((actual_channel q (hv.good t ht) i).reconstruct s σ hp).2]
  simp only [Seat.paint, Seat.density, Fintype.sum_bool]
  exact (step true).add (step false)

theorem Shot.U_arc (s : Shot q k b) (hv : LowArc v) (i : ℋ ℤ) (hx : Ret.Slab x) :
    K.Plot .arc (fun t => q.U k b (v t) i x) :=
  Ret.launch_plot (m := .arc) (u := fun t => q.U k b (v t) i) (fun t ht =>
      ⟨s.setup (hv.good t ht) i, s.paint (hv.good t ht) i, s.solution (hv.good t ht) i⟩)
    (fun _ hy _ _ => s.paint_arc hv i hy) (fun _ hy => hv.p_arc c i hy) hx

end

/-! ## Stability, via the mesh -/

namespace Shot
variable (s : Shot q k b)
include s

/-- Two runs (possibly different emission epochs) with the same
wave coefficients up to negligible terms. Tone discrepancy controls
output discrepancy by energy on the slab. -/
private theorem stability (hv : Low.Good v)
    {v' : ℋ Low} (hv' : Low.Good v') {i' : ℋ ℤ} {r : ℋ ℝ} (hr : K.Bd 500 r)
    (ha : ∀ x : ℋ (X 4), Here x → K.Negl ((air c v' i').p x - (air c v i).p x))
    {d : ℝ} (hf : ∀ m : ℋ Pixel, Exhibit q m → ∀ x : ℋ (X 4), Here x →
      K.Bd d (actual c v i m x - r • actual c v' i' m x)) :
    (∀ x : ℋ (X 4), Ret.Slab x → K.Bd (d+5) (q.U k b v i x - r • q.U k b v' i' x)) ∧
    (∀ x : ℋ (X 4), Ret.Out x → K.Sym c.h (d+5) (q.H k b v i - r • q.H k b v' i') x) := by
  -- Source discrepancy by summing over mesh; then wave by energy.
  have diff (x : ℋ (X 4)) (hx : Ret.Slab x) :
      K.Bd (1+(1+d)) (q.load k b v i x - r • q.load k b v' i' x) := by
    simp only [Seat.load, Seat.blend_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine dabs_card.hsum (fun j hj => ?_)
    refine ((s.fee j).smul (hf _ (s.touch hj) x hx.1)).congr ?_
    exact Ev.all (by intro; rw [smul_sub, smul_comm r])
  have budgets : 2*l ≤ c.h ∧ l ≤ c.x ∧ 0 ≤ c.x ∧ 1+(1+d) + 10*c.x ≤ d+5 :=
    by price only [gaps c]
  obtain ⟨nh, slow, pos, pay⟩ := budgets
  have sub := sol_sub (s.loaded hv i)
    (sol_smul (sol_rebase (s.loaded hv' i') pos ha) hr)
  have bound (x : ℋ (X 4)) (hx : Ret.Slab x) :
      K.Bd (d+5) (q.U k b v i x - r • q.U k b v' i' x) :=
    ((s.setup hv i).toGood.price slow sub diff x hx).kval.mono pay
  -- On outgoing region, combine value estimate with cap control via interpolation.
  refine ⟨bound, fun x hx => Ret.renew (b := 500+5000) ?_ ?_⟩
  · intro y hy
    have h := hx.near nh hy
    exact ((s.outgoing hv i h).kmono (by norm_num)).sub
      ((Gauge.Sym.kconst hr).ksmul (s.outgoing hv' i' h))
  · intro y hy
    have e := bound y (hx.near nh hy).slab
    have t := ex_mag (-((q.front k).L * (q.front k).phase y))
    refine Scale.Bd.congr ((t.1.smul e).mono (by simp)) ?_
    simp only [Pi.sub_apply, Pi.smul_apply, Seat.H, Ret.demod]
    exact Ev.all (by intro; rw [smul_sub, smul_comm r]; rfl)

private theorem sync [ToneKit] {v v' : ℋ Low} (hv : Low.Good v) (hv' : Low.Good v')
    {τ : RefTime} (lf : τ.Agrees Ep.lfView v.lf v'.lf)
    (drive : c = .act → LowDrive.Sync τ v.drive v'.drive)
    {i : ℋ ℤ} (hi : τ.has (Ep.mark i))
    {x : ℋ (X 4)} (hx : Ret.Slab x) :
    K.Negl (q.U k b v i x - q.U k b v' (i + τ.epochs) x) := by
  intro d
  have tone (m : ℋ Pixel) (hm : Exhibit q m) (y : ℋ (X 4)) (hy : Here y) :
      K.Bd (d-5) (actual c v i m y - (1 : ℝ) • actual c v' (i + τ.epochs) m y) := by
    simp only [one_smul]
    exact (ToneKit.law hm.valid.ready i m.sign).sync hv hv' hi lf drive hy _
  have base (y : ℋ (X 4)) (hy : Here y) := Base.p_congr (air_regular c hv i)
    (air_regular c hv' (i + τ.epochs))
    (fun _ => PrintKit.agrees _ hv.lf hv'.lf lf hi) hy
  simpa only [one_smul, sub_add_cancel] using
    (s.stability hv hv' (by dominance only) (fun y hy => by vdom [base y hy]) tone).1 x hx

end Shot

variable [ToneKit]

theorem Shot.undercoat (s : Shot q k b) : Undercoat q k b where
  sol := s.loaded
  reg := s.priced
  homogeneous hv i _ hx := s.free hv i hx
  sym hv i _ hx := s.outgoing hv i hx
  plot hv i _ hx := s.U_arc hv i hx
  sync := s.sync
  cost {v} hv i d _ h x hx := by
    have f (m : ℋ Pixel) (hm : Exhibit q m) (y : ℋ (X 4)) (hy : Here y) :
        K.Bd (d+34) (actual c v i m y - (0 : ℝ) • actual c v i m y) := by
      simp only [zero_smul, sub_zero]
      rcases h with h | ⟨hc, rfl⟩
      · exact hm.late_cost h.1 hv i h.2 hy
      · rw [zero_add]
        exact hm.cheap hv (fun he => (hc he).elim) i hy
    have e := (s.stability hv hv Scale.Bd.zero
      (by simp only [sub_self]; exact fun _ _ => Scale.Negl.zero) f).2 x hx
    simp only [zero_smul, sub_zero] at e
    exact e.kmono (by price)
  transfer hc v hv i r hr p hp close x hx := by
    have e := (s.stability hv (v' := (v.lf, tplDrive)) ⟨hv.lf, template⟩ hr
      (by simp only [air, Low.lf, sub_self]; exact fun _ _ => Scale.Negl.zero)
      (fun _ hm _ hy => hm.transfer hc s.seated hv i hr p hp close hy)).2 x hx
    exact e.kmono (by price)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen
