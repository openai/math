module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.Helpers
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BEETop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra

/-!
# Triangular identities and symmetry

We use the top coefficient lemma (`EE.Top`) pointwise, even on
not-necessarily-holomorphic fields. This gives the bridge between the
triangular Picard update and the raw fixed-point equation by projection.
See `Ready.raw_turn_id`.

Other tools: symmetry of through solutions, density, etc.; estimates.

See `Logic.API` for context.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic

set_option autoImplicit false

@[expose] public section

noncomputable section

section

open ZoomCalc Series

variable [Zoom] {α : Type} {ι : α → Type} {σ β : Type}
variable {n : MI σ} {z : Clocks ι × K4} {w : ℝ}

@[simp] theorem mat_pack (g : Meter σ ι) (z) (n) : mat (pack g z) n = g n z := rfl

theorem dxMeter_freeze (g : Meter σ ι) (z) (n) (i) :
    dxMeter i g n z = EE.Spot.dm (freeze (g n) z.1) z.2 i := rfl

theorem dxMeter_dxMeter_freeze (g : Meter σ ι) (z) (n) (i j) :
    dxMeter i (dxMeter j g) n z = EE.Spot.ddm (freeze (g n) z.1) z.2 i j := rfl

theorem dxMeter_excise (i) (n) (g : Meter σ ι) :
    dxMeter i (excise n g) = excise n (dxMeter i g) := by
  apply Series.ext; intro m; funext z
  by_cases he : m = n
  · subst m
    rw [dxMeter_freeze, excise_same, excise_same]
    exact Matrix.ext fun _ _ => difZ_const 0 z.2 _
  · rw [excise_of_ne _ he, dxMeter_freeze, dxMeter_freeze, excise_of_ne _ he]

theorem pack_change (n) (g : Meter σ ι) (z) :
    Change n (mat (pack g z)) (mat (pack (excise n g) z)) (g 0 z) (g n z) where
  agree m hm := by rw [mat_pack, mat_pack, excise_of_ne _ (show m < n from hm).ne]
  head := rfl
  diff := by simp

variable [Finite σ]

section

variable {g : Meter σ ι}

theorem pack_upper_eq_inv (hg : (g 0 z).det ≠ 0) : pack (upper g) z = (pack g z)⁻¹ :=
  (Matrix.inv_eq_right_inv (mul_upper hg)).symm

/-- Affine dependence of upper on same-degree input. -/
theorem upper_eq (hg : (g 0 z).det ≠ 0) (hn : n ≠ 0) :
    upper g n z = remainder upper g n z + EE.linInv (g 0 z)⁻¹ (g n z) := by
  have hg' : (excise n g 0 z).det ≠ 0 := by rwa [excise_of_ne _ hn.symm]
  have h := ((pack_change n g z).inv_mat hn hg.isUnit).diff
  rw [← pack_upper_eq_inv hg, ← pack_upper_eq_inv hg', mat_pack, mat_pack] at h
  rw [remainder_of_ne _ _ hn, ← h, add_sub_cancel]

theorem pack_dens' (hg : (g 0 z).det ≠ 0) (Λ : KC) :
    pack (dens Λ g) z =
    EE.density (C Λ) (point (volume g) z) (pack g z) (pack g z)⁻¹
      (fun i => pack (dxMeter i g) z)
      (fun i j => pack (dxMeter i (dxMeter j g)) z) := by
  rw [pack_dens, pack_upper_eq_inv hg]

private theorem dens_head (Λ : KC) :
    dens Λ g 0 z =
    EE.density Λ (volume g 0 z) (g 0 z) (upper g 0 z)
      (fun i => dxMeter i g 0 z)
      (fun i j => dxMeter i (dxMeter j g) 0 z) := by
  change (pack (dens Λ g) z).map head = _
  rw [pack_dens, EE.map_density, head_apply, C_zero]
  rfl

theorem dens_zero (hg : (g 0 z).det ≠ 0) (Λ : KC) :
    dens Λ g 0 z = Raw.E Λ (freeze (g 0) z.1) z.2 := by
  rw [dens_head, volume_zero hg, upper_zero hg]
  rfl

/-- Triangular identity. -/
theorem dens_add_L (hg : Background w (g 0 z)) (hn : n ≠ 0) (Λ : KC) :
    dens Λ g n z = quad Λ g n z +
      Raw.L Λ (freeze (g 0) z.1) (freeze (g n) z.1) z.2 := by
  have hexc : excise n g 0 z = g 0 z := by rw [excise_of_ne _ hn.symm]
  have hg' : Background w (excise n g 0 z) := hexc.symm ▸ hg
  have hm : EE.IsMetric (g 0 z) := ⟨hg.symmetric, hg.det_ne.isUnit⟩
  have e := volume_sq hg.negative
  have e' := volume_sq hg'.negative
  have hu : IsUnit ((point (volume g) z) 0) :=
    Series.isUnit_iff.mp (isUnit_of_mul_isUnit_left (y := point (volume g) z) (by
      rw [e]
      exact ((unit_mat_iff (pack g z)).mpr hg.det_ne.isUnit).neg))
  rw [← neg_one_mul] at e e'
  have h0 : point (volume g) z 0 = point (volume (excise n g)) z 0 := by
    simp only [point_apply, volume_zero hg.det_ne, volume_zero hg'.det_ne, hexc]
  rw [quad_of_ne _ _ hn, add_comm, ← sub_eq_iff_eq_add, ← mat_pack, ← mat_pack _ z,
    pack_dens' hg.det_ne, pack_dens' hg'.det_ne]
  simp only [dxMeter_excise]
  have h := ((pack_change n g z).density hn hm
    (fun i => pack_change n (dxMeter i g) z)
    (fun i j => pack_change n (dxMeter i (dxMeter j g)) z)
    e e' hu h0 (C Λ)).diff
  rw [C_zero, point_apply, volume_zero hg.det_ne] at h
  exact h

theorem dens_eq [DecidableEq α] [Finite α] (hg : ∀ z, Background w (g 0 z))
    (hs : Clocks.Free Set.univ (g 0)) (hn : n ≠ 0) (Λ : KC) :
    dens Λ g n = quad Λ g n + Raw.lin Λ (freeze (g 0) 0) (g n) := by
  funext z
  rw [dens_add_L (hg z) hn, hs.freeze_eq z.1 0]
  rfl

end

/-! ## Symmetry -/

section

omit [Finite σ]

/-- Symmetry at every point. -/
def Mirror (f : GM ι) : Prop := ∀ z, (f z).IsSymm

variable {f g : GM ι}

namespace Mirror

theorem zero : Mirror (0 : GM ι) := fun _ => rfl

theorem add (hf : Mirror f) (hg : Mirror g) : Mirror (f + g) :=
  fun z => (hf z).add (hg z)

theorem neg (hf : Mirror f) : Mirror (-f) := fun z => (hf z).neg

theorem sub (hf : Mirror f) (hg : Mirror g) : Mirror (f - g) :=
  fun z => (hf z).sub (hg z)

theorem sum {I : Type*} {s : Finset I} {f : I → GM ι} (h : ∀ i ∈ s, Mirror (f i)) :
    Mirror (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem entry (hf : Mirror f) (i j) :
    (fun z => f z j i) = (fun z => f z i j) :=
  funext fun z => (hf z).apply i j

theorem dxMeter {h : Meter σ ι} (hh : Mirror (h n)) (k) : Mirror (dxMeter k h n) := by
  intro z
  refine Matrix.ext fun i j => ?_
  rw [Matrix.transpose_apply, dxMeter_apply, dxMeter_apply, hh.entry i j]

end Mirror

theorem pack_symm_iff (g : Meter σ ι) (z) :
    (pack g z).IsSymm ↔ ∀ n, (g n z).IsSymm := by
  constructor
  · intro h n
    exact Matrix.ext fun i j => congrArg (fun p : Series σ KC => p n) (h.apply i j)
  · intro h
    exact Matrix.ext fun i j => Series.ext fun n => (h n).apply i j

private theorem upper_symm_full [Finite σ] {g : Meter σ ι}
    (h : ∀ m, (g m z).IsSymm) : (upper g n z).IsSymm := by
  have h' : (Series.invMIt n.size (C (g 0 z).det⁻¹) (pack g z)).IsSymm :=
    (((pack_symm_iff g z).mpr h).adjugate).smul _
  refine Matrix.ext fun i j => ?_
  rw [Matrix.transpose_apply, upper_apply, upper_apply, h'.apply i j]

end

theorem upper_symm {g : Meter σ ι}
    (h : ∀ m ≤ n, (g m z).IsSymm) : (upper g n z).IsSymm := by
  classical
  let g' : Meter σ ι := ⟨fun m => if m ≤ n then g m else 0⟩
  have e : ∀ m ≤ n, g m z = g' m z := by
    intro m hm
    simp only [g', ite_eq_left hm]
  rw [upper_local e]
  apply upper_symm_full
  intro m
  simp only [g']
  split
  · exact h _ ‹_›
  · exact rfl

variable [Finite α] [∀ a, Finite (ι a)]

omit [Finite σ] in
theorem dxMeter_comm [RawTheory] [ArcTheory] {g : Meter σ ι}
    (h : UniformZ w (g n)) (i j) :
    dxMeter i (dxMeter j g) n = dxMeter j (dxMeter i g) n := by
  funext z
  refine Matrix.ext fun a b => ?_
  have hv : HolAt (fun x => g n (z.1,x) a b) z.2 :=
    ⟨w, ((uniform_matrix.mp h a b).freeze z.1).hol z.2⟩
  exact hv.difZ_comm (Pi.single i 1) (Pi.single j 1)

private theorem dens_symm_full [RawTheory] [ArcTheory] {g : Meter σ ι}
    (hg : ∀ m, Mirror (g m)) (h : ∀ m, UniformZ w (g m)) (Λ : KC) :
    Mirror (dens Λ g n) := by
  intro z
  refine (pack_symm_iff _ z).mp ?_ n
  rw [pack_dens]
  apply EE.IsSymmJet.density_isSymm
  · exact {
      isSymm := (pack_symm_iff _ z).mpr (fun m => hg m z)
      d_symm := fun i => (pack_symm_iff _ z).mpr (fun m => (hg m).dxMeter i z)
      dd_symm := fun i j => (pack_symm_iff _ z).mpr (fun m => ((hg m).dxMeter j).dxMeter i z)
      comm := by
        intro i j
        have e := Series.ext (fun m => dxMeter_comm (h m) i j)
        rw [e]
    }
  · exact (pack_symm_iff _ z).mpr (fun _ => upper_symm_full (fun m => hg m z))

theorem dens_symm [RawTheory] [ArcTheory] {g : Meter σ ι}
    (hg : ∀ m ≤ n, Mirror (g m)) (h : ∀ m ≤ n, UniformZ w (g m)) (Λ : KC) :
    Mirror (dens Λ g n) := by
  classical
  let g' : Meter σ ι := ⟨fun m => if m ≤ n then g m else 0⟩
  have e : ∀ m ≤ n, g m = g' m := fun _ hm => (ite_eq_left hm).symm
  rw [dens_causal Λ e]
  apply dens_symm_full (w := w)
  · intro m
    simp only [g']
    split
    · exact hg _ ‹_›
    · exact Mirror.zero
  · intro m
    simp only [g']
    split
    · exact h _ ‹_›
    · exact UniformZ.zero

theorem quad_symm [RawTheory] [ArcTheory] {g : Meter σ ι}
    (hg : ∀ m < n, Mirror (g m)) (h : ∀ m < n, UniformZ w (g m)) (Λ : KC) :
    Mirror (quad Λ g n) := by
  by_cases hn : n = 0
  · rw [hn, quad_zero]; exact Mirror.zero
  rw [quad_of_ne _ _ hn]
  apply dens_symm (w := w)
  · intro m hm
    rcases hm.lt_or_eq with hlt | rfl
    · rw [excise_of_ne _ hlt.ne]; exact hg _ hlt
    · rw [excise_same]; exact Mirror.zero
  · intro m hm
    rcases hm.lt_or_eq with hlt | rfl
    · rw [excise_of_ne _ hlt.ne]; exact h _ hlt
    · rw [excise_same]; exact UniformZ.zero

variable [LinearOrder α]

open Clocks

namespace Mirror

variable {f : GM ι}

omit [Finite α] [∀ a, Finite (ι a)] [LinearOrder α] in
theorem limit {u : ℕ → GM ι} (hu : ∀ k, Mirror (u k)) (hl : Convs u f) : Mirror f := by
  intro z
  refine Matrix.ext fun i j => eq_of_price fun p => ?_
  obtain ⟨k,hk⟩ := (hl p).exists
  have he : Price p (u k z j i - f z j i) := hk z j i
  rw [(hu k z).apply] at he
  exact he.sub_symm.sub_trans (hk z i j)

theorem before (h : Mirror f) (s : Set α) : Mirror (before s f) := by
  intro z
  refine Matrix.ext fun i j => ?_
  rw [Matrix.transpose_apply, before_apply_apply, before_apply_apply, h.entry i j]

theorem proj (h : Mirror f) (a : α) : Mirror (proj a f) := by
  rw [proj_eq]
  exact (h.before _).sub (h.before _)

omit [∀ a, Finite (ι a)] [LinearOrder α] [Finite σ] in
theorem stitch {g : Meter σ ι} {y : Threads σ ι}
    (hg : Mirror (g n)) (hy : ∀ a, Mirror (y a n)) : Mirror (stitch g y n) := by
  let := Fintype.ofFinite α
  rw [stitch_apply]
  exact hg.add (sum (fun a _ => hy a))

omit [Finite α] [∀ a, Finite (ι a)] [LinearOrder α] in
theorem eval {g : Meter σ ι} {d} (hg : ∀ m : MI σ, m.size ≤ d → Mirror (g m)) :
    Mirror (g.eval d) :=
  sum (fun m hm => hg m (MI.mem_cap.mp hm))

end Mirror

variable {F : Frame σ β ι} {L : β → Loom ι} {g : β → Meter σ ι}
variable {seed y : β → Threads σ ι} {b : β}

namespace Ready

variable [Theory] (h : Ready F L g seed)
variable (hs : ∀ a y, (F.zone b a).saneY y → Mirror y) (hn : n ∈ F.D)
include h hs hn

theorem fabric_symm (hg : Mirror (g b n)) :
    Mirror ((L b).fabric (g b) (seed b) n) :=
  hg.stitch (fun a => hs a _ (h.sane_Y hn b a))

variable [RawTheory] [ArcTheory]

theorem density_symm (hg : ∀ m ≤ n, Mirror (g b m)) :
    Mirror (dens (L b).Λ ((L b).fabric (g b) (seed b)) n) := by
  apply dens_symm (w := F.w)
  · exact fun m hm => h.fabric_symm hs (h.works.down.mem hn hm) (hg m hm)
  · exact fun _ hm => h.fabric_uniform (h.works.down.mem hn hm) b

theorem corr_symm (hg : ∀ m < n, Mirror (g b m)) :
    Mirror ((L b).corr (g b) (seed b) n) := by
  rw [Loom.corr_apply]
  have through (m) (hm : m < n) := h.works.down.mem hn hm.le
  refine .sub (.before (quad_symm (w := F.w) ?_ ?_ _) _)
    (.before (quad_symm (w := F.w) hg ?_ _) _)
  · exact fun m hm => h.fabric_symm hs (through m hm) (hg m hm)
  · exact fun m hm => h.fabric_uniform (through m hm) b
  · intro m hm
    have hm' := through m hm
    exact h.works.master.ok_uniform hm' (h.ground.fits.ok hm') b

end Ready

/-! ## Cut corrections -/

variable [RawTheory]

section

variable {h g : Meter σ ι}

/-- Nonlinear correction after a partial mean. Contains no linear part
even with waves slower than the cut still present. -/
theorem effective_before (hg : ∀ z, Background w (h 0 z))
    (hs : Free Set.univ (h 0)) (hu : UniformZ w (h n))
    (h0 : h 0 = g 0) {s : Set α} (hm : before s (h n) = g n) (Λ : KC) :
    before s (dens Λ h n) - dens Λ g n = before s (quad Λ h n) - quad Λ g n := by
  by_cases hn : n = 0
  · subst n
    have hfree : Free s (dens Λ h 0) :=
      (dens_free Λ (fun _ hle => (nonpos_iff_eq_zero.mp hle).symm ▸ hs)).mono (Set.subset_univ _)
    have he : dens Λ h 0 = dens Λ g 0 :=
      dens_causal Λ (fun _ hle => (nonpos_iff_eq_zero.mp hle).symm ▸ h0)
    rw [hfree.before_eq, he, quad_zero, quad_zero, sub_self, before_zero, sub_self]
  have hg' : ∀ z, Background w (g 0 z) := h0 ▸ hg
  rw [dens_eq hg hs hn, dens_eq hg' (h0 ▸ hs) hn, h0, before_add,
    hu.before_lin, hm, add_sub_add_right_eq_sub]

/-- Density projected to one axis. -/
theorem proj_dens (hg : ∀ z, Background w (h 0 z))
    (hs : Free Set.univ (h 0)) (hu : UniformZ w (h n))
    (Λ : KC) (a : α) :
    proj a (dens Λ h n) = proj a (quad Λ h n) + Raw.lin Λ (freeze (h 0) 0) (proj a (h n)) := by
  by_cases hn : n = 0
  · subst n
    have hfree : Free Set.univ (dens Λ h 0) :=
      dens_free Λ (fun _ hle => (nonpos_iff_eq_zero.mp hle).symm ▸ hs)
    rw [(hfree a trivial).proj_eq_zero, quad_zero, proj_zero, (hs a trivial).proj_eq_zero,
      Raw.lin_zero, add_zero]
  rw [dens_eq hg hs hn, proj_add, hu.proj_lin]

end

namespace Works

variable (m : Works F L) (hg : Ground F g) (hy : ThreadOK F y) (hn : n ∈ F.D)
include m hg hy hn

theorem effective_id (b) :
    before Set.univ (dens (L b).Λ (stitch (g b) (y b)) n) =
      dens (L b).Λ (g b) n +
        (before Set.univ (quad (L b).Λ (stitch (g b) (y b)) n) -
          before Set.univ (quad (L b).Λ (g b) n)) := by
  have hfree : Free Set.univ (quad (L b).Λ (g b) n) :=
    quad_free _ (fun _ hlt => hg.slow (m.down.mem hn hlt.le) b)
  rw [hfree.before_eq, add_comm, ← sub_eq_iff_eq_add]
  apply effective_before _ _ (m.uniform_stitch hg hy hn b) (hy.stitch_zero b _) (hg.mean_stitch hy hn b)
  · rw [hy.stitch_zero]
    exact hg.star b
  · rw [hy.stitch_zero]
    exact hg.slow m.down.zero b

theorem proj_id (b a) :
    proj a (dens (L b).Λ (stitch (g b) (y b)) n) =
      proj a (quad (L b).Λ (stitch (g b) (y b)) n) +
        Raw.lin (L b).Λ (freeze (g b 0) 0) (y b a n) := by
  rw [proj_dens _ _ (m.uniform_stitch hg hy hn b), hy.stitch_zero, hg.proj_stitch hy hn]
  · rw [hy.stitch_zero]
    exact hg.star b
  · rw [hy.stitch_zero]
    exact hg.slow m.down.zero b

end Works

theorem Ready.raw_turn_id (h : Ready F L g seed) (hy : ThreadOK F y) (hn : n ∈ F.D) (b a) :
    (L b).turn (g b) (seed b) (y b) a n = (L b).rawTurn (g b) (seed b) (y b) a n := by
  rw [Loom.rawTurn_apply, h.works.proj_id h.ground hy hn]
  by_cases h0 : n = 0
  · subst n
    rw [Loom.turn_zero, quad_zero, proj_zero, h.seed_ok.zero, hy.zero, Raw.lin_zero,
      add_zero, (h.works.linear b a).C_zero, (h.works.linear b a).T_zero, add_zero, sub_self]
  exact (L b).turn_of_ne _ _ _ _ h0

end

section

open ZoomCalc

/-! ## Cost of linearized density

As a bonus of the identification, we can deduce an estimate with little
loss by sticking data in one dummy degree.
-/

variable [Zoom] [ArcTheory] {d p w : ℝ} {Λ : KC}

theorem L_pair {x : K4} (hw : 0 ≤ w) (hΛ : Price (-w) Λ)
    {g g' Y Y' : MF}
    (hg : Hol g (disc w x)) (hg' : Hol g' (disc w x))
    (hb : Background w (g x)) (hb' : Background w (g' x))
    (hp : ∀ y ∈ disc w x, PairPay d (-w) (g y) (g' y))
    (hv : Hol Y (disc w x)) (hv' : Hol Y' (disc w x))
    (hy : ∀ y ∈ disc w x, PairPay d p (Y y) (Y' y)) :
    PairPay d (p - 270*w) (Raw.L Λ g Y x) (Raw.L Λ g' Y' x) := by
  classical
  let t : Tariff Unit := Tariff.cap 1 (p+w-500*w) (500*w)
  have ht : t.Modest w :=
    ⟨Tariff.cap_balanced, hw, by change 20*w ≤ 500*w; linarith⟩
  have base {m} (hm : m ∈ t.D) (hm' : m ≠ 0) : t.base m = p+w := by
    rw [t.base_of_ne hm']
    have hs : m.size = 1 := Nat.le_antisymm hm (MI.size_pos.mpr hm')
    simp only [t, Tariff.cap, Tariff.linear, hs, Nat.cast_one, mul_one, sub_add_cancel]
  let ι := fun _ : Unit => Unit
  let f (g Y : MF) : Meter Unit ι := ⟨fun m => inert (if m = 0 then g else Y)⟩
  have pp {m} (hm : m ∈ t.D) (y) (hy' : y ∈ disc w x) :
      PairPay d (t.base m + -w) (f g Y m (0,y)) (f g' Y' m (0,y)) := by
    simp only [f, inert]
    by_cases he : m = 0
    · simpa only [ite_true, he, t.base_zero, zero_add] using hp y hy'
    · rw [ite_eq_right he, ite_eq_right he, base hm he, add_neg_cancel_right]
      exact hy y hy'
  have hol {g Y : MF} (h : Hol g (disc w x)) (h' : Hol Y (disc w x)) (m) :
      Hol (freeze (f g Y m) 0) (disc w x) := by
    simp only [f, freeze_inert]
    split <;> assumption
  have c : Board.Pair t w d (0,x) (f g Y) (f g' Y') := {
    left := ⟨fun _ => hol hg hv _, by simpa [f, inert], fun hm y hy => (pp hm y hy).left⟩
    right := ⟨fun _ => hol hg' hv' _, by simpa [f, inert], fun hm y hy => (pp hm y hy).right⟩
    diff := fun hm y hy => (pp hm y hy).diff
  }
  let n := MI.basis ()
  have hn : n ∈ t.D := show n.size ≤ 1 from (MI.size_basis ()).le
  have hn' : n ≠ 0 := MI.basis_ne_zero _
  have lin {g Y : MF} (b : Board t w (0,x) (f g Y)) :
      dens Λ (f g Y) n (0,x) - quad Λ (f g Y) n (0,x) = Raw.L Λ g Y x := by
    rw [dens_add_L b.head hn', add_sub_cancel_left]
    simp only [f, freeze_inert, ite_eq_right hn', ite_eq_left]
  rw [← lin c.left, ← lin c.right]
  apply PairPay.sub
  · exact (c.dens ht hΛ hn).mono (by rw [base hn hn']; linarith only [hw])
  · have he : t.reserve = 500*w := rfl
    exact (c.quad ht hΛ hn).mono (by rw [base hn hn', he]; linarith only [hw])

theorem lin_pair [RawTheory] {α : Type} {ι : α → Type} [Finite α] [∀ a, Finite (ι a)]
    (hw : 0 ≤ w) (hΛ : Price (-w) Λ)
    {g g' : MF} {Y Y' : GM ι}
    (hg : UniformZ w g) (hg' : UniformZ w g')
    (hb : ∀ x, Background w (g x)) (hb' : ∀ x, Background w (g' x))
    (hp : Price (-w + d) (g - g'))
    (hv : UniformZ w Y) (hv' : UniformZ w Y')
    (hy : PairPay d p Y Y') :
    PairPay d (p - 270*w) (Raw.lin Λ g Y) (Raw.lin Λ g' Y') := by
  have h (z) : PairPay d (p - 270*w) (Raw.lin Λ g Y z) (Raw.lin Λ g' Y' z) :=
    L_pair hw hΛ (hg.hol _) (hg'.hol _) (hb _) (hb' _)
      (fun x _ => ⟨(hb x).price, (hb' x).price, hp x⟩)
      ((hv.freeze z.1).hol _) ((hv'.freeze z.1).hol _)
      (fun x _ => ⟨hy.left (z.1,x), hy.right (z.1,x), hy.diff (z.1,x)⟩)
  exact ⟨fun z => (h z).left, fun z => (h z).right, fun z => (h z).diff⟩

end

open ZoomCalc

/-! ## Degree support, in particular the first degrees -/

variable {σ : Type} [Finite σ] {n : MI σ} {S : MI σ → Prop}

/-- Degree support compatible with multiplication, through a given degree. -/
structure Span (n : MI σ) (S : MI σ → Prop) : Prop where
  start : S 0
  add {i j} : i+j ≤ n → S i → S j → S (i+j)

/-- Series supported in selected degrees. -/
def Holds (n : MI σ) (S : MI σ → Prop) {R : Type} [Zero R] (f : Series σ R) : Prop :=
  ∀ m ≤ n, ¬ S m → f m = 0

namespace Span

variable (s : Span n S) [Zoom]

private theorem holds_C (a : KC) (s : Span n S) :
    Holds n S (Series.C a) :=
  fun _ _ h => Series.C_ne _ (fun e => h (e.symm ▸ s.start))

private def rel (s : Span n S) : EE.Rel (Series σ KC) (Series σ KC) where
  r _ f _ := Holds n S f
  mono h _ := h
  add h g m hm k := by rw [Series.add_apply, h m hm k, g m hm k, add_zero]
  neg h m hm k := by rw [Series.neg_apply, h m hm k, neg_zero]
  zero _ _ _ := rfl
  one := s.holds_C 1
  half := s.holds_C EE.half
  mul h g m hm k := by
    rw [Series.mul_apply]
    apply Finset.sum_eq_zero
    intro p hp
    by_cases e : S p.1
    · rw [g _ ((MI.snd_le hp).trans hm), mul_zero]
      rw [← MI.mem_split.mp hp] at k hm
      exact fun h' => k (s.add hm e h')
    · rw [h _ ((MI.fst_le hp).trans hm) e, zero_mul]

variable {α : Type} {ι : α → Type} {g : Meter σ ι}

omit [Finite σ] in
theorem dxMeter (h : Holds n S g) (i) : Holds n S (dxMeter i g) := by
  intro m hm k
  funext z
  rw [dxMeter_freeze, h m hm k]
  exact Matrix.ext fun _ _ => difZ_const 0 z.2 _

include s

private theorem mat (h : Holds n S g) (z) :
    s.rel.mat 0 (pack g z) (pack g z) :=
  fun _ _ m hm k => by rw [pack_apply, h m hm k]; rfl

private theorem c (a : KC) :
    s.rel.r 0 (Series.C a) (Series.C a) :=
  s.holds_C a

theorem upper (h : Holds n S g) : Holds n S (upper g) := by
  intro m hm k
  funext z
  refine Matrix.ext fun i j => ?_
  rw [upper_apply]
  exact s.rel.invMIt _ (s.c _) (s.mat h z) i j m hm k

theorem volume (h : Holds n S g) : Holds n S (volume g) := by
  intro m hm k
  funext z
  rw [volume_apply]
  exact s.rel.volMIt _ (s.c _) (s.c _) (s.c _) (s.mat h z) m hm k

theorem dens (h : Holds n S g) (Λ : KC) : Holds n S (dens Λ g) := by
  intro m hm k
  funext z
  refine Matrix.ext fun i j => ?_
  have hv : s.rel.r 0 (point (Logic.volume g) z) (point (Logic.volume g) z) :=
    fun i hi k => congrFun (s.volume h i hi k) z
  rw [dens_apply]
  exact s.rel.density (s.c Λ) hv (s.mat h z) (s.mat (s.upper h) z)
    (fun a => s.mat (dxMeter h a) z)
    (fun a b => s.mat (dxMeter (dxMeter h b) a) z) i j m hm k

end Span

variable [Zoom] {α : Type} {ι : α → Type} {g : Meter σ ι}

theorem quad_no_lower (h : ∀ m < n, m ≠ 0 → g m = 0) (Λ : KC) : quad Λ g n = 0 := by
  by_cases hn : n = 0
  · rw [hn, quad_zero]
  have s : Span n (· = 0) := ⟨rfl, fun _ h g => by rw [h, g, add_zero]⟩
  rw [quad_of_ne _ _ hn]
  refine s.dens ?_ Λ n le_rfl hn
  intro m hm k
  rcases hm.lt_or_eq with hlt | rfl
  · rw [excise_of_ne _ hlt.ne]
    exact h m hlt k
  · exact excise_same ..

theorem remainder_upper_no_lower (h : ∀ m < n, m ≠ 0 → g m = 0) :
    remainder upper g n = 0 := by
  by_cases hn : n = 0
  · rw [hn, remainder_zero]
  have s : Span n (· = 0) := ⟨rfl, fun _ h g => by rw [h, g, add_zero]⟩
  rw [remainder_of_ne _ _ hn]
  refine s.upper ?_ n le_rfl hn
  intro m hm k
  rcases hm.lt_or_eq with hlt | rfl
  · rw [excise_of_ne _ hlt.ne]
    exact h m hlt k
  · exact excise_same ..

private theorem empty_lower (g : Meter σ ι) (i : σ) :
    ∀ m < MI.basis i, m ≠ 0 → g m = 0 := by
  intro m hm hne
  have k := MI.size_lt_size hm
  rw [MI.size_basis] at k
  exact (hne (MI.size_eq_zero.mp (Nat.lt_one_iff.mp k))).elim

theorem quad_basis (Λ : KC) (g : Meter σ ι) (i : σ) : quad Λ g (MI.basis i) = 0 :=
  quad_no_lower (empty_lower _ _) _

theorem dens_basis [DecidableEq α] [Finite α] {w : ℝ} (i : σ)
    (hg : ∀ z, Background w (g 0 z)) (hs : Clocks.Free Set.univ (g 0)) (Λ : KC) :
    dens Λ g (MI.basis i) = Raw.lin Λ (freeze (g 0) 0) (g (MI.basis i)) := by
  rw [dens_eq hg hs (MI.basis_ne_zero i), quad_basis, zero_add]

theorem upper_basis (i : σ) {z} (hg : (g 0 z).det ≠ 0) :
    upper g (MI.basis i) z = EE.linInv (g 0 z)⁻¹ (g (MI.basis i) z) := by
  rw [upper_eq hg (MI.basis_ne_zero i), remainder_upper_no_lower (empty_lower _ _),
    Pi.zero_apply, zero_add]

theorem Loom.corr_basis [Finite α] [∀ a, Finite (ι a)] [LinearOrder α]
    (l : Loom ι) (g : Meter σ ι) (s : Threads σ ι) (i : σ) :
    l.corr g s (MI.basis i) = 0 := by
  rw [corr_apply, quad_basis, quad_basis, sub_self]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic
