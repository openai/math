module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymSlope
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Read
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdRibbonPrederiv

/-!
# One chord in contact phase space (implementation)

The Taylor estimate used throughout the comoving analysis. The input is
strong alignment (`Source.read` applied to a scalar residual gives zero), and a
reserve along the chord from the pole. The output controls value and first
derivatives of the residual. Valid with auxiliary parameters, derivative
costs and masks; e.g. the vanishing at the pole need only hold through that
mask.

The comoving estimates in Heart etc. take this abstract result, apply at
appropriate displacement sizes, and convert from contact to homogeneous
Ray phase quantities. Related steps: manuscript F1, H and ESlow.

Guide:
* `Meter` is a symbol estimate setup. `Pack` adds a derivative reserve
  in a second variable; below (`pack_iff`) we identify this with a plain
  symbol bound.
* See `Chord.Aligned.value` and `deriv` for the actual Taylor argument.
  We keep estimates `Keeps` all along the chord. One step (`sym_difference`)
  bounds the increment in terms of partial derivatives and the sizes
  of displacement components. Iterate paying special attention to the
  angular shifts, since angular is the largest displacement. Capture
  vanishing at the axis through order N+1; use the strong alignment,
  including angular velocity jets through degree N. Then `Keeps` gives
  the desired gains (with derivatives in auxiliary variables).
* `Duo` and `Both` are the corresponding structures for estimates
  (without and with a derivative reserve) with a single difference
  between two fields under control.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false

public section

open scoped Accelerate FastAdditive

noncomputable section

open scoped Dominance EO Est

open Source Cyl Gauge Set Filter Topology

/-! ## Measurements with a transverse reserve -/

variable {E F D ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [axE : Axes E ι] [Axes D κ]

/-- Symbol measurement setup. -/
structure Meter (E ι : Type) where
  G : Gauge
  k : ℕ∞
  x : ℋ E
  c : ℋ (ι → ℝ)
  m : Mask ι

namespace Meter
variable (M : Meter E ι)

@[est_unfold] abbrev S (f : ℋ (E → F)) (s : ℋ ℝ) := M.G.Sym M.k f M.x M.c s M.m

/-- Estimates at the moving evaluation point `U`, including the first
`l` derivatives in the transverse variables (the D-slot). -/
structure Pack (l : ℕ) (U : ℋ (E → D)) (f : ℋ (E → D → F)) (s : ℋ ℝ) : Prop where
  uc : UCAt (M.k+l) (Function.uncurry f) (M.x, U M.x)
  bound (w : List κ) : w.length ≤ l → M.S (fun z => pds w (f z) (U z)) s

include axE in
theorem slice {f : ℋ (E → D → F)} {p : ℋ (E × D)} {k l : ℕ∞}
    (hf : UCAt k (Function.uncurry f) p) (w : List κ) (hl : l + w.length ≤ k) :
    UCAt l (fun z => pds w (f z.1) z.2) p := by
  refine (hf.pds (w.map Sum.inr) (by simpa using hl)).congr ?_
  evt [hf w.length (by enat_omega)] with h
  filter_upwards [h.ev_nat] with y hy
  exact pds_right w hy

variable {M} {l : ℕ} {U : ℋ (E → D)} {s : ℋ ℝ}

theorem Pack.lower {f : ℋ (E → D → F)} (h : M.Pack l U f s) {j : ℕ} (hj : j ≤ l) :
    M.Pack j U f s :=
  ⟨h.uc.lower (by enat_omega), fun w hw => h.bound w (hw.trans hj)⟩

theorem Pack.slices {f : ℋ (E → D → F)} (h : M.Pack l U f s)
    (hu : UCAt (M.k+l) U M.x) (j : ℕ) (hj : j ≤ l) :
    Ev (∀ᶠ z in 𝓝 M.x, CAt j (f z) (U z)) := by
  evt [h.uc j (by enat_omega), hu.continuous] with reg cu
  filter_upwards [(tendsto_id.prodMk_nhds cu).eventually reg.ev_nat] with z hz
  exact hz.chain (f := fun y => (z, y)) (by est)

end Meter

/-! ## Taylor along a chord -/

namespace Chord

abbrev Ix := Fin 3 ⊕ Fin 2
abbrev V : Ix := .inl 0
abbrev Y (i : Fin 2) : Ix := .inl i.succ
abbrev P (i : Fin 2) : Ix := .inr i

/-- Displacements measured in three sizes: C for vertical,
A for angular and B for momentum, with C ≤ B ≤ A. -/
@[expose] def size (A B C : ℝ) : Ix → ℝ :=
  Sum.elim (Fin.cons C (fun _ => A)) (fun _ => B)

/-- Size for partials. -/
@[expose] def cost (A B C : ℝ) := size C B A

/-- Sample the chord. -/
@[expose] def stop (U : ℋ (E → Stage)) (t : ℋ ℝ) : ℋ (E → Stage) :=
  fun z => pole + t • (U z - pole)

variable (M : Meter E ι) (c : Config) (U : ℋ (E → Stage))

abbrev UnitSeg (t : ℋ ℝ) := Ev (t ∈ Icc 0 1)

/-- Taylor range. Displacements on scales `size A B C`; the output
sizes are R for value and `cost A B C` for first derivatives. -/
structure Range (R A B C : ℋ ℝ) : Prop where
  many : 1 ≤ c.N
  a1 : M.G.Dom A 1
  ba : M.G.Dom B A
  cb : M.G.Dom C B
  ab : M.G.Dom (A * B) C
  high : M.G.Dom (A ^ (c.N + 1)) C
  ac : M.G.Dom (A*C) R
  bb : M.G.Dom (B*B) R
  rc : M.G.Dom R C
  vert : M.S (fun z => ((U z).1 - focus) 0) C
  ang : M.S (fun z => X.tail ((U z).1 - focus)) A
  mom : M.S (fun z => (U z).2) B

/-- Alignment through measurement mask and reserve along chord. -/
structure Aligned (f : ℋ (E → Stage → ℝ)) (s : ℋ ℝ) : Prop where
  axis : M.S (fun z => Source.read c (f z)) 0
  reserve (t : ℋ ℝ) (ht : UnitSeg t) : M.Pack (c.N+2) (stop U t) f s

@[expose] def Keeps (f : ℋ (E → Stage → ℝ)) (w : List Ix) (s : ℋ ℝ) : Prop :=
  ∀ t : ℋ ℝ, UnitSeg t →
    M.S (fun z => pds w (f z) (stop U t z)) s

variable {M c U} {R A B C s : ℋ ℝ} {f : ℋ (E → Stage → ℝ)} {w : List Ix}

theorem seg0 : UnitSeg 0 := Ev.all (left_mem_Icc.mpr zero_le_one)
theorem seg1 : UnitSeg 1 := Ev.all (right_mem_Icc.mpr zero_le_one)

theorem seg_dom {t : ℋ ℝ} (ht : UnitSeg t) (G : Gauge) : G.Dom t 1 :=
  .of_le (by evt [ht]; simpa [abs_of_nonneg ht.1] using ht.2)

omit axE in
theorem uc_stop {k : ℕ∞} {x : ℋ E} (hu : UCAt k U x) (t : ℋ ℝ) :
    UCAt k (stop U t) x := by
  intro j hj
  evt [hu j hj] with h
  unfold stop
  est

theorem Keeps.finish (h : Keeps M U f w s) :
    M.S (fun z => pds w (f z) (U z)) s := by
  simpa only [stop, one_smul, add_sub_cancel] using h 1 seg1

theorem Keeps.mono {r : ℋ ℝ} (h : Keeps M U f w s) (hr : M.G.Dom s r) :
    Keeps M U f w r :=
  fun t ht => (h t ht).mono hr

private theorem size_y (a b c : ℝ) (i) : size a b c (Y i) = a := by simp [size]

theorem cost_y (a b c : ℝ) (i) : cost a b c (Y i) = c := size_y ..

theorem ix_cases {Q : Ix → Prop} (v : Q V) (y : ∀ i, Q (Y i)) (p : ∀ i, Q (P i)) : ∀ i, Q i
  | .inl j => Fin.cases v y j
  | .inr i => p i

namespace Range

variable (hw : Range M c U R A B C)
include hw

theorem displ : ∀ i, M.S (fun z => Axes.coord i (U z - pole)) (size A B C i) := by
  apply ix_cases
  · exact hw.vert
  · intro i; simp only [size_y]; exact hw.ang.apply i
  · intro i
    change M.S (fun z => (U z).2 i - 0) B
    simpa using hw.mom.apply i

theorem size_dom :
    ∀ i, M.G.Dom (size A B C i) A := by
  apply ix_cases
  · exact hw.cb.trans hw.ba
  · intro i; simp only [size_y]; exact Dom.refl
  · exact fun _ => hw.ba

theorem cost_bound :
    ∀ i, M.G.Dom R (cost A B C i) := by
  apply ix_cases
  · exact hw.rc.trans (hw.cb.trans hw.ba)
  · intro i; simp only [cost_y]; exact hw.rc
  · exact fun _ => hw.rc.trans hw.cb

theorem pays : ∀ i, M.G.Dom (size A B C i * cost A B C i) R := by
  apply ix_cases
  · change M.G.Dom (C*A) R
    dominance only [hw.ac]
  · intro i; simp only [size_y, cost_y]; exact hw.ac
  · exact fun _ => hw.bb

theorem sym : M.S (fun z => U z - pole) A :=
  Sym.of_coord fun i => (hw.displ i).mono (hw.size_dom i)

theorem bounded : M.S U 1 := by
  simpa using (hw.sym.mono hw.a1).add (Sym.fixed pole)

theorem stop {t : ℋ ℝ} (ht : UnitSeg t) :
    M.S (stop U t) 1 :=
  (Sym.fixed pole).add (by simpa using (Sym.const (seg_dom ht M.G)).smul (hw.sym.mono hw.a1))

end Range

namespace Aligned

variable (hf : Aligned M c U f s)
include hf

private theorem keeps (hw : w.length ≤ c.N + 2) :
    Keeps M U f w s :=
  fun t ht => (hf.reserve t ht).bound _ hw

private theorem slices :
    Ev (∀ᶠ z in 𝓝 M.x, CAt (c.N+1) (f z) pole) := by
  have h : M.Pack (c.N+2) (fun _ => pole) f s := by
    have h := hf.reserve 0 seg0
    unfold stop at h
    simpa using h
  simpa using h.slices (.const _) (c.N+1) (by omega)

/-- Pass alignment to a difference (given its reserve). -/
theorem diff {g : ℋ (E → Stage → ℝ)} {r : ℋ ℝ}
    (hg : Aligned M c U g s)
    (hd : ∀ t : ℋ ℝ, UnitSeg t → M.Pack (c.N+2) (stop U t) (f - g) r) :
    Aligned M c U (f - g) r := by
  refine ⟨(hf.axis.sub hg.axis).congr ?_, hd⟩
  evt [hf.slices, hg.slices] with h k
  filter_upwards [h, k] with z hz kz
  exact read_sub c hz kz

private theorem vanish (j : Key c) (perm : j.word.Perm w) :
    M.S (fun z => pds w (f z) pole) 0 := by
  apply (hf.axis.apply j).congr
  evt [hf.slices] with h
  filter_upwards [h] with z reg
  exact ((read_pds c reg j).trans (pds_perm perm
    (reg.lower (by exact_mod_cast j.word_len)))).symm

variable [Fintype ι] (hu : Range M c U R A B C)
include hu

/-- Single step on the chord. -/
private theorem step {r : ℋ ℝ} (zero : ∃ j : Key c, j.word.Perm w)
    (next : ∀ i, ∃ a : ℋ ℝ, Keeps M U f (i::w) a ∧ M.G.Dom (size A B C i * a) r) :
    Keeps M U f w r := by
  intro t ht
  obtain ⟨j, perm⟩ := zero
  have start := (hf.vanish j perm).mono (t := r) Dom.zero
  have lw := perm.length_eq ▸ j.word_len
  have td := seg_dom ht M.G
  have seg (u : ℋ ℝ) (hv : UnitSeg u) : UnitSeg (u*t) := by
    evt [hv, ht]
    exact ⟨mul_nonneg hv.1 ht.1,
      (mul_le_of_le_one_left ht.1 hv.2).trans ht.2⟩
  suffices M.S (fun z => pds w (f z) (stop U t z) - pds w (f z) pole) r by
    simpa only [sub_add_cancel] using this.add start
  refine sym_difference (a := stop U t) (f := fun z => pds w (f z))
    ?_ (UCAt.const pole) ?_ ?_
  · intro u hv
    have hh := hf.reserve _ (seg u hv)
    simp only [stop, add_sub_cancel_left, smul_smul]
    exact Meter.slice hh.uc w (by enat_omega)
  · simp only [stop, add_sub_cancel_left]
    exact ((Sym.const td).smul hu.sym).uc
  · intro u hv i
    obtain ⟨a, hk, hb⟩ := next i
    simp only [stop, add_sub_cancel_left, map_smul, smul_smul]
    refine (((Sym.const td).smul (hu.displ i)).smul (hk _ (seg u hv))).mono ?_
    simpa using hb

/-- Crude step: all read derivatives gain at least a factor A. -/
private theorem crude (zero : ∃ j : Key c, j.word.Perm w) :
    Keeps M U f w (A * s) := by
  refine hf.step hu zero fun i => ?_
  obtain ⟨j, hj⟩ := zero
  exact ⟨s, hf.keeps (by simpa [← hj.length_eq] using j.word_len),
    (hu.size_dom i).mul Dom.refl⟩

/-- Room for a number of further angular steps. -/
private def Room (c : Config) (w : List Ix) (n : ℕ) :=
  ∀ u : List (Fin 2), u.length < n → ∃ j : Key c, j.word.Perm (u.map Y ++ w)

/-- Iterating in angle. -/
private theorem coarse (n : ℕ) (len : w.length ≤ c.N + 2) (room : Room c w n) :
    Keeps M U f w ((|B| + |A| ^ n) * s) := by
  induction n generalizing w with
  | zero =>
    simp only [pow_zero]
    exact (hf.keeps len).mono (by dominance only)
  | succ n ih =>
    have zero := room [] (by simp)
    have len' (i : Ix) : (i::w).length ≤ c.N + 2 := by
      obtain ⟨j, hj : j.word.Perm w⟩ := zero
      simpa [← hj.length_eq] using j.word_len
    refine hf.step hu zero ?_
    apply ix_cases
    · refine ⟨s, hf.keeps (len' _), ?_⟩
      change M.G.Dom (C*s) _
      dominance only [hu.cb]
    · intro i
      have room' : Room c (Y i :: w) n := by
        intro u h
        simpa using room (u ++ [i]) (by simpa)
      refine ⟨_, ih (len' _) room', ?_⟩
      simp only [size_y, pow_succ]
      dominance only [hu.a1]
    · intro i
      refine ⟨s, hf.keeps (len' _), ?_⟩
      change M.G.Dom (B*s) _
      dominance only

omit hf hu in
private theorem pure_key (u : List (Fin 2)) (h : u.length ≤ c.N + 1) :
    ∃ j : Key c, j.word.Perm (u.map Y) :=
  ⟨.pure (AM.counts ⟨u, h⟩), (AM.perm_counts ⟨u, h⟩).map Y⟩

omit hf hu in
private theorem momentum_key (u : List (Fin 2)) (i : Fin 2) (h : u.length ≤ c.N) :
    ∃ j : Key c, j.word.Perm (u.map Y ++ [P i]) :=
  ⟨.angular i (AM.counts ⟨u, h⟩), ((AM.perm_counts ⟨u, h⟩).map Y).append_right _⟩

theorem keeps_v : Keeps M U f [V] (A*s) :=
  hf.crude hu ⟨.vert, .refl _⟩

theorem keeps_p (i : Fin 2) : Keeps M U f [P i] (B*s) := by
  refine (hf.coarse hu (c.N+1) (by simp) ?_).mono ?_
  · intro u h
    exact momentum_key _ _ (by omega)
  · dominance only [hu.high, hu.cb]

theorem keeps_y (i : Fin 2) : Keeps M U f [Y i] (C*s) := by
  refine hf.step hu (pure_key [i] (by simp)) ?_
  apply ix_cases
  · exact ⟨s, hf.keeps (by simp), Dom.refl⟩
  · intro j
    have room : Room c [Y j, Y i] c.N := by
      intro u h
      have l : (u ++ [j, i]).length ≤ c.N + 1 := by
        rw [List.length_append]; exact Nat.add_le_add_right h 1
      simpa using pure_key _ l
    refine ⟨_, hf.coarse hu _ (by simp) room, ?_⟩
    simp only [size_y]
    dominance only [hu.ab, hu.high]
  · intro j
    obtain ⟨k, hk⟩ := momentum_key (c := c) [i] j hu.many
    refine ⟨_, hf.crude hu ⟨k, hk.trans (List.Perm.swap ..)⟩, ?_⟩
    change M.G.Dom (B * _) _
    dominance only [hu.ab]

private theorem keeps_deriv :
    ∀ i, Keeps M U f [i] (cost A B C i * s) := by
  apply ix_cases
  · exact hf.keeps_v hu
  · intro i; simp only [cost_y]; exact hf.keeps_y hu i
  · exact hf.keeps_p hu

/-- Value estimate along one displacement. -/
theorem value : M.S (fun z => f z (U z)) (s*R) := by
  refine Keeps.finish (w := []) (hf.step hu (pure_key [] (by simp)) ?_)
  intro i
  exact ⟨_, hf.keeps_deriv hu i, by dominance only [hu.pays i]⟩

/-- First derivative estimate along one displacement. -/
theorem deriv (i : Ix) :
    M.S (fun z => pd i (f z) (U z)) (s * cost A B C i) :=
  (hf.keeps_deriv hu i).finish.mono (by dominance only)

end Aligned
end Chord

/-! ## Duplicating variables

Turns `Pack` into a single symbol estimate (with duplicate-variable mask),
so all the symbol calculus is available. -/

namespace Meter

/-- Mixed mask: left as measured (including order cutoff), right through l. -/
def both (k : ℕ∞) (m : Mask ι) (l : ℕ) : Mask (ι ⊕ κ) :=
  (m.throughOrder k).pairMask (Mask.limit l)

variable (M : Meter E ι)

/-- Duplicate-variable measurement. -/
@[expose] def dup (l : ℕ) : Meter (E × D) (ι ⊕ κ) where
  G := M.G
  k := M.k + l
  x := (M.x, 0)
  c := Sum.elim M.c 1
  m := both M.k M.m l

variable {M} {l : ℕ} {U : ℋ (E → D)} {f : ℋ (E → D → F)} {s : ℋ ℝ}

/-- Open up around the moving evaluation: external variable z,
fresh variable y in the reserve directions, evaluate at (z, U z + y). -/
@[expose] def openAt (U : ℋ (E → D)) (f : ℋ (E → D → F)) : ℋ (E × D → F) :=
  fun z => f z.1 (U z.1 + z.2)

private theorem open_reg {U : E → D} {g : E → D → F} {x : E} {k : ℕ∞}
    (hu : CAt k U x) :
    CAt k (Function.uncurry g) (x, U x) ↔ CAt k (fun z : E × D => g z.1 (U z.1 + z.2)) (x, 0) := by
  constructor
  · intro h
    rw [← add_zero (U x)] at h
    exact h.chain (x := (x, 0)) (f := fun z : E × D => (z.1, U z.1 + z.2)) (by est)
  · intro h
    rw [← sub_self (U x)] at h
    simpa using! h.chain (x := (x, U x))
      (f := fun z => (z.1, z.2 - U z.1)) (by est)

/-- Reinterpret reserve as a single symbol estimate. -/
theorem pack_iff (hu : UCAt (M.k+l) U M.x) :
    M.Pack l U f s ↔ (M.dup l).S (openAt U f) s := by
  have hl (v : List κ) (hv : v ∈ Mask.limit l) : (v.length : ℕ∞) ≤ l := Nat.cast_le.mpr hv
  simp only [S, dup, both, sym_slices_iff hl, openAt, pds_comp_add_left, add_zero,
    Pi.one_def, List.map_const', List.prod_replicate, one_pow, mul_one]
  constructor
  · intro h
    refine ⟨?_, h.bound⟩
    intro j hj
    evt [hu j hj, h.uc j hj] with a b
    exact (open_reg a).mp b
  · rintro ⟨uc, bnd⟩
    refine ⟨?_, bnd⟩
    intro j hj
    evt [hu j hj, uc j hj] with a b
    exact (open_reg a).mpr b

end Meter

/-! ## Symbol estimates with one difference -/

variable {H J : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup J] [NormedSpace ℝ J]

/-- Ordinary compactness where postcomposition is smooth. -/
@[expose] def Poised (φ : F → H) (x : ℋ F) : Prop :=
  ∃ a, Cv x a ∧ CAt ⊤ φ a

theorem Poised.smooth [FiniteDimensional ℝ F] {φ : F → H} {M : Meter E ι}
    {f : ℋ (E → F)} (hf : M.S f 1) (hp : Poised φ (f M.x)) :
    M.S (fun z => φ (f z)) 1 := by
  obtain ⟨a, cv, reg⟩ := hp
  exact hf.drift.post_smooth_cv cv (reg.lower le_top)

section Slope
variable [CompleteSpace H] {φ : F → H}

variable {M : Meter E ι} {f g : ℋ (E → F)} {r : ℋ ℝ}

private theorem poised_slope (sg : M.S g 1) (hg : Poised φ (g M.x))
    (hd : M.S (fun z => f z - g z) r) (sm : ¬ M.G.Dom (1 : ℋ ℝ) r) :
    Poised (slopeMap φ) (g M.x, f M.x - g M.x) ∧
    Ev ((fun z => φ (f z) - φ (g z)) =ᶠ[𝓝 M.x]
      fun z => slopeMap φ (g z, f z - g z) (f z - g z)) := by
  obtain ⟨a, cv, reg⟩ := hg
  have cd : Cv (f M.x - g M.x) 0 :=
    cv_zero_iff.mpr (by dominance only [sm, hd.val])
  have lim : Cv (g M.x, f M.x - g M.x) (a, 0) := cv.prodMk_nhds cd
  refine ⟨⟨_, lim, CAt.slope_smooth (k := ⊤) (reg.lower le_top)⟩, ?_⟩
  simpa only [add_sub_cancel] using (sg.uc.prod hd.uc).slope_factor lim (reg.lower le_top)
end Slope

namespace Meter

variable (M : Meter E ι)

/-- Pair estimates: size r and extra factor s for the difference. -/
@[estimate f -r]
structure Duo (s : ℋ ℝ) (f : ℋ (Bool → E → F)) (r : ℋ ℝ) : Prop where
  single (i : Bool) : M.S (f i) r
  diff : M.S (fun z => f false z - f true z) (s * r)

namespace Duo
variable {M} {s r u : ℋ ℝ} {f g : ℋ (Bool → E → F)}

theorem mono (h : M.Duo s f r) (hr : M.G.Dom r u) : M.Duo s f u :=
  ⟨fun i => (h.single i).mono hr, h.diff.mono (Dom.refl.mul hr)⟩

theorem congr (h : M.Duo s f r) (e : ∀ i, Ev (g i =ᶠ[𝓝 M.x] f i)) :
    M.Duo s g r := by
  refine ⟨fun i => (h.single i).congr (e i), h.diff.congr ?_⟩
  evt [e false, e true] with h₁ h₂
  exact h₁.sub h₂

theorem refl {f : ℋ (E → F)} (h : M.S f r) : M.Duo s (fun _ => f) r := by
  refine ⟨fun _ => h, ?_⟩
  simp only [sub_self]
  exact Sym.zero

theorem fixed (a : F) : M.Duo s (fun _ _ => a) 1 := refl (.fixed _)

theorem zero : M.Duo s (fun _ _ => (0 : F)) r := refl Sym.zero

theorem add (h : M.Duo s f r) (k : M.Duo s g r) :
    M.Duo s (fun i z => f i z + g i z) r :=
  ⟨fun i => (h.single i).add (k.single i),
    by simpa only [← sub_add_sub_comm] using h.diff.add k.diff⟩

theorem neg (h : M.Duo s f r) :
    M.Duo s (fun i z => -f i z) r :=
  ⟨fun i => (h.single i).neg, by simpa [sub_eq_add_neg, add_comm] using h.diff.neg⟩

theorem sub (h : M.Duo s f r) (k : M.Duo s g r) :
    M.Duo s (fun i z => f i z - g i z) r := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem pair {g : ℋ (Bool → E → H)} (h : M.Duo s f r) (k : M.Duo s g r) :
    M.Duo s (fun i z => (f i z, g i z)) r :=
  ⟨fun i => (h.single i).prodMk (k.single i), h.diff.prodMk k.diff⟩

theorem clm (h : M.Duo s f r) (L : F →L[ℝ] H) :
    M.Duo s (fun i z => L (f i z)) r :=
  ⟨fun i => (h.single i).clm L, by simpa using h.diff.clm L⟩

variable {α : Type}

theorem apply [Fintype α] {f : ℋ (Bool → E → α → F)}
    (h : M.Duo s f r) (j : α) :
    M.Duo s (fun i z => f i z j) r :=
  h.clm (ContinuousLinearMap.proj j)

theorem pi [Fintype α] {f : ℋ (Bool → E → α → F)}
    (h : ∀ j, M.Duo s (fun i z => f i z j) r) :
    M.Duo s f r :=
  ⟨fun i => Sym.pi (fun j => (h j).single i), Sym.pi (fun j => (h j).diff)⟩

theorem bilinear {g : ℋ (Bool → E → H)} (h : M.Duo s f r) (k : M.Duo s g u)
    (L : F →L[ℝ] H →L[ℝ] J) :
    M.Duo s (fun i z => L (f i z) (g i z)) (r*u) := by
  refine ⟨fun i => (h.single i).bilinear (k.single i) L, ?_⟩
  have df := (h.diff.bilinear (k.single false) L).mono (t := s*(r*u)) (by dominance only)
  have dg := ((h.single true).bilinear k.diff L).mono (t := s*(r*u)) (by dominance only)
  simpa only [map_sub, sub_apply, sub_add_sub_cancel] using df.add dg

theorem eval {L : ℋ (Bool → E → F →L[ℝ] H)} (h : M.Duo s L r) (k : M.Duo s f u) :
    M.Duo s (fun i z => L i z (f i z)) (r*u) :=
  h.bilinear k (.id ℝ _)

theorem smul {a : ℋ (Bool → E → ℝ)} (h : M.Duo s a r) (k : M.Duo s f u) :
    M.Duo s (fun i z => a i z • f i z) (r*u) :=
  h.bilinear k (ContinuousLinearMap.lsmul ℝ ℝ)

theorem mul {a b : ℋ (Bool → E → ℝ)} (h : M.Duo s a r) (k : M.Duo s b u) :
    M.Duo s (fun i z => a i z * b i z) (r*u) :=
  h.smul k

variable [FiniteDimensional ℝ F] [CompleteSpace H] {φ : F → H}

/-- Smooth postcomposition. To control a small difference, apply
`slopeMap` as an ordinary smooth function to the arguments. -/
theorem smooth (h : M.Duo s f 1) (hp : ∀ i, Poised φ (f i M.x)) :
    M.Duo s (fun i z => φ (f i z)) 1 := by
  have sm i := (hp i).smooth (h.single i)
  refine ⟨sm, ?_⟩
  by_cases large : M.G.Dom (1 : ℋ ℝ) (s*1)
  · exact ((sm false).sub (sm true)).mono large
  obtain ⟨ps, eq⟩ := poised_slope (h.single true) (hp true) h.diff large
  have ds := ps.smooth ((h.single true).prodMk ((h.single false).sub (h.single true)))
  simpa only [one_mul] using (ds.eval h.diff).congr eq

/-- Four-corner version. To control a small difference of fields,
apply `slopeMap` again (to a Duo). -/
theorem smooth_sub (h : M.Duo s f 1) (k : M.Duo s g 1)
    (hd : M.Duo s (fun i z => f i z - g i z) r)
    (hp : ∀ i, Poised φ (f i M.x)) (kp : ∀ i, Poised φ (g i M.x)) :
    M.Duo s (fun i z => φ (f i z) - φ (g i z)) r := by
  by_cases large : M.G.Dom (1 : ℋ ℝ) r
  · exact ((h.smooth hp).sub (k.smooth kp)).mono large
  have ps i := poised_slope (k.single i) (kp i) (hd.single i) large
  have ds := (k.pair (h.sub k)).smooth fun i => (ps i).1
  simpa only [one_mul] using (ds.eval hd).congr fun i => (ps i).2

/-! ### Algebra and automation for Duo estimates -/

attribute [est_weaken] mono
attribute [est] neg mul smul eval clm
attribute [est 10] apply
attribute [est 1010] fixed

end Duo

namespace Duo

variable {M} {s r t : ℋ ℝ} {f g : ℋ (Bool → E → F)}

@[est] theorem add_max (hf : M.Duo s f r) (hg : M.Duo s g t) :
    M.Duo s (fun i z => f i z + g i z) (max |r| |t|) :=
  (hf.mono (by dominance only)).add (hg.mono (by dominance only))

@[est] theorem sub_max (hf : M.Duo s f r) (hg : M.Duo s g t) :
    M.Duo s (fun i z => f i z - g i z) (max |r| |t|) :=
  (hf.mono (by dominance only)).sub (hg.mono (by dominance only))

@[est 1020] theorem zero' : M.Duo s (fun _ _ => (0 : F)) 0 := zero

variable {α : Type}

@[est 1002] theorem lambda [Fintype α] {f : ℋ (α → Bool → E → F)}
    (hf : ∀ a, M.Duo s (f a) r) :
    M.Duo s (fun i z a => f a i z) r :=
  pi hf

@[est] theorem sum (S : Finset α) {f : ℋ (α → Bool → E → F)}
    (hf : ∀ a ∈ S, M.Duo s (f a) r) :
    M.Duo s (fun i z => ∑ a ∈ S, f a i z) r := by
  refine ⟨fun i => Sym.sum _ fun a h => (hf a h).single i, ?_⟩
  simp only [← Finset.sum_sub_distrib]
  exact Sym.sum _ fun a h => (hf a h).diff

variable {n : ℕ}

theorem finCons {g : ℋ (Bool → E → Fin n → F)}
    (hf : M.Duo s f r) (hg : M.Duo s g r) :
    M.Duo s (fun i z => (Fin.cons (f i z) (g i z) : Fin (n+1) → F)) r := by
  apply pi
  intro a
  induction a using Fin.cases with
  | zero => exact hf
  | succ j => simp only [Fin.cons_succ]; exact hg.apply j

@[est] theorem cons {f : ℋ (Bool → E → ℝ)} {g : ℋ (Bool → E → X n)}
    (hf : M.Duo s f r) (hg : M.Duo s g t) :
    M.Duo s (fun i z => X.cons (f i z) (g i z)) (max |r| |t|) :=
  finCons (hf.mono (by dominance only)) (hg.mono (by dominance only))

@[est] theorem bil {f : ℋ (Bool → E → Mat n)} {g h : ℋ (Bool → E → X n)} {u : ℋ ℝ}
    (hf : M.Duo s f r) (hg : M.Duo s g t) (hh : M.Duo s h u) :
    M.Duo s (fun i z => (f i z).bil (g i z) (h i z)) (r*t*u) := by
  unfold Mat.bil
  est

end Duo

/-! ## Reserve and one difference together -/

structure Both (l : ℕ) (U : ℋ (E → D)) (s : ℋ ℝ)
    (f : ℋ (Bool → E → D → F)) (r : ℋ ℝ) : Prop where
  single (i : Bool) : M.Pack l U (f i) r
  diff : M.Pack l U (f false - f true) (s*r)

variable {M} {s r : ℋ ℝ} {l : ℕ} {U : ℋ (E → D)} {f : ℋ (Bool → E → D → F)}

theorem both_iff (hu : UCAt (M.k+l) U M.x) :
    M.Both l U s f r ↔ (M.dup l).Duo s (fun i => openAt U (f i)) r :=
  ⟨fun h => ⟨fun i => (pack_iff hu).mp (h.single i), (pack_iff hu).mp h.diff⟩,
   fun h => ⟨fun i => (pack_iff hu).mpr (h.single i), (pack_iff hu).mpr h.diff⟩⟩

namespace Both

theorem val (h : M.Both l U s f r) :
    M.Duo s (fun i z => f i z (U z)) r :=
  ⟨fun i => (h.single i).bound [] (by simp),
    h.diff.bound [] (by simp)⟩

theorem of_pd (h : M.Both l U s f r) (hu : UCAt (M.k+l) U M.x)
    (hl : 1 ≤ l) {j : κ} {a : ℋ ℝ}
    (hs : ∀ i, M.S (fun z => pd j (f i z) (U z)) a)
    (hd : M.S (fun z => pd j (f false z - f true z) (U z)) (s*a)) :
    M.Duo s (fun i z => pd j (f i z) (U z)) a := by
  refine ⟨hs, hd.congr ?_⟩
  evt [(h.single false).slices hu 1 hl, (h.single true).slices hu 1 hl] with h₁ h₂
  filter_upwards [h₁, h₂] with z hz hz'
  exact (pd_sub j hz.diff1 hz'.diff1).symm

theorem deriv (h : M.Both l U s f r) (hu : UCAt (M.k+l) U M.x)
    (hl : 1 ≤ l) (j : κ) :
    M.Duo s (fun i z => pd j (f i z) (U z)) r :=
  h.of_pd hu hl (fun i => (h.single i).bound [j] hl) (h.diff.bound [j] hl)

end Both
end Meter

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
