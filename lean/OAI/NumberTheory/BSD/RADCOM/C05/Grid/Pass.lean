module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Approximation
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.UL
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Complete

/-!
# Passing to ultralimits with a shift

`Grid.passed`: the grid obtained by first passing to a pointwise ultralimit
and then shifting widths by `-g`.
`Grid.Passes` is the requisite pre-limit condition:
length convergence to capacity at the effective width.
`Grid.PassesAll` for all-face diagrams.

Changing to another ultrafilter mapping to this one preserves volume,
by passage to the limit of test lengths.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Grid

open Sheet Filter Topology

variable {T : Tower} {C : Sheet} {k : Kinds}
  {U V : Ultrafilter ℕ} {W : ℕ → Grid T C} {s : Shape k} {rw : Bool}
  {F : Face} {g A : HMat ℕ}

section

variable [C.Length] [C.Linear KB]
  (U) (W) (s) (rw) (g)

structure Passes : Prop where
  valid : s.Valid rw g
  regular (i) : (W i).Regular (s.dom rw)
  cuts (i) : (W i).Cuts (s.dom rw)
  rk {F : Face} {A : HMat ℕ} : s.Node F → s.Valid rw A →
    Tendsto (fun i => ((W i).X F A).rk) U (𝓝 (s.cap F (A+g)))

structure PassesAll : Prop where
  valid : s.Valid rw g
  regular (i) : (W i).Regular (s.all rw)
  cuts (i) : (W i).Cuts (s.all rw)
  rk {F : Face} {A : HMat ℕ} : s.IsFace F → s.Valid rw A →
    Tendsto (fun i => ((W i).X F A).rk) U (𝓝 (s.cap F (A+g)))

end

variable [C.Length]

def passed [UPTheory] (U : Ultrafilter ℕ) (W : ℕ → Grid T C) (g : HMat ℕ) :
    Grid T (UP U (fun _ => C)) :=
  (ul U W).shift (-g)

theorem len_shift (τ : ResTest) (Z : Grid T C) (A B) :
    τ.len (Z.shift B) A = τ.len Z (B+A) := rfl

variable [C.Linear KB]

theorem PassesAll.passes (p : PassesAll U W s rw g) : Passes U W s rw g where
  valid := p.valid
  regular i := (p.regular i).restrict (s.dom_le_all rw)
  cuts i := (p.cuts i).restrict (s.dom_le_all rw)
  rk hf := p.rk hf.face

theorem Passes.fits (p : Passes U W s rw g) : Fits U W (s.dom rw) :=
  fits_of_typed (s.dom_closed rw) (.of_forall fun i => (p.regular i).typed)
    (fun _ _ hf ha => .of_tendsto (p.rk hf ha))

theorem PassesAll.fits (p : PassesAll U W s rw g) : Fits U W (s.all rw) :=
  fits_of_typed (s.all_closed rw) (.of_forall fun i => (p.regular i).typed)
    (fun _ _ hf ha => .of_tendsto (p.rk hf ha))

variable {t : ℕ → ℕ}

theorem Passes.pre (p : Passes U W s rw g) (h : Tendsto t V U) :
    Passes V (W ∘ t) s rw g where
  valid := p.valid
  regular _ := p.regular _
  cuts _ := p.cuts _
  rk hf ha := (p.rk hf ha).comp h

variable [UPTheory]

section Lift

variable [T.BasicLaws] [C.Reg]

theorem Passes.isGrid (p : Passes U W s rw g) : (passed U W g).IsGrid s rw 1 where
  toRegular :=
    (p.fits.ul.regular (s.dom_closed rw) (.of_forall p.regular)).shift p.valid.neg.dom_shift
  cuts :=
    (p.fits.ul.cuts (s.dom_closed rw) (.of_forall p.cuts)).shift p.valid.neg.dom_shift
  rk hf ha := by
    have hb := p.valid.neg.add ha
    simpa only [passed, shift_X, one_mul, add_right_comm (-g) _ g,
      neg_add_cancel, zero_add] using tendsto_nhds_unique (p.fits.ul.rk hf hb) (p.rk hf hb)

theorem PassesAll.isAllGrid (p : PassesAll U W s rw g) : (passed U W g).IsAllGrid s rw 1 where
  toRegular :=
    (p.fits.ul.regular (s.all_closed rw) (.of_forall p.regular)).shift p.valid.neg.all_shift
  cuts :=
    (p.fits.ul.cuts (s.all_closed rw) (.of_forall p.cuts)).shift p.valid.neg.all_shift
  rk hf ha := by
    have hb := p.valid.neg.add ha
    simpa only [passed, shift_X, one_mul, add_right_comm (-g) _ g,
      neg_add_cancel, zero_add] using tendsto_nhds_unique (p.fits.ul.rk hf hb) (p.rk hf hb)

end Lift

namespace Passes

variable (p : Passes U W s rw g) {τ : ResTest}
include p

theorem len (v : τ.Valid s.Node) (ha : s.Valid rw A) :
    Tendsto (fun i => τ.len (W i) (-g+A)) U (𝓝 (τ.len (passed U W g) A)) := by
  rw [passed, Grid.len_shift]
  exact ResTest.Valid.len_ul v p.fits.ul (p.valid.neg.add ha)
    (.of_forall fun i => (p.regular i).typed)

theorem len_shift (v : τ.Valid s.Node) (ha : s.Valid rw A) :
    Tendsto (fun i => τ.len (W i) A) U (𝓝 (τ.len (passed U W g) (A+g))) := by
  simpa [add_comm A g] using p.len v (ha.add p.valid)

theorem len_pre (h : Tendsto t V U) (v : τ.Valid s.Node) (ha : s.Valid rw A) :
    τ.len (passed V (W ∘ t) g) A = τ.len (passed U W g) A :=
  tendsto_nhds_unique ((p.pre h).len v ha) ((p.len v ha).comp h)

variable [VolumeTheory] [FreeUl U] [T.Laws] [C.Ab]

theorem vol_pre (h : Tendsto t V U) (hf : s.IsFace F) (ha : s.Valid rw A) :
    (passed V (W ∘ t) g).vol s F A = (passed U W g).vol s F A := by
  let : FreeUl V := FreeUl.of_tendsto h
  obtain ⟨q⟩ := VolumeTheory.exists_tests hf
  exact tendsto_nhds_unique
    ((q.tendsto (p.pre h).isGrid ha).congr (fun n => p.len_pre h (q.valid n) ha))
    (q.tendsto p.isGrid ha)

end Passes

section Normalized

variable (U)

omit [UPTheory] in
theorem passes_of_isGrid (w : ∀ i, (W i).IsGrid s rw 1) : Passes U W s rw 0 where
  valid := .zero
  regular i := (w i).toRegular
  cuts i := (w i).cuts
  rk hf ha := tendsto_const_nhds.congr (fun i => by rw [(w i).rk hf ha, add_zero, one_mul])

variable [VolumeTheory] [FreeUl U] [T.Laws] [C.Ab] [C.Complete] [C.HonestMeets]

theorem vol_passed_ge (w : ∀ i, (W i).IsGrid s rw 1)
    (hf : s.IsFace F) (ha : s.Valid rw A)
    {b : ℕ → ℝ} {l : ℝ} (hb : Tendsto b U (𝓝 l))
    (hle : ∀ i, b i ≤ (W i).vol s F A) :
    l ≤ (passed U W 0).vol s F A := by
  have p := passes_of_isGrid U w
  obtain ⟨q⟩ := VolumeTheory.exists_tests hf
  apply ge_of_tendsto (q.tendsto p.isGrid ha)
  filter_upwards [eventually_ge_atTop (q.threshold A)] with n hn
  have h := p.len_shift (q.valid n) ha
  rw [add_zero] at h
  exact le_of_tendsto_of_tendsto' hb h (fun i => (hle i).trans (q.lower (w i) ha hn))

end Normalized
end OAI.NumberTheory.BSD.RADCOM.C05.Grid
