module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.PinProof.Turn

/-!
# J, soft: warp

Finish the proof of `Kick` and `Pins` with the gauge solver on the belt.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.PinProof

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

section
open scoped XPay
variable [Zoom]

variable [Request] [Design] [Forecast]
variable {s : Stage} {G H : Rest} {w p δ : ℝ} {u : Motion} {l : Label}
variable {D R : Type} [Reps D R] {U : Set D}

variable {X Y : K4}

/-! ## Taper -/

def taper (s : Stage) (X : K4) : KC :=
  ((K.smoothTransition (4 + lane s X) * K.smoothTransition (4 - lane s X) : K) : KC)

theorem price_taper (s : Stage) (X) : Price 0 (taper s X) :=
  ((Price.smoothTransition _).mul (Price.smoothTransition _) |>.mono (by norm_num)).ofK

theorem taper_inner (h : |lane s X| ≤ 3) : taper s X = 1 := by
  rw [abs_le] at h
  rw [taper,K.smoothTransition.one_of_one_le (by linarith),
    K.smoothTransition.one_of_one_le (by linarith),mul_one]
  simp

theorem taper_outer (h : taper s X ≠ 0) : |lane s X| < 4 := by
  rw [abs_lt]
  constructor
  · by_contra! j
    exact h (by rw [taper,K.smoothTransition.zero_of_nonpos (by linarith), zero_mul]; simp)
  · by_contra! j
    exact h (by rw [taper,K.smoothTransition.zero_of_nonpos (a := 4 - _) (by linarith), mul_zero]; simp)

theorem radial_lane (g : Grid s.ξ w) (hx : |lane s X| ≤ 5) :
    Price 0 (X 2) :=
  g.price_slope_iff.mp ((Price.ofNat 5).of_abs_le (hx.trans (le_abs_self _)))

theorem drift_lane (g : Grid s.ξ w) (hx : |lane s X| ≤ 5)
    (hy : Y ∈ disc w X) : |lane s Y| ≤ |lane s X| + 1 := by
  have p : Price (0-w) (Soft.slope s.ξ X) :=
    (g.price_slope_iff.mpr (radial_lane g hx)).mono (sub_nonpos.mpr g.nonneg)
  have h := g.disc_subset_box le_rfl le_rfl g.nonneg p (mem_shadowBox mem_disc_self) hy
  have e : |lane s Y - lane s X| ≤ 1 := by
    simpa only [abs_one,Soft.slope,lane] using ((mem_disc.mp h.2.2.1).abs_lt ExactPrice.one.low).le
  calc
    _ ≤ |lane s Y - lane s X| + |lane s X| := by
      simpa using abs_add_le (lane s Y - lane s X) (lane s X)
    _ ≤ _ := by linarith

theorem still_taper (g : Grid s.ξ w) : Still (taper s) := by
  intro X y u k hk
  have e : lane s (X + shift4 y u k) = lane s X := by
    change (X 2 + 0) / s.ξ (X 3 + 2 * K.pi * k) = _
    rw [add_zero,g.periodic _ _ hk]; rfl
  rw [taper,e]; rfl

theorem lifts_taper (g : Grid s.ξ w) : Lifts (taper s) := by
  have h : Lifts (lane s) := (LiftsOn.id.apply 2).div
    ((LiftsOn.id.apply 3).post g.uniform.lifts) (fun _ _ => g.ne _)
  exact (((LiftsOn.const 4).add h).smoothTransition.mul
    (((LiftsOn.const 4).sub h).smoothTransition)).ofK

abbrev Strip {A : Type} [Arcs A] (w : ℝ) (x : K) (f : K4 → A) :=
  Tube 1 w w x 0 f

theorem strip_taper [ArcTheory] [ElemTheory] (g : Grid s.ξ w) (x) :
    Strip w x (taper s) := by
  by_cases px : Price 0 x
  · apply tube_to_straight g _ (px.mono (sub_nonpos.mpr g.nonneg)) le_rfl
    intro u
    let t := x / s.ξ u
    have h : Hol (fun y => K.smoothTransition (4+y)) (disc 0 t) :=
      (hol_smoothTransition (4+t)).comp ((Hol.const 4).add Hol.id)
        (fun y hy => by simpa only [mem_disc,id_eq,add_sub_add_left_eq_sub] using hy)
    have j : Hol (fun y => K.smoothTransition (4-y)) (disc 0 t) :=
      (hol_smoothTransition (4-t)).comp ((Hol.const 4).sub Hol.id)
        (fun y hy => by
          rw [mem_disc,sub_sub_sub_cancel_left]; exact (mem_disc.mp hy).sub_symm)
    exact (Tube.pitch g (h.mul j)).ofK
  · apply (Tube.const 0).congr
    intro X hx
    rw [slope_one] at hx
    symm
    by_contra h
    have p := radial_lane g ((taper_outer h).le.trans (by norm_num))
    apply px
    simpa using (mem_disc.mp hx).sub_symm.price.add p

/-! ## Radial extension of vectors -/

def slip (G : Rest) (u : Motion) (i : Fin 4) (X : K4) :=
  ∑ j, (G.gc X)⁻¹ i j * Cal.D j (fun Y => u Y 2) X

def pull (s : Stage) (G : Rest) (u : Motion) : Motion :=
  fun X i => taper s X * (u X i - stitch 1 0 (slip G u i) X)

structure Loom (s : Stage) (G : Rest) (l : Label) (w : ℝ) : Prop extends Facing G l w where
  vacuum : ∀ X, Price 0 (X 2) → G.Vacuum X
  coat : G.Coat 0 w
  grid : Grid s.ξ w
  inv : ∀ X, Price 0 (X 2) → Price 0 ((G.gc X)⁻¹)

omit [Request] [Design] [Forecast] in
theorem strip_of_sleeve [ArcTheory] {f : MF}
    (h : J.Sleeve 0 w f) (hw : 0 ≤ w) (x) : Strip w x f :=
  (cone_one.mpr (h.hol x)).tube_still (.one hw) h.still

namespace Loom
variable [ProfileTheory] [TransferTheory] [FilterTheory]

theorem rows_slip (L : Loom s G l w) {u : D → Motion} (hu : Rows u U)
    (un : ∀ d ∈ U, UniformZ w (u d)) (i) :
    Rows (fun d => slip G (u d) i) U := by
  unfold Rows Function.uncurry slip
  exact LiftsOn.sum fun j _ => ((LiftsOn.id.snd.post L.coat.field.inv.lifts).entry i j).mul
      (rows_D j (hu.rapply 2) fun d hd => (un d hd).apply 2).uncurry

theorem lifts_slip (L : Loom s G l w) (h : UniformZ w u) (i) :
    Lifts (slip G u i) :=
  (L.rows_slip (u := fun _ : K4 => u) (U := Set.univ) (LiftsOn.id.snd.post h.lifts)
    (fun _ _ => h) i).eval LiftsOn.id

omit [TransferTheory] [FilterTheory] in
theorem strip_slip [ArcTheory] (L : Loom s G l w) {x} (hu : Strip w x u) (i) :
    Strip w x (slip G u i) := by
  unfold slip
  have h := strip_of_sleeve L.coat.field.inv L.nonneg x
  exact .sum fun j _ => (h.entry i j).mul ((hu.apply 2).D (.one L.nonneg) j)

variable [IntegrationTheory]

theorem rows_pull (L : Loom s G l w) {u : D → Motion} (hu : Rows u U)
    (un : ∀ d ∈ U, UniformZ w (u d)) :
    Rows (fun d => pull s G (u d)) U := by
  apply Rows.rpi
  intro i
  exact (LiftsOn.id.snd.post (lifts_taper L.grid)).mul
    ((hu.rapply i).uncurry.sub
      (rows_stitch (σ := 1) (.const _) (.const 0) (L.rows_slip hu un i)).uncurry)

theorem strip_pull [ArcTheory] [ElemTheory] (L : Loom s G l w) (h : UniformZ w u)
    (hu : ∀ x, Strip w x u) (x) : Strip w x (pull s G u) := by
  apply Tube.pi
  intro i
  have f t := L.strip_slip (hu t) i
  exact (strip_taper L.grid x).mul (((hu x).apply i).sub
    ((f x).stitch_any (.one L.nonneg) (L.lifts_slip h i) f 0))

theorem uniform_pull [ArcTheory] [ElemTheory] (L : Loom s G l w) (h : UniformZ w u)
    (hu : ∀ x, Strip w x u) : UniformZ w (pull s G u) :=
  ⟨(L.rows_pull (u := fun _ : K4 => u) (U := Set.univ) (LiftsOn.id.snd.post h.lifts)
    (fun _ _ => h)).eval LiftsOn.id, fun _ =>
    (L.strip_pull h hu _).hol_disc_one le_rfl le_rfl L.nonneg mem_disc_self⟩

omit [TransferTheory] [FilterTheory] [IntegrationTheory]

theorem flo_pull [ArcTheory] (L : Loom s G l w) (h : Reg u)
    (hf : Flo l u) : Flo l (pull s G u) := by
  apply Flo.pi
  intro i
  have f : Flo l (slip G u i) := by
    intro X y z k hk
    have d j := (hf.apply 2).D (h.apply 2).holAt j X y z k hk
    unfold slip
    rw [L.valid.field.still_gc _ _ _ _ hk, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [d,mul_smul_comm]
  have a := stitch_flo (.one L.nonneg) 0 f
  intro X y z k hk
  dsimp only [pull]
  rw [hf _ _ _ _ hk,a _ _ _ _ hk,still_taper L.grid _ _ _ _ hk,
    Pi.smul_apply,← smul_sub,mul_smul_comm]

end Loom

theorem pull_add [ArcTheory] (s : Stage) (G : Rest) {v} (hu : Reg u) (hv : Reg v) :
    pull s G (u+v) = pull s G u + pull s G v := by
  funext X i
  have h : slip G (u+v) i = slip G u i + slip G v i := by
    funext Y
    simp only [slip,Pi.add_apply,D_add (hu.apply 2) (hv.apply 2),mul_add,Finset.sum_add_distrib]
  simp only [Pi.add_apply,pull,h,stitch_add]
  rw [add_sub_add_comm,mul_add]

theorem pull_smul [ArcTheory] (s : Stage) (G : Rest) (hu : Reg u) (c : KC) :
    pull s G (c • u) = c • pull s G u := by
  funext X i
  have h : slip G (c • u) i = c • slip G u i := by
    funext Y
    simp only [slip,Pi.smul_apply,smul_eq_mul,D_smul (hu.apply 2)]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  simp only [Pi.smul_apply,pull,h,stitch_smul]
  rw [← smul_sub,mul_smul_comm]

theorem pull_edge (s : Stage) (G : Rest) (u : Motion) (hx : X 2 = 0) :
    pull s G u X = u X := by
  funext i
  rw [pull,taper_inner (by simp [lane,hx]), stitch_eq_zero (by simp [hx]), sub_zero,one_mul]

abbrev cutLie (s : Stage) (G : Rest) (u : Motion) :=
  pullLie G (pull s G u)

section
omit [Request] [Design] [Forecast]
variable {f g : K4 → KC}
theorem local_D (e : ∀ Y ∈ disc w X, f Y = g Y) (j) :
    Cal.D j f X = Cal.D j g X :=
  difZ_congr (Filter.mem_of_superset (disc_mem_nhdsZ w) (fun Y hy => e Y hy)) _

theorem local_D_const {c} (e : ∀ Y ∈ disc w X, f Y = c) (j) : Cal.D j f X = 0 :=
  (local_D (g := fun _ => c) e j).trans (difZ_const ..)
end

namespace Loom

theorem outer_pull (L : Loom s G l w) (h : 5 ≤ |lane s X|) (u : Motion)
    (hy : Y ∈ disc w X) : pull s G u Y = 0 := by
  have e : taper s Y = 0 := by
    by_contra hh
    have b := taper_outer hh
    linarith [drift_lane L.grid (by linarith) (mem_disc.mpr (mem_disc.mp hy).sub_symm)]
  funext i
  rw [pull,e,zero_mul]; rfl

theorem D_outer (L : Loom s G l w) (h : 5 ≤ |lane s X|) (u : Motion) (i j) :
    Cal.D j (fun Y => pull s G u Y i) X = 0 :=
  local_D_const (fun _ hy => congrFun (L.outer_pull h u hy) i) _

theorem outer (L : Loom s G l w) (h : 5 ≤ |lane s X|) (u : Motion) :
    cutLie s G u X = 0 := by
  ext i j : 1
  simp [cutLie,pullLie_eq,L.outer_pull h u mem_disc_self,L.D_outer h]

theorem gauss (L : Loom s G l w) (X j) : G.gc X 2 j = if j = 2 then 1 else 0 := by
  simp [Rest.gc,L.gaussian X j,apply_ite]

variable [ProfileTheory]

theorem jacobi (L : Loom s G l w) (hu : Reg (pull s G u)) :
    G.L (cutLie s G u) = 0 := by
  let d := EE.Spot.density (G.lam : KC) G.mu G.gc
  refine (L.valid.field.L_lie hu).trans ?_
  change EE.Spot.lieDen _ d = 0
  funext X
  ext i j : 1
  rcases le_total 5 |lane s X| with h|h
  · simp [EE.Spot.lieDen,EE.lieDen,EE.Spot.dv,L.outer_pull h u mem_disc_self,L.D_outer h]
  · have e : ∀ Y ∈ disc w X, d Y = 0 := fun _ hy =>
      L.valid.field.density_zero (L.vacuum _ (stays L.nonneg (radial_lane L.grid h) hy))
    have a k : Cal.D k (fun Y => d Y i j) X = 0 :=
      local_D_const (c := 0) (fun _ hy => by rw [e _ hy]; rfl) _
    simp [EE.Spot.lieDen,EE.lieDen,EE.Spot.dm,a,e X mem_disc_self]

theorem unit (L : Loom s G l w) (X) : IsUnit (G.gc X).det :=
  isUnit_iff_ne_zero.mpr (L.valid.field.metricAt_c X).det_ne

theorem slip_eq (L : Loom s G l w) (u : Motion) (X j) :
    ∑ a, G.gc X j a * slip G u a X = Cal.D j (fun Y => u Y 2) X := by
  let v i := Cal.D i (fun Y => u Y 2) X
  change (G.gc X *ᵥ (G.gc X)⁻¹ *ᵥ v) j = v j
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (L.unit X),Matrix.one_mulVec]

theorem fall [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
    (L : Loom s G l w) (hu : UniformZ w u) (hp : Reg (pull s G u))
    (d : ∀ X i, Cal.D 2 (fun Y => u Y i) X = 0) :
    EvenFall s (cutLie s G u) := by
  have z : slip G u 2 = 0 := funext fun X => by
    simpa [L.gauss,d] using L.slip_eq u X 2
  intro X he j
  rcases he with h|h
  swap; · rw [L.outer h]; rfl
  have a : ∀ Y ∈ disc w X, ∀ i,
      u Y i - pull s G u Y i = stitch 1 0 (slip G u i) Y := by
    intro Y hy i
    rw [pull,taper_inner ((drift_lane L.grid (h.trans (by norm_num)) hy).trans (by linarith)),
      one_mul,sub_sub_cancel]
  have b i : Cal.D 2 (fun Y => pull s G u Y i) X = -slip G u i X := by
    have e := local_D (fun Y hy => a Y hy i) 2
    rw [D_sub (.of_uniform (hu.apply i)) (hp.apply i),d,D_stitch _ _ (L.lifts_slip hu i)] at e
    rw [← e]; abel
  have c : Cal.D j (fun Y => pull s G u Y 2) X = Cal.D j (fun Y => u Y 2) X := by
    apply local_D (w := w)
    intro Y hy
    symm
    rw [← sub_eq_zero,a Y hy,z]
    simpa using congrFun (stitch_smul 1 0 (0 : KC) (0 : K4 → KC)) Y
  have e k : Cal.D k (fun Y => G.gc Y 2 j) X = 0 :=
    local_D_const (w := w) (fun Y _ => L.gauss Y j) k
  rw [cutLie,pullLie_eq]
  simp only [e,mul_zero,zero_add,b,Finset.sum_add_distrib]
  have f : ∑ k, -slip G u k X * G.gc X k j = -Cal.D j (fun Y => u Y 2) X := by
    rw [← L.slip_eq, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by
      rw [neg_mul,(L.valid.field.sym_gc X).apply,mul_comm]
  rw [f]
  simp [L.gauss,c]

end Loom

theorem pull_zero [ArcTheory] (s : Stage) (G : Rest) : pull s G 0 = 0 := by
  simpa using pull_smul (u := 0) s G (.const _) 0

namespace Loom

variable {v : Motion} [ProfileTheory]

theorem inv_lip (L : Loom s G l w) (M : Loom s H l w)
    (near : Price δ (G.g - H.g)) (hx : Price 0 (X 2)) :
    Price δ ((G.gc X)⁻¹ - (H.gc X)⁻¹) := by
  rw [Matrix.inv_sub_inv]
  · have a : Price δ (H.gc X - G.gc X) := by
      intro i j
      change Price _ (↑(H.g X i j) - ↑(G.g X i j) : KC)
      rw [← KC.ofK_sub]
      exact (near.sub_symm.apply X |>.entry i j).ofK
    simpa using ((L.inv X hx).mul a).mul (M.inv X hx)
  · simp only [Matrix.isUnit_iff_isUnit_det,L.unit,M.unit]

variable [ArcTheory]

theorem slip_lip (L : Loom s G l w) (M : Loom s H l w) (near : Price δ (G.g - H.g))
    (hu : UniformZ w u) (hv : UniformZ w v) (hp : Price p v) (dp : Price (p+δ) (u-v))
    (i : Fin 4) (hx : Price 0 (X 2)) :
    Price (p-w+δ) (slip G u i X - slip H v i X) := by
  rw [slip,slip,← Finset.sum_sub_distrib]
  apply Price.sum
  intro j _
  have e (a b c d : KC) : a*b-c*d = a*(b-d)+(a-c)*d := by ring
  rw [e,← D_sub (.of_uniform (hu.apply 2)) (.of_uniform (hv.apply 2))]
  exact (((L.inv X hx).entry i j |>.mul (D_price ((hu.sub' hv).apply 2)
    (fun Y _ => (dp.apply Y).apply 2) j)).mono (by linarith)).add
    (((L.inv_lip M near hx).entry i j |>.mul
      (D_price (hv.apply 2) (fun Y _ => (hp.apply Y).apply 2) j)).mono (by linarith))

variable [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory]

theorem pull_lip (L : Loom s G l w) (M : Loom s H l w) (near : Price δ (G.g - H.g))
    (hu : UniformZ w u) (hv : UniformZ w v) (hp : Price p v) (dp : Price (p+δ) (u-v))
    (hx : Price 0 (X 2)) :
    Price (p-w+δ) (pull s G u X - pull s H v X) := by
  intro i
  rw [Pi.sub_apply,pull,pull,← mul_sub,sub_sub_sub_comm,← Pi.sub_apply (stitch 1 0 (slip G u i)),← stitch_sub]
  refine ((price_taper s X).mul (((dp.apply X).apply i |>.mono (show p-w+δ ≤ _ by
    linarith [L.nonneg])).sub ?_)).mono (by simp)
  rw [← zero_add (p-w+δ)]
  apply price_stitch ((L.lifts_slip hu i).sub (M.lifts_slip hv i)) (by simpa)
  intro x h
  rw [zero_mul,Set.mem_uIcc] at h
  apply L.slip_lip M near hu hv hp dp
  rw [Function.update_self]
  apply hx.of_abs_le
  rw [abs_le]
  rcases h with h|h <;> constructor <;> linarith [abs_le.mp (le_refl |X 2|)]

theorem pull_price (L : Loom s G l w) (hu : UniformZ w u) (hp : Price p u)
    (hx : Price 0 (X 2)) : Price (p-w) (pull s G u X) := by
  simpa [pull_zero] using L.pull_lip (δ := 0) (p := p) (v := 0) L
    (by rw [sub_self]; exact .zero) hu (.const _) .zero (by simpa) hx

theorem cost (L : Loom s G l w) (hu : UniformZ w u) (hp : Price p u)
    (uu : UniformZ w (pull s G u)) :
    Price (p-w-w) (cutLie s G u) := by
  intro X
  rcases le_total 5 |lane s X| with h|h
  · rw [L.outer h]; exact .zero
  have hx := radial_lane L.grid h
  exact L.lie_price hx uu (partCost_plain (fun _ hy => L.pull_price hu hp (stays L.nonneg hx hy)))

theorem lip (L : Loom s G l w) (M : Loom s H l w) (near : Price δ (G.g - H.g))
    (hu : UniformZ w u) (hv : UniformZ w v) (hp : Price p v) (dp : Price (p+δ) (u-v))
    (uu : UniformZ w (pull s G u)) (uv : UniformZ w (pull s H v)) :
    Price (p-w+δ-w) (cutLie s G u - cutLie s H v) := by
  intro X
  rcases le_total 5 |lane s X| with h|h
  · rw [Pi.sub_apply,L.outer h,M.outer h,sub_zero]; exact .zero
  have hx := radial_lane L.grid h
  exact L.lie_lip M.toFacing (fun Y _ => near.apply Y) hx uu uv
    (partCost_plain fun _ hy => M.pull_price hv hp (stays L.nonneg hx hy))
    (partCost_plain fun _ hy => L.pull_lip M near hu hv hp dp (stays L.nonneg hx hy))

end Loom

theorem strip_fine {f : MF} (g : Grid s.ξ s.bandN)
    (h : ∀ x, Strip s.bandN x f)
    (supp : ∀ X, f X ≠ 0 → Price 0 (X 2)) (t : K)
    (hw : 0 ≤ w ∨ Low w (1 + |t|)) : Fine s f t w := by
  apply Tube.cone (m := s.bandN) _ g
  by_cases a : ∃ X, Soft.slope s.ξ X ∈ disc w t ∧ f X ≠ 0
  · obtain ⟨X,hx,n⟩ := a
    have p := g.price_slope_iff.mpr (supp X n)
    have b : 0 ≤ w := by
      by_contra! l
      have r : High w t := by simpa using (mem_disc.mp hx).sub_symm.add (p.high l)
      exact (hw.resolve_left l.not_ge) ((Price.one.high l).add r.abs)
    exact (tube_from_straight g (fun _ => h _)
      (p.mono (sub_nonpos.mpr g.nonneg)) b).center (mem_disc.mpr (mem_disc.mp hx).sub_symm)
  · push Not at a
    exact (Tube.const 0).congr fun X hx => (a X hx).symm

theorem Loom.strip_lie [ProfileTheory] [ArcTheory]
    (L : Loom s G l w) {x} (h : Strip w x u) :
    Strip w x (pullLie G u) := by
  have g := strip_of_sleeve L.coat.field.gc L.nonneg x
  have o := Grid.one L.nonneg
  apply Tube.matrix
  intro i j
  simp only [pullLie_eq]
  exact .sum fun a _ => (((h.apply a).mul ((g.entry i j).D o a)).add
    (((h.apply a).D o i).mul (g.entry a j))).add (((h.apply a).D o j).mul (g.entry i a))

section
omit [Request] [Design] [Forecast]

theorem strip_winds [ArcTheory] [ElemTheory] (hw : 0 ≤ w)
    (hl : Price (-w) l) {Z} (hz : Voiced l.ell w Z) (x) :
    Strip w x (winds l Z) :=
  Cone.tube (cone_one.mpr fun t =>
    ((hz.uniform.hol t).comp Hol.id.snd (fun _ h => h.2)).congr (fun _ _ => (winds_slice ..).symm))
    (.one hw) (flo_winds hz) hl.fst.fst hl.fst.snd

theorem D_winds (l Z X i) :
    Cal.D 2 (fun Y => winds l Z Y i) X = 0 := by
  apply HasDifZ.difZ
  rw [← Function.update_eq_self 2 X,← normal_hasDifZ_iff]
  simp [winds,paint]
  apply HasDifZ.const
end

/-! ## Preliminary solver -/

structure Warped (s : Stage) (G : Rest) (i : Beat) (v : Ribbon) (h : MF) : Prop where
  belt : Belt s i h
  straight : Straight s h
  film : Filmy s h
  outer : ∀ X, 5 ≤ |lane s X| → h X = 0
  jacobi : (pen s G).L h = 0
  pins : pins s i (mid s G i h) = v

abbrev WarpOp := Rest → Beat → Ribbon → MF

structure Pre (s : Stage) (o : WarpOp) : Prop where
  solve {G i v} : Calm s G → WarpIn s i v → Warped s G i v (o G i v)
  thin {G i v w} : Calm s G → WarpIn s i v → w ≤ s.bandN → Thin s G w →
    Price (-w) (lab s i) → Pad w v → UniformZ w (o G i v)
  zero {G : Rest} : Calm s G → ∀ i, o G i 0 = 0
  add {G i v v'} : Calm s G → WarpIn s i v → WarpIn s i v' →
    o G i (v+v') = o G i v + o G i v'
  smul {G i v} (c : KC) : Calm s G → WarpIn s i v → o G i (c • v) = c • o G i v
  price {G i v p} : Calm s G → WarpIn s i v → Price p v →
    Price (p - fee s) (o G i v)
  lip {G H i v p δ} : Calm s G → Calm s H → WarpIn s i v → ClosePilot G H δ →
    Price p v → Price (p+δ - localToll s) (o G i v - o H i v)
  rows {G : Rest} {D R : Type} [Reps D R] {U : Set D} {i : D → Beat} {v : D → Ribbon} :
    Calm s G → LiftsOn i U → Rows v U → (∀ d ∈ U, WarpIn s (i d) (v d)) →
    ∀ p, (∀ d ∈ U, Price p (v d)) → Rows (fun d => o G (i d) (v d)) U

variable {i : Beat} {v : Ribbon}

abbrev sail (s : Stage) (G : Rest) (i : Beat) (v : Ribbon) : Motion :=
  winds (lab s i) (dial s (some G) i False v)

open Classical in
def raw (s : Stage) : WarpOp :=
  fun G i v => if Tick s i then cutLie s (pen s G) (sail s G i v) else 0

theorem sheet {w} (h : WarpIn s i v) (pad : Pad w v) :
    Sheet s i False w v :=
  ⟨pad,by rw [trim_base]; exact h.pins⟩

theorem Work.net [ArcTheory] [IntegrationTheory] [PlaneTheory] [ProfileTheory]
    (C : Work s (some G) i w) (hc : Calm s G) (ht : Thin s G w) :
    Loom s (pen s G) (lab s i) w := by
  refine ⟨C.facing,fun _ => vacuum_pen hc,?_,Grid.ξ C.plane,fun X hx => ?_⟩
  · have h := C.plane.fieldTape.coat_pen {hc.timber with uniform := ht.1} (exactPrice_alpha s)
    exact {h with sleeve := h.sleeve.mono (sub_nonpos.mpr (C.width.trans (by xpay s.weight_pos []))) le_rfl}
  · have t := (hc.thin_min C.stage).2.fieldTape.tape_pen hc.timber (exactPrice_alpha s)
      le_rfl (le_refl 0) (by xpay s.weight_pos []) (X := X) (by simpa)
    exact t.inv.plus.mono (by simp)

structure Route (s : Stage) (G : Rest) (i : Beat) (w : ℝ) (v : Ribbon) : Prop
    extends Work s (some G) i w where
  net' : Loom s (pen s G) (lab s i) w
  sheet' : Sheet s i False w v

theorem route [ArcTheory] [IntegrationTheory] [PlaneTheory] [ProfileTheory]
    (hs : s.Valid) (hc : Calm s G) (h : WarpIn s i v) : Route s G i s.bandN v :=
  let C := work_band hs hc h.tick
  ⟨C,C.net hc (hc.thin hs),sheet h h.pad⟩

section

variable [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory]
variable [ElemTheory] [PlaneTheory] [RoundKit] [Edge] [Surface]
variable [GenericTheory] [IntegrationTheory]

namespace Route

theorem song (R : Route s G i w v) :
    Voiced (lab s i).ell w (dial s (some G) i False v) :=
  (R.dialed R.sheet').1.voice

theorem strip (R : Route s G i w v) (x) : Strip w x (sail s G i v) :=
  strip_winds R.nonneg R.net'.lab R.song x

theorem un (R : Route s G i w v) : UniformZ w (sail s G i v) :=
  unif_winds R.net'.lab R.song

theorem joined (R : Route s G i w v) :
    UniformZ w (pull s (pen s G) (sail s G i v)) :=
  R.net'.uniform_pull R.un R.strip

theorem costed (R : Route s G i w v) (hp : Price p v) :
    Price (p-cost s w) (sail s G i v) :=
  price_winds _ (R.dial_volume R.sheet' hp).plain

theorem solves (R : Route s G i s.bandN v) :
    Warped s G i v (raw s G i v) := by
  rw [raw,ite_eq_left R.tick]
  let u := sail s G i v
  let h := cutLie s (pen s G) u
  have L := R.net'
  have outer X := L.outer (X := X) (u := u)
  have supp X (hn : h X ≠ 0) : Price 0 (X 2) :=
    radial_lane L.grid (le_of_not_ge (fun g => hn (outer X g)))
  have fine := fun {w} => strip_fine (w := w) (f := h) L.grid
    (fun x => L.strip_lie (L.strip_pull R.un R.strip x)) supp
  have pf := L.flo_pull (.of_uniform R.un) (flo_winds R.song)
  have reg := Reg.of_uniform R.joined
  have pro : Profile (lab s i) h :=
    ⟨.of_uniform (L.pullLie_uniform R.joined), ⟨0,supp⟩, L.pullLie_flo pf reg⟩
  refine ⟨⟨⟨pro,fun t => fine t (.inl L.nonneg)⟩,
      fun X hn => (supp X hn).mono (neg_nonpos.mpr (bandR_pos s).le)⟩,
    ⟨L.valid.field.sym_lie _, L.fall R.un reg (fun _ _ => D_winds ..)⟩,
    fun t _ hv => fine t (.inr hv.2), outer, L.jacobi reg, ?_⟩
  have t := L.extends_sway R.song R.joined pf
    (fun _ => (pull_edge _ _ _ rfl).trans (winds_slice ..))
  rw [mid,cutLie,t,←trim_base]
  exact (R.dialed R.sheet').2

theorem cheap (R : Route s G i s.bandN v) (hp : Price p v) :
    Price (p-fee s) (raw s G i v) := by
  rw [raw,ite_eq_left R.tick]
  have : cost s s.bandN + 2*s.bandN ≤ fee s := by unfold cost; xpay s.weight_pos []
  exact (R.net'.cost R.un (R.costed hp) R.joined).mono (by linarith)

theorem lip (R : Route s G i s.bandN v) (T : Route s H i s.bandN v)
    (near : ClosePilot G H δ) (hp : Price p v) :
    Price (p+δ - localToll s) (raw s G i v - raw s H i v) := by
  simp only [raw,ite_eq_left R.tick]
  have hc : cost s s.bandN ≤ s.fy 1 := by unfold cost; xpay s.weight_pos []
  have base := (T.costed hp).mono (sub_le_sub_left hc p)
  have dp : Price (p-s.fy 1 + (δ-s.fy 1)) (sail s G i v - sail s H i v) := by
    rw [sail,sail, show winds (lab s i) _ - winds (lab s i) _ = winds (lab s i)
      (dial s (some G) i False v - dial s (some H) i False v) by
        rw [sub_eq_iff_eq_add, ← winds_add,sub_add_cancel]]
    rw [sub_add_sub_comm,show s.fy 1 + s.fy 1 = s.fy 2 by apply le_antisymm <;> xpay s.weight_pos []]
    exact price_winds _ (R.dial_lip T.toScene near R.sheet' hp)
  have : 2*s.fy 1 + 2*s.bandN ≤ localToll s := by xpay s.weight_pos []
  exact (R.net'.lip T.net' (close_pen near s) R.un T.un base dp R.joined T.joined).mono (by linarith)

end Route

theorem pre_raw (hs : s.Valid) : Pre s (raw s) := by
  constructor
  · exact fun hc h => (route hs hc h).solves
  · intro G i v w hc h hw ht hl pad
    have C := work_thin hs hc h.tick hw ht hl
    have r : Route s G i w v := ⟨C,C.net hc ht,sheet h pad⟩
    rw [raw,ite_eq_left h.tick]
    exact r.net'.pullLie_uniform r.joined
  · intro G hc i
    rw [raw]
    split
    · rename_i hi
      rw [sail,(scene_band hs hc hi).dial_zero]
      have z : winds (lab s i) 0 = 0 := by simpa using winds_smul (lab s i) 0 0
      rw [z,cutLie,pull_zero]
      simpa using pullLie_smul (pen s G) (u := 0) (.const _) 0
    · rfl
  · intro G i v v' hc h h'
    simp only [raw,ite_eq_left h.tick,cutLie]
    have r := route hs hc h
    have t := route hs hc h'
    rw [← pullLie_add _ (.of_uniform r.joined) (.of_uniform t.joined),
      ← pull_add _ _ (.of_uniform r.un) (.of_uniform t.un)]
    simp only [sail,r.dial_add r.sheet' t.sheet',winds_add]
  · intro G i v c hc h
    simp only [raw,ite_eq_left h.tick,cutLie]
    have r := route hs hc h
    rw [← pullLie_smul _ (.of_uniform r.joined),
      ← pull_smul _ _ (.of_uniform r.un)]
    simp only [sail,r.dial_smul r.sheet',winds_smul]
  · exact fun hc h => (route hs hc h).cheap
  · exact fun hc hd h => (route hs hc h).lip (route hs hd h)
  · intro G D R _ U i v hc hi hv h p hp
    have a d hd := route hs hc (h d hd)
    have rs : Rows (fun d => sail s G (i d) (v d)) U :=
      rows_winds (hi.post (lab_lifts s)) (rows_dial hi hv (fun d hd => (a d hd).toScene)
        (fun d hd => (a d hd).sheet') (by xpay s.weight_pos []) hp)
    have L := (work_band hs hc (i := 0) tick_zero).net hc (hc.thin hs)
    exact (L.pullLie_rows (L.rows_pull rs (fun d hd => (a d hd).un))
      (fun d hd => (a d hd).joined)).rcongr
        (fun d hd => by rw [raw,ite_eq_left (h d hd).tick])

end

/-! ## Finite averaging for covariance -/

variable [ProfileTheory] [Edge]

omit [Edge] in
theorem frame_pen (hs : s.Valid) (hc : Calm s G) :
    FrameOK (pen s G) :=
  (scene_band hs hc tick_zero).facing.toFrameOK

namespace Warped
variable {f g : MF}

theorem add {v'} (h : Warped s G i v f) (k : Warped s G i v' g)
    (hs : s.Valid) (hc : Calm s G) :
    Warped s G i (v+v') (f+g) := by
  have F := frame_pen hs hc
  refine ⟨h.belt.add k.belt,h.straight.add k.straight,h.film.add k.film,fun X hx =>
    by rw [Pi.add_apply,h.outer X hx,k.outer X hx,add_zero],?_,?_⟩
  · rw [F.valid.field.L_add h.belt.reg k.belt.reg,h.jacobi,k.jacobi,add_zero]
  · rw [mid,F.rules.add _ _ h.belt.reg k.belt.reg,pins_add]
    exact congrArg₂ _ h.pins k.pins

theorem smul (h : Warped s G i v f) (hs : s.Valid) (hc : Calm s G) (c : KC) :
    Warped s G i (c • v) (c • f) := by
  have F := frame_pen hs hc
  refine ⟨h.belt.const_smul c,h.straight.const_smul c,h.film.const_smul c,fun X hx =>
    by rw [Pi.smul_apply,h.outer X hx,smul_zero],?_,?_⟩
  · rw [F.valid.field.L_smul h.belt.reg,h.jacobi,smul_zero]
  · rw [mid,F.rules.smul _ _ _ h.belt.reg,pins_smul]
    exact congrArg _ h.pins

theorem bar (h : Warped s G i v f) (hs : s.Valid) (hc : Calm s G) :
    Warped s G (-i) (conjR v) (bar f) := by
  have F := frame_pen hs hc
  refine ⟨h.belt.bar,h.straight.bar,h.film.bar,fun X hx => ?_,?_,?_⟩
  · ext j k : 1; simp [bar_apply,h.outer X hx]
  · rw [F.valid.field.L_bar h.belt.reg,h.jacobi,bar_zero]
  · rw [mid,lab_neg,F.rules.conjugate _ _ h.belt.reg,pins_neg_beat,pins_conjR]
    exact congrArg _ h.pins

theorem revF (h : Warped s G i v f) (hs : s.Valid) (hc : Calm s G) :
    Warped s G (-i) (revR v) (revF f) := by
  have F := frame_pen hs hc
  have e : (pen s G).Reversible := hc.reversible.pen _
  refine ⟨h.belt.revF hs,h.straight.revF hs,h.film.revF hs,fun X hx => ?_,?_,?_⟩
  · ext j k : 1
    simp [revF_apply,h.outer (rev X) (by rwa [lane_rev hs])]
  · rw [F.valid.field.L_rev e h.belt.reg h.straight.sym,h.jacobi,revF_zero]
  · rw [mid,lab_neg,F.rules.rev e h.belt.reg h.belt.flo,pins_neg_beat,pins_revR]
    exact congrArg _ h.pins

end Warped

variable {o j : WarpOp}

def starOp (o : WarpOp) : WarpOp := fun G i v => bar (o G (-i) (conjR v))

def backOp (o : WarpOp) : WarpOp := fun G i v => revF (o G (-i) (revR v))

theorem Pre.star (P : Pre s o) (hs : s.Valid) : Pre s (starOp o) := by
  unfold starOp
  constructor
  · intro _ _ _ hc h
    simpa using (P.solve hc h.conjR).bar hs hc
  · intro _ _ _ _ hc h hw ht hl pad
    have u := P.thin hc h.conjR hw ht (by rw [lab_neg]; exact hl.neg) pad.conjR
    exact .matrix fun _ _ => (u.entry _ _).conjKC
  · intro _ hc _
    rw [conjR_zero,P.zero hc,bar_zero]
  · intro _ _ _ _ hc h k
    rw [conjR_add,P.add hc h.conjR k.conjR,bar_add]
  · intro _ _ _ c hc h
    rw [conjR_smul,P.smul _ hc h.conjR,bar_smul]
    simp
  · exact fun hc h hp => price_bar_iff.mpr (P.price hc h.conjR (price_conjR hp))
  · intro _ _ _ _ _ _ hc hd h near hp
    rw [← bar_sub]
    exact price_bar_iff.mpr (P.lip hc hd h.conjR near (price_conjR hp))
  · intro _ _ _ _ U _ _ hc hi hv h p hp
    have r := P.rows hc hi.neg hv.conjR (fun d hd => (h d hd).conjR) p
      (fun d hd => price_conjR (hp d hd))
    exact .rmatrix fun j k => (r.uncurry.entry j k).conj

theorem Pre.back (P : Pre s o) (hs : s.Valid) : Pre s (backOp o) := by
  unfold backOp
  constructor
  · intro _ _ _ hc h
    simpa using (P.solve hc h.revR).revF hs hc
  · intro _ _ _ _ hc h hw ht hl pad
    have u := P.thin hc h.revR hw ht (by rw [lab_neg]; exact hl.neg) pad.revR
    exact uniform_revF u
  · intro _ hc _
    rw [revR_zero,P.zero hc,revF_zero]
  · intro _ _ _ _ hc h k
    rw [revR_add,P.add hc h.revR k.revR,revF_add]
  · intro _ _ _ c hc h
    rw [revR_smul,P.smul _ hc h.revR,revF_smul]
  · exact fun hc h hp => price_revF _ (P.price hc h.revR (price_revR hp))
  · intro _ _ _ _ _ _ hc hd h near hp
    rw [← revF_sub]
    exact price_revF _ (P.lip hc hd h.revR near (price_revR hp))
  · intro _ _ _ _ U _ _ hc hi hv h p hp
    have r := P.rows hc hi.neg hv.revR (fun d hd => (h d hd).revR) p
      (fun d hd => price_revR (hp d hd))
    exact .rmatrix fun j k => by
      have hr : Lifts rev := by
        apply LiftsOn.pi
        intro a
        fin_cases a
        · exact (LiftsOn.id.apply 0).neg
        · exact (LiftsOn.id.apply 1).neg
        · exact LiftsOn.id.apply 2
        · exact (LiftsOn.id.apply 3).neg
      have g := r.uncurry.comp (U := U ×ˢ Set.univ) (LiftsOn.id.fst.pair (LiftsOn.id.snd.post hr))
      exact (LiftsOn.const (revWeight j * revWeight k)).smul ((g (fun _ hd => ⟨hd.1,trivial⟩)).entry j k)

def mixOp (o j : WarpOp) : WarpOp :=
  fun G i v => (2⁻¹ : KC) • (o G i v + j G i v)

theorem Pre.mix (P : Pre s o) (Q : Pre s j) (hs : s.Valid) :
    Pre s (mixOp o j) := by
  unfold mixOp
  have cheap {p} {f : MF} (hp : Price p f) : Price p ((2⁻¹ : KC) • f) := by
    simpa only [zero_add,map_inv₀,map_ofNat] using (Price.complex 2⁻¹).smul hp
  constructor
  · intro _ _ _ hc h
    simpa only [← two_smul KC,inv_smul_smul₀ (by norm_num : (2 : KC) ≠ 0)] using
      ((P.solve hc h).add (Q.solve hc h) hs hc).smul hs hc 2⁻¹
  · exact fun hc h hw ht hl pad =>
      (UniformZ.const (2⁻¹ : KC)).smul
        ((P.thin hc h hw ht hl pad).add' (Q.thin hc h hw ht hl pad))
  · exact fun hc _ => by rw [P.zero hc,Q.zero hc,add_zero,smul_zero]
  · exact fun hc h k => by rw [P.add hc h k,Q.add hc h k,add_add_add_comm,smul_add]
  · exact fun c hc h => by rw [P.smul c hc h,Q.smul c hc h,←smul_add,smul_comm]
  · exact fun hc h hp => cheap ((P.price hc h hp).add (Q.price hc h hp))
  · intro _ _ _ _ _ _ hc hd h near hp
    rw [←smul_sub,add_sub_add_comm]
    exact cheap ((P.lip hc hd h near hp).add (Q.lip hc hd h near hp))
  · exact fun hc hi hv h p hp =>
      ((P.rows hc hi hv h p hp).radd (Q.rows hc hi hv h p hp)).rsmul (.const _)

theorem Pre.balance (P : Pre s o) (hs : s.Valid) :
    ∃ f, Pre s f ∧
      (∀ G i v, f G (-i) (conjR v) = bar (f G i v)) ∧
      ∀ G i v, f G (-i) (revR v) = revF (f G i v) := by
  let j := mixOp o (starOp o)
  have c G i v : j G (-i) (conjR v) = bar (j G i v) := by
    simp [j,mixOp,starOp,bar_smul,bar_add,bar_bar,map_ofNat,add_comm]
  have Q : Pre s j := P.mix (P.star hs) hs
  refine ⟨_,Q.mix (Q.back hs) hs,fun G i v => ?_,fun G i v => ?_⟩
  · unfold mixOp backOp
    rw [← conjR_revR,c,c,bar_smul,bar_add,bar_revF,map_inv₀,map_ofNat]
  · simp [mixOp,backOp,revF_smul,revF_add,revF_revF,add_comm]

variable [ReedRows]

theorem warp_exists_of_pre (P : Pre s o) (hs : s.Valid) :
    ∃ op, WarpSpec s op ∧ ∀ {G H i v p δ}, Calm s G → Calm s H →
      WarpIn s i v → ClosePilot G H δ → Price p v →
      Price (p+δ - localToll s) (op G i v - op H i v) := by
  obtain ⟨f,Q,c,r⟩ := P.balance hs
  refine ⟨f,⟨⟨?_,?_⟩,?_,fun hc h _ => Q.thin hc h⟩,@Q.lip⟩
  · intro G hc
    refine ⟨Q.zero hc,fun h k => Q.add hc h k,fun a h => Q.smul a hc h,
      fun _ => c ..,fun _ => r ..,fun h => Q.price hc h,?_⟩
    exact fun hi hv h => ReedRows.ribbon s.bandN (WarpIn s) (fun _ _ h => h.pad)
      (f G) (Q.zero hc) (fun _ _ _ h => Q.price hc h) hi hv h
      (fun _ a => Q.rows hc (hi.mono a) (hv.rmono a))
  · exact fun hc hd h near hp =>
      (Q.lip hc hd h near hp).mono (sub_le_sub_left (by xpay s.weight_pos []) _)
  · exact fun hc h =>
      let ⟨a,b,n,d,e,t⟩ := Q.solve hc h
      ⟨a,b,n,d,e,t⟩

end

variable [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory]
variable [ElemTheory] [PlaneTheory] [RoundKit] [Edge] [Surface]
variable [GenericTheory] [IntegrationTheory]

theorem provideKick [ReedRows] : Kick where
  build := kick_build
  estimate := kick_estimate
  plane := kick_plane
  warp hs := warp_exists_of_pre (pre_raw hs) hs

theorem providePins [Kick] : Pins where
  tether := tether
  warp_spec hs := by
    obtain ⟨op,h,_⟩ := Kick.warp hs
    exact Classical.epsilon_spec ⟨op,h⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.J.Soft.PinProof.provideKick
  SmoothBranching.ADS.Ext.J.Soft.PinProof.providePins

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.PinProof
