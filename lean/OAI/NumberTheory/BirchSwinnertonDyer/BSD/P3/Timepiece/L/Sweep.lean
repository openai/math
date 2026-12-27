module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.L.Fixture

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.L

open Common Hodge SharedCat Filter Two Patch Space Current R
open scoped NNReal Topology

variable {p : Nat.Primes} {σ : Bench p} (P P' : Panel σ)

/-!
# Applying limit rigidity to the sharp blocks

We assume the seam-squeeze estimates. Widths here are always finite. We only impose
limiting bounds **inside** the argument (`spreads`, application of `rigid`); at the
end, detection at finite width returns an exact conclusion on the fixed boxes.
-/
open P2 Log

attribute [local irreducible] QSlot

/-- Shrinking slope intervals; settings at source and target. -/
structure Sweep (p : Nat.Primes) where
  J : ℕ → Slope
  θ : ℝ
  pos : 0 < θ
  lo : Tendsto (fun i => (J i).lo) atTop (𝓝 θ)
  hi : Tendsto (fun i => (J i).hi) atTop (𝓝 θ)
  small (i) : (J i).hi ≤ 1
  S : Setting p
  b : Dial
  V : ℕ → Set (Pair p)
  hv : Focus V b
  co : Coincides S.a b S.r S.s S.d
  n : ℕ → ℝ≥0
  high : Tendsto (fun N => (n N:ℝ)) atTop atTop
  w : ℕ → ℝ≥0
  w' : ℕ → ℝ≥0
  long (N) : 2*n N ≤ w N ∧ 2*n N ≤ w' N

private theorem cost_zero (x y) : σ.cost x y 0 = pin σ .fst x + pin σ .snd y := by
  have e : σ.fee 0 = 0 := by simp [Bench.fee,seamCut]
  rw [Bench.cost,e,add_zero]
  rfl

namespace Sweep

/-- Widen boxes; **for each fixed width** shrink phase and slope cells. -/
abbrev l : Filter (ℕ × ℕ) := atTop.curry atTop

private theorem first : Tendsto Prod.fst l atTop :=
  tendsto_iff_forall_eventually_mem.mpr fun _ h =>
    eventually_curry_iff.mpr <| (eventually_mem_set.mpr h).mono fun _ hk => Eventually.of_forall fun _ => hk

private theorem second : Tendsto Prod.snd l atTop :=
  tendsto_iff_forall_eventually_mem.mpr fun _ h =>
    eventually_curry_iff.mpr <| Eventually.of_forall fun _ => h

variable (G : Sweep p)

abbrev T : Setting p := ⟨G.V,G.b,G.hv,1,1,0⟩

abbrev A (i : ℕ × ℕ) := G.S.frame P (G.w i.1) (G.n i.1) i.2
abbrev B (i : ℕ × ℕ) := G.T.frame P' (G.w' i.1) (G.n i.1) i.2

private theorem late (c : ℝ) : ∀ᶠ i in l,
    (G.n i.1:ℝ) + c ≤ G.w i.1 ∧ (G.n i.1:ℝ) + c ≤ G.w' i.1 := by
  filter_upwards [first.eventually (G.high.eventually (eventually_ge_atTop c))] with i hi
  obtain ⟨a,b⟩ := G.long i.1
  rw [← NNReal.coe_le_coe] at a b
  push_cast at a b
  constructor <;> linarith

private theorem wa : Wide l (G.A P) :=
  ⟨G.high.comp first,fun c => (G.late c).mono (fun _ h => h.1)⟩

private theorem wb : Wide l (G.B P') :=
  ⟨G.high.comp first,fun c => (G.late c).mono (fun _ h => h.2)⟩

/-- Normalized depth slope. -/
def r := G.θ * qx G.S.a / qx G.b

theorem r_pos : 0 < G.r :=
  div_pos (mul_pos G.pos (qx_pos _)) (qx_pos _)

private theorem sweep_aux {q q' a c : ℝ} (hq : G.r = G.θ * q / q')
    (hq' : 0 < q') (hc : c < G.r*a) :
    ∀ᶠ j in atTop, ∀ t ∈ G.J j, q'*c ≤ t * (q*a) := by
  rw [hq, div_mul_eq_mul_div, lt_div_iff₀' hq', mul_assoc] at hc
  filter_upwards [
    (G.lo.mul_const (q*a)).eventually (lt_mem_nhds hc),
    (G.hi.mul_const (q*a)).eventually (lt_mem_nhds hc)]
    with j h k t ht
  rcases le_total 0 (q*a) with ha|ha
  · exact (le_of_lt h).trans (mul_le_mul_of_nonneg_right ht.1 ha)
  · exact (le_of_lt k).trans (mul_le_mul_of_nonpos_right ht.2 ha)

def fits (i : ℕ × ℕ) (x x' : ℝ≥0) : Prop :=
  ∀ t ∈ G.J i.2, (x':ℝ) - G.n i.1 ≤ t * ((x:ℝ) - G.n i.1)

private theorem sweep {a c} (hc : c < G.r*a) :
    ∀ᶠ i in l,
      G.fits i ((G.A P i).cx a) ((G.B P' i).cx c) ∧
      G.fits i ((G.A P i).cy a) ((G.B P' i).cy c) := by
  have hx : G.r = G.θ * G.S.q.x / G.T.q.x := rfl
  have hy : G.r = G.θ * G.S.q.y / G.T.q.y := by
    rw [r,mul_div_assoc,mul_div_assoc,← G.co.ratio]
    rfl
  filter_upwards [second.eventually (G.sweep_aux hx G.T.q.xpos hc),
    second.eventually (G.sweep_aux hy G.T.q.ypos hc),
    (G.wa P).form a a,(G.wb P').form c c] with i h k e e'
  rw [show (G.A P i).n = G.n i.1 from rfl] at e
  rw [show (G.B P' i).n = G.n i.1 from rfl] at e'
  constructor
  · intro t ht
    rw [e'.1,e.1,add_sub_cancel_left,add_sub_cancel_left]
    exact h t ht
  · intro t ht
    rw [e'.2,e.2,add_sub_cancel_left,add_sub_cancel_left]
    exact k t ht

private theorem fits_zero (i) : G.fits i 0 0 := by
  intro t ht
  have h := ht.2.trans (G.small _)
  push_cast
  nlinarith [(G.n i.1).coe_nonneg]

variable {G} {P P'}
  {f : ∀ i : ℕ × ℕ, P.Box (G.w i.1) →+ P'.Box (G.w' i.1)}
  (send : ∀ i : ℕ × ℕ, P.Sends P' (G.J i.2) (G.n i.1) (f i))

include send

private theorem pass {i x x' y y'} (hx : G.fits i x x') (hy : G.fits i y y')
    {E E' : Cut Seam} (he : ∀ t ∈ G.J i.2, E'.val ≤ t • E.val) :
    Pass (f i) (σ.cost x y E) (σ.cost x' y' E') := by
  intro z hz
  obtain ⟨u,rfl⟩ := in_ran.mp hz
  exact send i x y x' y' E E' (fun t ht => ⟨hx t ht,hy t ht,he t ht⟩) u

private theorem pass_zero {i x x' y y'} (hx : G.fits i x x') (hy : G.fits i y y') :
    Pass (f i) (pin σ .fst x + pin σ .snd y) (pin σ .fst x' + pin σ .snd y') := by
  rw [← cost_zero,← cost_zero]
  apply pass send hx hy
  intro t _
  change (0 : Seam) ≤ t • (0 : Seam)
  simp

omit send in
private theorem seam (sq : P.Squeeze P') {m n : ℕ}
    (hm : p.val ^ σ.n ∣ m) (hn : p.val ^ σ.n ∣ n) (lt : n < G.r*m)
    (z : Cyc.Chart p) (j : WeilGroup p) (hj : j.deg = 0) :
    ∀ᶠ i in l, ∃ E E' : Cut Seam,
      (∀ t ∈ G.J i.2, E'.val ≤ t • E.val) ∧
      (∀ x, (G.A P i).P ((G.A P i).act (step z j ^ m) x) ∈
        ran (G.A P i).space (σ.fee E)) ∧
      (∀ y, ∃ x, (G.B P' i).act (step z j ^ n) x =
        (G.B P' i).P ((G.B P' i).space.shift (σ.fee E') y)) := by
  refine eventually_curry_iff.mpr (Eventually.of_forall fun N => ?_)
  obtain ⟨E,E',c,-,hc,e,h⟩ :=
    sq.step (G.w N) (G.w' N) G.S.h G.hv G.co G.pos hm hn lt j hj z
  filter_upwards [h, G.lo.eventually (lt_mem_nhds hc)] with i hi hc'
  refine ⟨E,E',fun t ht => ?_,fun x => ?_,fun y => ?_⟩
  · rw [e]
    exact smul_le_smul_of_nonneg_right ((le_of_lt hc').trans ht.1) E.property
  · rw [Frame.comm]
    change G.S.act P _ _ _ ∈ _
    rw [Setting.act_step]
    exact hi.1 x
  · rw [Map.map_shift]
    change ∃ x, G.T.act P' _ _ x = _
    rw [Setting.act_step]
    exact hi.2 y

theorem spreads (sq : P.Squeeze P') :
    Spreads (C := fun i => (G.A P i).cell) (D := fun i => (G.B P' i).cell)
      l G.r σ.n (fun i => block _ _ (f i)) where
  pos := G.r_pos
  depth hc := by
    filter_upwards [G.sweep P P' hc] with i hi
    constructor
    · have pass := pass_zero send hi.1 (G.fits_zero i)
      rw [map_zero,add_zero,add_zero] at pass
      exact Pass.stripe (A := G.A P i) (B := G.B P' i) pass
    · have pass := pass_zero send (G.fits_zero i) hi.2
      rw [map_zero,zero_add,zero_add] at pass
      exact Pass.stripe (A := G.A P i) (B := G.B P' i) pass
  move hc hd z j hj _ _ hm hn lt := by
    filter_upwards [G.sweep P P' hc,G.sweep P P' hd,seam sq hm hn lt z j hj] with i hx hy h
    obtain ⟨E,E',he,u,v⟩ := h
    exact Pass.via (pass send hx.1 hy.2 he) u v

theorem sharp (sq : P.Squeeze P') {m m'}
    {h : ∀ i : ℕ × ℕ, P.Box (G.w i.1) →+ P'.Box (G.w' i.1)}
    {g : ℕ → P.Box m →+ P'.Box m'}
    (through : ∀ i x, f i (P.shift _ (G.n i.1) (G.n i.1) 0 x) =
      P'.shift _ (G.n i.1) (G.n i.1) 0 (h i x))
    (wm : ∀ N, m ≤ G.w N) (wm' : ∀ N, m' ≤ G.w' N)
    (res : ∀ i x, P'.π (wm' _) (h i x) = g i.2 (P.π (wm _) x))
    {v v'} (hv : Compares G.r v v') :
    ∀ᶠ j in atTop, ∀ z,
      P.block P' (g j) (G.S.U j) (G.V j) (P.scalar m .fst (G.S.r • v) z) =
        P'.scalar m' .fst v' (P.block P' (g j) (G.S.U j) (G.V j) z) := by
  obtain ⟨d,hd⟩ := (G.wb P').detect m'
  have rig := (spreads send sq).rigid ⟨_, first⟩
    (G.S.stable P second (G.wa P)) (G.T.stable P' second (G.wb P')) σ.n
    (fun _ => kill P' _) hv 0 0 d
  obtain ⟨N,hN⟩ := (eventually_curry_iff.mp (rig.and hd)).exists
  filter_upwards [hN] with j hj z
  obtain ⟨x,rfl⟩ := π_surj P (wm N) z
  specialize through (N,j)
  unfold Panel.shift at through
  rw [cost_zero] at through
  have hh := π_kill P' (wm' N) (central (A := G.A P (N,j)) (B := G.B P' (N,j))
    through hj.1 hj.2 x)
  change P'.π (wm' N) (P'.proj _ (G.V j) (h (N,j)
    (P.proj _ (G.S.U j) (G.S.act P _ (xi v) x))) -
    G.T.act P' _ (xi v') (P'.proj _ (G.V j) (h (N,j) (P.proj _ (G.S.U j) x)))) = 0 at hh
  rw [map_sub,sub_eq_zero,G.S.act_xi,G.T.act_xi,
    show G.T.r = 1 from rfl,one_smul] at hh
  simp only [Panel.π_scalar,Panel.π_proj,res (N,j)] at hh
  exact hh

end Sweep

theorem result (sq : P.Squeeze P') : P.SharpBlocks P' := by
  intro m m' U V a b r s d hu hv co θ α J pos pa lo small hl hr g hg v v' he
  have a1 : α ≤ 1 := by
    rw [← NNReal.coe_le_coe,NNReal.coe_one]
    exact (lo 0).trans ((J 0).le.trans (small 0))
  let n (N : ℕ) := m + m' + N
  have high : Tendsto (fun N => (n N:ℝ)) atTop atTop := by
    suffices Tendsto (fun N : ℕ => ((m+m':ℝ≥0):ℝ) + N) atTop atTop by
      simpa only [n,NNReal.coe_add,NNReal.coe_natCast] using this
    exact tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have long (N) : 2*n N ≤ 3*n N/α := by
    rw [le_div_iff₀ pa]
    calc
      _ ≤ 2*n N*1 := by gcongr
      _ ≤ _ := by rw [mul_one]; gcongr; norm_num
  let G : Sweep p :=
    ⟨J,θ,pos,hl,hr,small,⟨U,a,hu,r,s,d⟩,b,V,hv,co,n,high,
      fun N => 3*n N/α, fun N => 2*n N,fun N => ⟨long N,le_rfl⟩⟩
  have wm (N) : m ≤ G.w N := by
    refine le_trans ?_ (long N)
    unfold n
    rw [two_mul]
    simp [add_assoc]
  have wm' (N) : m' ≤ 2*n N := by
    unfold n
    rw [two_mul]
    rw [add_comm m m']
    simp [add_assoc]
  choose f h send through res using
    fun i : ℕ × ℕ => hg i.2 (n i.1) (wm i.1) (wm' i.1)
  exact G.sharp send sq through wm wm' res he

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.L
