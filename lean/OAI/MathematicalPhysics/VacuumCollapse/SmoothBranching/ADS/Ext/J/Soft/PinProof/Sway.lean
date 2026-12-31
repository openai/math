module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.PinProof.Grant

/-!
# Displacing a jet

The full Darboux response to displacement along the edge.
Before we pin, study it in any good (stationary, normal,
vacuum at MID) background.

* It doesn't matter how we extend the displacement off the edge.
* By torque and the grant onto ribbons: high frequencies go to
  high frequencies exactly.

We use these properties both in the Neumann inversion and in
constructing jets by transposition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.PinProof

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom]

variable {G : Rest} {l : Label} {w r p : ℝ} {h k : MF} {v : Ribbon}
variable {Z Z' : Song} {m : K}
variable {D R : Type} [Reps D R] {U : Set D}

/-! ## The Lie operation and constraint row -/

abbrev Motion := K4 → Fin 4 → KC

abbrev pullLie (G : Rest) (u : Motion) := EE.Spot.lieCov u G.gc

variable {u : Motion}

theorem pullLie_eq (G : Rest) (u : Motion) (X i j) :
    pullLie G u X i j = ∑ a,
      (u X a * Cal.D a (fun Y => G.gc Y i j) X +
        Cal.D i (fun Y => u Y a) X * G.gc X a j +
        Cal.D j (fun Y => u Y a) X * G.gc X i a) := rfl

section
variable [ArcTheory] {f g : K4 → KC}

theorem D_has (hf : Reg f) (X i) :
    HasDifZ f X (Pi.single i 1) (Cal.D i f X) :=
  (hf.holAt X).hasDifZ _

theorem D_add (hf : Reg f) (hg : Reg g) (i X) :
    Cal.D i (fun Y => f Y + g Y) X = Cal.D i f X + Cal.D i g X :=
  ((D_has hf X i).add (D_has hg X i)).difZ

theorem D_smul (hf : Reg f) (c : KC) (i X) :
    Cal.D i (fun Y => c * f Y) X = c * Cal.D i f X :=
  ((D_has hf X i).linear (LinearMap.mul K KC c)).difZ

theorem uniform_D [TransferTheory] [FilterTheory] (hf : UniformZ w f) (i) :
    UniformZ w (Cal.D i f) :=
  hf.difZ_dir (Pi.single i 1)

theorem pullLie_add (G : Rest) {v : Motion} (hu : Reg u) (hv : Reg v) :
    pullLie G (u+v) = pullLie G u + pullLie G v := by
  funext X
  apply Matrix.ext; intro i j
  rw [Pi.add_apply, pullLie_eq, Matrix.add_apply, pullLie_eq, pullLie_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Pi.add_apply, D_add (hu.apply a) (hv.apply a), add_mul]
  abel

theorem pullLie_smul (G : Rest) (hu : Reg u) (c : KC) :
    pullLie G (c • u) = c • pullLie G u := by
  funext X
  apply Matrix.ext; intro i j
  rw [Pi.smul_apply, pullLie_eq, Matrix.smul_apply, pullLie_eq, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, D_smul (hu.apply a), mul_assoc, mul_add]

end

theorem rows_D [TransferTheory] [FilterTheory] {f : D → K4 → KC} (i)
    (hf : Rows f U) (un : ∀ d ∈ U, UniformZ w (f d)) :
    Rows (fun d => Cal.D i (f d)) U :=
 by
  refine LiftsOn.difZ_family (U := U ×ˢ Set.univ)
    (f := fun p : D × K4 => f p.1) (r := w) (a := Prod.snd)
    (v := fun _ => Pi.single i 1) ?_
    (fun p hp => (un _ hp.1).hol _) LiftsOn.id.snd (.const _)
  exact hf.evalOn LiftsOn.id.fst.fst LiftsOn.id.snd (fun _ hz => hz.1.1)

section
variable [ProfileTheory]

theorem FrameOK.pullLie_flo [ArcTheory] (F : FrameOK G) (hu : Flo l u) (reg : Reg u) :
    Flo l (pullLie G u) := by
  apply Flo.matrix
  intro i j X y z k hk
  dsimp only
  rw [pullLie_eq,pullLie_eq,Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have D a i := (hu.apply a).D (reg.apply a).holAt i X y z k hk
  have g := F.valid.field.still_gc
  rw [D, D, ((g.entry _ _).D a) _ _ _ _ hk, g _ _ _ _ hk, hu _ _ _ _ hk]
  simp only [Pi.smul_apply,smul_eq_mul,mul_add,mul_assoc]

namespace Facing

theorem ugc (F : Facing G l w) : UniformZ w G.gc := by
  simpa using (F.valid.coat F.uni).field.gc.uniform

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem pullLie_uniform (F : Facing G l w) (hu : UniformZ w u) :
    UniformZ w (pullLie G u) := by
  apply UniformZ.matrix
  intro i j
  simp only [pullLie_eq]
  have g := F.ugc
  exact .sum' fun a _ =>
    (((hu.apply a).mul' (uniform_D (g.entry i j) a)).add'
      ((uniform_D (hu.apply a) i).mul' (g.entry a j))).add'
      ((uniform_D (hu.apply a) j).mul' (g.entry i a))

theorem pullLie_rows (F : Facing G l w) {f : D → Motion} (hf : Rows f U)
    (un : ∀ d ∈ U, UniformZ w (f d)) : Rows (fun d => pullLie G (f d)) U := by
  apply Rows.rmatrix
  intro i j
  unfold Rows Function.uncurry
  simp only [pullLie_eq]
  apply LiftsOn.sum
  intro a _
  have d i := (rows_D i (hf.rapply a) fun d hd => (un d hd).apply a).uncurry
  have g := (LiftsOn.id (U := U ×ˢ Set.univ)).snd.post F.ugc.lifts
  exact ((hf.uncurry.apply a |>.mul
    (LiftsOn.id.snd.post (uniform_D (F.ugc.entry _ _) a).lifts)).add
      ((d i).mul (g.entry a j))).add ((d j).mul (g.entry i a))

theorem uniform_L (F : Facing G l w) (hu : UniformZ w h) :
    UniformZ w (G.L h) := by
  have jet a : UniformZ w (fun X => jet4 h X a) := by
    cases a with
    | v i j => exact hu.entry i j
    | d k i j => exact uniform_D (hu.entry i j) k
    | dd k l i j => exact uniform_D (uniform_D (hu.entry i j) l) k
  apply UniformZ.matrix
  intro i j
  simp only [F.valid.expand_L]
  apply UniformZ.sum'
  intro a _
  apply UniformZ.mul' _ (jet a)
  simpa using ((Invoice.kernel_L a i j).recipe.sleeve (F.valid.coat F.uni).field.base).uniform

theorem voiced_tune (F : Facing G l w) (hu : UniformZ w h) (hf : Flo l h) :
    Voiced l.ell w (tuneRow G 0 h) := by
  let g X := G.L h X * G.gc X
  have fg : Flo l g := fun _ _ _ _ hk => by
    dsimp [g]
    rw [F.valid.field.flo_L (.of_uniform hu) hf _ _ _ _ hk, F.valid.field.still_gc _ _ _ _ hk,
      smul_mul_assoc]
  have r j : Flo l (fun X => row G h X j) := (fg.entry 2 j).const_smul (2 : KC)
  have u : UniformZ w g := (F.uniform_L hu).matMul F.ugc
  exact .make (.pi fun j => slice_uniform ((UniformZ.const 2).mul' (u.entry _ j)) _)
    (slice_twist (Flo.pi r) 0)

end Facing

namespace FrameOK

theorem tune_add (F : FrameOK G) (hh : Reg h) (hk : Reg k) :
    tuneRow G 0 (h+k) = tuneRow G 0 h + tuneRow G 0 k := by
  funext u j
  unfold tuneRow row
  rw [F.valid.field.L_add hh hk,Pi.add_apply,Matrix.add_mul,Matrix.add_apply,mul_add]; rfl

theorem tune_smul (F : FrameOK G) (hh : Reg h) (c : KC) :
    tuneRow G 0 (c • h) = c • tuneRow G 0 h := by
  funext u j
  unfold tuneRow row
  rw [F.valid.field.L_smul hh,Pi.smul_apply,smul_mul_assoc,Matrix.smul_apply,smul_eq_mul,mul_left_comm]
  rfl

theorem tune_conj (F : FrameOK G) (hh : Reg h) :
    tuneRow G 0 (bar h) = conjSong (tuneRow G 0 h) := by
  have g X i j : conj (G.gc X i j) = G.gc X i j := by
    change conj (↑(G.g X i j) : KC) = ↑(G.g X i j); simp
  funext u j
  simp [tuneRow, row, conjSong, F.valid.field.L_bar hh, Matrix.mul_apply, bar_apply, g, map_ofNat]

theorem tune_rev (F : FrameOK G) (revG : G.Reversible) (hh : Reg h) (sym : SymF h) :
    tuneRow G 0 (revF h) = revSong (tuneRow G 0 h) := by
  funext u j
  have e : rev (section4 0 u) = section4 0 (-u) := by
    funext i
    fin_cases i <;> simp [section4,rev_apply,revWeight]
  unfold revSong tuneRow row
  nth_rw 1 [← F.valid.field.rev_gc revG]
  rw [F.valid.field.L_rev revG hh sym, Matrix.mul_apply, Matrix.mul_apply,
      ← mul_smul_comm, Finset.smul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [revF_apply, revF_apply, e, smul_mul_smul_comm, show revWeight 2 = 1 from rfl, one_mul,
    ← mul_assoc, show revWeight i * revWeight i = 1 by fin_cases i <;> simp [revWeight],
    one_mul]

end FrameOK

end

/-! ## Pairing on the circuit -/

def echo (a Z : Song) : KC := mean fun u => a u ⬝ᵥ Z u

theorem echo_add (a b Z) : echo (a+b) Z = echo a Z + echo b Z := by
  unfold echo
  simp only [Pi.add_apply, add_dotProduct, mean_add]

theorem echo_sub (a b Z) : echo (a-b) Z = echo a Z - echo b Z := by
  unfold echo
  simp only [Pi.sub_apply, sub_dotProduct, mean_sub]

theorem echo_comm (a Z) : echo a Z = echo Z a :=
  mean_congr fun _ => dotProduct_comm ..

@[simp] theorem echo_zero (Z) : echo 0 Z = 0 := by
  simpa using echo_sub 0 0 Z

theorem echo_smul (c : KC) (a Z) : echo (c • a) Z = c * echo a Z := by
  unfold echo
  simp only [Pi.smul_apply, smul_dotProduct, smul_eq_mul, mean_cmul]

theorem echo_sum (a Z) : echo a Z = ∑ j, mean (fun u => a u j * Z u j) := by
  exact integralZ_sum _ _ (fun j u => a (2*K.pi*u) j * Z (2*K.pi*u) j)

theorem echo_tall {a} (ha : Voiced (-m) w a) (hz : HighVoice m w Z) : echo a Z = 0 :=
  (echo_sum ..).trans (Finset.sum_eq_zero fun j _ => hz j _ (ha j).round (ha j).uniform)

section
variable [GenericTheory] [IntegrationTheory]

theorem echo_price {a} (ha : Lifts a) (hz : Lifts Z) {q : ℝ} (hp : Price p a) (hq : Price q Z) :
    Price (p+q) (echo a Z) := by
  rw [echo_sum]
  exact Price.sum fun j _ => price_mean ((ha.apply j).mul (hz.apply j))
    (price_pi_iff.mpr fun u => ((hp.apply u).apply j).mul ((hq.apply u).apply j))

theorem liftsOn_echo {a z : D → Song} (ha : Rows a U) (hz : Rows z U) :
    LiftsOn (fun d => echo (a d) (z d)) U :=
  Rows.mean (v := fun d u => a d u ⬝ᵥ z d u) (by
    unfold Rows Function.uncurry dotProduct
    exact LiftsOn.sum fun j _ => (ha.uncurry.apply j).mul (hz.uncurry.apply j))

end

/-- Superimpose. -/
def chorus (μ : MeasureZ D) (z : D → Song) : Song :=
  fun u j => ∫ᶻ d, z d u j ∂μ

section

variable [GenericTheory] [IntegrationTheory]
variable {μ : MeasureZ D} [μ.Finite] {z : D → Song}

theorem echo_chorus {a : Song} (ha : Lifts a) (hz : Rows z μ.set) :
    echo a (chorus μ z) = ∫ᶻ d, echo a (z d) ∂μ := by
  simp only [echo_sum, integralZ_sum]
  exact Finset.sum_congr rfl fun j _ => mean_mul_integral (hz.rapply j) (ha.apply j)

theorem voiced_chorus (hz : Rows z μ.set) (hv : ∀ d ∈ μ.set, Voiced m w (z d)) :
    Voiced m w (chorus μ z) := fun j =>
  ⟨(hz.rapply j).round_integral (fun d hd => (hv d hd j).round)
      (fun d hd => (hv d hd j).uniform),
    (hz.rapply j).uniform_integral fun d hd => (hv d hd j).uniform⟩

end

/-! ## Reading individual coordinates -/

abbrev tap (a : Mark) : Ribbon := Pi.single a 1

theorem price_tap (a) : Price 0 (tap a) :=
  price_pi_iff.mpr fun b => by
    rw [tap, Pi.single_apply]
    split
    · exact Price.one
    · exact Price.zero

section
variable [RoundKit] [GenericTheory] {d : Ribbon} {a : Mark}

theorem dot_eq_of_prod (hv : Padded v) (hd : Padded d) {v' d'}
    (hv' : Padded v') (hd' : Padded d') (e : ∀ a, v a * d a = v' a * d' a) :
    dot v d = dot v' d' := by
  obtain ⟨w,h⟩ := hv
  obtain ⟨z,hz⟩ := exists_cover w
  rw [h.dot_eq hd hz, hv'.dot_eq hd' (z := z)]
  · simp_rw [e]
  · intro a ha
    rw [← e, h.trunc hz _ ha, zero_mul]

theorem dot_tap (ha : Price (-w) a.key.val) (hd : Padded d) : dot (tap a) d = d a := by
  obtain ⟨z,hz⟩ := exists_cover w
  rw [(pad_single ha 1).dot_eq hd hz, tabInt_single ⟨a, hz _ ha⟩]
  · simp
  · intro b hb
    rw [Pi.single_eq_of_ne (show b.val ≠ a from fun e => hb (Subtype.ext e)), zero_mul]

theorem omega_spin (hv : Padded v) (hd : Padded d) : omega (spin v) d = dot v d := by
  rw [omega_skew hv.spin hd, omega, spin_spin, dot_comm, ← neg_one_smul KC v,
      smul_dot hv hd, neg_one_mul, neg_neg]

end

/-! ## The displacement operator on Songs -/

def winds (l : Label) (Z : Song) : Motion :=
  fun X j => paint l (part Z j) X

theorem winds_slice (l Z x u) : winds l Z (section4 x u) = Z u :=
  funext fun _ => paint_sec ..

theorem winds_add (l Z Z') : winds l (Z+Z') = winds l Z + winds l Z' :=
  funext fun _ => funext fun _ => mul_add ..

theorem winds_smul (l Z) (c : KC) : winds l (c • Z) = c • winds l Z :=
  funext fun _ => funext fun _ => mul_left_comm _ _ _

theorem price_winds (l) (hp : Price p Z) : Price p (winds l Z) :=
  fun X j => price_paint l (price_part hp j) X

theorem flo_winds (hz : Voiced l.ell w Z) : Flo l (winds l Z) :=
  .pi fun j => flo_paint (hz j).round

theorem unif_winds [ElemTheory] (hl : Price (-w) l) (hz : Voiced l.ell w Z) :
    UniformZ w (winds l Z) :=
  .pi fun j => uniform_paint hl (hz j).uniform

theorem rows_winds {l : D → Label} {z : D → Song} (hl : LiftsOn l U) (hz : Rows z U) :
    Rows (fun d => winds (l d) (z d)) U :=
  Rows.rpi fun j => rows_paint hl (hz.rapply j)

def sway (G : Rest) (l : Label) (Z : Song) : Ribbon :=
  track l G 0 (pullLie G (winds l Z))

theorem FrameOK.echo (F : FrameOK G) [Surface] (hh : Reg h) (sym : SymF h) (hf : Flo l h)
    (hu : Reg u) (flo : Flo (-l) u) (ext : ∀ θ, u (section4 0 θ) = Z θ) :
    echo (tuneRow G 0 h) Z = omega (track l G 0 h) (track (-l) G 0 (pullLie G u)) := by
  obtain ⟨q,vac⟩ := F.vac
  simpa only [ext, trackFlux, PinProof.echo, tuneRow, pullLie] using (Surface.torque F.valid F.gaussian).torque hh hu sym hf flo vac

namespace Facing

variable [ElemTheory]

theorem echo_sway [Surface] (F : Facing G l w) (hh : Reg h) (sym : SymF h) (hf : Flo l h)
    (hz : Voiced (-l.ell) w Z) :
    echo (tuneRow G 0 h) Z = omega (track l G 0 h) (sway G (-l) Z) :=
  F.toFrameOK.echo hh sym hf (.of_uniform (unif_winds F.neg.lab hz)) (flo_winds hz)
    (winds_slice _ _ _)

variable [ProfileTheory] [ArcTheory] [TransferTheory] [FilterTheory]

theorem lieW_uniform (F : Facing G l w) (hz : Voiced l.ell w Z) :
    UniformZ w (pullLie G (winds l Z)) :=
  F.pullLie_uniform (unif_winds F.lab hz)

variable [Edge]

theorem sway_add (F : Facing G l w) (hz : Voiced l.ell w Z) (hk : Voiced l.ell w Z') :
    sway G l (Z+Z') = sway G l Z + sway G l Z' := by
  unfold sway
  rw [winds_add, pullLie_add G (.of_uniform (unif_winds F.lab hz))
    (.of_uniform (unif_winds F.lab hk))]
  exact F.rules.add _ _ (.of_uniform (F.lieW_uniform hz)) (.of_uniform (F.lieW_uniform hk))

theorem sway_smul (F : Facing G l w) (hz : Voiced l.ell w Z) (c : KC) :
    sway G l (c • Z) = c • sway G l Z := by
  unfold sway
  rw [winds_smul, pullLie_smul G (.of_uniform (unif_winds F.lab hz))]
  exact F.rules.smul _ _ _ (.of_uniform (F.lieW_uniform hz))

theorem sway_zero (F : Facing G l w) : sway G l 0 = 0 := by
  simpa using F.sway_smul .zero 0

theorem sway_sub (F : Facing G l w) (hz : Voiced l.ell w Z) (hk : Voiced l.ell w Z') :
    sway G l (Z-Z') = sway G l Z - sway G l Z' :=
  eq_sub_of_add_eq ((F.sway_add (hz.sub hk) hk).symm.trans (by rw [sub_add_cancel]))

omit [ElemTheory] in
theorem pad_lie (F : Facing G l w) (hu : UniformZ w u) (flo : Flo l u) :
    Pad w (track l G 0 (pullLie G u)) :=
  F.rules.pad F.nonneg F.uni (F.pullLie_uniform hu) (F.pullLie_flo flo (.of_uniform hu)) F.ell

theorem pad_sway (F : Facing G l w) (hz : Voiced l.ell w Z) : Pad w (sway G l Z) :=
  F.pad_lie (unif_winds F.lab hz) (flo_winds hz)

theorem rows_sway (F : Facing G l w)
    {j : D → Label} {z : D → Song} (hj : LiftsOn j U) (hz : Rows z U)
    (pw : ∀ d ∈ U, Price (-w) (j d))
    (hv : ∀ d ∈ U, Voiced (j d).ell w (z d)) :
    Rows (fun d => sway G (j d) (z d)) U :=
  have h d hd := unif_winds (pw d hd) (hv d hd)
  F.rules.rows hj (.const _) (F.pullLie_rows (rows_winds hj hz) h)
    fun d hd _ _ => (F.pullLie_uniform (h d hd)).hol _

end Facing

/-- On this receiving Song, an angular displacement tests as the
corresponding coordinate of its response. -/
def receiver (G : Rest) (l : Label) (a : Mark) :=
  tuneRow G 0 (grant G (-l) (spin (tap a)))

namespace Facing

variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
variable [Surface] [Edge] [RoundKit] [ProfileTheory] {a : Mark}

theorem receiver_voiced (F : Facing G l w) (ha : Price (-w) a.key.val) :
    Voiced (-l.ell) w (receiver G l a) :=
  let h := (F.neg.granted (pad_single ha 1).spin).1
  F.neg.voiced_tune h.uniform h.flo

variable [GenericTheory]

theorem receive (F : Facing G l w) (ha : Price (-w) a.key.val)
    (hu : UniformZ w u) (flo : Flo l u) (ext : ∀ θ, u (section4 0 θ) = Z θ) :
    echo (receiver G l a) Z = track l G 0 (pullLie G u) a := by
  obtain ⟨h,e⟩ := F.neg.granted (pad_single ha 1).spin
  have d := (F.pad_lie hu flo).padded
  rw [receiver, F.toFrameOK.echo h.reg h.normal.sym h.flo (.of_uniform hu) (by simpa) ext,
    neg_neg, e, omega_spin (pad_single ha 1).padded d, dot_tap ha d]

theorem receive_sway (F : Facing G l w) (ha : Price (-w) a.key.val)
    (hz : Voiced l.ell w Z) :
    echo (receiver G l a) Z = sway G l Z a :=
  F.receive ha (unif_winds F.lab hz) (flo_winds hz) (winds_slice _ _ _)

theorem extends_sway (F : Facing G l w) (hz : Voiced l.ell w Z)
    (hu : UniformZ w u) (flo : Flo l u) (ext : ∀ θ, u (section4 0 θ) = Z θ) :
    track l G 0 (pullLie G u) = sway G l Z := by
  funext a
  by_cases h : Price (-w) a.key.val
  · rw [← F.receive h hu flo ext, F.receive_sway h hz]
  · rw [(F.pad_lie hu flo).van h,(F.pad_sway hz).van h]

theorem above_sway (F : Facing G l w) (hz : Voiced l.ell w Z)
    (B : Facing G l r) (high : HighVoice l.ell r Z) :
    Above r (sway G l Z) := by
  intro a ha
  by_cases h : Price (-w) a.key.val
  · rw [← F.receive_sway h hz]
    exact echo_tall (B.receiver_voiced ha) high
  exact (F.pad_sway hz).van h

theorem sway_chorus [IntegrationTheory] (F : Facing G l w)
    {μ : MeasureZ D} [μ.Finite] {z : D → Song} (hz : Rows z μ.set)
    (hv : ∀ d ∈ μ.set, Voiced l.ell w (z d))
    (ha : Price (-w) a.key.val) :
    sway G l (chorus μ z) a = ∫ᶻ d, sway G l (z d) a ∂μ := by
  rw [← F.receive_sway ha (voiced_chorus hz hv),
      echo_chorus (F.receiver_voiced ha).uniform.lifts hz]
  exact integralZ_congr fun d hd => F.receive_sway ha (hv d hd)

end Facing

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.PinProof
