module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Drum.Flat.Flat

/-!
# The inner flat solution: construction

Here we finish `Flat.run`. Besides carrier algebra and angular
differentiations, the ingredients are

* time interpolation on the incoming cylinder (to freely
  handle higher time derivatives of the axial profile at
  normalized cost),
* estimating the very high order smooth jets under the
  sphere integral, with the time oscillation already factored
  out.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Drum.Flat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open WJ Ultra
open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise Real
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped Ultra.Grow

variable {W : Scale} {s L : Hy ℝ}
variable {I : Type} [Fintype I]
local notation "V₀" => I → ℝ
variable {x : Hy X} {y : Hy Y} {z : Hy Z}

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Hy ℝ}
variable {f g : Hy (Z → E)}

/-! ### Cost of higher cylinder derivatives -/

lemma coarse (W : Scale) : (h W ≐[W.poly] 1) ∧ W.K ≐[W.poly] 1 := by
  constructor
  · ugrow [(axes W).2.1,W.a_poly]
  · ugrow [(axes W).1,W.a_poly]

lemma ScaleOK.rich (p : ScaleOK W s L) :
    (L ≐[W.poly] 1) ∧ s ≐[W.poly] 1 := by
  constructor <;> ugrow [p.gain,p.width,W.a_poly,W.sub_le]

lemma vanish {f : Z → E} {z : Z} (h : f =ᶠ[𝓝 z] 0) {v : Z → Z} :
    dz v f =ᶠ[𝓝 z] 0 :=
  h.eventuallyEq_nhds.mono fun _ e => (dz_congr e).trans (dz_const _)

lemma vanish_dt {f : Z → E} {z : Z} (h : f =ᶠ[𝓝 z] 0) (n : ℕ) :
    dtN n f =ᶠ[𝓝 z] 0 := by
  induction n with
  | zero => exact h
  | succ n ih => exact vanish ih

namespace Book
variable (p : Book W f)
include p

lemma o (i : Idx) : Book W (O i f) := by
  obtain ⟨A,c,k⟩ := p.crude
  exact ⟨p.field.mono fun h => h.o i, p.tail.mono fun h y hy b => vanish (h y hy b),
    A/h W,by ugrow [c,coarse W], fun y hy =>
      (k y hy).angular (grain_open W) hy (by ugrow [axes W]) i⟩

lemma dt : Book W (Dt f) := by
  obtain ⟨A,c,k⟩ := p.crude
  exact ⟨p.field.mono fun h => h.dt, p.tail.mono fun h y hy b => vanish (h y hy b),
    A/h W,by ugrow [c,coarse W], fun y hy => (k y hy).dt (grain_open W)⟩

lemma map (l : E →L[ℝ] F) : Book W (l ∘ f) := by
  obtain ⟨A,c,k⟩ := p.crude
  refine ⟨p.field.mono (field_comp l), p.tail.mono (fun h y hy b => (h y hy b).mono ?_),
    A,c,fun y hy => JAt.map l (k y hy)⟩
  intro _ a
  simp [a]

lemma add (q : Book W g) : Book W (f + g) := by
  obtain ⟨A,c,k⟩ := p.crude
  obtain ⟨B,d,r⟩ := q.crude
  refine ⟨(p.field.and q.field).mono (fun h => h.1.add h.2),
    (p.tail.and q.tail).mono (fun h y hy b => by
      simpa using (h.1 y hy b).add (h.2 y hy b)),
    |A|+|B|,by ugrow [c,d],?_⟩
  intro y hy
  exact JAt.add ((k y hy).mono (by ugrow [])) ((r y hy).mono (by ugrow []))

lemma high_ok : Book W (high W.K f) := by
  obtain ⟨A,c,k⟩ := p.dt.crude
  refine ⟨p.field.mono (fun h => field_high h W.K),
    p.dt.tail.mono (fun h y hy b => (h y hy b).mono fun _ a => by simp [high,a]),
    W.K⁻¹ * A, by ugrow [c,coarse W], ?_⟩
  exact fun y hy => (JAt.const (by ugrow [])).smul (k y hy)

end Book

lemma Book.interp {f : Hy (Z → ℝ)} (p : Book W f) (q : Sound W f A)
    (t : 1 ≲[W.poly] A) :
    Slice (fun y C => Dt f (0,y) ≲[W.sub] A*W.K^1*C) := by
  refine time_interp p.field q ?_ 1
  obtain ⟨B,c,k⟩ := p.crude
  filter_upwards [time_tail (W := W) (A := A) (B := B) (by ugrow [t,c])] with n le
  majorize [slice_room 1,slice_round] with y C a r
  by_cases b : Belt 1 y.1
  · ugrow [((k y r).dtN n).value,le,a b]
  have h : Ev (1 < |y.1|) := by unfold Belt at b; ugrow [b]
  have e : Ev (dtN n f (0,y) = 0) :=
    (p.tail.and (r.and h)).mono fun h => (vanish_dt (h.1 y h.2.1 h.2.2) n).eq_of_nhds
  ugrow [e]

lemma Book.more [FiniteDimensional ℝ E] (p : Book W f) (q : Quiet W f A)
    (t : 1 ≲[W.poly] A) : Quiet W (high W.K f) A := by
  have h : Slice (fun y C => ∀ i, read i (Dt f (0,y)) ≲[W.sub] A*W.K^1*C) := by
    apply slice_all; intro i
    majorize [(p.map (read i)).interp (q.sound _ (.of_forall fun _ _ => rfl)) t,slice_round]
      with y C a r
    have e : Ev (Dt (read i ∘ f) (0,y) = read i (Dt f (0,y))) :=
      (p.field.and r).mono fun h => dz_comp _ h.1 _ h.2
    ugrow [a,e]
  majorize [h] with y C a
  unfold high
  vgrow [read_pay a,axes W]

lemma dt_high {f : Z → E} {z : Z} (h : sm f z) (K : ℝ) :
    Dt (high K f) z = high K (Dt f) z := by
  unfold high Dt
  rw [dz_smul contDiffAt_const h.dt,dz_const,zero_smul,zero_add]

lemma o_high {f : Z → E} {z : Z} (h : sm f z) (K : ℝ) (i : Idx) :
    O i (high K f) z = high K (O i f) z := by
  unfold high O
  rw [dz_smul contDiffAt_const h.dt,dz_const,zero_smul,zero_add,dz_dt_o h i]

lemma oo_high {f : Z → E} {z : Z} (h : Field f) (hz : round z) (K : ℝ) (i : Idx) :
    O i (O i (high K f)) z = high K (O i (O i f)) z := by
  rw [← o_high ((h.o i).sm hz)]
  exact dz_on hz (((field_high h K).o i).sm hz) ((field_high (h.o i) K).sm hz)
    (to_ i) (.of_forall fun _ hz => o_high (h.sm hz) K i)

omit [NormedSpace ℝ E] in
lemma Quiet.eq (p : Quiet W f A) (e : Ev (∀ z, round z → g z = f z)) :
    Quiet W g A := by
  majorize [p,slice_round] with y C a r
  have v : Ev (g (0,y) = f (0,y)) := (e.and r).mono fun h => h.1 _ h.2
  vgrow [a,v]

lemma Input.higher [FiniteDimensional ℝ E] (p : Input W s L f) :
    Input W s L (high W.K f) where
  toScaleOK := p.toScaleOK
  toBook := p.toBook.high_ok
  value := p.toBook.more p.value (by ugrow [p.rich])
  first i := ((p.toBook.o i).more (p.first i) (by ugrow [p.rich])).eq
    (p.field.mono fun h _ hz => o_high (h.sm hz) _ _)
  second i := (((p.toBook.o i).o i).more (p.second i) (by ugrow [p.rich])).eq
    (p.field.mono fun h _ hz => oo_high h hz _ _)
  speed := (p.toBook.dt.more p.speed (by ugrow [])).eq
    (p.field.mono fun h _ hz => dt_high (h.sm hz) _)

/-! ### Volume algebra -/

omit [NormedSpace ℝ E] in
lemma Quiet.add (p : Quiet W f A) (q : Quiet W g A) : Quiet W (f + g) A := by
  majorize [p,q] with y C a b
  simp only [Pi.add_apply]
  vgrow [a,b]

lemma Quiet.map (p : Quiet W f A) (l : E →L[ℝ] F) : Quiet W (l ∘ f) A := by
  majorize [p] with y C a
  simp only [Function.comp_apply]
  vgrow [a,cost_cl _ l (f (0,y))]

lemma oo_add {f g : Z → E} {z : Z} (h : Field f) (k : Field g)
    (hz : round z) (i : Idx) :
    O i (O i (f + g)) z = O i (O i f) z + O i (O i g) z := by
  rw [← dz_add ((h.o i).sm hz) ((k.o i).sm hz)]
  exact dz_on hz (((h.add k).o i).sm hz) (((h.o i).add (k.o i)).sm hz)
    (to_ i) (.of_forall fun _ hz => dz_add (h.sm hz) (k.sm hz))

lemma Volume.add (p : Volume W s L f) (q : Volume W s L g) : Volume W s L (f + g) where
  field := (p.field.and q.field).mono fun h => h.1.add h.2
  value := p.value.add q.value
  first i := ((p.first i).add (q.first i)).eq
    ((p.field.and q.field).mono fun h _ hz => dz_add (h.1.sm hz) (h.2.sm hz))
  second i := ((p.second i).add (q.second i)).eq
    ((p.field.and q.field).mono fun h _ hz => oo_add h.1 h.2 hz i)

lemma Volume.map (p : Volume W s L f) (l : E →L[ℝ] F) : Volume W s L (l ∘ f) where
  field := p.field.mono (field_comp l)
  value := p.value.map l
  first i := ((p.first i).map l).eq (p.field.mono fun h _ hz => dz_comp l h _ hz)
  second i := ((p.second i).map l).eq (p.field.mono fun h _ hz =>
    map_dz l (h.o i) ((field_comp l h).o i) (fun _ hz => dz_comp l h _ hz) hz (to_ i))

lemma Input.add (p : Input W s L f) (q : Input W s L g) : Input W s L (f + g) where
  toScaleOK := p.toScaleOK
  toBook := p.toBook.add q.toBook
  value := (p.toVolume.add q.toVolume).value
  first := (p.toVolume.add q.toVolume).first
  second := (p.toVolume.add q.toVolume).second
  speed := (p.speed.add q.speed).eq
    ((p.field.and q.field).mono fun h _ hz => dz_add (h.1.sm hz) (h.2.sm hz))

lemma Input.map (p : Input W s L f) (l : E →L[ℝ] F) : Input W s L (l ∘ f) where
  toScaleOK := p.toScaleOK
  toBook := p.toBook.map l
  value := (p.toVolume.map l).value
  first := (p.toVolume.map l).first
  second := (p.toVolume.map l).second
  speed := (p.speed.map l).eq (p.field.mono fun h _ hz => dz_comp l h _ hz)

lemma Volume.prod {g : Hy (Z → F)} (p : Volume W s L f) (q : Volume W s L g) :
    Volume W s L (fun z => (f z,g z)) := by
  convert (p.map (.inl ℝ E F)).add (q.map (.inr ℝ E F)) using 1
  funext i z
  simp

lemma Volume.pi [Nonempty I] {f : Hy (Z → I → E)}
    (p : ∀ i, Volume W s L (fun z => f z i)) : Volume W s L f := by
  classical
  have h (t : Finset I) (n : t.Nonempty) :
      Volume W s L (fun z => ∑ i ∈ t, (Pi.single i (f z i) : I → E)) := by
    induction n using Finset.Nonempty.cons_induction with
    | singleton i =>
      simp only [Finset.sum_singleton]
      exact (p i).map (.single ℝ (fun _ => E) i)
    | cons i t n m ih =>
      simp only [Finset.sum_cons]
      exact ((p i).map (.single ℝ (fun _ => E) i)).add ih
  convert h _ Finset.univ_nonempty using 1
  funext j z i
  rw [Finset.sum_apply,Fintype.sum_pi_single]

lemma Volume.eq (p : Volume W s L f) (k : Ev (Field g))
    (e : Ev (∀ z, round z → g z = f z)) : Volume W s L g := by
  have a (i) : Ev (∀ z, round z → O i g z = O i f z) := by
    filter_upwards [k,p.field,e] with _ k h e z hz
    exact dz_on hz (k.sm hz) (h.sm hz) (to_ i) (.of_forall e)
  refine ⟨k,p.value.eq e, fun i => (p.first i).eq (a i), fun i => (p.second i).eq ?_⟩
  filter_upwards [k,p.field,a i] with _ k h e z hz
  exact dz_on hz ((k.o i).sm hz) ((h.o i).sm hz) (to_ i) (.of_forall e)

lemma oo_smul {f : Z → E} {a : Z → ℝ} {z : Z} (h : sm a z) (k : sm f z) (i : Idx) :
    O i (O i (fun z => a z • f z)) z =
    (O i (O i a) z • f z + O i a z • O i f z) +
    (O i a z • O i f z + a z • O i (O i f) z) := by
  have e : O i (fun z => a z • f z) =ᶠ[𝓝 z]
      fun w => O i a w • f w + a w • O i f w := by
    filter_upwards [(h.of_le (show 1 ≤ _ by decide)).eventually (by decide),
      (k.of_le (show 1 ≤ _ by decide)).eventually (by decide)] with w h k
    unfold O dz
    rw [fderiv_fun_smul (h.differentiableAt (by decide)) (k.differentiableAt (by decide))]
    simp [add_comm]
  rw [O,dz_congr e,dz_add ((h.o i).fun_smul k) (h.fun_smul (k.o i)),
    dz_smul (h.o i) k,dz_smul h (k.o i)]

def Tariff (W : Scale) (a : Hy (Z → ℝ)) :=
  Ev (Sm a) ∧ ∀ z : Hy Z, Ev (round z) → (a z ≲[W.sub] 1) ∧
    ∀ i, (O i a z ≲[W.sub] 1) ∧ O i (O i a) z ≲[W.sub] 1

lemma Volume.smul (p : Volume W s L f) (t : ScaleOK W s L)
    {a} (k : Tariff W a) : Volume W s L (fun z => a z • f z) where
  field := (p.field.and k.1).mono fun h => h.1.smul h.2
  value := by
    majorize [p.value,slice_round] with y C b r
    vgrow [b,(k.2 (0,y) r).1]
  first i := by
    majorize [p.value,p.first i,slice_round] with y C b c r
    have e := (p.field.and (k.1.and r)).mono fun h => dz_smul (v := vo i) (z := (0,y))
      (h.2.1 h.2.2) (h.1.sm h.2.2)
    obtain ⟨u,v⟩ := k.2 (0,y) r
    vgrow [e,b,c,u,v i,t.gain]
  second i := by
    majorize [p.value,p.first i,p.second i,slice_round] with y C b c d r
    have e := (p.field.and (k.1.and r)).mono fun h => oo_smul (z := (0,y))
      (h.2.1 h.2.2) (h.1.sm h.2.2) i
    obtain ⟨u,v⟩ := k.2 (0,y) r
    vgrow [e,b,c,d,u,v i,t.gain]

lemma qi_tariff (W : Scale) (i : Fin 4) : Tariff W (qi i) := by
  refine ⟨.of_forall (fun hz => qi_sm i hz), ?_⟩
  intro z hz
  have n : (1 : Hy ℝ) ≲[W.sub] 1 := by ugrow []
  have a : Lens W.sub 1 1 1 z 1 (qi i) := by
    cases i using Fin.cases with
    | zero => simp [Lens,qi,q]; exact JAt.const (by ugrow [])
    | succ i =>
      simp only [Lens,qi,q,tx_succ]
      exact (Lens.normal hz n).map (ContinuousLinearMap.proj i)
  have o : Open 1 1 1 := .of_forall (by simp)
  refine ⟨by ugrow [a.value],fun j => ?_⟩
  have b := a.angular o hz n j
  constructor
  · ugrow [b.value]
  · ugrow [(b.angular o hz n j).value]

lemma o_time {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) (i : Idx) :
    O i (fun z => f z.2.1) = 0 := by
  funext z
  unfold O dz
  change (fderiv ℝ (f ∘ fun z => z.2.1) z) _ = _
  rw [((h.differentiable (by decide) _).hasFDerivAt.comp z (hasFDerivAt_snd.fst)).fderiv]
  exact map_zero (fderiv ℝ f z.2.1)

lemma tariff_time (W : Scale) (f : Hy (ℝ → ℝ))
    (h : Ev (ContDiff ℝ ∞ f ∧ ∀ t, |f t| ≤ 1)) :
    Tariff W (fun z => f z.2.1) := by
  refine ⟨h.mono (fun h _ _ => (h.1.comp contDiff_id.snd.fst).contDiffAt), fun z _ =>
    ⟨by ugrow [h.mono (fun h => h.2 z.2.1)], fun i => ?_⟩⟩
  have e := h.mono fun h =>
    (show O i (fun z => f z.2.1) z = 0 ∧ O i (O i (fun z => f z.2.1)) z = 0 by
      rw [o_time h.1]; exact ⟨rfl,dz_const 0⟩)
  constructor <;> ugrow [e]

/-! ### Packet jet -/

def vane : E × E →L[ℝ] E × E :=
  (ContinuousLinearMap.snd ..).prod (-(ContinuousLinearMap.fst ..))

lemma vane_wave (a : E × E) (θ : ℝ) :
    wavelet (vane a) θ = wavelet a (θ + π/2) := by
  change wavelet (a.2,-a.1) _ = _
  simp [wavelet,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two,add_comm]

def song (K : ℝ) (g : Z → E × E) (z : Z) := wavelet (g z) (K*z.2.1)

def nextAmp (K : ℝ) (g : Z → E × E) := (vane ∘ g) + high K g

def packet (K : ℝ) (g : Z → E × E) (z : Z) : Jet2 E :=
  let g₁ := nextAmp K g
  let g₂ := nextAmp K g₁
  ((song K g z,fun i => qi i z • song K g₁ z),fun i j => qi i z • qi j z • song K g₂ z)

section
variable {K : ℝ} {g : Z → E × E} (h : Field g)
include h

lemma next_field (K : ℝ) : Field (nextAmp K g) :=
  (field_comp (vane (E := E)) h).add (field_high h K)

lemma song_sm (K : ℝ) : Sm (song K g) :=
  fun _ hz => cd_wavelet (h.sm hz) (contDiffAt_const.mul contDiffAt_id.snd.fst)

variable (k : K ≠ 0)
include k

lemma dt_song {z : Z} (hz : round z) :
    Dt (song K g) z = K • song K (nextAmp K g) z := by
  let f : Z → ℝ := fun z => K*z.2.1
  have c : sm f z := contDiffAt_const.mul contDiffAt_id.snd.fst
  have d : Dt f z = K := by
    unfold Dt f
    rw [dz_mul contDiffAt_const (show sm (fun z => z.2.1) z from contDiffAt_id.snd.fst),dz_const,dz_t]
    simp [vt]
  unfold Dt song dz
  rw [fderiv_wavelet (h.sm hz).df c.df]
  unfold Dt dz at d
  rw [d,nextAmp,Pi.add_apply,wavelet_add,Function.comp_apply,vane_wave,
    high,wavelet_smul,smul_add,smul_inv_smul₀ k]
  exact add_comm ..

omit h k in
lemma high_qi {f : Z → E} {z : Z} (hz : round z) (a : sm f z) (i : Fin 4) :
    high K (fun z => qi i z • f z) z = qi i z • high K f z := by
  unfold high
  rw [Dt,dz_smul (qi_sm i hz) a,← Dt,dt_qi,zero_smul,zero_add,smul_comm]

lemma high_song {z : Z} (hz : round z) :
    high K (song K g) z = song K (nextAmp K g) z := by
  rw [high,dt_song h k hz,inv_smul_smul₀ k]

lemma high_packet (a : Field (packet K g)) {z : Z} (hz : round z) :
    high K (packet K g) z = packet K (nextAmp K g) z := by
  have e (l : Jet2 E →L[ℝ] E) : l (high K (packet K g) z) = high K (l ∘ packet K g) z := by
    unfold high Dt
    rw [dz_comp l a _ hz,map_smul]
  have h₁ := next_field h K
  have h₂ := next_field h₁ K
  refine Prod.ext (Prod.ext ((e low).trans (high_song h k hz)) (funext fun i => (e (middle i)).trans ?_))
    (funext fun i => funext fun j => (e (top i j)).trans ?_)
  · exact (high_qi hz (song_sm h₁ K hz) i).trans
      (congrArg (qi i z • ·) (high_song h₁ k hz))
  · exact (high_qi hz ((qi_sm j hz).fun_smul (song_sm h₂ K hz)) i).trans
      (congrArg (qi i z • ·) ((high_qi hz (song_sm h₂ K hz) j).trans
        (congrArg (qi j z • ·) (high_song h₂ k hz))))

lemma stairs (a : Field (packet K g)) : Ladder K (packet K g) where
  first i _ hz := by rw [high_packet h k a hz]; rfl
  next i j _ hz := by rw [high_packet h k a hz]; rfl

end

variable [FiniteDimensional ℝ E]
variable {g : Hy (Z → E × E)}

lemma Input.next (p : Input W s L g) : Input W s L (nextAmp W.K g) :=
  (p.map (vane (E := E))).add p.higher

omit [FiniteDimensional ℝ E] in
lemma song_volume (p : Input W s L g) : Volume W s L (song W.K g) :=
  ((p.toVolume.map (.fst ℝ E E)).smul p.toScaleOK
    (tariff_time W (fun t => Real.cos (W.K*t)) (.of_forall
      ⟨(contDiff_const.mul contDiff_id).cos, fun _ => Real.abs_cos_le_one _⟩))).add
    ((p.toVolume.map (.snd ℝ E E)).smul p.toScaleOK
      (tariff_time W (fun t => Real.sin (W.K*t)) (.of_forall
        ⟨(contDiff_const.mul contDiff_id).sin, fun _ => Real.abs_sin_le_one _⟩)))

lemma packet_volume (p : Input W s L g) : Volume W s L (packet W.K g) := by
  unfold packet
  refine ((song_volume p).prod ?_).prod ?_
  · exact Volume.pi (fun i => (song_volume p.next).smul p.toScaleOK (qi_tariff W i))
  · exact Volume.pi (fun i => Volume.pi (fun j =>
      ((song_volume p.next.next).smul p.toScaleOK (qi_tariff W j)).smul p.toScaleOK (qi_tariff W i)))

section
omit [FiniteDimensional ℝ E]

lemma step {C θ : Hy ℝ} {v : Hy E} (h : ‖Dt g z‖ ≲[W.sub] 1*C)
    (e : ‖wavelet (g z) (θ + π/2) - v‖ ≲[W.sub] W.K⁻¹*C) :
    ‖wavelet (nextAmp W.K g z) θ - v‖ ≲[W.sub] W.K⁻¹*C := by
  simp only [nextAmp,Pi.add_apply,wavelet_add,Function.comp_apply,vane_wave,
    high,add_sub_right_comm]
  vgrow [e,h,wavelet_cost (W.K⁻¹ • Dt g z) θ]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma duo {u : Hy (E × F)} (a : ‖u.1‖ ≲[W.sub] A) (b : ‖u.2‖ ≲[W.sub] A) :
    ‖u‖ ≲[W.sub] A := by
  have e : Ev (‖u‖ ≤ ‖u.1‖ + ‖u.2‖) :=
    .of_forall (by
      intro _
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _)))
  ugrow [e,a,b]

lemma shoe {a : Hy ℝ} {u : Hy ℝ} (h : a ≲[W.sub] 1) (k : u ≲[W.sub] A) :
    ‖a‖ * u ≲[W.sub] A := by ugrow [h,k]

end

lemma inch (p : Input W s L g) :
    Quiet W (packet W.K (nextAmp W.K g) - center W.K g) W.K⁻¹ := by
  majorize [p.speed,p.next.speed,p.next.next.speed,slice_round] with y C a b c r
  have u i := ((qi_tariff W i).2 (0,y) r).1
  simp only [Pi.sub_apply,packet,center]
  refine duo (duo (step a ?_) (pay_pi fun i => ?_))
    (pay_pi fun i => pay_pi fun j => ?_)
  · simp only [sub_self,norm_zero]
    ugrow []
  · simp only [Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,modGrad,qi,← smul_sub,song,norm_smul]
    refine shoe (u i) (step b (step a ?_))
    simp only [wavelet_pow_shift,sub_self,norm_zero]
    ugrow []
  · simp only [Prod.snd_sub,Pi.sub_apply,topHess,mul_smul,qi,← smul_sub,song,norm_smul]
    refine shoe (u i) (shoe (u j) (step c (step b (step a ?_))))
    simp only [wavelet_pow_shift,sub_self,norm_zero]
    ugrow []

omit [FiniteDimensional ℝ E] in
lemma center_sm {g : Z → E × E} (h : Field g) (K : ℝ) :
    Sm (center K g) := by
  intro z hz
  have b := cd_wavelet (h.sm hz)
    (((contDiffAt_const (c := K)).mul contDiffAt_id.snd.fst).add (contDiffAt_const (c := π/2)))
  exact (b.prodMk (contDiffAt_pi.mpr fun i => (qi_sm i hz).smul (song_sm h K hz).neg)).prodMk
    (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      ((qi_sm i hz).mul (qi_sm j hz)).smul b.neg)

/-! ### Demodulation under the integral -/

section
omit [FiniteDimensional ℝ E]

def offset (K : ℝ) (x : X) (n : N) := K*((listen x n).2.1 - x 0)

def ring (K : ℝ) (b : Z → E × E) (x : X) (n : N) :=
  (wavelet (b (listen x n)) (offset K x n),
   wavelet (b (listen x n)) (offset K x n + π/2))

def edge (K : ℝ) (b : Z → E × E) (x : X) := K • ∫ n, ring K b x n ∂sphere

def outerPair (K : ℝ) (g : Z → E × E) :=
  edge K (nextAmp K (nextAmp K g))

lemma ring_page {b : Z → E × E} (h : Field b) (K : ℝ) (x : X) {n : N} (r : circle n) :
    ContDiffAt ℝ ∞ (Function.uncurry (ring K b)) (x,n) := by
  have c := listen_cd.contDiffAt (x := (x,n))
  have d : ContDiffAt ℝ ∞ (Function.uncurry (offset K)) (x,n) :=
    contDiffAt_const.mul (c.snd.fst.sub (((contDiff_apply ℝ ℝ 0).comp contDiff_fst).contDiffAt))
  have a := (h.sm (z := Function.uncurry listen (x,n)) r).comp _ c
  exact (cd_wavelet a d).prodMk (cd_wavelet a (d.add contDiffAt_const))

lemma ring_int {b : Z → E × E} (h : Field b) (K : ℝ) (x : X) :
    Integrable (ring K b x) sphere :=
  int_sphere fun _ r => ((ring_page h K x r).comp (f := fun n => (x,n)) _
    (contDiffAt_const.prodMk contDiffAt_id)).continuousAt

lemma outer_cd {g : Z → E × E} (h : Field g) (K : ℝ) :
    ContDiff ℝ ∞ (outerPair K g) := by
  unfold outerPair edge
  rw [← sphere_rest]
  exact (contDiff_const (c := K)).smul (contDiff_iff_contDiffAt.mpr fun x =>
    contDiffAt_setIntegral_compact (μ := sphere) compact_unit
      (fun _ r => ring_page (next_field (next_field h K) K) K x r) (by decide))

end

lemma edge_tone {K : ℝ} {g : Z → E × E} (k : K ≠ 0) (h : Field g)
    (a : Field (packet K g)) (x : X) :
    shoot K (packet K g) x = wavelet (outerPair K g x) (K*x 0) := by
  let g₁ := nextAmp K g
  let g₂ := nextAmp K g₁
  let l : E × E →L[ℝ] E :=
    Real.cos (K*x 0) • ContinuousLinearMap.fst .. + Real.sin (K*x 0) • ContinuousLinearMap.snd ..
  change _ = l (K • ∫ n, ring K g₂ x n ∂sphere)
  rw [map_smul,← l.integral_comp_comm (ring_int (next_field (next_field h K) K) K x),
    ← integral_smul]
  unfold shoot emit
  refine integral_congr_ae (sphere_ae.mono fun n r => ?_)
  have fst (z : Z) (hz : round z) : (low ∘ high K (packet K g)) z = song K g₁ z := by
    rw [Function.comp_apply,high_packet h k a hz]; rfl
  have hz : round (listen x n) := r
  have hg : Field g₁ := next_field h K
  refine (dz_on hz ((field_comp low (field_high a K)).sm hz) (song_sm hg K hz) tt
    (.of_forall fst)).trans ((dt_song hg k hz).trans ?_)
  change K • wavelet (g₂ (listen x n)) _ = K • wavelet (ring K g₂ x n) (K*x 0)
  rw [ring,← wavelet_shift,offset,mul_sub,sub_add_cancel]

section
omit [FiniteDimensional ℝ E]

lemma clip {g : Z → E × E} {v b : ℝ} (h : Field g)
    (p : ∀ t, |t-v| < b → ∀ n, circle n → g (0,t,n) = 0) (K : ℝ) :
    ∀ t, |t-v| < b → ∀ n, circle n → nextAmp K g (0,t,n) = 0 := by
  intro t a n r
  have e : (fun s => g (0,s,n)) =ᶠ[𝓝 t] 0 :=
    (((continuousAt_id.sub continuousAt_const).abs).eventually (gt_mem_nhds a)).mono
      fun s m => p s m n r
  have d : Dt g (0,t,n) = 0 :=
    (((h.sm (z := (0,t,n)) r).df.hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_const t (0:ℝ)).prodMk ((hasDerivAt_id' t).prodMk (hasDerivAt_const t n)))).unique
        ((hasDerivAt_const t (0 : E × E)).congr_of_eventuallyEq e)
  simp [nextAmp,p t a n r,high,d]

lemma cut {g : Z → E × E} (h : Field g) (K : ℝ) (x : X) (b : ℝ) (a : radius x < b)
    (p : ∀ t, |t-x 0| < b → ∀ n, circle n → g (0,t,n) = 0) :
    outerPair K g x = 0 := by
  rw [outerPair,edge,integral_eq_zero_of_ae,smul_zero]
  refine sphere_ae.mono fun n r => ?_
  have m : |x ⬝ᵥ q n - x 0| < b :=
    lt_of_le_of_lt (by simpa [dot_q,r,radius] using abs_dotProduct_le (sp x) n) a
  simp [ring,listen,clip (next_field h K) (clip h p K) K _ m n r,wavelet_zero]

end

omit [FiniteDimensional ℝ E] in
lemma ring_loupe {n : Hy N} (r : Ev (circle n))
    (a : Grain W (listen x n) A g) :
    Loupe W x A (fun y => ring W.K g y n) := by
  have nc := direction_cost (z := listen x n) r
  change ‖n‖ ≲ 1 at nc
  have d : Loupe W x (W.K⁻¹^2) (fun y => (sp y - sp x) ⬝ᵥ n) := by
    have f := (Magnify.space (h W) (W.K⁻¹^2) x).mono_budget W.sub.base_le
    unfold Loupe Magnify
    unfold dotProduct
    apply JAt.sum; intro i _
    exact ((f.apply i).mul (JAt.const (A := 1) (by ugrow [nc,rat n i]))).mono (by ugrow [])
  have t : Loupe W x A (fun y => g (listen y n)) := by
    refine a.via (grain_open W) (.of_forall (by intro; rw [zoom_zero])) ?_ ?_ ?_
    · simp only [listen,sub_self]; exact JAt.zero
    · simp only [listen,dot_q,add_sub_add_comm,← sub_dotProduct]
      exact ((Magnify.time ..).mono_budget W.sub.base_le).add (d.mono (by ugrow [axes W]))
    · simp only [listen,sub_self]; exact JAt.zero
  have o : Loupe W x 1 (fun y => offset W.K y n - offset W.K x n) := by
    simp only [offset,listen,dot_q,add_sub_cancel_left,← mul_sub,← sub_dotProduct]
    exact ((JAt.const (A := W.K) (by ugrow [])).mul d).mono (by ugrow [axes W])
  unfold Loupe Magnify ring
  refine (sj_wavelet t ?_).prodMk (sj_wavelet t ?_)
  · simp only [zoom_zero]; exact o
  · simp only [zoom_zero,add_sub_add_right_eq_sub]; exact o

omit [FiniteDimensional ℝ E] in
lemma sphere_loupe {f : Hy (X → N → E)}
    (c : Ev (∀ x n, circle n → ContDiffAt ℝ ∞ (Function.uncurry f) (x,n)))
    (t : ∀ n : Hy N, Ev (circle n) → Loupe W x A (fun y => f y n)) :
    Loupe W x A (fun y => ∫ n, f y n ∂sphere) := by
  let g : Hy (X → N → E) := fun y => f (zoom (h W) (W.K⁻¹^2) x y)
  have d : Ev (∀ n ∈ unit, ContDiffAt ℝ ∞ (Function.uncurry g) (0,n)) :=
    c.mono fun c n r => ContDiffAt.comp (g := Function.uncurry f)
      (f := fun z : X × N => (zoom (h W) (W.K⁻¹^2) x z.1,z.2)) (0,n) (c _ n r)
      ((((cd_zoom ..).comp contDiff_fst).prodMk contDiff_snd).contDiffAt)
  have u : SmoothJetAt W.sub (A * sphere.real unit) (fun y => ∫ n in unit, g y n ∂sphere) 0 := by
    refine ⟨fun k => JetAt.setIntegral_compact' (.of_forall (by intro; exact compact_unit)) ?_
      (fun n r => (t n r).jet k), fun _ => d.mono fun d =>
        contDiffAt_setIntegral_compact compact_unit d (by decide)⟩
    exact fun _ r => (d.and r).mono fun h => (h.1 _ h.2).of_le (WithTop.coe_le_coe.mpr (@le_top ℕ∞ _ _ _))
  rw [← sphere_rest]
  exact u.mono (by ugrow [])

lemma outer_crude (p : Input W s L g) :
    ∃ A : Hy ℝ, (A ≲[W.poly] 1) ∧ ∀ x : Hy X, Loupe W x A (outerPair W.K g) := by
  have b := p.next.next
  obtain ⟨A,c,k⟩ := b.crude
  refine ⟨W.K*A,by ugrow [c,coarse W], fun x => ?_⟩
  have m := sphere_loupe (b.field.mono fun h x _ => ring_page h W.K x)
    (fun n r => ring_loupe (x := x) r (k _ r))
  exact (JAt.const (c := W.K) (by ugrow [])).smul m

/-- Inner exact flat construction for an axial input. -/
theorem run {g : Hy (Z → (V₀) × (V₀))} (p : Input W s L g) :
    ∃ a, Result W s L g a := by
  have v := packet_volume p
  have f := (p.field.and W.K_pos).and v.field
  refine Roll.result (J := packet W.K g) (v := outerPair W.K g) ⟨p.toScaleOK,v,?_,
    f.mono (fun h => stairs h.1.1 h.1.2.ne' h.2),?_,p.field.mono (fun h => center_sm h W.K),
    f.mono (fun h => edge_tone h.1.2.ne' h.1.1 h.2),
    p.field.mono (fun h => cut h W.K), p.field.mono (fun h => outer_cd h W.K), outer_crude p⟩
  · exact (packet_volume p.next).eq (v.field.mono fun h => field_high h W.K)
      (f.mono fun h _ hz => high_packet h.1.1 h.1.2.ne' h.2 hz)
  · exact (inch p).eq (f.mono fun h _ hz => by
      rw [Pi.sub_apply,Pi.sub_apply,high_packet h.1.1 h.1.2.ne' h.2 hz])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Drum.Flat
