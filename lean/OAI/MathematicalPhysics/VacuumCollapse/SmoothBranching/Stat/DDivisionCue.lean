module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Division.Forecast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.ExchangeProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierBox

/-!
# The joint quadratic source

On a single Stage we accept either a product of two waves
or a correlation, as an array (`Wire`). Here:

* define the leading stress and verify that its spatial
  projection agrees (up to negligible error) with the vertex;
* define prices, including a wave condition on the joint array;
* handle product and diagonal inputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

namespace D.Division
open scoped VacuumCollapse.Extensions.Matrix

open Ultra Render Micro EAlg Matrix Angular Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

section
variable [Freq] {σ τ : Bool}
local notation "N" => Freq.N

/-! ## Turning the normal form into a spacetime field

Either with factorized inputs or with a general correlation array.
We postpone pricing; here we establish
* regularity (fairly crude joint frequency upper bound),
* the evolution identity on these fields (with a defect), and
* stability.
-/

variable {I J : Type}

abbrev Cord (I : Type) := ℝ → Arr I
abbrev Cable (ι : Type) := Cord (Port ι)
abbrev Wire := Cord (Port SymIx × Port SymIx)

local notation "H" => (N^10)

/-- Time-periodic and limited to the crude bandwidth in time
(componentwise). -/
structure Sounding (x : Hy (Cord I)) : Prop where
  per : Ev (Function.Periodic x 1)
  speed (i : Hy I) : Speed H (fun t => x t i)

theorem rough : Scale H := by constructor <;> dgrow [freq_hints]

namespace Sounding
variable {x : Hy (Cord I)}

theorem size (h : Sounding x) (i : Hy I) (a : Hy ℝ) :
    ‖x a i‖ ≲[poly] 1 :=
  ((h.speed i).moderate rough.tame).val a

theorem diff (h : Sounding x) (a : Hy ℝ) :
    Ev (ArrDiffAt x a) :=
  Testable.ev_all fun i =>
    ((((h.speed i).moderate rough.tame).cd 1)).mono fun g => g.differentiable (by simp) _

variable [PacketAPI]

theorem uniform [Nonempty I] (h : Sounding x) :
    ∃ A : Hy ℝ, Tame A ∧ ∀ i : Hy I, Nice subpow H A (fun t => x t i) := by
  obtain ⟨c,g,pos,e⟩ := poly.uniform (fun _ : I × ℝ => True)
    (fun ia => ‖x ia.2 ia.1‖) (fun _ => 1) (fun ia _ => h.size ia.1 ia.2)
  have hc : Tame (c+1) := by fgrow [pos,poly.bound_one.mpr g]
  refine ⟨_,hc,fun i => (h.speed i).nice rough.tame.nz hc (fun t => ?_)⟩
  have j := e.mono fun h => (le_abs_self _).trans (h (i,t) trivial)
  fgrow [pos,j]

end Sounding

def run (T : ℝ → Op I J) : Cord I →ₗ[ℂ] Cord J :=
  LinearMap.pi fun a => T a ∘ₗ LinearMap.proj a

omit [Freq] in
theorem run_apply (T : ℝ → Op I J) (x : Cord I) (a : ℝ) :
    run T x a = T a (x a) := rfl

omit [Freq] in
theorem costsum {s : Finset I} {T : Op I J}
    (h : InSupp (s : Set I) T) (x : Arr I) (j : J) :
    (∑ i ∈ s, Micro.mat T j i * x i) = T x j := by
  rw [h.apply_eq_sum]
  exact (Finset.sum_attach ..).symm

theorem Sounding.go [PacketAPI] [Nonempty I] {x : Hy (Cord I)} (h : Sounding x)
    {s : Hy (Finset I)} (hs : ↑s.card ≲[poly] 1)
    {T : Hy (ℝ → Op I J)} (per : Ev (Function.Periodic T 1))
    (cap : Ev (∀ a, InSupp (s : Set I) (T a)))
    {A : Hy ℝ} (ha : Tame A) (nice : EntryNice subpow A T) :
    Sounding (run T x) := by
  refine ⟨(per.and h.per).mono (fun ⟨f,g⟩ a => by rw [run_apply,run_apply,f a,g a]), ?_⟩
  intro j
  obtain ⟨B,hb,g⟩ := h.uniform
  have e : Nice subpow H (∑ _i ∈ s, |A*B|) (fun a => run T x a j) :=
    Nice.congr (Nice.hsum (f := fun i a => Micro.mat (T a) j i * x a i)
      (fun i _ => (Nice.mono_freq (fun a => NiceAt.one_iff.mpr (nice i j a))
        (.of_forall one_ne_zero) rough.lower).mul (g i)))
      (cap.mono (fun h => funext fun a => by rw [Finset.sum_apply]; exact costsum (h a) (x a) j))
  simp only [Finset.sum_const,nsmul_eq_mul] at e
  exact e.speed (by fgrow [ha,hb,hs])

def send {I : Type} : Cable I →ₗ[ℂ] (V 4 → I → ℂ) :=
  LinearMap.pi fun x => LinearMap.proj (sp x) ∘ₗ vsynth ∘ₗ LinearMap.proj (x 0)

omit [Freq] in
theorem send_apply (v : Cable I) (x : V 4) : send v x = vsynth (v (x 0)) (sp x) := rfl

attribute [irreducible] send run

def live (K : ℝ) (v : Cable I) := ∀ a, Supported (portBox K) (v a)

omit [Freq] in
theorem live.snap [Fintype I] {K : ℝ} {v : Cable I} (h : live K v) :
    snapshots I (send v) = v := by
  funext a; rw [snapshots_apply]
  simp only [send_apply,tx_zero,sp_tx]
  exact vanalyze_vsynth_finite ((h a).finSupp (portBox_finite _))

structure OnAir (x : Hy (Cable I)) extends Sounding x where
  live : Ev (live capFreq x)
  short (a : Hy ℝ) (k : Hy (Port I)) : Ev (x a k ≠ 0) → ‖freq k.1‖ ≲ₛ H

namespace OnAir

variable [PacketAPI] [HardAPI] [Fintype I] [Nonempty I] {x : Hy (Cable I)}

theorem low (h : OnAir x) : Low H (send x) := by
  obtain ⟨_,ha,g⟩ := h.uniform
  have e := low_vsynth rough ha h.per h.live g (fun k a n => h.short a k (by
    exact ev_not.mpr fun t => n (Tiny.of_zero (t.mono fun g => by rw [g,norm_zero]))))
  simpa only [← send_apply] using e

theorem pd (h : OnAir x) : Ev (pd 0 (send x) = send (darr x)) := by
  have d : Ev (∀ a, ArrDiffAt x a) := ev_forall.mpr h.diff
  filter_upwards [d,h.live,h.low.reg.cd 1] with _ d s g
  funext y
  rw [← tx_sp y]
  refine (hasDerivAt_tx_left (g.differentiable (by simp) _)).unique ?_
  simp only [send_apply,tx_zero,sp_tx]
  exact hasDerivAt_vsynth_box s (d _).hasArrDerivAt _

end OnAir

namespace Stage

section
omit [Freq]

abbrev Bench := Port SymIx
abbrev house (K : ℝ) : Set (Bench × Bench) := portBox K ×ˢ portBox K

theorem house_finite (K : ℝ) : (house K).Finite :=
  (portBox_finite K).prod (portBox_finite K)

variable {K : ℝ} {T : Op (Bench × Bench) Bench} {g : Op Bench Bench}

theorem boxed_left (h : Box (house K) (portBox K) T) (d : InSupp (portBox K) g) :
    Box (house K) (portBox K) (T ∘ₗ onFst _ g) := by
  refine ⟨LinearMap.ext (fun x => h.inp.read (fun i hi => ?_)),h.out.comp _⟩
  rw [onFst_apply,onFst_apply]
  refine congrFun (d.read ?_) _
  exact fun _ hj => projOp_mem _ ⟨hj,hi.2⟩

theorem boxed_right (h : Box (house K) (portBox K) T) (d : InSupp (portBox K) g) :
    Box (house K) (portBox K) (T ∘ₗ onSnd _ g) := by
  refine ⟨LinearMap.ext (fun x => h.inp.read (fun i hi => ?_)),h.out.comp _⟩
  rw [onSnd_apply,onSnd_apply]
  refine congrFun (d.read ?_) _
  exact fun _ hj => projOp_mem _ ⟨hi.1,hj⟩

theorem boxed_gen (K θ : ℝ) (g : Gen) (a : ℝ) :
    Box (portBox K) (portBox K) (genOp SymIx K θ g a) := by
  rw [genOp]
  exact box_op ..

theorem boxed_error (d : Triad SymIx SymIx SymIx)
    (hv : ∀ a, Box (house K) (portBox K) (d.vertex a))
    (hn : ∀ a, Box (house K) (portBox K) (d.normal a)) (a : ℝ) :
    Box (house K) (portBox K) (d.error K a) := by
  rw [Triad.error,Angular.comm]
  exact (hv _).sub ((((box_dop hn _).add
    (boxed_left (hn _) (boxed_gen ..).inp)).add
    (boxed_right (hn _) (boxed_gen ..).inp)).sub
    ((boxed_gen ..).comp (hn _)))

variable (s : Stage) (ρ : Bool)

/-- Joint evolution defect of the two inputs. -/
def defect (K : ℝ) (x : Wire) : Wire :=
  fun a => darr x a -
    onFst _ (genOp SymIx K 0 s.u.g a) (x a) - onSnd _ (genOp SymIx K 0 s.v.g a) (x a)

abbrev out (K : ℝ) := genOp SymIx K 1 (s.trio ρ).h

abbrev normal := run (s.trio ρ).normal
abbrev vertex := run (s.trio ρ).vertex

theorem evolve (x : Wire) (a : ℝ)
    (hx : ArrDiffAt x a)
    (hn : ∀ a, Box (house K) (portBox K) ((s.trio ρ).normal a))
    (hd : OpDiffAt (s.trio ρ).normal a) :
    s.vertex ρ x a - (darr (s.normal ρ x) a - s.out ρ K a (s.normal ρ x a)) =
      (s.trio ρ).error K a (x a) - s.normal ρ (s.defect K x) a := by

  have ee : s.normal ρ x = fun a => (s.trio ρ).normal a (x a) :=
    funext fun _ => run_apply ..
  rw [ee, darr_apply_op hd hx (house_finite K) (.inl fun a => (hn a).inp)]
  simp only [normal,vertex,run_apply,Triad.error,Angular.comm,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.comp_apply,defect,map_sub]
  have addit {E : Type} [AddCommGroup E] (a b c d i j : E) :
      a - (b+c-d) = a-(b+i+j-d)-(c-i-j) := by abel
  exact addit ..

end

abbrev lobby (I : Type) [Fintype I] : Hy (Finset (Port I)) := (Splice.tape I capFreq).s
abbrev hall : Hy (Finset (Bench × Bench)) := lobby SymIx ×ˢ lobby SymIx

theorem lobby_set [Fintype I] [UIdx] :
    ((lobby I : Finset (Port I)) : Set (Port I)) = portBox capFreq :=
  Set.ext fun _ => Splice.mem

theorem hall_set [UIdx] :
    ((hall : Finset (Bench × Bench)) : Set (Bench × Bench)) = house capFreq := by
  simp only [hall,house,Finset.coe_product,lobby_set]

theorem lobby_cost (I : Type) [Fintype I] : ↑(lobby I).card ≲[poly] 1 := by
  have e : Ev (1 ≤ capFreq) := by dgrow [freq_hints] unfolding [capFreq]
  simp only [lobby,Splice.tape,Finset.card_product,Finset.card_univ,Nat.cast_mul]
  refine Budget.Bound.mul_right ?_ (.const _)
  refine .trans (.of_le (.of_forall (Nat.cast_nonneg _)) (e.mono card_freqBall_le')) ?_
  dgrow [Freq.tame] unfolding [capFreq]

theorem hall_cost : ↑hall.card ≲[poly] 1 := by
  simp only [hall,Finset.card_product,Nat.cast_mul]
  exact (lobby_cost _).mul_right (lobby_cost _)

variable {s : Hy Stage}

namespace Sound

variable (h : Sound subpow σ τ s) (ρ : Bool) {x : Hy Wire}
include h

theorem error_box :
    Ev (∀ a, Box (house capFreq) (portBox capFreq) ((s.trio ρ).error capFreq a)) :=
  ((h.vertex_box ρ).and (h.normal_box ρ)).mono fun ⟨i,j⟩ => boxed_error _ i j

theorem voice [PacketAPI] (hx : Sounding x)
    {T : Hy (ℝ → FVertex SymIx SymIx SymIx)}
    (hp : Ev (Function.Periodic T 1))
    (cap : ∀ a : Hy ℝ, Ev (Box (house capFreq) (s.seats ρ) (T a)))
    {A : Hy ℝ} (ha : Tame A) (nice : EntryNice subpow A T) :
    OnAir (run T x) := by
  have e : Ev (∀ a, Box (house capFreq) (s.seats ρ) (T a)) := ev_forall.mpr cap
  refine ⟨hx.go hall_cost hp (e.mono fun g a => by rw [hall_set]; exact (g a).inp) ha nice,
      ?_, fun a k he => ?_⟩
  · refine (e.and (h.seats_cap ρ)).mono fun ⟨g,c⟩ a => ?_
    rw [run_apply]
    exact ((g a).mono (Set.Subset.refl _) c).out.write _
  · simp only [run_apply] at he
    exact (h.seat_size ρ (((cap a).and he).mono fun ⟨b,n⟩ =>
      not_not.mp (fun hn => n (b.out.write _ k hn)))).1.trans h.hr.upper

variable [ModalAPI]

theorem air [PacketAPI] (hx : Sounding x) : OnAir (s.normal ρ x) :=
  h.voice ρ hx ((h.regular ρ).mono Regular.normal_time) (h.normal_seated ρ)
    h.wage (h.estimates ρ).nice_normal

theorem starlet [PacketAPI] (hx : Sounding x) : OnAir (s.vertex ρ x) :=
  h.voice ρ hx ((h.regular ρ).mono Regular.vertex_time) (h.vertex_seated ρ)
    .one (h.estimates ρ).nice_vertex

theorem evolution (hx : Sounding x) :
    Ev (s.vertex ρ x - (darr (s.normal ρ x) - run (s.out ρ capFreq) (s.normal ρ x)) =
      run ((s.trio ρ).error capFreq) x - s.normal ρ (s.defect capFreq x)) := by
  have e : Ev (∀ a, ArrDiffAt x a) := ev_forall.mpr hx.diff
  filter_upwards [e,h.normal_box ρ,(h.estimates ρ).nice_normal.hasDerivAt] with _ e n z
  funext a; simp only [Pi.sub_apply,run_apply]
  simpa only [normal,vertex,run_apply] using evolve s ρ x a (e a) n (opDiffAt_of_mat (house_finite _)
    (fun a => (n a).inp) (fun _ _ _ => (z _ _ a).differentiableAt))

end Sound
end Stage

/-- Scalar spatial generator symbol. -/
def tempo (g : Gen) (a : ℝ) (z : PS 3) : Osc := g a z • 1

/-- Spatial act, also as linear map. -/
def frame {I J : Type} [Fintype I] (K θ : ℝ) (m : ℝ → MSym 3 I J) :
    (V 4 → I → ℂ) →ₗ[ℂ] (V 4 → J → ℂ) :=
  LinearMap.pi fun x => LinearMap.proj (sp x) ∘ₗ act K θ (m (x 0)) ∘ₗ
    LinearMap.pi (fun y => LinearMap.proj (tx (x 0) y))

/-- Physical evolution operator (time minus generator). -/
def roll (K θ : ℝ) (g : Gen) (f : V 4 → Ten ℂ) :=
  pd 0 f - frame K θ (tempo g) f

section
omit [Freq]

theorem frame_apply [Fintype I] (K θ : ℝ) (m : ℝ → MSym 3 I J) (f : V 4 → I → ℂ) (x : V 4) :
    frame K θ m f x = act K θ (m (x 0)) (fun y => f (tx (x 0) y)) (sp x) := rfl

attribute [irreducible] frame

theorem snap_frame [Fintype I] [Fintype J] (K θ : ℝ) (m : ℝ → MSym 3 I J) (f : V 4 → I → ℂ) :
    snapshots J (frame K θ m f) = run (fun a => op K θ (m a)) (snapshots I f) := by
  funext a
  simp only [snapshots_apply,run_apply,frame_apply,tx_zero,sp_tx,vanalyze_act]

theorem snap_pd [Fintype I] {f : V 4 → I → ℂ} (hf : ContDiff ℝ 1 f) :
    snapshots I (pd 0 f) = darr (snapshots I f) := by
  symm; funext a
  exact HasArrDerivAt.darr_eq (fun i => by
    simp only [snapshots_apply]
    exact hasDerivAt_sliceHat hf a i)

theorem snap_roll (K θ : ℝ) (g : Gen) {f : V 4 → Ten ℂ} (hf : ContDiff ℝ 1 f) :
    snapshots _ (roll K θ g f) =
      darr (snapshots _ f) - run (genOp _ K θ g) (snapshots _ f) := by
  rw [roll,map_sub,snap_pd hf,snap_frame]
  have e : genOp SymIx K θ g = fun a => op K θ (tempo g a) := by
    funext a; rw [genOp]; congr 1; funext z; rw [tempo]; congr!
  rw [e]

end

/-! ## Stability of the normal output -/

section

variable [PacketAPI] [Fintype I] {n : ℕ} {f g : Hy (V n → I → ℂ)}

theorem fuzz_tones (hf : TReg f) (hg : TReg g) :
    f ≋ g ↔ ∀ i : Hy (Λ n × I), MatchUp (vanalyze f i) (vanalyze g i) := by
  rw [hf.fuzz_dist hg]
  constructor
  · intro h i
    refine ⟨?_, by simpa only [Pi.sub_apply,dist_eq_norm] using h.point i⟩
    have : ∃ j, Ev (i.2=j) := Ultrafilter.eventually_exists_iff.mp
      (Eventually.of_forall fun _ => ⟨_,rfl⟩)
    obtain ⟨j,e⟩ := this
    refine .trans ?_ (hf.vsoft.point i.1 j)
    fgrow [e.mono (fun h => show ‖vanalyze f i‖ = ‖vanalyze f (i.1,j)‖ by rw [← h])]
  intro h
  refine (PacketAPI.dust_iff_v ?_).mpr fun k i => (h (k,i)).sub_tiny
  simpa only [← map_sub] using (hf.sub hg).vsoft

theorem fuzz_snap {f g : Hy (V 4 → I → ℂ)} (hf : TReg f) (hg : TReg g) :
    f ≋ g ↔ ∀ (a : Hy ℝ) (i : Hy (Port I)),
      MatchUp (snapshots I f a i) (snapshots I g a i) := by
  simp only [snapshots_apply]
  constructor
  · exact fun h a => (fuzz_tones (hf.slice a) (hg.slice a)).mp (fun x => h _)
  · intro h x
    simpa only [tx_sp] using
      (fuzz_tones (hf.slice (x 0)) (hg.slice (x 0))).mpr (h (x 0)) (sp x)

end

theorem MatchUp.congr {E : Type} [NormedAddCommGroup E] {u v a c : Hy E} (h : MatchUp u v) (hx : Ev (u=a)) (hy : Ev (v=c)) :
    MatchUp a c :=
  ⟨.trans (by fgrow [hx.mono (congrArg norm)]) h.left,
    h.near.of_eq ((hx.and hy).mono fun ⟨i,j⟩ => by rw [i,j])⟩

namespace Stage

omit [Freq] in
theorem note (s : Stage) (ρ : Bool) (a : ℝ) (k i j : Bench) :
    Micro.mat ((s.trio ρ).normal a) k (i,j) =
      smallShift s.p (k.1-i.1-j.1) *
        vanalyze (fun z => (s.axle ρ (tx a z) (freq j.1) (freq k.1)).col (i.2,j.2))
          (k.1-i.1-j.1,k.2) := by
  rw [Triad.mat_normal,vanalyze_apply]
  simp only [axle,tx_zero,sp_tx]; rfl

namespace Aligned

variable [PacketAPI] [ModalAPI]
variable {s s' : Hy Stage} (hs : Sound subpow σ τ s) (hs' : Sound subpow σ τ s')
  (h : Aligned s s') (ρ : Bool)
include h hs hs'

theorem notes (a : Hy ℝ) (k i j : Hy Bench) :
    MatchUp (Micro.mat ((s.trio ρ).normal a) k (i,j)) (Micro.mat ((s'.trio ρ).normal a) k (i,j)) := by
  simp only [note]
  refine .mul ?_ ((fuzz_tones
    ((hs.axle_low ρ _ _ _).reg.slice a)
    ((hs'.axle_low ρ _ _ _).reg.slice a)).mp ?_ _)
  · constructor
    · exact .of_le (.of_forall (norm_nonneg _))
        (.of_forall (by intro; unfold smallShift; split <;> simp))
    · exact Tiny.of_zero (h.scale.mono fun e => by rw [e,dist_self])
  · exact fun x => ((h.core ρ ((tx a x) 0) (sp (tx a x)) _ _).col _).near

variable {x y : Hy Wire}

theorem raw (a : Hy ℝ) (k : Hy Bench)
    (hr : ∀ i : Hy (Bench × Bench), MatchUp (x a i) (y a i)) :
    MatchUp (s.normal ρ x a k) (s'.normal ρ y a k) := by
  simp only [normal,run_apply]
  refine MatchUp.congr (MatchUp.hsum hall_cost
    (f := fun i => _ * x a i) (g := fun i => _ * y a i)
    (fun i _ => (h.notes hs hs' ρ a k i.1 i.2).mul (hr i))) ?_ ?_
  · exact (hs.normal_box ρ).mono fun g =>
      costsum (by rw [hall_set]; exact (g a).inp) (x a) k
  · exact (hs'.normal_box ρ).mono fun g =>
      costsum (by rw [hall_set]; exact (g a).inp) (y a) k

theorem stable [HardAPI] (hx : Sounding x) (hy : Sounding y)
    (hr : ∀ (a : Hy ℝ) (i : Hy (Bench × Bench)), MatchUp (x a i) (y a i)) :
    send (s.normal ρ x) ≋ send (s'.normal ρ y) :=
  let f := hs.air ρ hx
  let g := hs'.air ρ hy
  (fuzz_snap f.low.reg g.low.reg).mpr fun a k => (h.raw hs hs' ρ a k (hr a)).congr
    (f.live.mono fun t => by rw [t.snap]) (g.live.mono fun t => by rw [t.snap])

end Aligned

end Stage

end

/-! ## Leading stress -/

variable {I J : Type}

namespace Stage

abbrev lobbyAt (I : Type) [Fintype I] (K : ℝ) := (Splice.tape I K).s
abbrev hallAt (K : ℝ) := lobbyAt SymIx K ×ˢ lobbyAt SymIx K

/-- One synthesized column of the jet slot. -/
def rayCol (K : ℝ) (s : Slot) (y : V 4) (i : Bench) : Jets ℂ :=
  vsynth (op K 0 (s.J (y 0)) (unit i)) (sp y)

def headCol (K : ℝ) (s : Stage) (y : V 4) (i : Bench × Bench) :=
  act₂ (s.t.top y) (rayCol K s.u y i.1) (rayCol K s.v y i.2)

/-- Leading quadratic source. -/
def stress (s : Stage) (K : ℝ) : Wire →ₗ[ℂ] (V 4 → Ten ℂ) where
  toFun x y := ∑ i ∈ hallAt K, x (y 0) i • headCol K s y i
  map_add' := by intro x z; funext y; simp only [Pi.add_apply,add_smul, Finset.sum_add_distrib]
  map_smul' := by intro c x; funext y; simp only [Pi.smul_apply,smul_eq_mul,mul_smul,
    Finset.smul_sum,RingHom.id_apply]

theorem stress_eval (s : Stage) (K : ℝ) (x : Wire) (y : V 4) :
    s.stress K x y = ∑ i ∈ hallAt K, x (y 0) i • headCol K s y i := rfl

attribute [irreducible] stress

theorem stress_zero (s : Stage) (K : ℝ) (x : Wire) (y : V 4)
    (h : s.t.m₀ (Cyl.wrap y) = 0) : s.stress K x y = 0 := by
  simp [stress_eval,headCol,Terrain.top_zero h, act₂_eq_sum]

def scriptCol (s : Stage) (y : V 4) (i : Bench × Bench) :=
  osc i.1.1 (sp y) • osc i.2.1 (sp y) •
    s.strike y (freq i.1.1) (freq i.2.1) i.1.2 i.2.2

def script (s : Stage) (K : ℝ) (x : Wire) (y : V 4) :=
  ∑ i ∈ hallAt K, x (y 0) i • scriptCol s y i

def project (s : Stage) (ρ : Bool) (f : V 4 → Ten ℂ) (a : ℝ) (k : Bench) (z : V 3) : ℂ :=
  (s.pull ρ a (z,freq k.1) *ᵥ f (tx a z)) k.2

variable (s : Stage) (ρ : Bool) (K : ℝ) (x : Wire) (a : ℝ) (k : Bench)

theorem scripted (i : Bench × Bench) :
    Micro.mat ((s.trio ρ).vertex a) k i =
      analyze (s.project ρ (fun y => scriptCol s y i) a k) k.1 := by
  rw [Triad.mat_vertex]
  unfold project
  simp only [scriptCol,sp_tx,mulVec_smul,Pi.smul_apply,smul_eq_mul]
  rw [analyze_osc_mul,analyze_osc_mul]
  simp only [trio,panel,view_tx]; rfl

theorem scripted_vertex
    (h : InSupp (hallAt K) ((s.trio ρ).vertex a)) :
    s.vertex ρ x a k = analyze (s.project ρ (s.script K x) a k) k.1 := by
  have e : s.project ρ (s.script K x) a k =
      ∑ i ∈ hallAt K, x a i • (s.project ρ (fun y => scriptCol s y i) a k) := by
    funext z
    simp only [project,script,tx_zero,mulVec_sum,mulVec_smul,Finset.sum_apply,Pi.smul_apply]
  rw [vertex,run_apply,← costsum h,e,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [scripted,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

end Stage

theorem unit_col [Fintype I] [DecidableEq I] (i : Port I) :
    vanalyze (fun z => osc i.1 z • Pi.single i.2 (1 : ℂ)) = unit i := by
  rcases i with ⟨k,i⟩
  funext ⟨l,j⟩
  by_cases e : j = i
  · subst j; simp [vanalyze_apply, analyze_osc,unit_apply]
  · simp [vanalyze_apply,e]
    exact congrFun (analyze.map_zero) _

theorem ray_vanish [Fintype I] (K : ℝ) (u : MSym 3 I J)
    {i : Port I} (hi : i ∈ portBox K)
    (h : ∀ z, u (z,freq i.1) = 0) : op K 0 u (unit i) = 0 := by
  rcases i with ⟨k,i⟩
  funext ⟨l,j⟩
  by_cases g : ‖freq l‖ ≤ K
  · change Micro.mat _ _ _ = 0
    rw [mat_op 0 _ g hi,qtCenter_zero]
    unfold xhat
    simp [h]
    change manalyze 0 _ _ _ = _; rw [map_zero]; rfl
  · exact (box_op K 0 u).out.mat_eq_zero (i:=(l,j)) g (k,i)

variable [Freq]

theorem MatchUp.csmul {I : Type} [Fintype I] {a b : Hy ℂ} {u v : Hy (I → ℂ)}
    (h : MatchUp a b) (g : MatchUp u v) :
    MatchUp (a • u) (b • v) :=
  MatchUp.pi fun i => h.mul (g.apply i)

local notation "D" => capFreq

theorem match_ray [HardAPI] {p : Hy ℝ} (hp : High p) {u : Hy Slot}
    (h : Mark subpow p 1 u.J) (y : Hy (V 4)) {i : Hy Stage.Bench}
    (hi : Ev (i ∈ portBox capFreq)) :
    MatchUp (Stage.rayCol D u y i)
      (osc i.1 (sp y) • (view u.J y (freq i.1)).col i.2) := by
  have c := h.compact (y 0)
  have e := (MatchUp.refl (u:=osc i.1 (sp y)) (by simp only [norm_osc]; exact .refl _)).csmul
    ((MatchUp.refl (((h.good (y 0) (sp y) (freq i.1)).val).mono subpow_le_poly)).col i.2)
  apply MatchUp.symm
  refine e.trans' ?_
  by_cases g : ‖freq i.1‖ ≐ₛ p
  · have v : ‖(Pi.single i.2 (1 : ℂ) : Ten ℂ)‖ ≲[poly] 1 := by
      simp only [Pi.norm_single, norm_one]; exact .refl _
    have m := ((c.slice.band hp.scale .one .one).reg.act_left_mode .one
      (by fgrow [g,hp.cap] : ‖freq i.1‖ ≺ₛ capFreq) v (sp y))
    refine m.of_eq (.of_forall ?_)
    intro; dsimp only; rw [act_apply,unit_col i,mulVec_single_one,dist_comm]
    rfl
  · have z : Ev (∀ z, u.J (y 0) (z,freq i.1) = 0) :=
      ev_forall.mpr fun z => (c.off (x := z) g).mono fun h => h.eq_of_nhds
    exact Tiny.of_zero ((hi.and z).mono fun ⟨i,b⟩ => by
      simp [Stage.rayCol,ray_vanish _ _ i b,b]; right; rfl)

variable {σ τ : Bool}

namespace Stage.Sound

variable {s : Hy Stage} (h : Sound subpow σ τ s) {x : Hy Wire} (ρ : Bool)
include h

theorem match_head [HardAPI] (y : Hy (V 4)) {i : Hy (Bench × Bench)}
    (hi : Ev (i ∈ house D)) :
    MatchUp (headCol D s y i) (scriptCol s y i) := by
  have m := (MatchUp.refl ((h.land.top y).val.mono subpow_le_poly)).act
    (match_ray h.hp h.tunedU.markJ y (hi.mono fun e => e.1))
    (match_ray h.hq h.tunedV.markJ y (hi.mono fun e => e.2))
  simp only [act₂_smul_left] at m
  simpa only [headCol,scriptCol,strike,act₂_smul_right] using m

theorem match_script [HardAPI] (hx : Sounding x) (y : Hy (V 4)) :
    MatchUp (s.stress D x y) (s.script D x y) := by
  simp only [stress_eval,script]
  exact MatchUp.hsum hall_cost (fun i e =>
    (MatchUp.refl (hx.size i _)).csmul (h.match_head _ <| e.mono fun g => hall_set ▸ g))

omit h [Freq] in
private theorem txc (a : ℝ) : Continuous (fun z : V 3 => tx a z) := by
  refine continuous_pi fun i => ?_
  cases i using Fin.cases <;> simpa [tx] using (by fun_prop)

variable (a : Hy ℝ)

theorem script_cont (x : Hy Wire) : Ev (Continuous (fun z => s.script D x (tx a z))) := by
  have v : Ev (∀ i j ξ η y, ContinuousAt (fun u => s.strike u ξ η i j) y) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
    ev_forall.mpr fun ξ => ev_forall.mpr fun η => ev_forall.mpr fun y =>
      (h.strikeJ (x:=y) .id (.const ξ) (.const η) i j 0).1.mono fun e => e.continuousAt
  filter_upwards [v] with _ v
  simp only [script,scriptCol,tx_zero,sp_tx]
  exact continuous_finsetSum _ (fun i _ =>
    Continuous.smul (continuous_const (y := x a i))
      ((continuous_osc i.1.1).smul ((continuous_osc i.2.1).smul
      ((continuous_iff_continuousAt.mpr (v i.1.2 i.2.2 (freq i.1.1) (freq i.2.1))).comp (txc a)))))

theorem project_cont {f : Hy (V 4 → Ten ℂ)} (hf : Ev (Continuous (fun z => f (tx a z))))
    (k : Hy Bench) : Ev (Continuous (s.project ρ f a k)) := by
  have v : Ev (∀ y, ContinuousAt (fun u => view (s.pull ρ) u (freq k.1)) y) :=
    ev_forall.mpr fun y =>
      ((h.pull ρ).viewJ (x:=y) (high_ne h.hr) .id (.const _) 0).1.mono fun e => e.continuousAt
  filter_upwards [hf,v] with _ c w
  have g := (continuous_iff_continuousAt.mpr w).comp (txc a)
  simp only [Function.comp_def,view_tx] at g
  exact continuous_pi_iff.mp (g.matrix_mulVec c) _

omit h in
open MeasureTheory in
private theorem tiny_mode {f g : Hy (V 3 → ℂ)} (hf : Ev (Continuous f)) (hg : Ev (Continuous g))
    (e : f ≋ g) (l : Hy (Λ 3)) : Tiny (dist (analyze f l) (analyze g l)) := by
  have z : Ev (∃ x, dist (analyze f l) (analyze g l) ≤ 2 * dist (f x) (g x)) := by
    filter_upwards [hf,hg] with _ h j
    simp only [dist_eq_norm, ← Pi.sub_apply, ← map_sub]
    let w := ‖analyze (f-g) l‖
    by_contra! a
    have hw : 0 < w := (mul_nonneg (by norm_num) (norm_nonneg _)).trans_lt (a 0)
    have i := integrable_tvol (h.sub j)
    have : w ≤ w/2 := (norm_analyze_le i l).trans
      ((integral_mono i.norm (integrable_const (w/2)) (fun x =>
        (le_div_iff₀' (by norm_num)).mpr (a x).le)).trans (by simp))
    exact (half_lt_self hw).not_ge this
  obtain ⟨x,u⟩ := ev_exists.mp z
  have b := Budget.Bound.of_le (b:=poly) (.of_forall dist_nonneg) u
  fgrow [b,e x]

local notation "H" => Freq.N ^ 10
variable [HardAPI] [PacketAPI] [ModalAPI]

/-- Vertex identification, modulo negligible aliasing. -/
theorem aliasing (hx : Sounding x) (hg : Low (Freq.N^10) (s.stress capFreq x)) :
    send (s.vertex ρ x) ≋ frame D 1 (s.pull ρ) (s.stress D x) := by
  suffices ∀ a : Hy ℝ, (fun z => send (s.vertex ρ x) (tx a z)) ≋
      act D 1 (s.pull ρ a) (fun z => s.stress D x (tx a z)) from fun y => by
    simpa only [tx_sp,frame_apply] using this (y 0) (sp y)
  intro a
  have u := h.starlet ρ hx
  have hv := hg.slice a
  have c := (((h.pull ρ).compact a).slice.band h.hr.scale .one .one).reg
  apply (fuzz_tones (u.low.reg.slice a) (c.act_reg .one 1 hv.reg)).mpr
  suffices ∀ (l : Hy (Λ 3)) (j : SymIx),
      MatchUp (s.vertex ρ x a (l,j))
        (vanalyze (act D 1 (s.pull ρ a) (fun z => s.stress D x (tx a z))) (l,j)) by
    intro i
    obtain ⟨j,e⟩ : ∃ j, Ev (j=i.2) := Ultrafilter.eventually_exists_iff.mp
      (.of_forall fun _ => ⟨_,rfl⟩)
    exact (this i.1 j).congr ((e.and u.live).mono fun ⟨e,v⟩ => by
      rw [e,←snapshots_apply,v.snap]) (e.mono fun e => by rw [e])
  intro l j
  by_cases g : Ev (‖freq l‖ ≤ D)

  · refine ((MatchUp.refl (u.size (l,j) a)).trans'
      (w:=analyze (s.project ρ (s.stress D x) a (l,j)) l) ?_).trans' ?_
    · have e := tiny_mode (h.project_cont ρ a (h.script_cont a x) (l,j))
        (h.project_cont ρ a hv.reg.cont (l,j))
        (fun z => ((MatchUp.refl (((h.pull ρ).good _ _ _).val.mono subpow_le_poly)).mv
          (h.match_script hx (tx a z)).symm |>.apply j).near) l
      refine e.of_eq ((h.vertex_box ρ).mono fun b => ?_)
      rw [scripted_vertex]
      · change InSupp (I:=Bench × Bench) (↑hall) _; rw [hall_set]; exact (b _).inp
    · refine (c.act_right_coeff .one (hv.safe rough) g j).of_eq (.of_forall ?_)
      intro
      rw [← dist_eq_norm,dist_comm]
      rfl
  · refine ⟨u.size _ _, Tiny.of_zero ?_⟩
    filter_upwards [u.live, Ultrafilter.eventually_not.mpr g] with _ v e
    rw [vanalyze_act]
    have z : (l,j) ∉ portBox D := e
    rw [v a _ z, (box_op ..).out.write _ _ z,dist_self]

end Stage.Sound

/-! ## Admissible wires -/

namespace Stage

abbrev Gate := FVertex SymIx SymIx SymIx

/-- The cost of running any priced gate against the wire.
We need this for two gates and on the evolution defect. -/
def Bid {α : Hy Type} (s : Hy Stage) (k : Rate α) (x : Family (α → Wire)) (A : Hy ℝ) :=
  ∀ {T : Hy (ℝ → Gate)} {B : Hy ℝ}, Tame B →
    (∀ a : Hy ℝ, CapReads (T a)) →
    (∀ a : Hy ℝ, Fee subpow s.p s.q s.r (T a) B) →
    k.Cost (fun i => run T (x i)) (A*B)

structure Booked {α : Hy Type} (s : Hy Stage) (k : Two α)
    (x : Family (α → Wire)) (A : Hy ℝ) : Prop where
  tame : Tame A
  sounds (i : Family α) : Sounding (x i)
  strong : Bid s k.strong x A
  weak : Bid s k.weak (fun i => s.defect capFreq (x i)) A

end Stage

/-! ## Product wires -/

abbrev PortField := V 4 → Ten ℂ

section
omit [Freq]

/-- Product of two spatial analyses. -/
def splice : PortField →ₗ[ℂ] PortField →ₗ[ℂ] Wire :=
  LinearMap.mk₂ ℂ (fun f g a => outer (snapshots _ f a) (snapshots _ g a))
    (by intros; funext a; simp)
    (by intros; funext a; simp)
    (by intros; funext a; simp)
    (by intros; funext a; simp)

theorem splice_eq (f g : PortField) (a : ℝ) :
    splice f g a = outer (snapshots _ f a) (snapshots _ g a) := rfl

attribute [irreducible] splice

theorem defect_splice (s : Stage) (K : ℝ) {f g : PortField}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    s.defect K (splice f g) =
      splice (roll K 0 s.u.g f) g + splice f (roll K 0 s.v.g g) := by
  funext a
  have e : darr (splice f g) a =
      outer (snapshots _ (pd 0 f) a) (snapshots _ g a) +
      outer (snapshots _ f a) (snapshots _ (pd 0 g) a) := by
    apply HasArrDerivAt.darr_eq
    intro i
    simp only [splice_eq,outer_apply,Pi.add_apply,snapshots_apply]
    exact (hasDerivAt_sliceHat hf _ _).mul (hasDerivAt_sliceHat hg _ _)
  rw [Stage.defect,e,splice_eq,onFst_outer,onSnd_outer,Pi.add_apply,
    splice_eq,splice_eq,snap_roll _ _ _ hf,snap_roll _ _ _ hg,
    ← snap_pd hf,← snap_pd hg]
  simp only [Pi.sub_apply,run_apply,map_sub,LinearMap.sub_apply]
  abel

theorem snap_per {f : PortField} (hf : TPer f) :
    Function.Periodic (snapshots _ f) 1 := by
  intro a
  simp only [snapshots_apply]
  congr 1
  funext z
  simpa [gridCons,←txPlus] using hf (tx a z) (Fin.cons 1 0)

end

local notation "H" => (Freq.N^10)

theorem sounding_splice [PacketAPI] {f g : Hy PortField}
    (hf : Low (Freq.N^10) f) (hg : Low (Freq.N^10) g) :
    Sounding (splice f g) where
  per := (hf.reg.per.and hg.reg.per).mono (fun ⟨a,b⟩ x => by
    rw [splice_eq,splice_eq,snap_per a x,snap_per b x])
  speed i := by
    obtain ⟨a,ha,f⟩ := hf.speed rough
    obtain ⟨b,hb,g⟩ := hg.speed rough
    simp only [splice_eq,outer_apply,snapshots_apply]
    exact ⟨_, ha.mul hb, (f.sliceHat rough.tame.nz i.1).mul (g.sliceHat rough.tame.nz i.2)⟩

section

variable {α β γ : Hy Type}
variable {s : Hy Stage}
variable {l : Family (γ → α)} {r : Family (γ → β)}
variable {A B C : Hy ℝ}
variable {f : Family (α → PortField)} {g : Family (β → PortField)}

theorem bid_splice {i : Rate α} {j : Rate β} {k : Rate γ}
    (h : Rate.Pairs s.p s.q s.r i j k l r C)
    (hf : i.Field f A) (hg : j.Field g B) :
    Stage.Bid s k (fun x => splice (f (l x)) (g (r x))) (C*A*B) := by
  intro T w hw cap fee
  have e := h.cost hw hf hg cap fee
  rw [show (fun [UIdx] => C*w*A*B) = (fun [UIdx] => C*A*B*w) from funext fun _ => by ring] at e
  simp only [fire_def] at e
  convert e using 1
  funext _ x a
  simp only [run_apply,splice_eq]
  rfl

theorem booked_splice [PacketAPI] [Testable γ] {i : Two α} {j : Two β} {k : Two γ}
    (h : Mix s.p s.q s.r i j k l r C)
    (lf : ∀ x : Family α, Low (Freq.N^10) (f x))
    (lg : ∀ x : Family β, Low (Freq.N^10) (g x))
    (hf : i.strong.Field f A) (hg : j.strong.Field g B)
    (vf : i.weak.Field (fun x => roll capFreq 0 s.u.g (f x)) A)
    (vg : j.weak.Field (fun x => roll capFreq 0 s.v.g (g x)) B) :
    Stage.Booked s k (fun x => splice (f (l x)) (g (r x))) (C*A*B) where
  tame := (h.strong.tame.mul (i.strong_valid.field_tame hf)).mul (j.strong_valid.field_tame hg)
  sounds x := sounding_splice (lf _) (lg _)
  strong := bid_splice h.strong hf hg
  weak := by
    intro T w hw cap fee
    refine k.weak_valid.congr (k.weak_valid.add
      (bid_splice h.left vf hg hw cap fee) (bid_splice h.right hf vg hw cap fee)) ?_
    refine Eventually.mono ?_ (fun _ h => funext h)
    refine Testable.ev_all (fun x => ?_)
    filter_upwards [(lf (l x)).reg.cd 1,(lg (r x)).reg.cd 1] with _ f g
    simp only [Nat.cast_one] at f g
    simp only [Pi.add_apply,defect_splice s capFreq f g,map_add]

end

section
omit [Freq]

theorem costfield {s : Finset I} {T : Op I J} (h : InSupp s T) (x : Arr I) :
    T x = ∑ i ∈ s, x i • T (unit i) := by
  funext j
  rw [← costsum h,Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem slot_cost (u : Slot) (K a : ℝ) (x : FSeq 3 SymIx) :
    op K 0 (u.J a) x = ∑ i ∈ Stage.lobbyAt SymIx K, x i • op K 0 (u.J a) (unit i) :=
  costfield (by
    rw [show (Stage.lobbyAt SymIx K : Set (Port SymIx)) = portBox K from Set.ext fun _ => Splice.mem]
    exact (box_op ..).inp) _

theorem freight (u : Slot) (K : ℝ) (f : PortField) (y : V 4) :
    frame K 0 u.J f y =
    ∑ i ∈ Stage.lobbyAt SymIx K, snapshots _ f (y 0) i • Stage.rayCol K u y i := by
  simp only [frame_apply,act_apply]
  rw [slot_cost,map_sum,Finset.sum_apply]
  simp only [snapshots_apply,map_smul,Pi.smul_apply,Stage.rayCol]

def duet (c : C2) : Jets ℂ →ₗ[ℂ] Jets ℂ →ₗ[ℂ] Ten ℂ :=
  LinearMap.mk₂ ℂ (act₂ c)
    (act₂_add_left _) (act₂_smul_left _) (act₂_add_right _) (act₂_smul_right _)

theorem duet_eq (c : C2) (u v : Jets ℂ) : duet c u v = act₂ c u v := rfl

attribute [irreducible] duet

theorem stress_splice (s : Stage) (K : ℝ) (f g : PortField) (y : V 4) :
    s.stress K (splice f g) y =
      act₂ (s.t.top y) (frame K 0 s.u.J f y) (frame K 0 s.v.J g y) := by
  rw [Stage.stress_eval,Stage.hallAt,Finset.sum_product,← duet_eq,freight,freight,
      map_sum (duet _),LinearMap.sum_apply]
  simp only [map_smul,LinearMap.smul_apply,map_sum,
    Stage.headCol,splice_eq,outer_apply,mul_smul,duet_eq]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm ..

end

/-! ## Correlation wires -/

namespace Mirror

open Stage
open scoped ComplexConjugate

section
omit [Freq]

def rev (i : Bench) : Bench := (-i.1,i.2)

theorem back (i : Bench) : rev (rev i) = i := Prod.ext (neg_neg _) rfl

theorem rev_mem {K : ℝ} {i : Bench} (h : i ∈ lobbyAt SymIx K) :
    rev i ∈ lobbyAt SymIx K := by
  apply Splice.mem.mpr
  change ‖freq (-i.1)‖ ≤ K
  rw [freq_neg,norm_neg]
  exact Splice.mem.mp h

theorem rev_sum {X : Type} [AddCommMonoid X] (K : ℝ) (f : Bench → X) :
    ∑ i ∈ lobbyAt SymIx K, f (rev i) = ∑ i ∈ lobbyAt SymIx K, f i :=
  Finset.sum_nbij' rev rev (fun _ => rev_mem) (fun _ => rev_mem)
    (fun i _ => back i) (fun i _ => back i) (by intros; rfl)

theorem lobby_eq (K : ℝ) : (lobbyAt SymIx K : Set Bench) = portBox K :=
  Set.ext fun _ => Splice.mem

theorem rev_unit (i : Bench) : vflipConj (unit i) = unit (rev i) := by
  funext j
  rw [vflipConj_apply]
  have : rev j = i ↔ j = rev i :=
    ⟨fun h => (back j).symm.trans (congrArg rev h), fun h => h ▸ back i⟩
  change conj (unit i (rev j)) = _
  simp [unit_apply,this]

variable (u : Slot) (K a : ℝ)

theorem ray_back (y : V 4) (i : Bench) :
    rayCol K u.mirror y (rev i) = star (rayCol K u y i) := by
  rw [rayCol,rayCol]
  have e := (vflipConj_op K 0 (u.J (y 0)) (unit i))
  rw [rev_unit] at e
  change _ = op K 0 (u.mirror.J (y 0)) _ at e
  rw [←e,vsynth_vflipConj]
  rfl

theorem gen (s : Slot) : genOp SymIx K 0 s.g a = s.G K a := by
  unfold genOp Slot.G; congr 1; funext z; congr!

theorem mat_back (i j : Bench) :
    Micro.mat (u.mirror.G K a) i (rev j) = conj (Micro.mat (u.G K a) (rev i) j) := by
  have e : vflipConj (u.G K a (unit j)) = u.mirror.G K a (unit (rev j)) := by
    rw [Slot.G,Slot.G,vflipConj_op,rev_unit]
    congr 2
    funext z
    ext k l
    by_cases h : k=l <;> simp [h,Slot.mirror]
  exact congrFun e.symm i

/-- Reverse the second port to use the analysis rather than adjoint convention. -/
def spin (T : Op Bench Bench) (i : Bench × Bench) : ℂ :=
  Micro.mat T i.1 (rev i.2)

theorem either_left (S T : Op Bench Bench) :
    onFst _ S (spin T) = spin (S ∘ₗ T) := rfl

theorem either_right (T : Op Bench Bench) (h : InSupp (portBox K) T) :
    onSnd _ (u.mirror.G K a) (spin T) = spin (T ∘ₗ adj (u.G K a)) := by
  rw [← lobby_eq] at h
  have e : InSupp (lobbyAt SymIx K) (u.mirror.G K a) := by
    rw [lobby_eq]; exact (box_op ..).inp
  funext i
  rw [onSnd_apply,← costsum e, ← rev_sum]
  conv => rhs; rw [spin, Micro.mat,LinearMap.comp_apply]
  rw [← costsum h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mat_back]
  simp only [spin,back]
  rw [show adj (u.G K a) (unit _) j = _ from mat_adj ..,mul_comm]

def wire (T : Slot.Cov) : Wire := fun a => spin (T a)

theorem defect_wire (t : Terrain) (p r : ℝ) (T : Slot.Cov) (h : InSupp (portBox K) (T a)) :
    (t.diagPair u p r).defect K (wire T) a = spin (u.defect K T a) := by
  have d : darr (wire T) a = spin (dop T a) := by
    funext i; rw [spin,mat_dop]
    rfl
  rw [Stage.defect,d,gen,gen]
  simp only [wire,either_left,either_right _ _ _ _ h]
  funext i
  simp only [spin,Slot.defect,mat_sub,Pi.sub_apply]

theorem adjcol (y : V 4) (k : JetIx) (i : Bench) :
    adj (op K 0 (u.J (y 0))) (inj k (oscTest (sp y))) i = conj (rayCol K u y i k) := by
  have e := ((portBox_finite (n:=3) (I:=JetIx) K).image Prod.fst)
  have h := (box_op K 0 (u.J (y 0))).out.mono
    (S':= (e.toFinset : Set (Λ 3)) ×ˢ Set.univ)
    (fun z g => ⟨by rw [e.coe_toFinset]; exact ⟨z,g,rfl⟩,trivial⟩)
  rw [h.adjoint.apply_evalTest,h.adj_evalTest]
  rfl

theorem block_diag (y : V 4) (T : Slot.Cov) (h : InSupp (portBox K) (T (y 0))) :
    u.diag K T y =
      ∑ i ∈ lobbyAt SymIx K, ∑ j ∈ lobbyAt SymIx K,
        vecMulVec (Micro.mat (T (y 0)) i j • rayCol K u y i) (star (rayCol K u y j)) := by
  rw [←lobby_eq] at h
  ext l k
  simp only [Slot.diag,physKernel_eval,LinearMap.comp_apply,Matrix.sum_apply, vecMulVec_apply,
    Pi.smul_apply,Pi.star_apply]
  rw [slot_cost,map_sum]
  simp only [map_smul, Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← costsum h,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [adjcol,mul_right_comm]
  rfl

theorem stress_wire (t : Terrain) (p r : ℝ) (T : Slot.Cov) (h : ∀ a, InSupp (portBox K) (T a)) :
    (t.diagPair u p r).stress K (wire T) = u.stress K t T := by
  funext y
  rw [Slot.stress,block_diag _ _ _ _ (h _),stress_eval,hallAt,Finset.sum_product,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← rev_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [pairJets_vecMulVec,act₂_smul_left,headCol,ray_back,
    wire,spin,back]
  unfold Terrain.top
  rfl

end

omit [Freq] in
theorem ball {T : Hy (Op Bench Bench)} {A : Hy ℝ} {b : Budget}
    (h : OBall b 1 (vecOp T) A) : OBall b 1 (spin T) A := by
  obtain ⟨c,h,k⟩ := h
  refine ⟨c,h.mono (fun e => Ball.reindex e (f:=fun z : Bench × Bench => (z.1,rev z.2)) ?_),k⟩
  exact Function.LeftInverse.injective (g:=fun z => (z.1,rev z.2)) (fun z => Prod.ext rfl (back _))

local notation "N" => Freq.N

theorem dollar : Tame (bern N) := by unfold bern; fgrow [freq_hints,Freq.tame]

abbrev seats := (Tariff.basic subpow Unit).sliced

def rows [ExchangeAPI] : Two Unit :=
  let h := (Tariff.basic subpow Unit).sliced_valid
  ⟨seats,seats,h,h,fun h => h⟩

variable {t : Hy Terrain} {u : Hy Slot} {r A : Hy ℝ}

theorem bid (ha : Tame A) {x : Hy Wire} (h : ∀ a : Hy ℝ, OBall subpow 1 (x a) A) :
    Bid (t.diagPair u N r) seats (fun _ => x) (bern N * A) := by
  intro T B hB _ fee
  rw [Tariff.sliced_cost]
  have tame := (dollar.mul ha).mul hB
  refine ⟨tame,fun a => Tariff.cost_basic.mpr ⟨tame.nz,fun _ => ?_⟩⟩
  have c : OBall subpow 1 (T a (x a)) (B * bern (min N N) * A) :=
    (fee a).mask.fwd.ap (h a)
  simp only [run_apply]
  simpa only [min_self, mul_assoc, mul_comm, mul_left_comm] using c

theorem booked [ExchangeAPI] {T : Hy Slot.Cov} (h : Slot.Correlation u T A) :
    Booked (t.diagPair u N r) rows (fun _ => wire T) (bern N * A) where
  tame := dollar.mul h.tame
  strong := bid h.tame fun a => ball (h.cost a)
  weak := bid h.tame fun a =>
    (ball (h.defect a)).congr (h.capped.mono fun g => (defect_wire _ _ _ _ _ _ _ (g _).inp).symm)
  sounds _ :=
    ⟨h.periodic.mono (fun g x => congrArg spin (g x)), fun i => h.speed i.1 (rev i.2)⟩

end Mirror

/-! ## Products with the terrain coefficient -/

open ExchangeProof (Principal Deposit)

variable {p q r A B C : Hy ℝ}
variable {α β γ : Hy Type}

/-- A smoothly priced periodic coefficient. -/
structure Paint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Hy (V 4 → E)) (A : Hy ℝ) : Prop where
  per : Ev (TPer c)
  nice : Nice subpow 1 A c
  tame : Tame A

namespace Paint

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {c : Hy (V 4 → E)}

theorem low [PacketAPI] (h : Paint c A) (hp : Scale p) : Low p c :=
  (h.nice.low .one h.tame.1 h.per).mono hp.lower

theorem map (h : Paint c A) (L : E →L[ℝ] F) :
    Paint (fun y => L (c y)) A :=
  ⟨h.per.mono (fun p => p.map _), h.nice.map _, h.tame⟩

end Paint

theorem Terrain.Region.paint {t : Hy Terrain} (h : Region subpow t) :
    Paint t.top 1 := by
  refine ⟨.of_forall (by intro; exact Terrain.top_per t), ?_, .one⟩
  exact fun x => NiceAt.one_iff.mpr (h.top x)

namespace Stage

/-- The input to the normal form step.

* array with gate prices;
* leading stress already priced at the output scale. -/
structure Feed (s : Hy Stage) (k : Two α) (x : Family (α → Wire)) (A : Hy ℝ) : Prop
    extends Booked s k x A where
  range : k.strong.Range s.r (fun i => s.stress capFreq (x i)) A
  low (i : Family α) : Low s.p (s.stress capFreq (x i))

end Stage

namespace Mirror

local notation "N" => Freq.N

omit [Freq] in
def palette : C2 →L[ℝ] Matrix JetIx JetIx ℂ →L[ℝ] Ten ℂ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp pairJets)

theorem feed [PacketAPI] [ExchangeAPI] {u : Hy Slot} {t : Hy Terrain} {T : Hy Slot.Cov}
    (hp : Scale Freq.N) (ht : Terrain.Region subpow t) (h : Slot.Correlation u T A) :
    Stage.Feed (t.diagPair u N r) rows (fun _ => wire T) (bern N * A) := by
  let f : Hy PortField := (t.diagPair u N r).stress D (wire T)
  have e : Ev ((fun y => palette (t.top y) (u.diag D T y)) = f) :=
    h.capped.mono (fun g => by
      simpa only [Terrain.top] using! (stress_wire u D t N r T (fun a => (g a).inp)).symm)
  have lf : Low N f :=
    ((ht.paint.low hp).bilinear palette h.low).congr e
  refine ⟨booked h, .of_field rows.strong_valid (fun _ => lf.mono hp.upper) ?_, fun _ => lf⟩
  have ha := dollar.mul h.tame
  have g := ht.paint.map palette
  have sf := (h.slice.clm ha.nz g.tame.nz h.low.reg.cont ((g.low hp).reg.cont)
    g.nice.val).congr e
  simp only [one_mul] at sf
  exact (Tariff.sliced_field _).mpr ⟨ha,sf.pay ha.nz⟩

end Mirror

section
omit [Freq]

/-- A matrix combining a coefficient and the left leg. -/
def grille (c : C2) : Matrix (SymIx × JetIx) JetIx ℂ :=
  of fun ij k => ↑(c k ij.2 ij.1)

def grilleMap : C2 →L[ℝ] Matrix (SymIx × JetIx) JetIx ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := grille
    map_add' := by intros; ext; simp [grille]
    map_smul' := by intros; ext; simp [grille, Complex.real_smul] }

def clutch : (SymIx × JetIx → ℂ) →ₗ[ℂ] Jets ℂ →ₗ[ℂ] Ten ℂ :=
  LinearMap.mk₂ ℂ (fun x v i => ∑ j, v j * x (i,j))
    (by intros; ext; simp [mul_add,Finset.sum_add_distrib])
    (by intros; ext; simp [Finset.mul_sum,mul_left_comm])
    (by intros; ext; simp [add_mul,Finset.sum_add_distrib])
    (by intros; ext; simp [Finset.mul_sum,mul_assoc])

theorem grip (c : C2) (u v : Jets ℂ) :
    clutch ((grilleMap c) *ᵥ u) v = act₂ c u v := by
  funext i
  change ∑ j, v j * ∑ k, ↑(c k j i) * u k = _
  rw [act₂_eq_sum,Finset.sum_comm]
  simp only [Finset.mul_sum, Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [←mul_assoc,mul_comm]
    rfl

end

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rate.Range.congr [Fintype I] {i : Rate α}
    {f g : Family (α → V 4 → I → ℂ)} (h : i.Range p f A) (e : Ev (f = g)) :
    i.Range p g A := by
  have ee (x : Family α) : Ev (f x = g x) := e.mono fun he => congrFun he _
  refine ⟨fun x => (h.low x).congr (ee x),h.tame,fun R v => ?_⟩
  obtain ⟨g',l,c,d⟩ := h.mimic R v
  exact ⟨_,l,c,fun x k hg => d x k (hg.congr ((ee x).mono fun he => by rw [he]))⟩

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rate.Range.mono [Fintype I] {i : Rate α}
    {f : Family (α → V 4 → I → ℂ)} (h : i.Range p f A)
    (v : i.Valid) (le : A ≲ₛ B) (hb : Tame B) : i.Range p f B :=
  ⟨h.low,hb,fun R hD =>
    let ⟨_,l,c,d⟩ := h.mimic R hD
    ⟨_,l,v.field_mono c hb le,d⟩⟩

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rate.Range.price [Fintype I] {i : Rate α}
    {f : Family (α → V 4 → I → ℂ)} (h : i.Range p f A)
    (v : i.Valid) (e : A ≐ₛ B) : i.Range p f B :=
  h.mono v e.1 ⟨(e.2.mono subpow_le_poly).trans h.tame.1,h.tame.2.trans (e.1.mono subpow_le_poly)⟩

variable [PacketAPI] [HardAPI]

theorem Mark.principal [Fintype I] [Fintype J] {v : Hy (ℝ → MSym 3 I J)}
    (h : Mark subpow p A v) (hp : High p) (ha : Tame A) (θ : ℝ) :
    Principal False p (frame capFreq θ v) (asJoint v) A :=
  (Principal.spatial hp ha (TCompactBand.band_joint h.compact h.time hp.scale .one ha) θ).congr
    fun _ => .of_forall (by intro; funext y; rw [frame_apply])

namespace Paint
variable {E : Hy ℝ}
variable {c : Hy (V 4 → C2)}
variable {f g : Hy (V 4 → Jets ℂ)}

omit [HardAPI] in
theorem source_low (h : Paint c E) (hp : Scale p) (hf : Low p f) (hg : Low p g) :
    Low p (fun y => act₂ (c y) (f y) (g y)) := by
  have u := ((h.map grilleMap).low hp).bilinear Principal.matVec hf
  refine (u.bilinear (ExchangeProof.asReal (ExchangeProof.promote clutch)) hg).congr ?_
  exact .of_forall (funext fun y => grip ..)

theorem source [SymbolAPI] [VertexAPI] [Testable α] [Testable β]
    {i : Rate α} {j : Rate β} {k : Rate γ}
    {l : Family (γ → α)} {u : Family (γ → β)}
    {f : Family (α → V 4 → Jets ℂ)} {g : Family (β → V 4 → Jets ℂ)}
    (h : Paint c E) (hf : Deposit i p f A) (hg : Deposit j q g B)
    (mix : Rate.Pairs p q r i j k l u C) (v : k.Valid) (hr : Scale r) :
    k.Range r (fun x y => act₂ (c y) (f (l x) y) (g (u x) y)) (E*C*A*B) := by
  have pc := h.map grilleMap
  have f' := (Principal.position hf.high h.tame pc.nice pc.per).push hf
  refine ((ExchangeProof.range hf.high.scale hg.high.scale hr mix v f'.low hg.low f'.field hg.field
      (ExchangeProof.promote clutch)).congr ?_).price v (by fgrow [])
  exact .of_forall (funext fun x => funext fun y => grip ..)

end Paint

variable [SymbolAPI] [VertexAPI]

theorem Stage.Sound.feed [Testable α] [Testable β] [Testable γ]
    {s : Hy Stage} {i : Two α} {j : Two β} {k : Two γ}
    {l : Family (γ → α)} {u : Family (γ → β)}
    {f : Family (α → PortField)} {g : Family (β → PortField)}
    (h : Sound subpow σ τ s) (m : Mix s.p s.q s.r i j k l u C)
    (hf : Deposit i.strong s.p f A) (hg : Deposit j.strong s.q g B)
    (vf : i.weak.Field (fun x => roll capFreq 0 s.u.g (f x)) A)
    (vg : j.weak.Field (fun x => roll capFreq 0 s.v.g (g x)) B) :
    Stage.Feed s k (fun x => splice (f (l x)) (g (u x))) (C*A*B) := by
  have a := (h.tunedU.markJ.principal h.hp .one 0).push hf
  have b := (h.tunedV.markJ.principal h.hq .one 0).push hg
  refine ⟨booked_splice m hf.top hg.top hf.field hg.field vf vg,?_,fun x => ?_⟩
  · refine ((h.land.paint.source a b m.strong k.strong_valid h.hr.scale).price k.strong_valid
      (by simp only [one_mul]; exact ⟨.rfl,.rfl⟩)).congr ?_
    exact .of_forall (by intro; funext x y; exact (stress_splice ..).symm)
  · exact (h.land.paint.source_low h.hp.scale (a.low (l x))
        ((b.low (u x)).mono (.of_le (h.hq.pos.mono le_of_lt) h.order))).congr
      (.of_forall (by intro; funext y; exact (stress_splice ..).symm))

omit [SymbolAPI] [VertexAPI]

/-! ## Evolution of the modal normal form -/

section
omit [PacketAPI] [HardAPI] [Freq]

/-- Principal symbol of the evolution. -/
def pendulum (g : Gen) (z : PS 4) : Osc :=
  (Complex.I * z.2 0) • (1 : Osc) - asJoint (tempo g) z

namespace Stage

def launch (s : Stage) (ρ : Bool) : Wire →ₗ[ℂ] PortField :=
  send.comp (s.normal ρ)

abbrev liftOff (s : Stage) (K : ℝ) (ρ : Bool) :=
  roll K 1 (s.t.clock s.r ρ)

/-- Error in writing the vertex as evolution. -/
def hum (s : Stage) (K : ℝ) (ρ : Bool) (x : Wire) : PortField :=
  frame K 1 (s.pull ρ) (s.stress K x) - s.liftOff K ρ (s.launch ρ x)

end Stage
end

theorem Mark.roll {v : Hy Gen} (h : Mark subpow p p v) (hp : High p) (θ : ℝ) :
    Principal False p (roll capFreq θ v) (pendulum v) p := by
  have c : Band p 1 p (asJoint (tempo v)) :=
    (TCompactBand.band_joint h.compact h.time hp.scale .one hp.tame).map
      ((ContinuousLinearMap.id ℝ ℂ).smulRight (1 : Osc))
  unfold Division.roll
  exact (Principal.pd hp _).sub
    ((Principal.spatial hp hp.tame c θ).congr fun _ =>
      .of_forall (by intro; funext y; rw [frame_apply]))

namespace Stage.Sound

variable {s : Hy Stage} (h : Sound subpow σ τ s) (ρ : Bool)
include h

theorem fly : Principal False s.r (s.liftOff D ρ) (pendulum (s.t.clock s.r ρ)) s.r :=
  (h.clock ρ).roll h.hr _

theorem drag : Principal False s.r (frame D 1 (s.pull ρ)) (asJoint (s.pull ρ)) 1 :=
  (h.pull ρ).principal h.hr .one _

variable [ModalAPI]

theorem low_launch {x : Hy Wire} (hx : Sounding x) :
    Low H (s.launch ρ x) :=
  (h.air ρ hx).low

omit [HardAPI] in
theorem snap_launch {x : Hy Wire} (hx : Sounding x) :
    Ev (snapshots _ (s.launch ρ x) = s.normal ρ x) :=
  (h.air ρ hx).live.mono live.snap

theorem snap_evolution {x : Hy Wire} (hx : Sounding x) :
    Ev (snapshots _ (send (s.vertex ρ x) - s.liftOff capFreq ρ (s.launch ρ x)) =
      run ((s.trio ρ).error capFreq) x - s.normal ρ (s.defect capFreq x)) := by
  filter_upwards [(h.starlet ρ hx).live,(h.low_launch ρ hx).reg.cd 1,h.snap_launch ρ hx,
    h.evolution ρ hx] with _ v c l e
  simp only [Nat.cast_one] at c
  rw [map_sub,v.snap,liftOff,snap_roll _ _ _ c,l]
  exact e

variable {k : Two α} {x : Family (α → Wire)} (d : Feed s k x A)
include d

theorem low_hum (i : Family α) : Low H (s.hum D ρ (x i)) :=
  ((h.drag ρ).low (d.range.low i)).sub
    ((h.fly ρ).low (h.low_launch ρ (d.sounds i)))

variable [Testable α]

theorem launch_range : k.strong.Range s.r (fun i => s.launch ρ (x i)) (A*s.wage) := by
  have c := d.strong h.wage
      (fun a => (h.normal_box ρ).mono fun g => (g a).inp) (h.estimates ρ).fee_normal
  refine .of_field k.strong_valid (fun i => h.low_launch ρ (d.sounds i))
    (k.strong_valid.congr c ?_)
  refine Eventually.mono ?_ (fun _ e => funext e)
  exact Testable.ev_all fun i => (h.snap_launch ρ (d.sounds i)).mono Eq.symm

theorem hum_range : k.weak.Range s.r (fun i => s.hum D ρ (x i)) (A*s.wage) := by
  have c := k.relax <| d.strong h.wage
    (fun a => (h.error_box ρ).mono fun g => (g a).inp) (h.estimates ρ).fee_error
  have f := d.weak h.wage
    (fun a => (h.normal_box ρ).mono fun g => (g a).inp) (h.estimates ρ).fee_normal
  have g : k.weak.Field (fun i => send (s.vertex ρ (x i)) - s.liftOff D ρ (s.launch ρ (x i)))
      (A*s.wage) := by
    have v := k.weak_valid.smul f (c := -(1 : ℂ)) .one (by simp; exact .rfl)
    simp only [neg_smul,one_smul,one_mul] at v
    have w := k.weak_valid.add c v
    simp only [←sub_eq_add_neg] at w
    refine k.weak_valid.congr w ?_
    refine Eventually.mono ?_ (fun _ e => funext e)
    exact Testable.ev_all fun i => (h.snap_evolution ρ (d.sounds i)).mono Eq.symm

  exact .of_field k.weak_valid (h.low_hum ρ d) (k.weak_valid.field_fuzz g
    (fun i => ((h.starlet ρ (d.sounds i)).low.sub
      ((h.fly ρ).low (h.low_launch ρ (d.sounds i)))).reg)
    (fun i => (h.low_hum ρ d i).reg)
    (fun i => (h.aliasing ρ (d.sounds i) (d.range.low i)).sub (.refl _)))

end Stage.Sound

/-! ## Wire stability -/

/-- The two wires agree modulo negligible errors and are polynomially bounded. -/
def InSync (x y : Hy Wire) : Prop :=
  ∀ (a : Hy ℝ) (i : Hy (Stage.Bench × Stage.Bench)), MatchUp (x a i) (y a i)

omit [HardAPI] in
theorem InSync.splice {f g f' g' : Hy PortField} (f₁ : TReg f) (f₂ : TReg f')
    (g₁ : TReg g) (g₂ : TReg g') (hf : f ≋ f') (hg : g ≋ g') :
    InSync (splice f g) (splice f' g') := by
  intro a i
  simp only [splice_eq,outer_apply]
  exact ((fuzz_snap f₁ f₂).mp hf _ _).mul ((fuzz_snap g₁ g₂).mp hg _ _)

namespace Stage.Aligned

variable {s s' : Hy Stage} (hs : Sound subpow σ τ s)
variable (hs' : Sound subpow σ τ s') (h : Aligned s s')
include h

omit [PacketAPI] [HardAPI] in
theorem scriptCol (y : Hy (V 4)) (i : Hy (Bench × Bench)) :
    MatchUp (s.scriptCol y i) (s'.scriptCol y i) := by
  refine .csmul (.refl (by simp only [norm_osc]; exact .rfl))
    (.csmul (.refl (by simp only [norm_osc]; exact .rfl)) ?_)
  unfold Stage.strike view
  exact (h.top y).act ((h.u.beam _ _).col _) ((h.v.beam _ _).col _)

omit [PacketAPI] [HardAPI] in
theorem script {x y : Hy Wire} (e : InSync x y) (z : Hy (V 4)) :
    MatchUp (s.script D x z) (s'.script D y z) :=
  .hsum hall_cost fun i _ => (e _ i).csmul (h.scriptCol _ _)

include hs hs'

omit [PacketAPI] in
theorem stress {x y : Hy Wire} (hx : Sounding x) (hy : Sounding y) (e : InSync x y) :
    s.stress D x ≋ s'.stress D y :=
  fun z => ((hs.match_script hx z).trans ((h.script e z).trans (hs'.match_script hy z).symm)).near

theorem launched [ModalAPI] (ρ : Bool)
    {x y : Hy Wire} (hx : Sounding x) (hy : Sounding y) (e : InSync x y) :
    s.launch ρ x ≋ s'.launch ρ y :=
  h.stable hs hs' ρ hx hy e

end Stage.Aligned

/-! ## Forecast on product wires -/

namespace Stage

/-- Response to a pair of plane waves, for the leading stress. -/
def impulse (s : Stage) (y ξ η : V 4) (u v : Ten ℂ) : Ten ℂ :=
  act₂ (s.t.top y) (asJoint s.u.J (y,ξ) *ᵥ u) (asJoint s.v.J (y,η) *ᵥ v)

/-- Response for the modal normal form. -/
def spin (s : Stage) (τ ρ : Bool) (δ : ℝ) (y ξ η : V 4) (u v : Ten ℂ) : Ten ℂ :=
  s.rotor τ ρ δ y (sp ξ) (sp η) *ᵥ Splice.dyad u v

private def sounder : C2 →ₗ[ℝ] Jets ℂ →L[ℂ] Jets ℂ →L[ℂ] Ten ℂ :=
  {
    toFun := fun c => ExchangeProof.promote (duet c)
    map_add' := by
      intro c d
      ext u v : 2
      unfold ExchangeProof.promote duet; exact add_act₂ c d u v
    map_smul' := by
      intro r c
      ext u v : 2
      unfold ExchangeProof.promote duet; exact smul_act₂ r c u v }

namespace Sound

variable {s : Hy Stage} (h : Sound subpow σ τ s) (z : Snug s)

variable {f g : Hy PortField} {y : Hy (V 4)}
variable {t : Family (Tape 4 α)} {u : Family (Tape 4 β)}
variable {v : Family (α → Ten ℂ)} {w : Family (β → Ten ℂ)}
variable {R : Hy ℝ} (hf : Splice.Signal y t f v R) (hg : Splice.Signal y u g w R) (hr : Allowance R)
variable [Testable α] [Testable β] [Testable (fun [UIdx] => α × β)]

include h z hf hg hr
omit [HardAPI]

omit hf hg hr z [PacketAPI] in
private theorem nice_sounder :
    Nice subpow 1 1 (fun y => sounder (s.t.top y)) :=
  fun y => NiceAt.one_iff.mpr
    (lmJ (Z := ExchangeProof.Operation JetIx JetIx SymIx) (by exact sounder) (h.land.top y))

omit h z hf hg hr [PacketAPI] [Testable α] [Testable β]
    [Testable (fun [UIdx] => α × β)] in
private theorem large {f : Hy PortField} (lt : ∃ p : Hy ℝ, p ≺ₛ Splice.cap ∧ Low p f) :
    Low H f :=
  let ⟨_,e,l⟩ := lt
  l.mono (by dgrow [freq_hints,e] unfolding [Splice.cap])

theorem impulse [SymbolAPI] (he : R ≲ₛ 1) :
    Tracks (t.join u)
      (fun d => s.stress D (splice f g) (y+d))
      (fun i => s.impulse y (t.k i.1) (u.k i.2) (v i.1) (w i.2))
      1 R := by
  have a := hf.tracks.spatial .one (large hf.low) hf.run hr h.tunedU.markJ.compact
    h.hp.scale z.p.fast .one
  have b := hg.tracks.spatial .one (large hg.low) hg.run hr h.tunedV.markJ.compact
    h.hq.scale z.q.fast .one
  have e (d : Hy (V 4)) (hd : closeBy d) :
      Match (sounder (s.t.top (y+d))) (sounder (s.t.top y)) (1*R) := by
    refine (nice_match h.nice_sounder (.of_forall one_ne_zero) _ _).mono ?_
    simp only [one_mul,add_sub_cancel_left]
    exact hd.trans hr.pays
  simp only [stress_splice,frame_apply]
  have p := a.product b he (h.nice_sounder.val y)
      (L := fun d => sounder (s.t.top (y+d))) e
  have eq (c : C2) (u v : Jets ℂ) : sounder c u v = act₂ c u v := by
    exact duet_eq ..
  simpa only [one_mul,eq,Stage.impulse] using! p

theorem spin [SymbolAPI] [ModalAPI] (ρ : Bool) :
    Tracks (t.join u)
      (fun d => s.launch ρ (splice f g) (y+d))
      (fun i => s.spin τ ρ Splice.aperture y (t.k i.1) (u.k i.2) (v i.1) (w i.2))
      s.wage (Splice.residual R) := by
  have p := Splice.forecast hf hg hr.tame (h.test ρ z y)
  simp only [launch,LinearMap.comp_apply,send_apply,normal,run_apply,splice_eq,snapshots_apply]
  simp only [fire_def] at p
  exact p

end Sound
end Stage

end D.Division

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
