module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Play

/-!
# Longitudinal Schur reduction: recovering from a profile

Our two scalar coordinates are relative mass and frequency
(the mass denominator has an extra factor for satellite lanes).
Extend by identity off the chosen tray.

Fix levels by the readout row and fix detunings by mean cancellation
in the mass residual after multiplying by local frequency. Thus at
given profile a unique candidate is possible. The reduction presents a
pair of mean-free residuals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

open scoped ZoomCalc.KGrow
open Pack Hart
open Classical

set_option genSizeOf false
set_option genInjectivity false
set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Loom] [Selection] [Limit] [Hart.Theory]
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] [SobTheory]
  [FogTrapTheory] [QuadTheory] [ElemTheory] [GalTheory] [CLogTheory]
  [Tied] [ModeTheory] [LinChangeTheory] [FourierTheory]

section

abbrev Index := Clr × Fin 2
abbrev PairProfile := Profile Index

variable {T : Troupe} {i : Clr}

structure Color (m : Chirps) : Prop where
  returns : Returns m
  mean (j) : integralZ circleZ (m j) = 0
  round (j) : RoundTrip (m j)

def swap : Index → Index := fun i => (i.1,i.2.rev)

theorem swap_swap : Function.Involutive swap := fun _ => by simp [swap]

def leftPart (x : PairProfile) : Chorus := fun i j ψ => (x (i,j) ψ).1
def rightPart (x : PairProfile) : Chorus := fun i j ψ => (x (i,j) ψ).2
def staff (m f : Chorus) : PairProfile := fun i ψ => (m i.1 i.2 ψ,f i.1 i.2 ψ)

structure Sheet (x : PairProfile) : Prop where
  fst (i : Clr) : Color (leftPart x i)
  snd (i : Clr) : Color (rightPart x i)

namespace RoundTrip
variable {f g : K → K}

theorem const (u) : RoundTrip (fun _ => u) := ⟨.const _,.const _⟩

theorem add (h : RoundTrip f) (k : RoundTrip g) :
    RoundTrip (fun ψ => f ψ + g ψ) := ⟨h.1.add k.1,h.2.add k.2⟩
theorem sub (h : RoundTrip f) (k : RoundTrip g) :
    RoundTrip (fun ψ => f ψ - g ψ) := ⟨h.1.sub k.1,h.2.sub k.2⟩

theorem div (h : RoundTrip f) (c : K) : RoundTrip (fun ψ => f ψ / c) := by
  simp only [div_eq_mul_inv]; exact h.mul (.const _)

end RoundTrip

namespace Color
variable {m n : Chirps}

theorem zero : Color 0 := ⟨.zero,fun _ => integralZ_zero _,fun _ => .const _⟩

theorem add (h : Color m) (k : Color n) :
    Color (fun j ψ => m j ψ + n j ψ) where
  returns := h.returns.add k.returns
  mean _ := by rw [integralZ_add,h.mean,k.mean,zero_add]
  round _ := (h.round _).add (k.round _)

theorem sub (h : Color m) (k : Color n) :
    Color (fun j ψ => m j ψ - n j ψ) where
  returns := h.returns.sub k.returns
  mean _ := by rw [integralZ_sub,h.mean,k.mean,sub_self]
  round _ := (h.round _).sub (k.round _)

theorem left (h : Color m) (c : K) :
    Color (fun j ψ => c * m j ψ) where
  returns := h.returns.map _
  mean _ := by rw [integralZ_const_mul,h.mean,mul_zero]
  round _ := (.const _ : RoundTrip _).mul (h.round _)

theorem div (h : Color m) (c : K) :
    Color (fun j ψ => m j ψ / c) := by
  simpa only [div_eq_inv_mul] using h.left c⁻¹
end Color

namespace Sheet
variable {x y : PairProfile}

theorem zero : Sheet 0 := ⟨fun _ => .zero,fun _ => .zero⟩

theorem add (h : Sheet x) (k : Sheet y) : Sheet (x+y) :=
  ⟨fun _ => (h.fst _).add (k.fst _),fun _ => (h.snd _).add (k.snd _)⟩

theorem sub (h : Sheet x) (k : Sheet y) : Sheet (x-y) :=
  ⟨fun _ => (h.fst _).sub (k.fst _),fun _ => (h.snd _).sub (k.snd _)⟩

theorem per (h : Sheet x) (l) : PeriodicAngle (x l) := by
  rintro ψ k hk
  exact Prod.ext (((h.fst _).round _).1 _ hk) (((h.snd _).round _).1 _ hk)

theorem lifts (h : Sheet x) (l) : Lifts (x l) :=
  ((h.fst _).round _).2.pair ((h.snd _).round _).2

theorem form (h : Sheet x) (k : Ink x) : Form swap x where
  toInk := k
  twist _ _ := Prod.ext ((h.fst _).returns ..) ((h.snd _).returns ..)
  mean _ := Prod.ext ((fst_integralZ ..).trans ((h.fst _).mean _))
    ((snd_integralZ ..).trans ((h.snd _).mean _))

end Sheet

theorem Form.sheet {x} (h : Form swap x) : Sheet x where
  fst i := ⟨fun j t => congr(($(h.twist (i,j) t)).1),
    fun _ => by unfold leftPart; rw [←fst_integralZ,h.mean]; rfl,
    fun j => ⟨fun t _ hk => congr(($(h.per (i,j) t hk)).1),(h.lifts _).fst⟩⟩
  snd i := ⟨fun j t => congr(($(h.twist (i,j) t)).2),
    fun _ => by unfold rightPart; rw [←snd_integralZ,h.mean]; rfl,
    fun j => ⟨fun t _ hk => congr(($(h.per (i,j) t hk)).2),(h.lifts _).snd⟩⟩

theorem pair_ext {x y : PairProfile}
    (a : ∀ i j ψ, leftPart x i j ψ = leftPart y i j ψ)
    (b : ∀ i j ψ, rightPart x i j ψ = rightPart y i j ψ) :
    x = y :=
  funext fun _ => funext fun _ => Prod.ext (a ..) (b ..)

open Camp

def Camp.amplifier (p : Camp T) (i) := if T.Live i then (1 : K) else p.F i ^ 2
def Camp.den (p : Camp T) (i) := p.M i * p.amplifier i

namespace Camp.Standard
variable {p : Camp T} (a : p.Standard)
include a

theorem star_ne (hi : T.Play i) : p.star i ≠ 0 := by kgrow [a.star hi,a.gap i]

theorem amp_ne (hi : T.Play i) : p.amplifier i ≠ 0 := by
  unfold amplifier; split; exact one_ne_zero; exact pow_ne_zero _ (a.Fpos hi).ne'

theorem den_ne (hi : T.Play i) : p.den i ≠ 0 :=
  mul_ne_zero (a.mass_pos hi).ne' (a.amp_ne hi)

end Camp.Standard

@[simp] theorem left_staff (m f) : leftPart (staff m f) = m := rfl
@[simp] theorem right_staff (m f) : rightPart (staff m f) = f := rfl

namespace Tray
variable (U : Tray T) (p : Camp T)

def weight (y : Vars) (x : PairProfile) :=
  U.onLane (fun i j ψ => y.nu i / 2 + p.den i * leftPart x i j ψ)
def frequency (x : PairProfile) :=
  U.onLane (fun i j ψ => p.F i * rightPart x i j ψ)

def profile (y z : Vars) : PairProfile :=
  staff
    (U.onLane (fun i j ψ => (z.m i j ψ - y.nu i / 2) / p.den i))
    (U.onLane (fun i j ψ => z.f i j ψ / p.F i))

theorem weight_eq (hi : U.has i) (y x) :
    U.weight p y x i = (fun j ψ => y.nu i / 2 + p.den i * leftPart x i j ψ) := U.get hi
theorem frequency_eq (hi : U.has i) (x) :
    U.frequency p x i = (fun j ψ => p.F i * rightPart x i j ψ) := U.get hi

theorem profile_m (hi : U.has i) (y z) :
    leftPart (U.profile p y z) i = (fun j ψ => (z.m i j ψ - y.nu i / 2) / p.den i) := by
  simp [profile,onLane,hi]
theorem profile_f (hi : U.has i) (y z) :
    rightPart (U.profile p y z) i = (fun j ψ => z.f i j ψ / p.F i) := by
  simp [profile,onLane,hi]

theorem weight_mean {x} (d : Sheet x) (y) (hi : U.has i) (j) :
    integralZ circleZ (U.weight p y x i j) = y.nu i / 2 := by
  rw [U.weight_eq _ hi]
  simp [integralZ_add,integralZ_const,circleZ_mass,integralZ_const_mul,(d.fst i).mean]

theorem roles {x} (d : Sheet x) (y) :
    U.Roles (U.weight p y x) (U.frequency p x) where
  m i := by
    unfold weight onLane
    split
    · exact (d.fst i).returns.map (fun t => y.nu i / 2 + p.den i * t)
    · exact .zero
  f i := by
    unfold frequency onLane; split
    · exact (d.snd i).returns.map (p.F i * ·)
    · exact .zero
  mean i j := by
    by_cases hi : U.has i
    · rw [U.frequency_eq _ hi]; exact ((d.snd i).left _).mean j
    · simp [frequency,onLane,hi]; exact integralZ_zero _
  off _ hi := ⟨ite_eq_right hi,ite_eq_right hi⟩

/-- Mass residual after multiplication (only taking a lane where needed). -/
def miss (r : Vars) : Chorus :=
  fun i j ψ => p.f i ψ * r.m i j ψ

/-- Certificate for the triangular part. -/
structure Cutout (l : Bool) (y : Vars) (x : PairProfile) (z : Vars) : Prop
    extends U.Locus p l y z where
  room : U.Room 1 z
  m : z.m = U.weight p y x
  f : z.f = U.frequency p x
  b : (U.mark p l z).b = y.b
  mean {k} : U.has k → ∀ j, integralZ circleZ (miss p (U.mark p l z - y) k j) = 0

/-- Normalized mass and clock residuals. -/
def μ (r : Vars) : Chorus :=
  fun i j ψ => miss p r i j ψ / (p.F i * p.star i)

def clock (r : Vars) : Chorus :=
  fun i j ψ => p.F i * r.f i j ψ / (p.den i * p.star i)

def duet (x : PairProfile) (r : Vars) : PairProfile :=
  staff
    (fun i => if U.has i then
      fun j ψ => clock p r i j ψ + 2 / p.amplifier i * μ p r i j ψ
      else leftPart x i)
    (fun i => if U.has i then μ p r i else rightPart x i)

def residual (l : Bool) (y : Vars) (x : PairProfile) (z : Vars) :=
  U.duet p x (U.mark p l z - y)

theorem duet_m (hi : U.has i) (x r) :
    leftPart (U.duet p x r) i =
      fun j ψ => clock p r i j ψ + 2 / p.amplifier i * μ p r i j ψ := by simp [duet,hi]
theorem duet_f (hi : U.has i) (x r) :
    rightPart (U.duet p x r) i = μ p r i := by simp [duet,hi]

theorem duet_sub (x r x' r') :
    U.duet p (x-x') (r-r') = U.duet p x r - U.duet p x' r' := by
  funext ⟨i,j⟩ ψ
  by_cases hi : U.has i
  · apply Prod.ext <;> simp [duet,staff,hi,clock,μ,miss,mul_sub,sub_div]
    abel
  · simp [duet,staff,hi]; exact ⟨rfl,rfl⟩

theorem residual_sub (l y x z y' x' z') :
    U.residual p l (y-y') (x-x') (z-z') =
      U.residual p l y x z - U.residual p l y' x' z' := by
  unfold residual
  rw [mark_sub,sub_sub_sub_comm,duet_sub]

variable {U p} {x x' : PairProfile} {y y' z z' : Vars} {l : Bool}

theorem miss_sub (p : Camp T) (r r') : miss p (r-r') = miss p r - miss p r' := by
  funext i j ψ; exact mul_sub ..

def tuning (p : Camp T) (X Y : Chorus) (w : Swarm) (b : K) (y : Vars) : Chorus :=
  fun i j ψ => p.f i ψ * (p.pitchfork X Y (p.tangent w) i ψ - b - y.m i j ψ)
    + Y i j ψ * p.raised i ψ

theorem miss_eq (a : p.Standard) (hi : U.has i) (l y z) (j) :
    miss p (U.mark p l z - y) i j =
      fun ψ => tuning p z.m z.f z.u z.b y i j ψ - z.nu i := by
  funext ψ
  rw [miss,Vars.sub_m,Pi.sub_apply,mark_m _ _ _ _ hi,Pi.sub_apply,Pi.sub_apply,massRow,
    add_sub_right_comm,mul_add,mul_div_cancel₀ _ (a.f_pos (U.play hi) ψ).ne',tuning]
  abel

namespace Cutout

theorem sub (h : U.Cutout p l y x z) (g : U.Cutout p l y' x' z') :
    U.Cutout p l (y-y') (x-x') (z-z') where
  toLocus := h.toLocus.sub g.toLocus
  room := h.room.sub g.room
  m := by
    rw [Vars.sub_m,h.m,g.m]
    funext i j ψ
    by_cases hi : U.has i
    · simp [weight,onLane,hi,leftPart,mul_sub,sub_div]; abel
    · simp [weight,onLane,hi]
  f := by
    rw [Vars.sub_f,h.f,g.f]
    funext i j ψ
    by_cases hi : U.has i <;> simp [frequency,onLane,hi]
    exact (mul_sub ..).symm
  b := by rw [mark_sub,Vars.sub_b,Vars.sub_b,h.b,g.b]
  mean hi j := by
    rw [mark_sub,sub_sub_sub_comm,miss_sub,Pi.sub_apply,Pi.sub_apply]
    rw [show ∀ f g : K → K, f - g = (fun ψ => f ψ - g ψ) from fun _ _ => rfl,
      integralZ_sub,h.mean hi,g.mean hi,sub_self]

theorem level (h : U.Cutout p l y x z) :
    z.b = y.b + if l then p.readout z.m z.f (p.tangent z.u) else 0 :=
  sub_eq_iff_eq_add.mp h.b

theorem nu (h : U.Cutout p l y x z) (a : p.Standard) (hi : U.has i) (j) :
    z.nu i = integralZ circleZ (tuning p z.m z.f z.u z.b y i j) := by
  have e := h.mean hi j
  rw [miss_eq a hi,integralZ_sub,integralZ_const,circleZ_mass,one_smul] at e
  exact (sub_eq_zero.mp e).symm

theorem unique (h : U.Cutout p l y x z) (g : U.Cutout p l y x z') (a : p.Standard) :
    z = z' := by
  have m := h.m.trans g.m.symm
  have f := h.f.trans g.f.symm
  have d := h.toLocus.sub g.toLocus
  rw [sub_self] at d
  obtain ⟨u,g'⟩ := d.nil a (h.room.sub g.room) (sub_eq_zero.mpr m) (sub_eq_zero.mpr f)
  have u' : z.u = z'.u := sub_eq_zero.mp u
  have b : z.b = z'.b := by rw [h.level,m,f,u',←g.level]
  refine h.room.toCut.ext g.room.toCut (fun _ _ => congrFun m _) (fun _ _ => congrFun f _)
    (fun _ _ => congrFun u' _) (fun i hi => ?_) b (sub_eq_zero.mp g')
  rw [h.nu a hi 0,g.nu a hi 0,m,f,u',b]

theorem energy (h : U.Cutout p l y x z) (s : Sheet x) (hi : U.has i) :
    z.energy i = y.nu i := by
  rw [Vars.energy,h.m,Fin.sum_univ_two,weight_mean _ _ s _ hi,weight_mean _ _ s _ hi]
  ring

end Cutout

theorem Room.freq (h : U.Room 1 z) (i) : Color (z.f i) :=
  ⟨h.f i,h.mean i,fun _ => ⟨h.pf _ _,h.lf ..⟩⟩

theorem Room.miss (h : U.Room 1 z) (a : p.Standard) (hi : U.has i) :
    Returns (miss p z i) ∧ ∀ j, RoundTrip (miss p z i j) := by
  have f := a.f_slow (U.play hi)
  constructor
  · intro j ψ; simp [Tray.miss,f.half,h.m i j ψ]
  · intro j
    exact RoundTrip.mul ⟨f.periodic,f.lifts⟩ ⟨h.pm _ _,h.lm ..⟩

theorem Cutout.sheet (h : U.Cutout p l y x z) (s : Sheet x) (a : p.Standard)
    (r : U.Room 1 y) :
    Sheet (U.residual p l y x z) := by
  have k := (h.room.marked a l).sub r
  have u (i) (hi : U.has i) : Color (μ p (U.mark p l z - y) i) :=
    Color.div ⟨(k.miss a hi).1,h.mean hi,(k.miss a hi).2⟩ _
  unfold residual duet
  constructor
  · intro i
    rw [left_staff]
    split
    · exact (((k.freq i).left _).div _).add ((u i (by assumption)).left _)
    · exact s.fst i
  · intro i
    rw [right_staff]; split
    · exact u i (by assumption)
    · exact s.snd i

theorem duet_zero (a : p.Standard) (e : U.duet p x z = 0)
    (hi : U.has i) (j ψ) :
    z.m i j ψ = 0 ∧ z.f i j ψ = 0 := by
  have l := U.play hi
  have f := (a.Fpos l).ne'
  have h : μ p z i j ψ = 0 := by rw [←U.duet_f _ hi x,e]; rfl
  have c : clock p z i j ψ = 0 := by
    have k : leftPart (U.duet p x z) i j ψ = 0 := by rw [e]; rfl
    simpa [U.duet_m _ hi,h] using k
  simpa [clock,μ,miss,(a.f_pos l ψ).ne',f,a.star_ne l,a.den_ne l] using And.intro h c

theorem Cutout.answer (h : U.Cutout p l y x z) (a : p.Standard)
    (r : U.Room 1 y) (s : Sheet x) (e : U.residual p l y x z = 0) :
    U.Answer p l y z where
  room := h.room
  eq := (U.marked ..).toCut.ext r.toCut
    (fun _ hi => funext fun j => funext fun ψ => sub_eq_zero.mp (duet_zero a e hi j ψ).1)
    (fun _ hi => funext fun j => funext fun ψ => sub_eq_zero.mp (duet_zero a e hi j ψ).2)
    (fun _ _ => congrFun h.u _)
    (fun _ hi => (U.mark_nu _ _ _ hi).trans (h.energy s hi)) h.b h.geo

namespace Answer
variable (h : U.Answer p l y z)
include h

theorem data (a : p.Standard) : U.Room 1 y := by rw [←h.eq]; exact h.room.marked a _

theorem sheet : Sheet (U.profile p y z) where
  fst i := by
    by_cases hi : U.has i
    · rw [U.profile_m _ hi]
      refine Color.div ⟨(h.room.m i).map (· - y.nu i/2),fun j => ?_,
        fun _ => RoundTrip.sub ⟨h.room.pm _ _, h.room.lm ..⟩ (.const _)⟩ _
      rw [integralZ_sub,h.room.energy,integralZ_const,circleZ_mass,one_smul,
        ←h.eq,U.mark_nu _ _ _ hi,sub_self]
    · simp [profile,onLane,hi]; exact .zero
  snd i := by
    by_cases hi : U.has i
    · rw [U.profile_f _ hi]; exact (h.room.freq i).div _
    · simp [profile,onLane,hi]; exact .zero

theorem cutout (a : p.Standard) : U.Cutout p l y (U.profile p y z) z where
  u := by rw [h.eq]
  geo := by rw [h.eq]
  room := h.room
  m := by
    funext i
    by_cases hi : U.has i
    · funext j ψ
      simp only [U.weight_eq _ hi,U.profile_m _ hi,mul_div_cancel₀ _ (a.den_ne (U.play hi))]
      abel
    · simp [weight,onLane,hi,(h.room.off hi).1]
  f := by
    funext i
    by_cases hi : U.has i
    · funext j ψ
      simp [U.frequency_eq _ hi,U.profile_f _ hi,mul_div_cancel₀ _ (a.Fpos (U.play hi)).ne']
    · simp [frequency,onLane,hi,(h.room.off hi).2.1]
  b := by rw [h.eq]
  mean _ _ := by
    rw [h.eq,sub_self]
    unfold miss
    simp

theorem residual : U.residual p l y (U.profile p y z) z = 0 := by
  rw [Tray.residual,h.eq,sub_self]
  apply pair_ext
  · intro i j ψ
    change _ = 0
    by_cases hi : U.has i
    · simp [U.duet_m _ hi,clock,μ,miss]
    · simp [duet,profile,onLane,hi]
  · intro i j ψ
    change _ = 0
    by_cases hi : U.has i
    · simp [U.duet_f _ hi,μ,miss]
    · simp [duet,profile,onLane,hi]

end Answer

def setLevel (p : Camp T) (l : Bool) (y : Vars) (X Y : Chorus) (w : Swarm) :=
  y.b + if l then p.readout X Y (p.tangent w) else 0

def recover (U : Tray T) (p : Camp T) (l : Bool) (y : Vars)
    (X Y : Chorus) (w : Swarm) (g : GeoVec) :=
  let b := setLevel p l y X Y w
  U.stamp X Y w g b (fun i => integralZ circleZ (tuning p X Y w b y i 0))

theorem cutout (a : p.Standard) (r : U.Room 1 y)
    {X Y w g}
    (m : X = U.weight p y x) (f : Y = U.frequency p x)
    (d : U.Room 1 (U.recover p l y X Y w g))
    (e : U.Locus p l y (U.recover p l y X Y w g)) :
    U.Cutout p l y x (U.recover p l y X Y w g) where
  toLocus := e
  room := d
  m := m
  f := f
  b := add_sub_cancel_right ..
  mean {i} hi j := by
    let z := U.recover p l y X Y w g
    have h : integralZ circleZ (miss p (U.mark p l z - y) i 0) = 0 := by
      rw [miss_eq a hi,integralZ_sub,integralZ_const,circleZ_mass,one_smul]
      exact sub_eq_zero.mpr (U.get (f := fun i => integralZ circleZ
        (tuning p z.m z.f z.u z.b y i 0)) hi).symm
    fin_cases j
    · exact h
    obtain ⟨k,v⟩ := ((d.marked a l).sub r).miss a hi
    exact (k.mean (v _).1 (v _).2).symm.trans h

def candidate (U : Tray T) (p : Camp T) (l : Bool) (y : Vars) (x : PairProfile) :=
  Classical.epsilon (U.Cutout p l y x)

theorem Cutout.candidate (h : U.Cutout p l y x z) (a : p.Standard) :
    U.candidate p l y x = z :=
  Cutout.unique (Classical.epsilon_spec ⟨z,h⟩) h a

end Tray

variable {P R : Type} [Reps P R] {s : Spot P} {p : P → Camp T}
variable {U : Tray T} {l : Bool} {q : Timbre} {A E : K}

theorem Shade.amp (a : Shade s p) (hi : T.Play i) :
    Rich s ((p s.eye).F i^2) (fun x _ => (p x).amplifier i) := by
  unfold amplifier; split
  · rename_i h
    exact (Rich.const one_ne_zero).mono ⟨a.flo2 hi,a.fhi2 h⟩
  · simp only [sq]
    exact (a.F hi).mul (a.F hi)

theorem Shade.den (a : Shade s p) (hi : T.Play i) :
    Rich s (T.mat i*(p s.eye).F i^2) (fun x _ => (p x).den i) :=
  (a.M hi).mul (a.amp hi)

/-- All data needed for the quantitative recovery. -/
structure Casting (U : Tray T) (k : Skid P) (p : P → Camp T) (l : Bool)
    (q : Timbre) (E A : K) (y : P → Vars) : Prop extends Run k p where
  lock : l ≤ !T.primary
  fare : Fare U k.spot p q E
  room (v) : U.Room 1 (y v)
  apron : Apron U k.spot q A y

structure Dye (s : Spot P) (A : K) (x : P → PairProfile) : Prop where
  sheet (v) : Sheet (x v)
  shimmer : Shimmer s A x

variable {y z : P → Vars} {x : P → PairProfile} {k : Skid P}

namespace Dye

theorem zero : Dye s A (fun _ => 0) := ⟨fun _ => .zero,fun _ => .zero⟩

theorem mono (d : Dye s A x) {B} (h : A ≲ₖ[s.b] B) : Dye s B x :=
  ⟨d.sheet,d.shimmer.mono h⟩

theorem weight (d : Dye s A x) (a : Shade s p) (hi : U.has i) (j) :
    Gem s (A*T.mat i*(p s.eye).F i^2)
      (fun v ψ => U.weight (p v) (y v) (x v) i j ψ - (y v).nu i / 2) := by
  simp only [U.weight_eq _ hi,add_sub_cancel_left]
  exact ((a.den (U.play hi)).toGem.mul (d.shimmer (i,j)).fst).mono (by kgrow [])

theorem frequency (d : Dye s A x) (a : Shade s p) (hi : U.has i) (j) :
    Gem s (A*(p s.eye).F i) (fun v => U.frequency (p v) (x v) i j) := by
  simp only [U.frequency_eq _ hi]
  exact ((a.F (U.play hi)).toGem.mul (d.shimmer (i,j)).snd).mono (by kgrow [])

end Dye

namespace Casting
variable (c : Casting U k p l q E A y)
include c

theorem mono {B} (h : A ≲ₖ[k.spot.b] B) : Casting U k p l q E B y :=
  ⟨c.toRun,c.lock,c.fare,c.room,c.apron.raise h⟩

theorem input (d : Dye k.spot A x) :
    SceneInput U k p q A y
      (fun v => U.weight (p v) (y v) (x v))
      (fun v => U.frequency (p v) (x v)) where
  data := c.room
  apron := c.apron
  roles v := U.roles _ (d.sheet v) _
  f := d.frequency c.scene.toShade
  levy hi _ := by
    simp only [U.weight_mean _ (d.sheet _) _ hi]
    exact (c.apron.nu hi).half
  m {i} hi j :=
    ((d.weight (y := y) c.scene.toShade hi j).add ((c.apron.nu hi).half.mono (by
      kgrow [log_tax T A,T.ledger i,c.scene.flo2 (U.play hi)]))).congr fun _ _ => sub_add_cancel ..

/-- Through the wave reactions. -/
theorem ticket (d : Dye k.spot A x) :
    let Z v := U.candidate (p v) l (y v) (x v)
    Ticket U k.spot p q (A*E^24)
      (fun v => (Z v).m) (fun v => (Z v).f)
      (fun v => (Z v).u) (fun v => (Z v).geo) ∧
    ∀ v, U.Room q (Z v) ∧ U.Cutout (p v) l (y v) (x v) (Z v) := by
  intro Z
  obtain ⟨w,g,t,h⟩ := (c.input d).stage c.toRun c.fare
  let z v := U.recover (p v) l (y v) (U.weight (p v) (y v) (x v))
    (U.frequency (p v) (x v)) (w v) (g v)
  have both v : U.Room q (z v) ∧ U.Locus (p v) l (y v) (z v) := h v l _ _
  have cert v : U.Cutout (p v) l (y v) (x v) (z v) :=
    Tray.cutout (c.joint.std v) (c.room v) rfl rfl ((both v).1.widen c.fare.hi) (both v).2
  rw [show Z = z from funext fun v => (cert v).candidate (c.joint.std v)]
  refine ⟨?_,fun v => ⟨(both v).1,cert v⟩⟩
  rw [show A*E^24 = A*E^12*E^12 by ring]
  exact t.ticket c.scene.toShade c.fare (.inl c.scene)

end Casting

/-! ### Tracking coefficients against their dominant constants -/

structure DuoGem (s : Spot P) (δ A : K) (f g : P → K → K) : Prop where
  first : Gem s A f
  second : Gem s A g
  diff : Gem s (δ*A) (fun x ψ => f x ψ - g x ψ)

namespace DuoGem
variable {δ B : K} {f g u v : P → K → K}

theorem refl (δ) (h : Gem s A f) : DuoGem s δ A f f := ⟨h,h,by simp; exact .zero⟩

theorem add (h : DuoGem s δ A f g) (k : DuoGem s δ A u v) :
    DuoGem s δ A (fun x t => f x t + u x t) (fun x t => g x t + v x t) :=
  ⟨h.first.add k.first,h.second.add k.second,
    (h.diff.add k.diff).congr fun _ _ => by abel⟩

theorem mul (h : DuoGem s δ A f g) (k : DuoGem s δ B u v) :
    DuoGem s δ (A*B) (fun x t => f x t * u x t) (fun x t => g x t * v x t) where
  first := h.first.mul k.first
  second := h.second.mul k.second
  diff :=
    (Gem.add ((h.diff.mul k.first).mono (by kgrow []))
      ((h.second.mul k.diff).mono (by kgrow []))).congr fun _ _ => by ring

end DuoGem

local notation "ε" => Camp.eps (p s.eye)
local notation "F₀" => Camp.F (p s.eye)
local notation "G" => Camp.gap (p s.eye)
namespace Scene
variable (a : Scene s p)
include a

theorem budget (i) : ε*G i = T.pit i :=
  mul_div_cancel₀ _ (a.eye.eps_ne)

theorem strum (hi : T.Play i) : Gem s (T.pit i) (fun x ψ =>
    (p x).raised i ψ - (p x).star i) :=
  ((a.rest hi).add (a.bump hi)).congr fun _ _ => by unfold Camp.raised Camp.h; abel

theorem duo_raised (hi : T.Play i) : DuoGem s ε (G i)
    (fun x => (p x).raised i) (fun x _ => (p x).star i) :=
  ⟨a.raised_gem hi,(a.star hi).toGem,by rw [a.budget]; exact a.strum hi⟩

theorem duo_h (hi : T.Play i) : DuoGem s ε (G i)
    (fun x => (p x).h i) (fun x _ => (p x).star i) :=
  ⟨(a.h hi).toGem,(a.star hi).toGem,by rw [a.budget]; simpa [Camp.h] using a.rest hi⟩

theorem duo_m (hi : T.Play i) : DuoGem s ε (T.mat i)
    (fun x => (p x).m i) (fun x _ => (p x).M i) :=
  ⟨a.m_gem hi,(a.M hi).toGem,a.m_dev hi⟩

theorem duo_div (hi : T.Play i) {f g} (h : DuoGem s ε A f g) :
    DuoGem s ε (A / F₀ i)
      (fun x ψ => f x ψ / (p x).f i ψ) (fun x ψ => g x ψ / (p x).F i) where
  first := h.first.div (a.f hi)
  second := h.second.div (a.F hi)
  diff := by
    have t := (h.diff.sub (((a.f_dev hi).mul (h.second.div (a.F hi))).mono
      (by kgrow []))).div (a.f hi)
    refine (t.mono (by kgrow [])).congr fun x ψ => ?_
    rw [sub_mul,mul_div_cancel₀ _ ((a.std x).Fpos hi).ne',
      sub_sub_sub_cancel_right,sub_div,mul_div_cancel_left₀ _ ((a.std x).f_pos hi ψ).ne']

end Scene

/-! ### Estimating the Schur error -/

def Tray.body (p : Camp T) (z : Vars) : Chorus :=
  fun i j ψ => p.F i * T.critical z.m i ψ + z.f i j ψ * p.star i

def Tray.center (p : Camp T) (z : Vars) : Chorus :=
  fun i j ψ => z.m i j ψ / p.F i * p.star i -
    p.M i / p.F i * (z.f i j ψ / p.F i * (p.star i + p.star i))

/-- Recovery certificate with estimates through response of the waves. -/
structure Taking (U : Tray T) (s : Spot P) (p : P → Camp T) (l : Bool)
    (q : Timbre) (A : K) (y : P → Vars) (x : P → PairProfile) (z : P → Vars) : Prop
    extends Ticket U s p q A
      (fun v => (z v).m) (fun v => (z v).f) (fun v => (z v).u) (fun v => (z v).geo) where
  scene : Scene s p
  apron : Apron U s q A y
  lock : l ≤ !T.primary
  cert (v) : U.Cutout (p v) l (y v) (x v) (z v)
  sheet (v) : Sheet (x v)
  room (v) : U.Room q (z v)

theorem Casting.take (c : Casting U k p l q E A y) (d : Dye k.spot A x) :
    Taking U k.spot p l q (A*E^24) y x (fun v => U.candidate (p v) l (y v) (x v)) := by
  obtain ⟨t,h⟩ := c.ticket d
  exact ⟨t,c.scene,c.apron.raise (by kgrow [c.fare.unit]),c.lock,fun v => (h v).2,
    d.sheet,fun v => (h v).1⟩

namespace Taking
open Principal.Tray

variable (h : Taking U s p l q A y x z)
include h

theorem b : Token s (A*T.low) (fun v => (z v).b) :=
  (h.apron.b.add (h.read h.scene.toShade (.inl h.scene) h.lock)).congr
    fun v _ => (h.cert v).level.symm

theorem body_mean (v i j) : integralZ circleZ (body (p v) (z v) i j) = 0 := by
  have r := h.room v
  unfold body
  rw [integralZ_add,integralZ_const_mul,integralZ_mul_const,r.mean,
    T.critical_mean (fun _ _ _ => ⟨r.pm _ _,r.lm ..⟩),mul_zero,zero_mul,zero_add]

local notation "tune" v:max =>
  tuning (p v) (Vars.m (z v)) (Vars.f (z v)) (Vars.u (z v)) (Vars.b (z v)) (y v)

theorem tuning_error (hi : U.has i) (j) :
    Gem s (A*T.pit i*F₀ i) (fun v ψ =>
      (tune v) i j ψ - body (p v) (z v) i j ψ) := by
  have a := h.scene
  have g := U.play hi
  have t : A*T.low ≲ₖ[s.b] A*T.pit i := by kgrow [T.ledger i]
  have t₁ := (a.f_gem g).mul (((h.split hi).sub (h.b.mono t)).sub ((h.apron.m hi j).mono t))
  have t₂ := (a.f_dev g).mul (h.critical a.toShade i)
  have t₃ := (h.f hi j).mul (a.strum g)
  refine (Gem.add (.add (t₁.mono (by kgrow []))
    (t₂.mono (by kgrow [a.eye.eps_low,T.ledger i,s.hb]))) (t₃.mono (by kgrow []))).congr
    fun _ _ => ?_
  unfold tuning body
  simp only [mul_sub,sub_mul]
  abel

theorem nu (hi : U.has i) :
    Token s (A*T.pit i*F₀ i) (fun v => (z v).nu i) :=
  (h.tuning_error hi 0).mean.congr fun v _ => by
    beta_reduce
    rw [integralZ_sub,h.body_mean,sub_zero,(h.cert v).nu (h.scene.std v) hi 0]

theorem script : Script U s p q A z := ⟨h.toTicket,h.b,h.nu⟩

local notation "res" v:max => (U.mark (p v) l (z v) - y v)

theorem miss_error (hi : U.has i) (j) :
    Gem s (A*T.pit i*F₀ i) (fun v ψ =>
      miss (p v) (res v) i j ψ - body (p v) (z v) i j ψ) :=
  ((h.tuning_error hi j).sub (h.nu hi)).congr fun v _ => by
    simp only [miss_eq (h.scene.std v) hi]; abel

theorem μ_error (hi : U.has i) (j) :
    Gem s (A*ε) (fun v ψ => μ (p v) (res v) i j ψ -
      (rightPart (x v) i j ψ + T.critical (z v).m i ψ / (p v).star i)) := by
  have a := h.scene
  have g := U.play hi
  refine (((h.miss_error hi j).div ((a.F g).mul (a.star g))).mono
    (by kgrow [a.budget i])).congr fun v ψ => ?_
  rw [μ,sub_div,body,add_div]
  have t := a.std v
  rw [mul_div_mul_left _ _ (t.Fpos g).ne',mul_div_mul_right _ _ (t.star_ne g),
    (h.cert v).f,U.frequency_eq _ hi]
  beta_reduce
  rw [mul_div_cancel_left₀ _ (t.Fpos g).ne',add_comm]

local notation "long" v:max =>
  Camp.clockRow (p v) (Vars.m (z v)) (Vars.f (z v))
    (Camp.tangent (p v) (Vars.u (z v))) (Vars.nu (z v))

theorem long_error (hi : U.has i) (j) :
    Gem s (A*T.low*F₀ i) (fun v ψ =>
      (long v) i j ψ - center (p v) (z v) i j ψ) := by
  have a := h.scene
  have g := U.play hi
  have k := a.duo_div g (a.duo_m g)
  have t₁ := ((a.duo_div g (.refl _ (h.m hi j))).mul (a.duo_raised g)).diff
  have t₂ := (k.mul ((a.duo_div g (.refl _ (h.f hi j))).mul
    ((a.duo_h g).add (a.duo_raised g)))).diff
  have t₃ := k.first.mul ((h.echo hi j).add (((h.nu hi).div (a.f g)).mono
    (by kgrow [a.flo g])))
  have c := T.ledger i
  have e := a.budget i
  refine (Gem.add (.sub (t₁.mono (by kgrow [c,e])) (t₂.mono (by kgrow [c,e,a.flo g])))
    (t₃.mono (by kgrow [c]))).congr fun _ _ => ?_
  rw [clockRow,routed,mul_sub,center,Camp.ratio]
  abel

theorem center_error (hi : U.has i) (j) :
    Gem s (A*T.low*F₀ i) (fun v ψ =>
      (res v).f i j ψ - nc (center (p v) (z v) i j) ψ) :=
  ((h.long_error hi j).nc.sub ((h.apron.f hi j).mono
    (by kgrow [h.scene.flo (U.play hi)]))).congr fun v ψ => by
      simp only [Vars.sub_f,Pi.sub_apply,U.mark_f _ _ _ hi,nc,integralZ_sub]
      abel

omit h in
private theorem matrix {F M S g t u v : K}
    (hf : F ≠ 0) (hm : M ≠ 0) (hs : S ≠ 0) (hg : g ≠ 0) :
    F * (((t + M*S*u) / F * g - M / F * (F*v/F * (g+g))) - t / F * g) /
      (M*S*g) = u - 2/S*v := by field_simp; ring

theorem center_equal (hi : U.has i) (j v ψ) :
    (p v).F i * nc (center (p v) (z v) i j) ψ / ((p v).den i * (p v).star i) =
      leftPart (x v) i j ψ - 2 / (p v).amplifier i * rightPart (x v) i j ψ := by
  have c := h.cert v
  have e : integralZ circleZ (center (p v) (z v) i j) =
      (y v).nu i / 2 / (p v).F i * (p v).star i := by
    unfold center
    simp only [div_eq_mul_inv,integralZ_sub,integralZ_mul_const,
      integralZ_const_mul,c.room.mean,c.m,U.weight_mean _ (h.sheet v) _ hi,
      zero_mul,mul_zero,sub_zero]
  rw [nc,e,center,c.m,c.f,U.weight_eq _ hi,U.frequency_eq _ hi]
  have a := h.scene.std v
  have g := U.play hi
  exact matrix (a.Fpos g).ne' (a.mass_pos g).ne' (a.amp_ne g) (a.star_ne g)

theorem clock_error (hi : U.has i) (j) :
    Gem s (A*ε) (fun v ψ => clock (p v) (res v) i j ψ -
      (leftPart (x v) i j ψ - 2 / (p v).amplifier i * rightPart (x v) i j ψ)) := by
  have a := h.scene
  have g := U.play hi
  refine ((((a.F g).toGem.mul (h.center_error hi j)).div ((a.den g).mul (a.star g))).mono
    (by kgrow [a.budget i,T.ledger i])).congr fun v ψ => ?_
  rw [clock,mul_sub,sub_div,h.center_equal hi]

end Taking

end

/-!
## Static inversion and the small Schur update

There is only one critical part to the dominant operator on profiles:
the mean (over helicity) of the relative majority mass. In particular
the static criterion in `Seal` is sufficient; no odd-mode conditions
are needed.
-/

open Camp

/-- Average of the first profile coordinate. -/
def leadLine (x : PairProfile) : Soloist :=
  fun i ψ => (leftPart x i 0 ψ + leftPart x i 1 ψ) / 2

/-- Contribution of a static term to the two profile coordinates. -/
def doubleLine (f : Soloist) : PairProfile :=
  staff (fun i _ => f i) (fun i _ ψ => f i ψ / 2)

theorem lead_add (x y) : leadLine (x+y) = leadLine x + leadLine y := by
  funext i ψ; simp [leadLine,leftPart]; ring
theorem lead_sub (x y) : leadLine (x-y) = leadLine x - leadLine y := by
  funext i ψ; simp [leadLine,leftPart]; ring
theorem double_sub (x y) : doubleLine (x-y) = doubleLine x - doubleLine y := by
  funext i ψ; simp [doubleLine,staff,sub_div]

theorem lead_double (f) : leadLine (doubleLine f) = f := by
  funext i ψ; simp only [leadLine,doubleLine,left_staff]; ring

theorem Sheet.half {x} (s : Sheet x) (i ψ) :
    leadLine x i (ψ+K.pi) = leadLine x i ψ := by
  have e := (s.fst i).returns.total ψ
  simp only [Fin.sum_univ_two] at e
  simp [leadLine,e]

theorem Sheet.filter {x} (s : Sheet x) (T : Troupe) :
    T.FilterEven (leadLine x) := by
  intro i _
  have r j := (s.fst i).round j
  have t := ((r 0).add (r 1)).div 2
  exact ⟨t.1,t.2,s.half i⟩

theorem reprise_sub (T : Troupe) (g x y) :
    T.reprise g (x-y) = T.reprise g x - T.reprise g y := by
  funext i ψ
  by_cases hi : i ∈ T.major <;>
    simp [Troupe.reprise,hi,mul_sub,integralZ_sub,Finset.sum_sub_distrib,
      -Troupe.mem_major]

variable {T : Troupe} {i : Clr}

namespace Camp
variable (p : Camp T)

def dominant (x : PairProfile) :=
  x + doubleLine (p.bass (leadLine x))
def erase (g : Record) (x : PairProfile) :=
  x - doubleLine (p.bass (p.playBack g (leadLine x)))

theorem bass_sub (x y) : p.bass (x-y) = p.bass x - p.bass y := by
  funext i ψ
  by_cases hi : i ∈ T.major <;>
    simp [bass,hi,Troupe.buzz_sub,mul_sub,Finset.sum_sub_distrib,-Troupe.mem_major]

theorem play_sub (g x y) :
    p.playBack g (x-y) = p.playBack g x - p.playBack g y := by
  simp only [playBack,bass_sub,reprise_sub]; abel

theorem dominant_sub (x y) : p.dominant (x-y) = p.dominant x - p.dominant y := by
  simp only [dominant,lead_sub,bass_sub,double_sub]; abel

theorem erase_sub (g x y) : p.erase g (x-y) = p.erase g x - p.erase g y := by
  simp only [erase,lead_sub,play_sub,bass_sub,double_sub]; abel

theorem RegularStatic.forward {p : Camp T} {g} (h : p.RegularStatic g)
    {x} (s : Sheet x) : p.erase g (p.dominant x) = x := by
  rw [erase,dominant,lead_add,lead_double,h.left (s.filter T),add_sub_cancel_right]

theorem RegularStatic.backward {p : Camp T} {g} (h : p.RegularStatic g)
    {x} (s : Sheet x) : p.dominant (p.erase g x) = x := by
  rw [dominant,erase,lead_sub,lead_double,←eq_sub_iff_add_eq.mpr (h.right (s.filter T)),
    sub_add_cancel]

/-- Automatic static criterion in the suppressed or noncritical cases. -/
theorem automatic (r : T.primary = false ∨ T.noise = false) :
    p.RegularStatic 0 := by
  have b (x) : p.bass x = 0 := by
    funext i ψ
    by_cases hi : i ∈ T.major
    · rcases r with h|h
      · exact False.elim (Bool.false_ne_true (h.symm.trans (Troupe.mem_major.mp hi).2.1))
      · simp [bass,hi,Troupe.buzz,h,-Troupe.mem_major]
    · simp [bass,hi,-Troupe.mem_major]
  have e x : p.playBack 0 x = x := by
    have k : T.reprise 0 x = 0 := by
      funext i ψ
      unfold Troupe.reprise
      split <;> simp
    rw [playBack,b,k,sub_zero,add_zero]
  exact ⟨fun _ _ => ⟨.const _,fun _ => .zero⟩,
    fun _ => by rw [b,add_zero,e],fun _ => by rw [b,add_zero,e]⟩

end Camp

namespace Tray
variable (U : Tray T) (p : Camp T)

private theorem harmonize {k} (hk : T.Live k) (y x l r ψ) :
    (∑ j, T.buzz l r (U.weight p y x k j) ψ) =
      (2*p.M k) * T.buzz l r (leadLine x k) ψ := by
  have e : U.weight p y x k 0 + U.weight p y x k 1 =
      (fun _ => y.nu k) + (2*p.M k) • leadLine x k := by
    funext t
    simp [U.weight_eq _ (U.earn hk),den,amplifier,hk,leadLine]
    ring
  rw [Fin.sum_univ_two,←Pi.add_apply,←T.buzz_add,e,T.buzz_add,T.buzz_const,
    zero_add,T.buzz_smul]
  rfl

theorem harmony (hi : U.has i) (y x ψ) :
    T.critical (U.weight p y x) i ψ / p.star i =
      p.bass (leadLine x) i ψ / 2 := by
  by_cases h : T.Major i
  · have k := Troupe.mem_major.mpr ⟨h.live (U.play hi),h⟩
    simp only [Troupe.critical,bass,ite_eq_left h,ite_eq_left k]
    rw [Finset.sum_congr rfl (fun j hj => U.harmonize p (Troupe.mem_major.mp hj).1 y x _ _ ψ)]
    ring
  · simp [Troupe.critical,bass,h]

def schur (l : Bool) (y : Vars) (x : PairProfile) :=
  U.residual p l y x (U.candidate p l y x)

/-- The small update on profiles. -/
def step (g : Record) (l : Bool) (y : Vars) (x : PairProfile) :=
  p.erase g (p.dominant x - U.schur p l y x)

variable {U p} {g : Record} {l : Bool} {x : PairProfile} {y z : Vars}

theorem Answer.fixed (h : U.Answer p l y z) (a : p.Standard) (k : p.RegularStatic g) :
    U.step p g l y (U.profile p y z) = U.profile p y z := by
  rw [step,schur,(h.cutout a).candidate a,h.residual,sub_zero,k.forward h.sheet]

theorem Cutout.fixed (c : U.Cutout p l y x z)
    (a : p.Standard) (r : U.Room 1 y) (k : p.RegularStatic g)
    (s : Sheet x) (e : U.step p g l y x = x) :
    U.Answer p l y z := by
  rw [step,schur,c.candidate a,p.erase_sub,k.forward s,sub_eq_self] at e
  apply c.answer a r s
  rw [←k.backward (c.sheet s a r),e]
  simpa using p.dominant_sub 0 0

theorem Cutout.step_sub (c : U.Cutout p l y x z) {x' y' z'}
    (d : U.Cutout p l y' x' z') (a : p.Standard) (g) :
    U.step p g l (y-y') (x-x') = U.step p g l y x - U.step p g l y' x' := by
  unfold step schur
  rw [(c.sub d).candidate a,c.candidate a,d.candidate a,
    residual_sub,dominant_sub,←erase_sub,sub_sub_sub_comm]

end Tray

theorem Camp.bass_off (p : Camp T) (hi : ¬ T.Live i) (u) : p.bass u i = 0 := by
  simp [bass,hi]

theorem Camp.bass_amp (p : Camp T) (i u ψ) :
    2 / p.amplifier i * (p.bass u i ψ / 2) = p.bass u i ψ := by
  by_cases hi : T.Live i
  · rw [amplifier,ite_eq_left hi]
    ring
  · simp [p.bass_off hi]

/-! ### Static estimates -/

variable {P R : Type} [Reps P R] {s : Spot P} {p : P → Camp T} {A : K}

structure Clang (s : Spot P) (A : K) (f : P → Soloist) : Prop where
  gem (i : Clr) : Gem s A (fun v => f v i)
  half (v : P) (i : Clr) (ψ) : f v i (ψ+K.pi) = f v i ψ

namespace Clang
variable {f : P → Soloist} {g : Record} (h : Clang s A f)
include h

theorem buzz (l r i v ψ) :
    T.buzz l r (f v i) (ψ+K.pi) = T.buzz l r (f v i) ψ := by
  have k := (h.gem i).round v
  simpa [h.half] using congrFun (T.buzz_shift l r k.1 k.2 K.pi).symm ψ

theorem bass_mean (c : Camp T) (v i) :
    integralZ circleZ (c.bass (f v) i) = 0 := by
  unfold Camp.bass
  split
  · rw [integralZ_const_mul,integralZ_sum,Finset.sum_eq_zero, mul_zero]
    intro j _
    have k := (h.gem j).round v
    rw [integralZ_const_mul,T.buzz_mean _ _ k.1 k.2,mul_zero]
  · exact integralZ_zero _

theorem bass (a : Scene s p) : Clang s A (fun v => (p v).bass (f v)) where
  half _ _ _ := by unfold Camp.bass; split; simp only [h.buzz]; rfl
  gem i := by
    unfold Camp.bass
    split
    · rename_i hi
      have t := (Troupe.mem_major.mp hi).1.play
      refine (((Gem.two.div (a.star t)).mono (N := 1) (by kgrow [a.eye.gap i,s.hb])).mul
        (Gem.sum (M := A) fun j hj => ?_)).mono (by rw [one_mul])
      exact (((Gem.two.mul (a.M (Troupe.mem_major.mp hj).1.play).toGem).mul
        ((h.gem j).buzz ..))).mono (by kgrow [T.mat_small j])
    · exact .zero

theorem loop {u} (k : Lifts u) (t : ∀ ψ, u ψ ≲ₖ[haze] (1 : K)) (i) :
    Gem s A (fun v ψ => ∫ᶻ φ, u φ * f v i (ψ-φ) ∂circleZ) :=
  .avg (fun φ => ((h.gem i).shift φ).scale_unit ((t φ).mono s.hb))
    (.mul (LiftsOn.id.snd.post k) (((LiftsOn.id.fst.fst).pair
      (LiftsOn.id.fst.snd.sub LiftsOn.id.snd)).post (h.gem i).lifts))

theorem reprise {c : Camp T} (k : c.RegularStatic g) :
    Clang s A (fun v => T.reprise g (f v)) where
  half _ _ ψ := by
    unfold Troupe.reprise
    split
    · simp only [add_sub_right_comm ψ,h.half]
    · rfl
  gem _ := by
    unfold Troupe.reprise
    split
    · rename_i hi
      exact .sum fun _ hj => h.loop (k.kernel hi hj).1 (k.kernel hi hj).2 _
    · exact .zero

theorem play (a : Scene s p) (k : (p s.eye).RegularStatic g) :
    Clang s A (fun v => (p v).playBack g (f v)) where
  gem _ := ((h.gem _).sub ((h.bass a).gem _)).add ((h.reprise k).gem _)
  half _ _ _ := by simp [playBack,h.half,(h.bass a).half,(h.reprise k).half]

theorem double (a : Scene s p) :
    Dye s A (fun v => doubleLine ((p v).bass (f v))) where
  sheet v := by
    have good (i) : Color (fun _ => (p v).bass (f v) i) :=
      ⟨fun _ => (h.bass a).half v i,fun _ => h.bass_mean ..,
        fun _ => ((h.bass a).gem _).round v⟩
    exact ⟨good,fun _ => (good _).div _⟩
  shimmer i := ((h.bass a).gem i.1).pair ((h.bass a).gem i.1).half

end Clang

variable {g : Record} {x : P → PairProfile}

namespace Dye
variable (d : Dye s A x)
include d

theorem lead : Clang s A (fun v => leadLine (x v)) where
  gem i := ((d.shimmer (i,0)).fst.add (d.shimmer (i,1)).fst).half
  half v := (d.sheet v).half

theorem dominant_sheet (a : Scene s p) (v) : Sheet ((p v).dominant (x v)) :=
  (d.sheet v).add ((d.lead.double a).sheet v)

theorem sub {y} (e : Dye s A y) : Dye s A (fun v => x v - y v) :=
  ⟨fun _ => (d.sheet _).sub (e.sheet _),fun _ => (d.shimmer _).sub (e.shimmer _)⟩

theorem erase (a : Scene s p) (k : (p s.eye).RegularStatic g) :
    Dye s A (fun v => (p v).erase g (x v)) :=
  d.sub ((d.lead.play a k).double a)

end Dye

variable {U : Tray T} {l : Bool} {q : Timbre} {E : K} {y z : P → Vars}

namespace Taking
open Principal.Tray
variable (h : Taking U s p l q A y x z)
include h
local notation "ε" => Camp.eps (p s.eye)
local notation:max "r" v:max => (U.mark (p v) l (z v) - y v)
local notation:max "B" v:max => Camp.bass (p v) (leadLine (x v))

theorem μ_error' (hi : U.has i) (j) :
    Gem s (A*ε) (fun v ψ => μ (p v) (r v) i j ψ -
      (rightPart (x v) i j ψ + B v i ψ / 2)) :=
  (h.μ_error hi j).congr fun v ψ => by rw [(h.cert v).m,U.harmony _ hi]

theorem lower_error (hi : U.has i) (j) :
    Gem s (A*ε) (fun v ψ =>
      (clock (p v) (r v) i j ψ + 2 / (p v).amplifier i * μ (p v) (r v) i j ψ) -
        (leftPart (x v) i j ψ + B v i ψ)) := by
  have a := h.scene
  refine ((h.clock_error hi j).add (((Gem.two.div (a.amp (U.play hi))).mul
    (h.μ_error' hi j)).mono (by kgrow [a.flo (U.play hi)]))).congr fun _ _ => ?_
  rw [mul_sub,mul_add,bass_amp]
  abel

theorem error : Shimmer s (A*ε) (fun v =>
    (p v).dominant (x v) - U.residual (p v) l (y v) (x v) (z v)) := by
  rintro ⟨i,j⟩
  by_cases hi : U.has i
  · refine ((h.lower_error hi j).pair (h.μ_error' hi j)).neg.congr fun _ _ => ?_
    simp [dominant,doubleLine,Tray.residual,duet,staff,hi,leftPart,rightPart]
    rfl
  · have n : ¬T.Live i := fun k => hi (U.earn k)
    refine Gem.zero.congr fun _ _ => ?_
    simp [dominant,doubleLine,Tray.residual,duet,staff,hi,leftPart,rightPart,bass_off _ n]
    rfl

end Taking

namespace Casting
variable {k : Skid P} (c : Casting U k p l q E A y)
include c

/-- The Schur contraction estimate. -/
theorem shrink (d : Dye k.spot A x) (reg : (p k.spot.eye).RegularStatic g) :
    Dye k.spot (A*E^24*(p k.spot.eye).eps)
      (fun v => U.step (p v) g l (y v) (x v)) := by
  have h := c.take d
  refine Dye.erase ⟨fun v => ?_,h.error⟩ c.scene reg
  exact (d.dominant_sheet c.scene v).sub
    ((h.cert v).sheet (d.sheet v) (c.joint.std v) (c.room v))

end Casting

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal
