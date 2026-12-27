module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle.Spring
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle.Key

/-! # Augmentation via dlog -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle

open CategoryTheory Common Plate Filter
open scoped Analytic

set_option autoImplicit false
open AlgebraicGeometry _root_.Topology Topology Modular.Geo Hodge Function
variable {p : Nat.Primes}

local notation "C" => Cp p
local notation "D" => Disk p
local notation "ι" => algebraMap C D

open Sing

variable {k : Type} [Field k] {B : Vista k} {X Y : QP k}

abbrev Stack (p : Nat.Primes) (b : k →+* ℂ) (Y : QP k) :=
  ∀ n : ℕ, Y.B b (ZMod (p.val ^ n))

/-- Compatibility of a stack of finite-level Betti classes. -/
def Flows {b : k →+* ℂ} (a : Stack p b Y) : Prop :=
  ∀ n, bCoeff _ (ZMod.castHom (pow_dvd_pow p.val (Nat.le_succ n)) _).toAddMonoidHom
    (a (n + 1)) = a n

/-- Setting for collecting limits from an integral log-type operation. -/
structure Bend (p : Nat.Primes) (B : Vista k) {R : Type} [CommRing R] (i : k →+* R)
    (A : Type) [NormedAddCommGroup A] where
  ρ : R →+* ℂ
  inj : Injective ρ
  sock : Socket B i ρ
  has {Y : QP k} {n : ℕ} (x : Y.space.pt i) (a : Y.B B.emb (ZMod (p.val ^ n))) :
    ∃ v, sock.Key x a v
  sip : Rˣ →* Multiplicative A
  le (u : Rˣ) : ‖(sip u).toAdd‖ ≤ 1

namespace Bend

variable {A R : Type} [NormedAddCommGroup A] [CommRing R] {i : k →+* R}
variable (b : Bend p B i A)

def pick {n : ℕ} (x : Y.space.pt i) (a : Y.B B.emb (ZMod (p.val ^ n))) :=
  (b.has x a).choose

lemma key_pick {n : ℕ} (x : Y.space.pt i) (a : Y.B B.emb (ZMod (p.val ^ n))) :
    b.sock.Key x a (b.pick x a) :=
  (b.has x a).choose_spec

abbrev sipVal (u : Rˣ) : A := (b.sip u).toAdd

def yieldAt (x : Y.space.pt i) (a : Stack p B.emb Y) : A :=
  limUnder atTop (fun n => b.sipVal (b.pick x (a n)))

variable [IsDomain R] [IsIntegrallyClosed R] [NormedSpace (Cp p) A]

abbrev rad (p : Nat.Primes) := ‖(p.val : Cp p)‖

lemma rad_lt (p : Nat.Primes) : rad p < 1 := by
  rw [rad,← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap,norm_one,mul_one]
  exact Padic.norm_p_lt_one

lemma rad_zero (p : Nat.Primes) : Tendsto (rad p ^ ·) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (rad_lt p)

lemma dist_le {x : Y.space.pt i} {n : ℕ} {a : Y.B B.emb (ZMod (p.val ^ n))} {u v}
    (hu : b.sock.Key x a u) (hv : b.sock.Key x a v) :
    dist (b.sipVal u) (b.sipVal v) ≤ rad p ^ n := by
  obtain ⟨z,hz⟩ := hu.unique hv b.inj
  have e := congrArg (fun u => (b.sip u).toAdd) hz
  simp only [map_div,map_pow,toAdd_div,toAdd_pow] at e
  rw [dist_eq_norm,sipVal,sipVal,e,← Nat.cast_smul_eq_nsmul C,norm_smul,Nat.cast_pow,norm_pow]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (b.le _)

variable {a : Stack p B.emb Y}

lemma dist_le_of {x : Y.space.pt i} (h : Flows a) {n m : ℕ} (e : n ≤ m) {u v}
    (hu : b.sock.Key x (a n) u) (hv : b.sock.Key x (a m) v) :
    dist (b.sipVal u) (b.sipVal v) ≤ rad p ^ n := by
  induction m, e using Nat.le_induction with
  | base => exact b.dist_le hu hv
  | succ m _ ih => exact ih (h m ▸ hv.restrict _)

variable [CompleteSpace A]

lemma tendsto_pick (x : Y.space.pt i) (h : Flows a) :
    Tendsto (fun n => b.sipVal (b.pick x (a n))) atTop (𝓝 (b.yieldAt x a)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff'.mpr fun ε he => ?_
  obtain ⟨n,hn⟩ := ((rad_zero p).eventually (gt_mem_nhds he)).exists
  exact ⟨n,fun _ e => (dist_comm _ _).trans_lt
    ((b.dist_le_of h e (b.key_pick _ _) (b.key_pick _ _)).trans_lt hn)⟩

lemma dist_yield {x : Y.space.pt i} (h : Flows a)
    {n u} (hu : b.sock.Key x (a n) u) :
    dist (b.sipVal u) (b.yieldAt x a) ≤ rad p ^ n :=
  le_of_tendsto (tendsto_const_nhds.dist (b.tendsto_pick x h))
    ((eventually_ge_atTop n).mono fun _ e => b.dist_le_of h e hu (b.key_pick _ _))

lemma tendsto {x : Y.space.pt i} (h : Flows a) (u : ℕ → Rˣ)
    (hu : ∀ n, b.sock.Key x (a n) (u n)) :
    Tendsto (fun n => b.sipVal (u n)) atTop (𝓝 (b.yieldAt x a)) :=
  tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun _ => b.dist_yield h (hu _)) (rad_zero p))

end Bend

def sipD (v : (D)ˣ) : C := Disk.coeff 1 v.val / pearl 0 v.val

def sipHom : (D)ˣ →* Multiplicative C where
  toFun v := .ofAdd (sipD v)
  map_one' := by simp [sipD,Disk.coeff_one]
  map_mul' u v := by
    refine Multiplicative.toAdd.injective ?_
    change sipD (u*v) = sipD u + sipD v
    have := (u.isUnit.map (pearl 0)).ne_zero
    have := (v.isUnit.map (pearl 0)).ne_zero
    rw [sipD,sipD,sipD,Units.val_mul,coeff₁_mul,map_mul]
    field_simp; ring

lemma sipD_le (v : (D)ˣ) : ‖sipD v‖ ≤ 1 := by
  rw [sipD,div_eq_mul_one_div]
  have e : 1 / pearl 0 v.val = pearl 0 v⁻¹.val := by
    apply (div_eq_iff ((v.isUnit.map (pearl 0)).ne_zero)).mpr
    rw [← map_mul]; simp [Disk.coeff_one]
  rw [e,pearl_zero,norm_mul]
  refine (mul_le_mul (Disk.norm_coeff_le _ _) (Disk.norm_coeff_le _ _)
    (norm_nonneg _) (norm_nonneg _)).trans ?_
  simp [← norm_mul]

/-- Choice of socket embedding for the ordinary disk. -/
structure Intake (B : Vista k) (i : k →+* C) where
  ρ : D →+* ℂ
  inj : Injective ρ
  over : ρ.comp (nozzle i) = B.emb

variable {i : k →+* Cp p}

namespace Intake

variable (s : Intake B i)

lemma socket : Socket B (nozzle i) s.ρ :=
  Socket.of_closed i ι rfl s.over

def bend : Bend p B (nozzle i) C where
  ρ := s.ρ
  inj := s.inj
  sock := s.socket
  has x a :=
    let ⟨v,h⟩ := s.socket.exists_keys i ι rfl s.inj x a
    ⟨v,h _ s.socket rfl⟩
  sip := sipHom
  le := sipD_le

/-- Limit dlog on disk arcs. At the center. -/
abbrev note (a : Stack p B.emb Y) (γ : Y.space.pt (nozzle i)) :=
  s.bend.yieldAt γ a

lemma key_shift {n : ℕ} [NeZero n] {a : Y.B B.emb (ZMod n)}
    {γ : Y.space.pt (nozzle i)} {v}
    (h : s.socket.Key γ a v) (σ : Shift p) :
    s.socket.Key (shift γ σ) a (Units.map σ.toMonoidHom v) := by
  have w : Socket B (nozzle i) (s.ρ.comp σ.toRingHom) :=
    Socket.of_closed i ι rfl (by rw [RingHom.comp_assoc,shift_over,s.over])
  exact (h.stretch s.inj i ι rfl w (RingHom.ext fun x => congrArg _ (σ.commutes x))).map
    _ _ (shift_over σ i) rfl

lemma note_shift {a : Stack p B.emb Y} (ha : Flows a) (γ : Y.space.pt (nozzle i))
    (σ : Shift p) (h : Holds σ) :
    s.note a (shift γ σ) = rate σ * s.note a γ := by
  apply tendsto_nhds_unique
    (s.bend.tendsto ha _ (fun n => s.key_shift (s.bend.key_pick γ _) σ))
  refine ((s.bend.tendsto_pick γ ha).const_mul (rate σ)).congr (fun n => ?_)
  let v := (s.bend.pick γ (a n)).val
  change rate σ * (_ / _) = Disk.coeff 1 (σ v) / pearl 0 (σ v)
  rw [h.coeff₁,h.eval,mul_div_assoc]

/-- Augmented differential, as functional on the tangent space. -/
def tap (a : Stack p B.emb Y) (x : Y.space.pt i) : Module.Dual C (Y.space.Tangent x) :=
  Classical.epsilon fun w => ∀ γ h, w (speed γ h) = s.note a γ

lemma tapped (dim : SmoothOfRelativeDimension 1 Y.space.scheme.hom)
    {a : Stack p B.emb Y} (ha : Flows a) {x : Y.space.pt i}
    (γ : Y.space.pt (nozzle i)) (h : bead γ 0 = x) :
    s.tap a x (speed γ h) = s.note a γ :=
  Classical.epsilon_spec (factor _ (s.note_shift ha) x) γ h

lemma tap_tendsto (dim : SmoothOfRelativeDimension 1 Y.space.scheme.hom)
    {a : Stack p B.emb Y} (ha : Flows a) {x : Y.space.pt i}
    (γ : Y.space.pt (nozzle i)) (h : bead γ 0 = x)
    (u) (hu : ∀ n, s.socket.Key γ (a n) (u n)) :
    Tendsto (sipD ∘ u) atTop (𝓝 (s.tap a x (speed γ h))) := by
  rw [s.tapped dim ha]; exact s.bend.tendsto ha u hu

end Intake

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle
