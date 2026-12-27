module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle.SamplingFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Sea
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Rift.Current

/-! # Plume: dlog limit on a punctured arc

The same frame interpolates both tap on tangents and plume
on suitable arcs. For applications in which the arc represents
a cusp, this will give control of expansions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle

open CategoryTheory Common Plate Filter
open scoped Analytic

set_option autoImplicit false

open Cross Pin AlgebraicGeometry _root_.Topology Topology Hodge Function Drop Sing Modular.Geo
open Vista (qq)

variable {p : Nat.Primes} {Y : QP ℚ}

local notation "K" => PadicAlgCl p
local notation "C" => Cp p
local notation "D" => Disk p
local notation "R" => Rift p
local notation "ι" => algebraMap K C
local notation "ladder" => algebraMap C R
local notation "κ" => RingHom.comp ladder ι

variable (Φ : Sea p ≃+* ℂ)

local notation "σ" => algebraMap D R

abbrev rim (p : Nat.Primes) : ℚ →+* Rift p :=
  (algebraMap (Cp p) _).comp (noK p)

abbrev rimEmb : R →+* ℂ :=
  Φ.toRingHom.comp (algebraMap _ _)

lemma rim_inj : Injective (rimEmb Φ) :=
  Φ.injective.comp Sea.injective_rift

def intake : Intake qq (noK p) where
  ρ := (rimEmb Φ).comp σ
  inj := (rim_inj Φ).comp Rift.injective_disk
  over := Subsingleton.elim ..

lemma rimSock (τ : R →+* ℂ) : Socket qq (rim p) τ :=
  Socket.of_closed (noK p) ladder rfl (Subsingleton.elim ..)

def rimBend : Bend p qq (rim p) D where
  ρ := rimEmb Φ
  inj := rim_inj Φ
  sock := rimSock _
  has x a :=
    let ⟨v,h⟩ := (rimSock _).exists_keys (noK p) ladder rfl (rim_inj Φ) x a
    ⟨v,h _ (rimSock _) rfl⟩
  sip := {
    toFun := Multiplicative.ofAdd ∘ Rift.dlog
    map_one' := by simpa using Rift.dlog_pow (1 : (R)ˣ) 0
    map_mul' := Rift.dlog_mul }
  le := Rift.norm_dlog_le

variable (x : Y.space.pt (rim p))

/-- dlog limit on an arc. -/
def plume (a : Stack p qq.emb Y) : R :=
  σ ((rimBend Φ).yieldAt x a)

section
variable (t : Cp p) (ht : ‖t‖ < 1) (ne : t ≠ 0)

local notation "ζ" => Rift.recenter t ht ne
local notation "ε" => Rift.eval t ht ne

private def center : Y.space.pt (noK p) :=
  Y.space.map (ε).toRingHom (Subsingleton.elim ..) x

private def arc : Y.space.pt (nozzle (noK p)) :=
  Y.space.map (ζ).toRingHom (Subsingleton.elim ..) x

private lemma center_arc : bead (arc x t ht ne) 0 = center x t ht ne :=
  Y.space.map_map_eq (RingHom.ext fun y =>
    (pearl_zero _).trans (Rift.coeff_zero_recenter t ht ne y)) x

private lemma center_speed (j : Y ⟶ QP.ga ℚ) :
    dval j _ (speed _ (center_arc x t ht ne)) =
      ε (Rift.theta (val j x)) := by
  rw [dval]
  simp only [speed,arc,Sch.Split.val,val_map]
  exact Rift.coeff_one_recenter ..

private lemma center_sip (u : (R)ˣ) :
    sipD (Units.map (ζ).toMonoidHom u) = Disk.eval t ht (Rift.dlog u) := by
  change Disk.coeff 1 (ζ u.val) / pearl 0 (ζ u.val) = _
  rw [Rift.coeff_one_recenter,pearl_zero,Rift.coeff_zero_recenter,
    Rift.theta_unit,map_mul,Rift.eval_disk,mul_div_cancel_right₀ _ (u.isUnit.map _).ne_zero]

private lemma center_key {n : ℕ} [NeZero n] {a : Y.B qq.emb (ZMod n)} {u}
    (h : (rimSock (rimEmb Φ)).Key x a u) :
    (intake Φ).socket.Key (arc x t ht ne) a (Units.map (ζ).toMonoidHom u) := by
  let h' := h.stretch (rim_inj Φ) (noK p) ladder rfl
    (rimSock ((intake Φ).ρ.comp (ζ).toRingHom))
    (RingHom.ext fun c => congrArg (intake Φ).ρ ((ζ).commutes c))
  exact h'.map _ _ _ rfl

private lemma center_plume {a : Stack p qq.emb Y} (dy : Y.Dim 1) (h : Flows a) :
    (intake Φ).tap a _ (speed _ (center_arc x t ht ne)) = ε (plume Φ x a) := by
  refine tendsto_nhds_unique ((intake Φ).tap_tendsto dy h _ _ _
    (fun n => center_key Φ x t ht ne ((rimBend Φ).key_pick x (a n)))) ?_
  rw [plume,Rift.eval_disk]
  have c : Continuous (Disk.eval (q := p) t ht) :=
    AddMonoidHomClass.continuous_of_bound _ 1
      (fun _ => (Disk.norm_eval_le ..).trans_eq (one_mul _).symm)
  exact ((c.tendsto _).comp ((rimBend Φ).tendsto_pick x h)).congr
    (fun _ => (center_sip t ht ne _).symm)

end

private lemma eval_ext {x y : R}
    (h : ∀ t ht ne, (∀ g : Gp p, g • t = t) →
      Rift.eval t ht ne x = Rift.eval t ht ne y) : x = y := by
  let f (i : ℕ) : C := (p.val : C) ^ (i+1)
  have nz : (p.val : C) ≠ 0 := NeZero.ne _
  have inj : Injective f := by
    intro i j e
    replace e := congrArg norm e
    simp only [f,norm_pow] at e
    exact Nat.succ.inj ((pow_right_strictAnti₀ (norm_pos_iff.mpr nz)
      (Bend.rad_lt p)).injective e)
  refine sub_eq_zero.mp (Rift.eq_zero_of_infinite_eval_zero _
    ((Set.infinite_range_of_injective inj).mono ?_))
  rintro _ ⟨i,rfl⟩
  have ht : ‖f i‖ < 1 := by
    simp only [f,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (Bend.rad_lt p) (Nat.succ_ne_zero _)
  refine ⟨ht,pow_ne_zero _ nz,(map_sub _ _ _).trans (sub_eq_zero.mpr (h _ _ _ fun g => ?_))⟩
  change wind g (_ ^ _) = _
  rw [map_pow,map_natCast]

abbrev gustR (g : Gp p) : R →+* R :=
  MulSemiringAction.toRingHom _ _ g

def Anchored : Prop :=
  ∀ᶠ g : Gp p in 𝓝 1, Y.space.map (gustR g) (Subsingleton.elim ..) x = x

private lemma center_fixed (hx : Anchored x)
    (t : C) (ht : ‖t‖ < 1) (ne : t ≠ 0) (fix : ∀ g : Gp p, g • t = t) :
    ∀ᶠ g : Gp p in 𝓝 1,
      Y.space.map (wind g) (Subsingleton.elim ..) (center x t ht ne) =
        center x t ht ne := by
  filter_upwards [hx] with g hg
  unfold center
  conv_rhs => rw [← hg]
  rw [Sch.map_map,Sch.map_map]
  exact Sch.map_congr _ (RingHom.ext (Rift.eval_smul _ _ _ _ (fix _))).symm _

variable {Φ}

lemma Frame.interp_rim [Y.space.Aff] (dy : Y.Dim 1) {j : Y ⟶ QP.ga ℚ}
    (F : Frame (intake Φ) j) (hx : Anchored x)
    {a} (h : Flows a) (l : Level a 1) :
    applies κ x F.den * plume Φ x a =
      Rift.theta (val j x) *
        ∑ i, applies κ x (F.num i) * ladder (F.sample a i) := by
  refine eval_ext fun t ht ne fix => ?_
  have e (f : InkRing p Y) :
      Rift.eval t ht ne (applies κ x f) = applies ι (center x t ht ne) f :=
    (applies_map κ x f _ (RingHom.ext fun _ => (Rift.eval t ht ne).commutes _)).symm
  simp only [map_mul,map_sum,AlgHom.commutes,Algebra.algebraMap_self_apply,e]
  rw [← center_speed, ← center_plume Φ x t ht ne dy h]
  exact F.interp_tap dy h l _ (center_fixed x hx _ _ _ fix) _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle
