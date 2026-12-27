module

public import OAI.NumberTheory.BirchSwinnertonDyer.CasselsGrid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrameGrid.BlochPt.BlochEval

/-!
# A cyclic staircase

Given a tuple of frames over a first cocycle, with cyclic Galois action,
we construct a bridge. Its closure is proved by the carry identity.
If the tuple itself comes from a boundary, evaluation yields a cyclic symbol.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory

namespace FrameGrid.Side

lemma reindex {E I J T : Type} [AddCommGroup J] {idx : E → I} {proj : E → J}
    [Fintype T] (s : Side idx proj) (e : Equiv.Perm T) (i) (f : T → E) :
    s.sum i (fun x => f (e x)) = s.sum i f := by
  refine s.ext_at i (s.idx_sum ..) (s.idx_sum ..) ?_
  rw [s.coord_sum_at,s.coord_sum_at]
  exact Equiv.sum_comp e (fun x => s.coord i (f x))

end FrameGrid.Side

namespace Biext.Stairs

variable {n : ℕ} [NeZero n]
local notation "I" => ZMod n

def frac (a : I) : ℚ := (a.val : ℚ) / n

def angle (a : I) : QModZ := ↑(frac a)

def off (a : I) : ℤ := Classical.epsilon fun k : ℤ =>
  (k : ℚ) = Br.rep (angle a) - frac a

omit [NeZero n] in
lemma off_cast (a : I) : (off a : ℚ) = Br.rep (angle a) - frac a := by
  apply Classical.epsilon_spec (p := fun k : ℤ => (k : ℚ) = Br.rep (angle a) - frac a)
  have : ((Br.rep (angle a) - frac a : ℚ) : QModZ) = 0 := by
    rw [AddCircle.coe_sub,Br.coe_rep]; exact sub_self _
  simpa using (AddCircle.coe_eq_zero_iff _).mp this

def entry (a i : I) : ℤ := off a + if i.val < a.val then 1 else 0

lemma entry_cast (a i : I) :
    (entry a i : ℚ) = Br.rep (angle a) + (frac (i-a) - frac i) := by
  obtain ⟨b,rfl⟩ := show ∃ b, b + a = i from ⟨_,sub_add_cancel ..⟩
  rw [entry, Int.cast_add, off_cast, add_sub_cancel_right]
  rcases lt_or_ge (b.val + a.val) n with h|h
  · rw [frac,frac,frac,ZMod.val_add_of_lt h,_root_.ite_eq_right (by omega),Int.cast_zero,Nat.cast_add,
      add_div]; abel
  · have hb := b.val_lt
    have hn : (n : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne n
    rw [frac,frac,frac,ZMod.val_add_of_le h,_root_.ite_eq_left (by omega),Int.cast_one,Nat.cast_sub h,
      Nat.cast_add,sub_div,add_div,div_self hn]; abel

lemma angle_add (a b : I) : angle (a+b) = angle a + angle b := by
  have : (((entry b (a+b) : ℤ) : ℚ) : QModZ) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]; exact ⟨_,by rw [zsmul_eq_mul,mul_one]⟩
  rw [entry_cast,add_sub_cancel_right,AddCircle.coe_add,Br.coe_rep,AddCircle.coe_sub,
    ← add_sub_assoc,sub_eq_zero] at this
  exact this.symm.trans (add_comm ..)

def w (c a : I) : I → ℤ := fun i => entry a (i - c)

lemma w_add (c a b : I) :
    w c a + w (c+a) b =
      w c (a+b) + Br.carry (angle a) (angle b) • (1 : I → ℤ) := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply,w]
  simp only [smul_eq_mul,mul_one]
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_add,Br.cast_carry,entry_cast,angle_add,← sub_sub]
  abel

variable {K L : Type} [Field K] [Field L]
variable {G H : GS K} [G.LocallyFiniteType] [H.LocallyFiniteType]
local notation "Ω" => AlgebraicClosure
open GS

structure Orbit (H : GS K) [H.LocallyFiniteType] (y : H.galPts.Z1)
    (m : GalAbs K → ZMod n) where
  q : ZMod n → H.pts (AlgebraicClosure K)
  eqv (σ i) : σ • q i = q (i + m σ)
  stairs (σ) : atZ y σ = ∑ i, w 0 (m σ) i • q i
  lc : IsLocallyConstant m
  add (σ τ) : m (σ * τ) = m σ + m τ

variable {m : GalAbs K → ZMod n} {y : H.galPts.Z1}
variable (P : Biext G H) (O : Orbit H y m)

def turn (σ : GalAbs K) (J : P.geom.BlochPt O.q) : P.geom.BlochPt O.q where
  base := σ • J.base
  frame i := P.act σ (J.frame (i - m σ))
  fst := by simp
  snd := by simp [O.eqv]

lemma Orbit.smul_stairs (σ τ) :
    σ • atZ y τ = ∑ i, w (m σ) (m τ) i • O.q i := by
  rw [O.stairs,Finset.smul_sum, ← Equiv.sum_comp (Equiv.addRight (m σ)) (fun i =>
    w (m σ) (m τ) i • O.q i)]
  simp_rw [smul_comm σ (_ : ℤ),O.eqv]
  simp [w]

omit [G.LocallyFiniteType] in
lemma eval_turn (σ) (J : P.geom.BlochPt O.q) (c a : I) :
    P.act σ (J.eval (w c a)) =
      (turn P O σ J).eval (w (m σ + c) a) := by
  unfold FrameGrid.BlochPt.eval
  refine (P.map_v_sum _ _ (by simp)).trans ?_
  rw [← P.geom.v.reindex (Equiv.addRight (m σ)) (turn P O σ J).base]
  refine congrArg _ (funext fun i => ?_)
  rw [P.map_v_mul]
  simp [turn,w, ← sub_sub]
  rfl

structure Rotor (x : G.galPts.Z1) where
  step : GalAbs K → P.geom.BlochPt O.q
  base (σ) : (step σ).base = atZ x σ
  total (σ) : (step σ).eval 1 = P.geom.v.zero (step σ).base
  cross (σ τ) : step (σ*τ) = step σ + turn P O σ (step τ)
  lc : IsLocallyConstant step

variable {P O} {x : G.galPts.Z1} (R : Rotor P O x)

open FrameGrid.BlochPt

def Rotor.bridge : P.Bridge x y where
  app σ τ := (R.step σ).eval (w (m σ) (m τ))
  lc := (R.lc.comp_continuous continuous_fst).eval₂
    ((O.lc.comp_continuous continuous_fst).eval₂ (O.lc.comp_continuous continuous_snd) w) _
  fst σ τ := (fst_eval ..).trans (R.base _)
  snd σ τ := (snd_eval ..).trans (O.smul_stairs σ τ).symm
  closed σ τ ρ := by
    rw [R.cross,O.add,O.add,eval_turn P O,add_eval,P.geom.h.add_diff_cancel (by simp)]
    have h := congrArg (R.step σ).eval (w_add (m σ) (m τ) (m ρ))
    rw [eval_add,eval_add,eval_zsmul,R.total,P.geom.v.mul_zero,
      P.geom.v.add_zero_of (by simp)] at h
    rw [← h,P.geom.v.add_diff_cancel' (by simp)]

variable (P O)
lemma factors_of_edge (x : G.galPts.Z1) (f : GalAbs K → GalAbs K → P.geom.E)
    (Z : GalAbs K → P.geom.BlochPt O.q)
    (hf : ∀ σ τ, f σ τ = (Z σ).eval (w (m σ) (m τ)))
    (J : P.geom.BlochPt O.q) (a : (Ω K)ˣ)
    (hx : G.IsOrigin x J.base)
    (he : ∀ σ, Z σ + turn P O σ J = J)
    (ha : J.eval 1 = a • P.geom.v.zero J.base) :
    P.Factors x y f J.base (fun σ τ =>
      a ^ Br.carry (angle (m σ)) (angle (m τ))) := by
  refine ⟨hx,fun σ => J.eval (w 0 (m σ)),
    O.lc.comp (fun i => J.eval (w 0 i)),fun _ => fst_eval ..,
    fun _ => (snd_eval ..).trans (O.stairs _).symm,fun σ τ => ?_⟩
  have h := w_add 0 (m σ) (m τ)
  rw [zero_add] at h
  dsimp only
  rw [FrameGrid.twist,hf,eval_turn P O,add_zero, ← add_eval,he, ← eval_add,h,O.add,
    eval_add,eval_zsmul,ha,P.geom.v_mul_smul,P.geom.v.mul_zero]
  rw [← P.geom.smul_v_right _ (by simp), P.geom.v.add_zero_of (by simp)]

variable [Algebra K L] (j : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

def Orbit.res : Orbit (H.bc (algebraMap K L)) (H.galResZ1 j y) (m ∘ GalAbs.restrict j) where
  q i := H.toOver j (O.q i)
  eqv σ i := by rw [smul_toOver,O.eqv]; rfl
  stairs σ := by rw [atZ_res,O.stairs,map_sum]; simp_rw [map_zsmul]; rfl
  lc := O.lc.comp_continuous (GalAbs.restrict j).continuous
  add σ τ := by simp [O.add]

variable {P O}

def Rotor.localStep (σ : GalAbs L) : (P.over L).geom.BlochPt (O.res j).q where
  base := atZ (G.galResZ1 j x) σ
  frame i := P.lift j ((R.step (GalAbs.restrict j σ)).frame i)
  fst := by intro i; simp [fst_lift,R.base,atZ_res]
  snd := by intro i; simp [snd_lift,Orbit.res]

lemma Rotor.gauge
    (J : (P.over L).geom.BlochPt (O.res j).q) (a : Lˣ)
    (hx : (G.bc (algebraMap K L)).IsOrigin (G.galResZ1 j x) J.base)
    (he : ∀ σ, R.localStep j σ + turn (P.over L) (O.res j) σ J = J)
    (ha : J.eval 1 = Units.map (algebraMap L (Ω L)).toMonoidHom a •
      (P.over L).geom.v.zero J.base) :
    R.bridge.Gauge j J.base (fun σ => angle (m (GalAbs.restrict j σ))) a := by
  refine factors_of_edge _ _ _ _ (R.localStep j) ?_ J _ hx he ha
  intro σ τ
  refine (P.map_v_sum _ _ (by simp)).trans ?_
  unfold eval localStep
  simp only [R.base,atZ_res]
  simp_rw [map_v_mul]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.Stairs
