module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Quiet.Basic
public import OAI.Analysis.AsymptoticField.Periodic
public import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.VectorCalculus.PlanarTurns
import OAI.Analysis.AsymptoticField.Material
import OAI.Analysis.AsymptoticField.MVT
import OAI.Analysis.AsymptoticField.Piola

/-!
# Axial rotation geometry

Part of the quiet-ball lemma (Paper III RX.u): lemmas on the
pullback of a vector field through Rodrigues rotations. Used to
compute the Euler rotational average in Stencil.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Quiet
open Set Metric Filter IsUltrametricDist
open Analysis.AsymptoticField Asymptotic.Wind
open scoped FastCol Topology Matrix Matrix.Norms.Elementwise

section
/-!
## Axial rotations

Rodrigues formula in the sharp field, including realizability from
internal tokens.
-/

variable [Scale]

variable (k : Fin 3)

def rot (t : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  ccos t • x + csin t • (asymptoticUnitVec k ⨯₃ x) +
    ((1 - ccos t) * (asymptoticUnitVec k ⬝ᵥ x)) • asymptoticUnitVec k

open scoped FastVector

private lemma via {T : RepresentativeSequence ℝ} {X : RepresentativeSequence R3} {t x}
    (ht : Represents T t) (hx : VRep X x) :
    VRep (fun i => ISynth.turn (unitVec k) (T i) (X i)) (rot k t x) :=
  let a := vrep_unitVec k
  ((hx.smul ht.ccos).add ((a.cross hx).smul ht.csin)).add
    (a.smul ((Represents.one.sub ht.ccos).mul (a.dot hx)))

private def ticket (t : ℝ) : Token :=
  ⟨ISynth.turnIso (norm_unitVec k) t, ISynth.turnIso_det (norm_unitVec k) t⟩

private lemma posed {T : RepresentativeSequence ℝ} {t} (ht : Represents T t) :
    ⇑(Tag.pose (Hyper.mk (fun i => ticket k (T i)))) = rot k t := by
  funext x
  obtain ⟨X, hx⟩ := VRep.exists_rep x
  exact (Tag.via _ rfl hx).eq (via k ht hx)

lemma rot_token (t) : ∃ a : Tag, ⇑a.pose = rot k t :=
  ⟨_, posed k (represents_reprSeq t)⟩

lemma rot_tokens {S} {t : Hyper ℕ → 𝓡} (hn : NearlyInternalOn t S) :
    ∃ a : Hyper ℕ → Tag, NearlyInternal a ∧ ∀ i ∈ S, ⇑(a i).pose = rot k (t i) := by
  obtain ⟨g, hg⟩ := hn
  let A := Hyper.mk (fun j i => ticket k (g j i))
  refine ⟨A.app, by ni_hyper, fun i hi => ?_⟩
  have : A.app i = Hyper.mk (fun j => ticket k (g j (i.seq j))) := by transfer j; rfl
  rw [this]
  exact posed k (hg hi (Hyper.mk_seq i))

lemma rot_zero : rot k 0 = id := by ext; simp [rot]

lemma rot_add (t s x) : rot k t (rot k s x) = rot k (t + s) x := by
  obtain ⟨_, hx⟩ := VRep.exists_rep x
  have ht := represents_reprSeq t
  have hs := represents_reprSeq s
  have h := via k ht (via k hs hx)
  simp_rw [ISynth.turn_turn (norm_unitVec k)] at h
  exact h.eq (via k (ht.add hs) hx)

lemma rot_left (t x) : rot k (-t) (rot k t x) = x := by rw [rot_add, neg_add_cancel, rot_zero]; rfl

lemma rot_right (t x) : rot k t (rot k (-t) x) = x := by rw [rot_add, add_neg_cancel, rot_zero]; rfl

lemma rot_cross (t x y) : rot k t (x ⨯₃ y) = rot k t x ⨯₃ rot k t y := by
  obtain ⟨_, hx⟩ := VRep.exists_rep x
  obtain ⟨_, hy⟩ := VRep.exists_rep y
  have ht := represents_reprSeq t
  have h := via k ht (hx.cross hy)
  simp_rw [ISynth.turn_cross (norm_unitVec k)] at h
  exact h.eq ((via k ht hx).cross (via k ht hy))

lemma rot_axis (t) : rot k t (asymptoticUnitVec k) = asymptoticUnitVec k := by
  have e : asymptoticUnitVec k ⬝ᵥ asymptoticUnitVec k =
    1 := by rw [asymptoticUnitVec_dotProduct]; simp [asymptoticUnitVec]
  rw [rot, e, cross_self, smul_zero, add_zero, mul_one, ← add_smul, add_sub_cancel, one_smul]

section Regular

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

lemma reg_rot {t : X → 𝓡} {x : X → AsymptoticVector3} {s} (ht : RegularOn t s) (hx : RegularOn x s) :
    RegularOn (fun z => rot k (t z) (x z)) s := by
  have e : RegularOn (fun _ => asymptoticUnitVec k) s := .const _
  exact (((ht.ccos.smul hx).add (ht.csin.smul (e.cross hx))).add
    ((((RegularOn.const _).sub ht.ccos).mul (e.dot hx)).smul e))

end Regular

lemma discSin {p t} (h : WDisc t 1 p) : BDisc (fun z => csin (p z)) 1 :=
  h.bdisc_of_cjet zero_lt_one (regular_csin.mono (subset_univ _))
    (fun y _ => (cjet_csin y).mono_set fun _ => mem_closedBall_zero_iff.mp)

lemma discCos {p t} (h : WDisc t 1 p) : BDisc (fun z => ccos (p z)) 1 :=
  h.bdisc_of_cjet zero_lt_one (regular_ccos.mono (subset_univ _))
    (fun y _ => (cjet_ccos y).mono_set fun _ => mem_closedBall_zero_iff.mp)

lemma disc_rot {T t} (h : WDisc t 1 T) {p} (hp : BDisc p 1) :
    BDisc (fun z => rot k (T z) (p z)) 1 := by
  have c := discCos h
  have d := hp.linear (dotBiLinear (asymptoticUnitVec k)).toLinearMap
    (norm_nonneg _) (norm_dotProduct_le _)
  have e := hp.linear (crossBiLinear (asymptoticUnitVec k)).toLinearMap
    (norm_nonneg _) (norm_crossProduct_le _)
  simpa only [norm_asymptoticUnitVec, norm_one, mul_one, max_self] using!
    ((c.smul hp).add ((discSin h).smul e)).add
      ((((BDisc.const 1).sub c).mul d).smul (.const (asymptoticUnitVec k)))

/-- Moving both angle and point, at angle zero. -/
private lemma motion {p : 𝓡 → 𝓡} {q : 𝓡 → AsymptoticVector3} {t a v}
    (h : HasRegularDerivAlongAt t 1 p a) (g : HasRegularDerivAlongAt t 1 q v) (hz : p t = 0) :
    HasRegularDerivAlongAt t 1 (fun z => rot k (p z) (q z))
      (v + a • (asymptoticUnitVec k ⨯₃ q t)) := by
  unfold rot
  jets
  simp [hz]

private lemma rot_basis {i j} {v} (hne : i ≠ j)
    (hv : asymptoticUnitVec i ⨯₃ asymptoticUnitVec j = v) (t) :
    rot i t (asymptoticUnitVec j) = ccos t • asymptoticUnitVec j + csin t • v := by
  have e : asymptoticUnitVec i ⬝ᵥ asymptoticUnitVec j =
    0 := by rw [asymptoticUnitVec_dotProduct]; simp [asymptoticUnitVec, hne]
  rw [rot, hv, e, mul_zero, zero_smul, add_zero]

lemma rot_zx (t) : rot 2 t (asymptoticUnitVec 0) =
    ccos t • asymptoticUnitVec 0 + csin t • asymptoticUnitVec 1 :=
  rot_basis (by decide) (cross_asymptoticUnitVec 1) t

lemma rot_zy (t) : rot 2 t (asymptoticUnitVec 1) =
    ccos t • asymptoticUnitVec 1 - csin t • asymptoticUnitVec 0 := by
  rw [sub_eq_add_neg, ← smul_neg]
  refine rot_basis (by decide) ?_ t
  rw [← cross_anticomm]
  exact congrArg _ (cross_asymptoticUnitVec 0)

lemma rot_yz (t) : rot 1 t (asymptoticUnitVec 2) =
    ccos t • asymptoticUnitVec 2 + csin t • asymptoticUnitVec 0 :=
  rot_basis (by decide) (cross_asymptoticUnitVec 0) t

end

section
/-!
## Stirring

The infinitesimal rotation operator, i.e. the Lie derivative of
a vector field along a rigid rotation. If it vanishes for three axes,
the field is radial; if moreover divergence-free, then it vanishes.
-/

variable [Scale]

/-- Infinitesimal rotation operator applied to f, at x;
linear in the rotation axis vector k. -/
def stir (f : AsymptoticVector3 → AsymptoticVector3)
    (x : AsymptoticVector3) : AsymptoticVector3 →ₗ[𝓡] AsymptoticVector3 where
  toFun k := dirDerivWithin univ (k ⨯₃ x) f x - k ⨯₃ f x
  map_add' := by intros; simp [dirDerivWithin_add_dir, add_sub_add_comm]
  map_smul' := by intros; simp [dirDerivWithin_smul_dir, smul_sub]

lemma stir_apply (f x k) : stir f x k = dirDerivWithin univ (k ⨯₃ x) f x - k ⨯₃ f x := rfl

variable {b : Room} {x : AsymptoticVector3} {f : AsymptoticVector3 → AsymptoticVector3}

/-- Symmetry for rotations about one axis. -/
def Still (b : Room) (f : AsymptoticVector3 → AsymptoticVector3) (k : AsymptoticVector3) : Prop :=
  ∀ ⦃x⦄, x ∈ b.safe → stir f x k = 0

section

variable (hf : Windless b f) (hs : ∀ i, Still b f (asymptoticUnitVec i))

include hs in
private lemma parallel (hx : x ∈ b.safe) : x ⨯₃ f x = 0 := by
  have e : stir f x = 0 := by
    refine (Pi.basisFun 𝓡 (Fin 3)).ext fun i => ?_
    rw [Pi.basisFun_apply]
    exact hs i hx
  have a : stir f x x = 0 := by rw [e]; rfl
  rwa [stir_apply, cross_self, dirDerivWithin_zero_dir, zero_sub, neg_eq_zero] at a

include hf hs

private lemma radial (hx : x ∈ b.safe) :
    dirDerivWithin univ x f x = (-2 : 𝓡) • f x := by
  -- Into x × f(x) = 0, take curl.
  have i : RegularAt id x := .id
  have e : (fun y => id y ⨯₃ f y) =ᶠ[𝓝 x] (fun y => id y ⨯₃ id y) := by
    filter_upwards [b.spot.isOpen.mem_nhds hx] with y hy
    rw [cross_self]; exact parallel hs hy
  have h := ccurl_congr e
  have a : cdiv univ id x = 3 := by
    change (jacobianWithin univ id x).trace = _
    rw [jacobianWithin_id, Matrix.trace_one]; simp
  have d : cdiv univ f x = 0 := hf.trace hx
  have b₁ : dirDerivWithin univ (f x) id x = f x := dirDerivWithin_id_univ _
  rw [Material.curl_cross i (hf.jet hx).reg, Material.curl_cross i i, sub_self,
    a, d, zero_smul, sub_zero, sub_eq_zero, id_eq, b₁] at h
  rw [← h]
  module

lemma still_zero (hx : x ∈ b.safe) : f x = 0 := by
  -- The only regular radial-homogeneous solution.
  let g (t : 𝓡) := (t * t) • f (t • x)
  have mem : MapsTo (· • x) (uIcc (0 : 𝓡) 1) b.safe := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    apply b.radial hx
    rw [clen_smul, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (clen_nonneg _) ht.2
  have n : NearlyInternalOn g (uIcc 0 1) :=
    (NearlyInternalOn.id.mul .id).smul (hf.ni.comp (NearlyInternalOn.id.smul (.const x)) mem)
  have d (t) (ht : t ∈ uIoo 0 1) : HasDerivAt g 0 t := by
    have hy := mem (uIoo_subset_uIcc_self ht)
    have v : HasRegularDerivAlongAt t 1 (· • x) x :=
      (HasRegularDerivAlongAt.id.smul (.const x)).of_eq (by simp)
    refine (((HasRegularDerivAlongAt.id.mul .id).smul
      (v.after _ (hf.jet hy).reg)).of_eq ?_).hasDerivAt
    rw [mul_smul, ← dirDerivWithin_smul_dir, radial hf hs hy]
    module
  simpa [g] using n.norm_sub_le d (fun _ _ => norm_zero.le)

end

/-! ### Rotating a field -/

private lemma Tag.mapJet (t : Tag) (h : JetBound U f x 1) : JetBound U (t.pose ∘ f) x 1 := by
  refine (h.clm t.pose).mono ?_
  rw [mul_one]
  exact t.pose.opNorm_le_bound zero_le_one fun y => by
    rw [← norm_clen, t.length, norm_clen, one_mul]

private lemma Tag.jac (t : Tag) (x y) :
    jacobianWithin univ t.pose x = jacobianWithin univ t.pose y := by
  ext i j
  change dirDerivWithin univ (asymptoticUnitVec j) t.pose x i =
    dirDerivWithin univ (asymptoticUnitVec j) t.pose y i
  rw [dirDerivWithin_univ, dirDerivWithin_univ, t.pose.fderiv, t.pose.fderiv]

lemma Windless.pullback (hf : Windless b f) (t : Tag) : Windless b (t.pullback f) where
  spot := b.spot
  reg := (hf.reg.comp (RegularOn.id.clm t.pose) (fun _ => t.safe)).clm _
  jet x hx := t.inv.mapJet ((hf.jet (t.safe hx)).comp_ball
    (t.mapJet ((Fine.id b.spot).jet hx)))
  trace x hx := by
    have d := (hf.jet (t.safe hx)).reg.diff
    change (jacobianWithin univ ((t.inv.pose ∘ f) ∘ t.pose) x).trace = 0
    rw [jacobianWithin_comp (t.inv.pose.differentiableAt.comp _ d) t.pose.differentiableAt,
      jacobianWithin_comp t.inv.pose.differentiableAt d, Matrix.trace_mul_cycle,
      t.jac x (t.inv.pose _), ← jacobianWithin_comp
        t.pose.differentiableAt t.inv.pose.differentiableAt,
      show t.pose ∘ t.inv.pose = id from funext t.right,
      jacobianWithin_id, one_mul, hf.trace (t.safe hx)]

variable (k : Fin 3)

/-- Pullback by the rotation through angle t. -/
def roll (f : AsymptoticVector3 → AsymptoticVector3) (t : 𝓡) (x : AsymptoticVector3) :=
  rot k (-t) (f (rot k t x))

variable {k} {t : 𝓡} {a : Tag}

lemma pose_neg (e : ⇑a.pose = rot k t) : ⇑a.inv.pose = rot k (-t) := by
  funext y
  apply a.left.injective
  rw [a.right, e, rot_right]

lemma roll_eq (e : ⇑a.pose = rot k t) : roll k f t = a.pullback f := by
  funext x
  rw [roll, Tag.pullback, e, pose_neg e]

lemma roll_add (k f t s) : roll k f (t + s) = roll k (roll k f t) s := by
  funext x
  simp only [roll, rot_add, neg_add_rev]

lemma rot_safe (k t) (hx : x ∈ b.safe) : rot k t x ∈ b.safe := by
  obtain ⟨a, e⟩ := rot_token k t
  exact e ▸ a.safe hx

lemma rot_smul (k t) (r : 𝓡) (x) : rot k t (r • x) = r • rot k t x := by
  obtain ⟨a, e⟩ := rot_token k t
  rw [← e, map_smul]

lemma rot_add_vec (k t x y) : rot k t (x + y) = rot k t x + rot k t y := by
  obtain ⟨a, e⟩ := rot_token k t
  rw [← e, map_add]

lemma rot_sub_vec (k t x y) : rot k t (x - y) = rot k t x - rot k t y := by
  obtain ⟨a, e⟩ := rot_token k t
  rw [← e, map_sub]

namespace Windless

variable (hf : Windless b f) (k : Fin 3)
include hf

lemma rolling (t) : Windless b (roll k f t) := by
  obtain ⟨a, e⟩ := rot_token k t
  rw [roll_eq e]
  exact hf.pullback _

/-- `L_v(R^* f) = R^* (L_{R v} f)`. -/
lemma stir_roll (t) (hx : x ∈ b.safe) (v) :
    stir (roll k f t) x v =
      rot k (-t) (stir f (rot k t x) (rot k t v)) := by
  rw [stir_apply, stir_apply, rot_sub_vec, rot_cross, rot_left]
  congr 1
  rw [← rot_cross]
  obtain ⟨a, e⟩ := rot_token k t
  rw [roll_eq e, ← e, ← pose_neg e, dirDerivWithin_univ, dirDerivWithin_univ]
  have h := (hf.jet (a.safe hx)).reg.diff.hasFDerivAt
  exact DFunLike.congr_fun ((a.inv.pose.hasFDerivAt.comp _ h).comp x a.pose.hasFDerivAt).fderiv _

lemma along_axis (t) (hx : x ∈ b.safe) :
    stir (roll k f t) x (asymptoticUnitVec k) =
      rot k (-t) (stir f (rot k t x) (asymptoticUnitVec k)) := by
  rw [hf.stir_roll k t hx, rot_axis]

/-- Angular derivative of the pullback is its own Lie derivative. -/
lemma derivative (hx : x ∈ b.safe) (t) :
    HasDerivAt (fun s => roll k f s x) (stir (roll k f t) x (asymptoticUnitVec k)) t := by
  -- Express as the roll by angle s-t of a fixed rolled field.
  let g := roll k f t
  have e : (fun s => roll k f s x) = fun s => roll k g (s - t) x :=
    funext fun s => by rw [← roll_add, add_sub_cancel]
  rw [e]
  have a : HasRegularDerivAlongAt t 1 (· - t) 1 :=
    (HasRegularDerivAlongAt.id.sub (.const t)).of_eq (sub_zero _)
  have p := motion k a (.const x) (sub_self t)
  rw [zero_add, one_smul] at p
  have r : RegularAt g (rot k (t - t) x) := by
    rw [sub_self, rot_zero]
    exact ((hf.rolling k t).jet hx).reg
  refine ((motion k a.neg (p.after g r) (by simp)).of_eq ?_).hasDerivAt
  rw [sub_self, rot_zero, neg_one_smul]; rfl

lemma reg_roll {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] {t : X → 𝓡} {x : X → AsymptoticVector3} {s}
    (ht : RegularOn t s) (hx : RegularOn x s) (hm : MapsTo x s b.safe) :
    RegularOn (fun z => roll k f (t z) (x z)) s :=
  reg_rot k ht.neg (hf.reg.comp (reg_rot k ht hx)
    (fun _ h => rot_safe _ _ (hm h)))

lemma disc_roll {p} (hp : WDisc t 1 p) (hx : x ∈ b.safe) :
    BDisc (fun z => roll k f (p z) x) 1 := by
  have h := disc_rot k hp ((BDisc.const x).weaken (b.spot.sub hx))
  have hy := rot_safe k t hx
  have hn : WDisc (-t) 1 (fun z => -p z) := by simpa using hp.const_mul (-1)
  exact disc_rot k hn ((hf.disc hy (.of_bdisc h (by rw [hp.center]))).bdisc (hf.unit hy))

end Windless

end

end PressureFeedback.Quiet

end

end OAI.MathematicalPhysics.NavierStokes
