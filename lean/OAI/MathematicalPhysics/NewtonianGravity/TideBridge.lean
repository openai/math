module

public import OAI.MathematicalPhysics.NewtonianGravity.Tide
public import OAI.MathematicalPhysics.NewtonianGravity.RegSys.FlowPhys
public import OAI.MathematicalPhysics.NewtonianGravity.PassDefs
import OAI.MathematicalPhysics.NewtonianGravity.StickIdx.Stick
import OAI.MathematicalPhysics.NewtonianGravity.Triple.RemoteSystem
import OAI.MathematicalPhysics.NewtonianGravity.Triple.Split.TripleBridge
import OAI.MathematicalPhysics.NewtonianGravity.TidePass
import OAI.MathematicalPhysics.NewtonianGravity.Invariants
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegMap
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Mass.NBody
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
import OAI.MathematicalPhysics.NewtonianGravity.JacobiBasic
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic

/-!
# Tidal systems: symmetry and physical interpretation

* Symmetries: similarity and independent rotations.
* Change of split; bridge from remote to full system.
* Physical field: return from the tide system to genuine N-body motion.

All bridges cover regularized passages. See in particular

* `tide_passOrd_symm`, `remote_passOrd_symm`,
* `tide_passOrd_change`, `tide_passOrd_unshrink`,
* `H_tide`, `vec_tide`, `pass_tide`, `flowPhys_tide`.

The first two groups use linear canonical changes extended componentwise,
respecting the possibly degenerate Poisson tensor. The physical interpretation
uses the invariant slice with δ = ε, drops the auxiliary momentum and lands
in the centered subspace. We certify this map (to ambient phase;
no bijectivity needed) using the energy identity on the slice and symplectic tests
against all centered vectors. This also yields matching of the regularized
binary modes, as required to transport contacts.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open scoped FastNormed FastBox FastBoxCLM FastCoord

open ContinuousLinearMap

variable {ι κ : Type} {d : ℕ}

/-- Remote scale transformation. -/
def tideShrink (σ : ℝ) : TidePt κ d →L[ℝ] TidePt κ d :=
  prodMap (prodMap (Triple.shrink σ) 1) 1

lemma tideShrink_apply (σ : ℝ) (x : TidePt κ d) :
    tideShrink σ x = ((Triple.shrink σ x.1.1, x.1.2), x.2) :=
  rfl

/-- Change of split extended to tide coordinates. -/
def StickIdx.tideChange (I : StickIdx ι κ) (s r : Triple.Split) (m : Mass ι) :
    TidePt κ d →L[ℝ] TidePt κ d :=
  prodMap (prodMap (s.change r (I.triple m)) 1) 1

variable [Fintype κ]

/-- Combined similarity (action factor a) and independent rotations.
The tidal matrix should intertwine the rotations. -/
def tideSymm (a : ℝ) (L S : V d →L[ℝ] V d) : TidePt κ d →L[ℝ] TidePt κ d :=
  prodMap
    (prodMap
      ((Triple.scale (a ^ 2) a⁻¹).comp (Triple.mapPt L))
      ((Y.scale (a ^ 2) a⁻¹).comp (Y.act S)))
    (prodMap 1 (a • 1))

lemma tideSymm_apply (a : ℝ) (L S : V d →L[ℝ] V d) (x : TidePt κ d) :
    tideSymm a L S x =
      ((Triple.scale (a ^ 2) a⁻¹ (Triple.mapPt L x.1.1),
        Y.scale (a ^ 2) a⁻¹ (Y.act S x.1.2)), x.2.1, a * x.2.2) :=
  rfl

/-! ### Lift a canonical map to the tidal system -/

namespace RegSys.TensorMap

variable {Z W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {P P' : Tensor Z} {Q Q' : Tensor W}
variable {c : ℝ} {A : Z →L[ℝ] Z} {B : W →L[ℝ] W}

private lemma pair (h : TensorMap c A P P') (g : TensorMap c B Q Q') :
    TensorMap c (prodMap A B) (P.pair Q) (P'.pair Q') where
  bij := h.bij.prodMap g.bij
  push l := by
    have h₁ : (l.comp (prodMap A B)).comp (inl ℝ _ _) = (l.comp (inl ℝ _ _)).comp A := by
      ext; simp only [comp_apply, coe_prodMap', Prod.map, inl_apply, map_zero]
    have h₂ : (l.comp (prodMap A B)).comp (inr ℝ _ _) = (l.comp (inr ℝ _ _)).comp B := by
      ext; simp only [comp_apply, coe_prodMap', Prod.map, inr_apply, map_zero]
    rw [Tensor.pair_apply, Tensor.pair_apply, h₁, h₂]
    exact Prod.ext (h.push _) (g.push _)

private lemma scaleMom (h : c ≠ 0) :
    TensorMap c (prodMap 1 (c • 1)) (Symp.canon ℝ).inverse (Symp.canon ℝ).inverse := by
  apply of_forms (Symp.isSymp_canon ℝ) (Symp.isSymp_canon ℝ) h
  intro x y
  rw [Symp.canon_apply, Symp.canon_apply]
  simp only [Real.inner_apply, coe_prodMap', Prod.map, one_apply_eq_self, smul_apply, smul_eq_mul]
  ring

end RegSys.TensorMap

namespace StickIdx

namespace Tidal

variable {α β : Type} [Fintype α] [Fintype β]
variable {I : StickIdx ι κ} {m : Mass ι} {ε : ℝ} {U U' : V d →L[ℝ] V d}
variable {S : RegSys α d (Triple.Pt d)} {S' : RegSys β d (Triple.Pt d)}
variable {pos pos' : Triple.Q d →L[ℝ] Config (Fin 3) d}
variable {T : RegSys α d (TidePt κ d)} {T' : RegSys β d (TidePt κ d)}
variable (h : I.Tidal m ε U S pos T) (g : I.Tidal m ε U' S' pos' T')
variable {ρ : α → β} {a b : ℝ} {A : Triple.Pt d →L[ℝ] Triple.Pt d} {B : Y κ d →L[ℝ] Y κ d}

omit [Fintype α] in
private lemma clearFor (h : I.Tidal m ε U S pos T) {η : Type} (r : η → α) (x : TidePt κ d) :
    T.ClearFor r x ↔ S.ClearFor r x.1.1 ∧ I.Clear U (pos x.1.1.1) x.1.2 := by
  simp only [RegSys.ClearFor, h.dom, h.q]
  exact and_right_comm

include h g

private lemma lift (f : S.CanonicalMap S' ρ a b A)
    (hy : ∀ x y, Y.omega κ d (B x) (B y) = a * b * Y.omega κ d x y)
    (ho : ∀ y, I.Ho m ε (B y) = b ^ 2 * I.Ho m ε y)
    (hc : ∀ z y, I.Clear U' (pos' (A z).1) (B y) ↔ I.Clear U (pos z.1) y)
    (hr : ∀ z y, I.R m U' (pos' (A z).1) (B y) = b ^ 2 * I.R m U (pos z.1) y) :
    T.CanonicalMap T' ρ a b (prodMap (prodMap A B) (prodMap 1 ((a * b) • 1))) where
  source := h.valid
  target := g.valid
  inj := f.inj
  pos := f.pos
  ne := f.ne
  tensor := by
    rw [h.pois, g.pois]
    have hn := mul_ne_zero f.pos.ne' f.ne
    have hb := RegSys.TensorMap.of_forms Y.isSymp_omega Y.isSymp_omega hn hy
    exact (f.tensor.pair (hb.smul ε)).pair (.scaleMom hn)
  proj i := by
    obtain ⟨L, hL, hp⟩ := f.proj i
    refine ⟨L, hL, fun x => ?_⟩
    rw [h.q, h.p, g.proj]
    exact hp x.1.1
  k i := by rw [g.k, h.k, f.k]
  dom x := by simp only [g.clearFor, coe_prodMap', Prod.map, f.dom, hc, h.dom]
  energy x := by
    simp only [g.H, h.H, coe_prodMap', Prod.map, f.energy, ho, hr, one_apply_eq_self]
    ring

-- When the tide readout is unchanged, no exterior change or scale is needed.
private lemma lift_base (f : S.CanonicalMap S' ρ 1 1 A)
    (hq : ∀ z i, U' (pos' (A z).1 i) = U (pos z.1 i)) :
    T.CanonicalMap T' ρ 1 1 (prodMap (prodMap A 1) 1) := by
  have hm := h.lift g f (B := 1)
  simp only [one_apply_eq_self, one_pow, mul_one, one_mul, one_smul, implies_true, true_implies,
    Clear, R, hq, iff_self] at hm
  exact hm

variable {L R₀ : V d →L[ℝ] V d}
variable (ha : 0 < a) (hS : ∀ v, ‖R₀ v‖ = ‖v‖)
variable (hU : ∀ v, U' (L v) = R₀ (U v))
include ha hS hU

private lemma lift_symm
    (f : S.CanonicalMap S' ρ (a ^ 2) a⁻¹
      ((Triple.scale (a ^ 2) a⁻¹).comp (Triple.mapPt L)))
    (hq : ∀ q, pos' (Triple.mapQ L q) = rotateConfig L (pos q)) :
    T.CanonicalMap T' ρ (a ^ 2) a⁻¹ (tideSymm a L R₀) := by
  have hp := pow_pos ha 2
  have he : a ^ 2 * a⁻¹ = a := by vector [ha]
  unfold tideSymm
  rw [show a • (1 : ℝ →L[ℝ] ℝ) = (a ^ 2 * a⁻¹) • 1 by rw [he]]
  apply h.lift g f
  · intro x y
    rw [comp_apply, comp_apply, Y.omega_scale, Y.omega_act hS]
  · intro y
    have hs := Y.H_scale (I.site m) hp a⁻¹ ε (Y.act R₀ y)
    rw [show a ^ 2 * a⁻¹ ^ 2 * ε = ε by vector [ha], Y.H_act _ hS] at hs
    exact hs
  · simp only [comp_apply, Triple.scale_apply, Triple.mapPt_apply, map_smul, hq,
      I.clear_scale hp.ne', I.clear_act hS hU, implies_true]
  · simp only [comp_apply, Triple.scale_apply, Triple.mapPt_apply, map_smul, hq,
      R_scale, I.R_act m hS hU, abs_of_pos hp, inv_pow, implies_true]

end Tidal

variable (I : StickIdx ι κ) (s r : Triple.Split)
variable {m : Mass ι} (hm : m.Pos)
variable {σ ε t : ℝ} {U : V d →L[ℝ] V d} {x z : TidePt κ d}

/-! ### Symmetry -/

section

variable {a : ℝ} {L S U' : V d →L[ℝ] V d}
variable (ha : 0 < a) (hL : ∀ v, ‖L v‖ = ‖v‖) (hS : ∀ v, ‖S v‖ = ‖v‖)
variable (hU : ∀ v, U' (L v) = S (U v))
include hm ha hL hS hU

private lemma tide_canonical_symm (ε : ℝ) :
    (I.tide s m ε U).CanonicalMap (I.tide s m ε U')
      id (a ^ 2) a⁻¹ (tideSymm a L S) := by
  apply (I.tidal s hm ε U).lift_symm (I.tidal s hm ε U') ha hS hU
  · have hp := I.pos_triple hm
    have hf := (s.canonical_mapPt hp hL).then_comp
      (s.canonical_pt hp (Triple.pos_dilation ha) d)
    rw [Triple.dilation_mass, one_smul, Triple.Scale.pt,
      Triple.dilation_pos, Triple.dilation_vel, mul_one, mul_one] at hf
    exact hf
  · exact fun _ => funext (s.writeQ_mapQ _ _ _)

lemma tide_ordinary_symm :
    tideSymm a L S x ∈ (I.tide s m ε U').ordinary ↔
      x ∈ (I.tide s m ε U).ordinary :=
  (I.tide_canonical_symm s hm ha hL hS hU ε).ordinary

lemma tide_H_symm (ε : ℝ) (x : TidePt κ d) :
    (I.tide s m ε U').H (tideSymm a L S x) =
      (a ^ 2)⁻¹ * (I.tide s m ε U).H x := by
  rw [(I.tide_canonical_symm s hm ha hL hS hU ε).energy, inv_pow]

lemma tide_morphism_symm (ε : ℝ) :
    (I.tide s m ε U).Morphism (I.tide s m ε U')
      id (a ^ 2) a⁻¹ (tideSymm a L S) :=
  (I.tide_canonical_symm s hm ha hL hS hU ε).morphism

lemma tide_passOrd_symm :
    (I.tide s m ε U').PassOrd (tideSymm a L S x) (tideSymm a L S z) (a ^ 3 * t) ↔
      (I.tide s m ε U).PassOrd x z t := by
  rw [show a ^ 3 = a ^ 2 / a⁻¹ by vector]
  exact (I.tide_canonical_symm s hm ha hL hS hU ε).passOrd_iff Function.surjective_id

private lemma remote_canonical_symm (σ ε : ℝ) :
    (I.remote s m σ ε U).CanonicalMap (I.remote s m σ ε U')
      id (a ^ 2) a⁻¹ (tideSymm a L S) := by
  apply (I.tidal_remote s hm σ ε U).lift_symm (I.tidal_remote s hm σ ε U') ha hS hU
  · have hp := I.pos_triple hm
    have hf := (s.remote_canonical_mapPt hp hL σ).then_comp
      (s.remote_canonical_pt hp (Triple.pos_dilation ha) σ d)
    rw [Triple.dilation_mass, one_smul, Triple.Scale.pt,
      Triple.dilation_pos, Triple.dilation_vel, mul_one, mul_one] at hf
    exact hf
  · intro q
    rw [Triple.Split.remotePos_apply, Triple.Split.remotePos_apply]
    have he : ((Triple.mapQ L q).1, σ • (Triple.mapQ L q).2) =
        Triple.mapQ L (q.1, σ • q.2) := by simp only [Triple.mapQ_apply, map_smul]
    rw [he]
    exact funext (s.writeQ_mapQ _ _ _)

lemma remote_ordinary_symm :
    tideSymm a L S x ∈ (I.remote s m σ ε U').ordinary ↔
      x ∈ (I.remote s m σ ε U).ordinary :=
  (I.remote_canonical_symm s hm ha hL hS hU σ ε).ordinary

lemma remote_H_symm (σ ε : ℝ) (x : TidePt κ d) :
    (I.remote s m σ ε U').H (tideSymm a L S x) =
      (a ^ 2)⁻¹ * (I.remote s m σ ε U).H x := by
  rw [(I.remote_canonical_symm s hm ha hL hS hU σ ε).energy, inv_pow]

lemma remote_morphism_symm (σ ε : ℝ) :
    (I.remote s m σ ε U).Morphism (I.remote s m σ ε U')
      id (a ^ 2) a⁻¹ (tideSymm a L S) :=
  (I.remote_canonical_symm s hm ha hL hS hU σ ε).morphism

lemma remote_passOrd_symm :
    (I.remote s m σ ε U').PassOrd (tideSymm a L S x) (tideSymm a L S z) (a ^ 3 * t) ↔
      (I.remote s m σ ε U).PassOrd x z t := by
  rw [show a ^ 3 = a ^ 2 / a⁻¹ by vector]
  exact (I.remote_canonical_symm s hm ha hL hS hU σ ε).passOrd_iff Function.surjective_id

end

/-! ### Change of split -/

include hm

private lemma tide_canonical_change (ε : ℝ) (U : V d →L[ℝ] V d) :
    (I.tide s m ε U).CanonicalMap (I.tide r m ε U) id 1 1 (I.tideChange s r m) := by
  apply (I.tidal s hm ε U).lift_base (I.tidal r hm ε U)
    (s.canonical_change r (I.pos_triple hm) d)
  intro v i
  rw [Triple.Split.change_apply, s.writeQ_changeQ r (I.pos_triple hm)]

lemma tide_morphism_change (ε : ℝ) (U : V d →L[ℝ] V d) :
    (I.tide s m ε U).Morphism (I.tide r m ε U)
      id 1 1 (I.tideChange s r m) :=
  (I.tide_canonical_change s r hm ε U).morphism

lemma tide_passOrd_change :
    (I.tide r m ε U).PassOrd (I.tideChange s r m x) (I.tideChange s r m z) t ↔
      (I.tide s m ε U).PassOrd x z t := by
  simpa only [div_one, one_mul] using
    (I.tide_canonical_change s r hm ε U).passOrd_iff (z := x) (w := z) (t := t)
      Function.surjective_id

/-! ### Unshrinking -/

section

variable (hσ : 0 < σ)
include hσ

-- Position readout under unshrinking.
omit hm [Fintype κ] in
lemma remotePos_unshrink (v : Triple.Pt d) :
    σ • s.writeQ (I.triple m) (Triple.shrink σ⁻¹ v).1 = s.remotePos (I.triple m) σ v.1 := by
  rw [Triple.shrink_apply, ← Triple.Split.remotePos_scaled, smul_inv_smul₀ hσ.ne']

private lemma tide_canonical_unshrink (ε : ℝ) (U : V d →L[ℝ] V d) :
    (I.remote s m σ ε U).CanonicalMap (I.tide s m ε (σ • U))
      (fun _ => s) 1 1 (tideShrink σ⁻¹) := by
  apply (I.tidal_remote s hm σ ε U).lift_base (I.tidal s hm ε (σ • U))
    (s.canonical_unshrink (I.pos_triple hm) hσ d)
  intro v i
  rw [← I.remotePos_unshrink s hσ, smul_apply, Pi.smul_apply, map_smul]

lemma tide_ordinary_unshrink :
    tideShrink σ⁻¹ x ∈ (I.tide s m ε (σ • U)).ordinary ↔
      x ∈ (I.remote s m σ ε U).ordinary :=
  (I.tide_canonical_unshrink s hm hσ ε U).ordinary

lemma tide_H_unshrink (ε : ℝ) (U : V d →L[ℝ] V d) (x : TidePt κ d) :
    (I.tide s m ε (σ • U)).H (tideShrink σ⁻¹ x) = (I.remote s m σ ε U).H x := by
  rw [(I.tide_canonical_unshrink s hm hσ ε U).energy, one_pow, one_mul]

lemma remote_morphism_unshrink (ε : ℝ) (U : V d →L[ℝ] V d) :
    (I.remote s m σ ε U).Morphism (I.tide s m ε (σ • U))
      (fun _ => s) 1 1 (tideShrink σ⁻¹) :=
  (I.tide_canonical_unshrink s hm hσ ε U).morphism

lemma tide_passOrd_unshrink (hp : (I.remote s m σ ε U).PassOrd x z t) :
    (I.tide s m ε (σ • U)).PassOrd (tideShrink σ⁻¹ x) (tideShrink σ⁻¹ z) t := by
  simpa only [div_one, one_mul] using (I.remote_morphism_unshrink s hm hσ ε U).passOrd hp

end

/-! ### Return to the physical system -/

variable [Fintype ι] (hε : 0 < ε)
include hε

omit [Fintype ι] in
lemma ordinary_tide (hx : x ∈ (I.tide s m ε (ε • 1)).ordinary) :
    I.write s m ε x.1 ∈ ordinary := by
  rw [(I.tidal s hm ε _).ordinary, Triple.Split.reg_ordinary] at hx
  exact (I.write_mem_ordinary s hm hε.ne' hx.2.1).mpr hx

local notation "T" => I.tide s m ε (ε • (1 : V d →L[ℝ] V d))
local notation "W" => I.write s m ε (d := d)

/-- Criterion by testing the symplectic pairing against all centered vectors. -/
private lemma eq_write (v : Phase ι d) (a : TidePt κ d) (hv : m.com v = 0)
    (he : ∀ b, m.symp d v (W b) = tideForm κ d ε a (b, 0)) :
    v = W a.1 := by
  have hx := I.write_read_centered s hm hε.ne' hv
  have hs : Symp.IsSymp (stickForm κ d ε) :=
    (Triple.isSymp_form d).prodForm (Y.isSymp_omega.smul (inv_ne_zero hε.ne'))
  rw [← hx]
  apply congrArg
  apply hs.ext_right
  intro b
  rw [← I.symp_write s hm, hx, he, tideForm, Symp.prodForm_apply, map_zero, add_zero]

local notation "ρ" => Triple.Split.pair I.body_injective

open scoped RealInnerProductSpace

private lemma physical_modes :
    (T).ModeMap (m.reg d) ρ 1 1 ((W).comp (fst ℝ _ (ℝ × ℝ))) := by
  have h := I.tidal s hm ε (ε • (1 : V d →L[ℝ] V d))
  refine ⟨h.valid, hm.reg_valid d, Triple.Split.pair_injective _,
    one_pos, one_ne_zero, ?_, ?_⟩
  · intro i
    obtain ⟨L, hL, hp⟩ := Triple.Split.proj_pair I.body_injective d i hm
    have he (x : TidePt κ d) :
        (m.reg d).proj (ρ i) (W x.1) = (L ((T).q i x), L ((T).p i x)) := by
      rw [hp]
      have hr := congrArg Prod.fst (I.read_write_change s i hm hε.ne' x.1)
      let f (v : Triple.Pt d) :=
        (L (Triple.binary d v).1, L (Triple.binary d v).2)
      exact congrArg f hr
    refine ⟨L, hL, RegSys.put_map_of_linear (fun x => ?_) (fun q p => ?_)⟩
    · rw [one_smul, one_smul]; exact he x
    rw [one_smul, one_smul]
    symm
    apply I.eq_write s hm hε
    · exact (ρ i).mode.com_writePair hm _
    intro b
    have hi : ∀ u v, ⟪L u, L v⟫ = ⟪u, v⟫ :=
      LinearIsometry.inner_map_map ⟨L.toLinearMap, hL⟩
    rw [(hm.reg_valid d).apply_inj (hm.reg_compatible d),
      h.valid.apply_inj (I.tide_compatible s hm hε.ne' _)]
    have hb := he (b, 0)
    dsimp only at hb
    rw [hb, Symp.canon_apply, Symp.canon_apply, hi, hi]
    rfl
  · intro i
    rw [h.k, one_pow, mul_one, one_mul]
    exact Triple.Split.k_pair _ _ _ _

variable (hd : x.2.1 = ε)
include hd

lemma H_tide : m.H (I.write s m ε x.1) = (I.tide s m ε (ε • 1)).H x := by
  rw [I.H_write s hm hε, (I.tidal s hm ε _).H, hd, Triple.Split.reg_H]

lemma vec_tide (hx : x ∈ (I.tide s m ε (ε • 1)).ordinary) :
    (m.vf d).vec (I.write s m ε x.1) =
      I.write s m ε ((I.tide s m ε (ε • 1)).vec x).1 := by
  apply I.eq_write s hm hε
  · rw [Mass.com_vec, I.com_write s hm]; rfl
  intro b
  rw [RegSys.vec, (I.tide_compatible s hm hε.ne' _).apply_pois]
  have h₁ := (m.hasFDerivAt_H (I.ordinary_tide s hm hε hx)).comp x.1 (W).hasFDerivAt
  have h₂ := ((I.tidal s hm ε _).valid.analyticAt_H hx).differentiableAt
  have he : m.H ∘ W = fun y => (T).H (y, x.2) :=
    funext fun y => I.H_tide s hm hε (x := (y, x.2)) hd
  rw [he] at h₁
  have h := RegSys.Tensor.d_left h₂
  rw [h₁.fderiv] at h
  exact DFunLike.congr_fun h.symm b

private lemma physical_pass (hp : (T).PassOrd x z t) :
    m.Pass t (W x.1) (W z.1) ∧
      ∀ u ∈ Set.uIcc 0 t, (m.reg d).flowPhys u (W x.1) = W ((T).flowPhys u x).1 := by
  have h := I.tidal s hm ε (ε • (1 : V d →L[ℝ] V d))
  refine hp.map_phys (f := fun _ x => W x.1) (fun _ _ => I.physical_modes s hm hε)
    ((W).continuous.comp continuous_snd.fst).continuousOn ?_ ?_ ?_
  · intro u hu
    refine ⟨Set.mem_univ _, fun p hn => (hm.reg_q_ne_zero _ _).mpr (fun he => ?_)⟩
    have hc := h.clear_flowPhys hp hu
    apply hn
    exact (Triple.Split.mem_range_pair _ _).mpr
      ⟨I.collision_internal s m hε.ne' hc p.ne he,
        I.collision_internal s m hε.ne' hc p.ne.symm he.symm⟩
  · intro u hu ho
    rw [hm.reg_H, I.H_tide s hm hε ((h.delta_flowPhys hp hu).trans hd), I.H_tide s hm hε hd]
    exact (hp.flowPhys_of_mem h.valid hu ho).energy h.valid
  · intro u hu ho
    rw [hm.reg_vec (I.ordinary_tide s hm hε ho),
      I.vec_tide s hm hε ((h.delta_flowPhys hp hu).trans hd) ho]
    have ha := Tidal.dfst (hp.deriv_phys h.valid hu ho)
    have hb := (W).hasFDerivAt.comp_hasDerivWithinAt u ha
    exact hb

lemma pass_tide (hp : (I.tide s m ε (ε • 1)).PassOrd x z t) :
    m.Pass t (I.write s m ε x.1) (I.write s m ε z.1) :=
  (I.physical_pass s hm hε hd hp).1

lemma flowPhys_tide (hp : (I.tide s m ε (ε • 1)).PassOrd x z t)
    {u : ℝ} (hu : u ∈ Set.uIcc 0 t) :
    (m.reg d).flowPhys u (I.write s m ε x.1) =
      I.write s m ε ((I.tide s m ε (ε • 1)).flowPhys u x).1 :=
  (I.physical_pass s hm hε hd hp).2 u hu

end StickIdx
end OAI.MathematicalPhysics.NewtonianGravity
