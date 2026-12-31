module

public import OAI.MathematicalPhysics.NewtonianGravity.StickDefs
public import OAI.MathematicalPhysics.NewtonianGravity.SitesBasic
public import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegNCDefs
public import OAI.MathematicalPhysics.NewtonianGravity.FastCoord
import OAI.MathematicalPhysics.NewtonianGravity.StickIdx.Stick
import OAI.MathematicalPhysics.NewtonianGravity.Triple.RemoteSystem
import OAI.MathematicalPhysics.NewtonianGravity.RegNC
import OAI.MathematicalPhysics.NewtonianGravity.Y.NC
import OAI.MathematicalPhysics.NewtonianGravity.NC.Symplectic
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open ContinuousLinearMap NC

open scoped FastNormed FastBox FastBoxCLM FastCoord

/-! ### Product Poisson tensor -/

abbrev RegSys.Tensor (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] :=
  (Z →L[ℝ] ℝ) →L[ℝ] Z

namespace RegSys.Tensor

variable {Z W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable [NormedAddCommGroup W] [NormedSpace ℝ W]

def pair (P : Tensor Z) (Q : Tensor W) : Tensor (Z × W) :=
  ContinuousLinearMap.prod
    (P.comp ((compL ℝ Z (Z × W) ℝ).flip (inl ℝ _ _)))
    (Q.comp ((compL ℝ W (Z × W) ℝ).flip (inr ℝ _ _)))

variable {P : Tensor Z} {Q : Tensor W}

lemma pair_apply (P : Tensor Z) (Q : Tensor W) (l) :
    pair P Q l = (P (l.comp (inl ℝ _ _)), Q (l.comp (inr ℝ _ _))) :=
  rfl

lemma pair_left (P : Tensor Z) (Q : Tensor W) (l : Z →L[ℝ] ℝ) :
    pair P Q (l.comp (fst ℝ _ _)) = (P l, 0) := by
  rw [pair_apply]
  have e : (l.comp (fst ℝ Z W)).comp (inr ℝ _ _) = 0 := by
    exact ContinuousLinearMap.ext fun _ => map_zero l
  rw [e, map_zero]
  rfl

lemma skew_pair (hp : ∀ a b : Z →L[ℝ] ℝ, a (P b) = -b (P a))
    (hq : ∀ a b : W →L[ℝ] ℝ, a (Q b) = -b (Q a))
    (a b : Z × W →L[ℝ] ℝ) :
    a (pair P Q b) = -b (pair P Q a) := by
  have h (l : Z × W →L[ℝ] ℝ) (z w) :
      l (z, w) = l.comp (inl ℝ _ _) z + l.comp (inr ℝ _ _) w := by
    rw [comp_apply, comp_apply, ← map_add]
    simp
  rw [pair_apply, pair_apply, h, h b, hp, hq, neg_add]

lemma pair_inverse [FiniteDimensional ℝ Z] [FiniteDimensional ℝ W]
    {Ω : Symp.Bil Z} {Θ : Symp.Bil W}
    (h : Symp.IsSymp Ω) (h' : Symp.IsSymp Θ) :
    (Symp.prodForm Ω Θ).inverse = pair Ω.inverse Θ.inverse :=
  ContinuousLinearMap.ext (Symp.inverse_prodForm h h')

lemma nc_pair [Coord Z] [Coord W] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [Coord A]
    {x : A} {p : A → Tensor Z} {q : A → Tensor W} (hp : NCAt p x) (hq : NCAt q x) :
    NCAt (fun y => pair (p y) (q y)) x := by
  unfold pair
  nc

-- Restricting a differentiable function to a slice reads the corresponding
-- component of its differential.
lemma d_left {F : Z × W → ℝ} {x : Z × W} (h : DifferentiableAt ℝ F x) :
    (fderiv ℝ F x).comp (inl ℝ _ _) = fderiv ℝ (fun z => F (z, x.2)) x.1 :=
  (h.hasFDerivAt.comp x.1 ((hasFDerivAt_id _).prodMk (hasFDerivAt_const x.2 x.1))).fderiv.symm

lemma d_right {F : Z × W → ℝ} {x : Z × W} (h : DifferentiableAt ℝ F x) :
    (fderiv ℝ F x).comp (inr ℝ _ _) = fderiv ℝ (fun w => F (x.1, w)) x.2 :=
  (h.hasFDerivAt.comp x.2 ((hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id _))).fderiv.symm

end RegSys.Tensor

/-! ### The common recipe -/

namespace StickIdx

open RegSys.Tensor (pair pair_apply)

variable {ι κ α : Type} {d : ℕ} [Fintype κ]

section

variable {I : StickIdx ι κ} {m : Mass ι} {ε : ℝ} {U : V d →L[ℝ] V d}
variable {S : RegSys α d (Triple.Pt d)} {pos : Triple.Q d →L[ℝ] Config (Fin 3) d}
variable {T : RegSys α d (TidePt κ d)}

variable (I m ε U S pos T) in
/-- Common setting: a triple system `S` and triple configuration readout `pos`,
coupled system `T`. Use `tidal` or `tidal_remote`. -/
structure Tidal : Prop where
  mass : m.Pos
  base : S.Valid
  horizontal : ∀ i v, (S.inj i (0, v)).1 = 0
  centered : ∀ q, (I.triple m).cm (pos q) = 0
  eq : T = I.tideCore m ε U S pos

namespace Tidal

variable (h : I.Tidal m ε U S pos T)
include h

lemma proj (i) :
    T.proj i = ((S.proj i).comp (fst ℝ _ _)).comp (fst ℝ _ _) := by
  rw [h.eq]; rfl

lemma q (i) (x) : T.q i x = S.q i x.1.1 := by rw [h.eq]; rfl

lemma p (i) (x) : T.p i x = S.p i x.1.1 := by rw [h.eq]; rfl

lemma inj (i) :
    T.inj i = (inl ℝ _ _).comp ((inl ℝ _ _).comp (S.inj i)) := by
  rw [h.eq]; rfl

lemma inj_apply (i) (v) : T.inj i v = ((S.inj i v, 0), 0) := by rw [h.inj]; rfl

lemma k : T.k = S.k := by rw [h.eq]; rfl

lemma pois :
    T.pois = pair (pair S.pois (ε • (Y.omega κ d).inverse)) (Symp.canon ℝ).inverse := by
  rw [h.eq]
  rfl

lemma h0 (x) :
    T.h0 x = S.h0 x.1.1 + I.Ho m ε x.1.2 + x.2.1 * I.R m U (pos x.1.1.1) x.1.2 := by
  rw [h.eq]
  rfl

lemma dom {x : TidePt κ d} :
    x ∈ T.dom ↔ x.1.1 ∈ S.dom ∧ I.Clear U (pos x.1.1.1) x.1.2 := by
  rw [h.eq]
  exact ⟨fun hd => ⟨hd.1.1, hd.2⟩, fun hd => ⟨⟨hd.1, hd.2.1⟩, hd.2⟩⟩

lemma ordinary {x : TidePt κ d} :
    x ∈ T.ordinary ↔ x.1.1 ∈ S.ordinary ∧ I.Clear U (pos x.1.1.1) x.1.2 := by
  simp only [RegSys.ordinary, Set.mem_ofPred_eq, h.dom, h.q]
  exact and_right_comm

lemma valid : T.Valid where
  skew := by
    rw [h.pois]
    apply RegSys.Tensor.skew_pair _ (Symp.isSymp_canon ℝ).inverse_skew
    refine RegSys.Tensor.skew_pair h.base.skew (fun a b => ?_)
    rw [smul_apply, smul_apply, map_smul, map_smul, Y.isSymp_omega.inverse_skew, smul_neg]
  proj_inj i v := by rw [h.inj_apply, h.proj]; exact h.base.proj_inj i v
  canonical i v := by
    rw [h.inj_apply, h.proj, h.pois, ← comp_assoc, RegSys.Tensor.pair_left,
      ← comp_assoc, RegSys.Tensor.pair_left, h.base.canonical]
  q_inj i j v := by rw [h.q, h.inj_apply]; exact h.base.q_inj i j v
  k_pos := by rw [h.k]; exact h.base.k_pos
  isOpen := by
    rw [show T.dom = {x | _} from Set.ext fun _ => h.dom]
    exact (h.base.isOpen.preimage (continuous_fst.fst)).inter
      (I.isOpen_clear.preimage (continuous_const.prodMk
        ((pos.continuous.comp continuous_fst.fst.fst).prodMk continuous_fst.snd)))
  dom_add i x v := by
    simp only [h.dom, h.inj_apply, Prod.fst_add, Prod.snd_add, h.horizontal, add_zero]
    exact fun hd => ⟨h.base.dom_add i _ v hd.1, hd.2⟩
  analytic x hx := by
    let := Fintype.ofEquiv _ I.lab
    obtain ⟨hz, hc⟩ := h.dom.mp hx
    rw [funext h.h0]
    cd [h.base.analytic _ hz, (I.ncAt_Ho h.mass ε hc.1).analyticAt, (I.ncAt_R m hc).analyticAt]
  kinetic i x v hx := by
    simp only [h.h0, h.p, h.inj_apply, Prod.fst_add, Prod.snd_add, h.horizontal, add_zero,
      h.base.kinetic i x.1.1 v (h.dom.mp hx).1]
    ring

lemma compatible {Ω} (hΩ : S.Compatible Ω) (hε : ε ≠ 0) :
    T.Compatible
      (Symp.prodForm (Symp.prodForm Ω (ε⁻¹ • Y.omega κ d)) (Symp.canon ℝ)) := by
  have ha := hΩ.symp
  have hb := Y.isSymp_omega (κ := κ) (d := d)
  have hb' := hb.smul (inv_ne_zero hε)
  have hc := Symp.isSymp_canon ℝ
  refine ⟨(ha.prodForm hb').prodForm hc, ?_⟩
  rw [RegSys.Tensor.pair_inverse (ha.prodForm hb') hc, RegSys.Tensor.pair_inverse ha hb',
    hb.inverse_smul (inv_ne_zero hε), inv_inv, h.pois, hΩ.pois_eq]

/-! ### Equations of motion -/

variable [Fintype α] {x : TidePt κ d}

lemma H (x : TidePt κ d) :
    T.H x = S.H x.1.1 + I.Ho m ε x.1.2 + x.2.1 * I.R m U (pos x.1.1.1) x.1.2 := by
  simp only [RegSys.H, h.h0, h.q, h.k]
  ring

lemma vec_fst_slices (hx : x ∈ T.ordinary) :
    (T.vec x).1 = (
      S.pois (fderiv ℝ (fun z => T.H ((z, x.1.2), x.2)) x.1.1),
      ε • (Y.omega κ d).inverse (fderiv ℝ (fun y => T.H ((x.1.1, y), x.2)) x.1.2)) := by
  have hd := (h.valid.analyticAt_H hx).differentiableAt
  have hd' : DifferentiableAt ℝ (fun p => T.H (p, x.2)) x.1 := by cd [hd]
  simp only [RegSys.vec, h.pois, pair_apply, RegSys.Tensor.d_left hd, smul_apply]
  rw [RegSys.Tensor.d_left hd', RegSys.Tensor.d_right hd']

lemma vec_snd (hx : x ∈ T.ordinary) :
    (T.vec x).2 = (0, -I.R m U (pos x.1.1.1) x.1.2) := by
  have hd := (h.valid.analyticAt_H hx).differentiableAt
  simp only [RegSys.vec, h.pois, pair_apply, RegSys.Tensor.d_right hd]
  rw [Symp.inverse_canon_real, funext h.H]
  fd
  simp

lemma vec_fst (hx : x ∈ T.ordinary) (hd : x.2.1 = 0 ∨ U = 0) :
    (T.vec x).1 = (S.vec x.1.1, ε • (Y.vf (I.site m) ε).vec x.1.2) := by
  have he (u) : T.H (u, x.2) = S.H u.1 + I.Ho m ε u.2 := by
    rcases hd with hd | hd
    · simp [h.H, hd]
    · subst U
      simp [h.H, R_zero]
  simp only [h.vec_fst_slices hx, he, fderiv_add_const, fderiv_const_add]
  rfl

end Tidal

variable (I) (s : Triple.Split)

lemma tidal (hm : m.Pos) (ε : ℝ) (U : V d →L[ℝ] V d) :
    I.Tidal m ε U (s.reg (I.triple m) d) (s.writeQ (I.triple m)) (I.tide s m ε U) := by
  have hp := I.pos_triple hm
  refine ⟨hm, s.valid hp _, ?_, s.cm_writeQ hp, rfl⟩
  intro i v
  simp only [Triple.Split.reg_inj, comp_apply, Triple.binaryInj_apply, Triple.Split.change_apply,
    Prod.mk_zero_zero, map_zero]

lemma tidal_remote (hm : m.Pos) (σ ε : ℝ) (U : V d →L[ℝ] V d) :
    I.Tidal m ε U (s.remote (I.triple m) σ d) (s.remotePos (I.triple m) σ)
      (I.remote s m σ ε U) := by
  have hp := I.pos_triple hm
  exact ⟨hm, s.remote_valid hp σ _, fun _ _ => rfl, s.cm_remotePos hp σ, rfl⟩

lemma tide_compatible (hm : m.Pos) (hε : ε ≠ 0) (U : V d →L[ℝ] V d) :
    (I.tide s m ε U).Compatible (tideForm κ d ε) :=
  (I.tidal s hm ε U).compatible (s.compatible _ _) hε

lemma remote_compatible (hm : m.Pos) {σ : ℝ} (hσ : σ ≠ 0) (hε : ε ≠ 0) (U : V d →L[ℝ] V d) :
    (I.remote s m σ ε U).Compatible (remoteTideForm κ d σ ε) :=
  (I.tidal_remote s hm σ ε U).compatible (s.remote_compatible _ _ hσ _) hε

end

/-! ### Family regularity -/

variable (I : StickIdx ι κ) (s : Triple.Split)

abbrev TideParams (ι : Type) (d : ℕ) := Mass ι × ℝ × (V d →L[ℝ] V d)

abbrev RemoteParams (ι : Type) (d : ℕ) := Mass ι × ℝ × ℝ × (V d →L[ℝ] V d)

abbrev tideFamily (d : ℕ) (p : TideParams ι d) :=
  I.tide s p.1 p.2.1 p.2.2

abbrev remoteFamily (d : ℕ) (p : RemoteParams ι d) :=
  I.remote s p.1 p.2.1 p.2.2.1 p.2.2.2

variable [Fintype ι]

section

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [Coord A]
variable {m : A → Mass ι} {ε : A → ℝ} {U : A → V d →L[ℝ] V d}
variable {S : A → RegSys α d (Triple.Pt d)} {pos : A → Triple.Q d →L[ℝ] Config (Fin 3) d}
variable {T : A → RegSys α d (TidePt κ d)} {D : Set A}

variable (m ε U S pos T D) in
/-- A family of tidal systems with base, readout and parameters varying in NC. -/
structure TidalFamily : Prop where
  tidal : ∀ {p}, p ∈ D → I.Tidal (m p) (ε p) (U p) (S p) (pos p) (T p)
  base : RegSys.NCFamilyOn S D
  mass : ∀ {p}, p ∈ D → NCAt m p
  eps : ∀ {p}, p ∈ D → NCAt ε p
  matrix : ∀ {p}, p ∈ D → NCAt U p
  positions : ∀ {p}, p ∈ D → NCAt pos p

variable {I} (h : I.TidalFamily m ε U S pos T D)
include h

lemma TidalFamily.nc : RegSys.NCFamilyOn T D where
  isOpen := h.base.isOpen
  valid _ hp := (h.tidal hp).valid
  proj p hp i := by
    refine NCAt.congr ?_ ((h.base.isOpen.eventually_mem hp).mono fun _ hb =>
      ((h.tidal hb).proj i).symm)
    nc [h.base.proj p hp i]
  inj p hp i := by
    refine NCAt.congr ?_ ((h.base.isOpen.eventually_mem hp).mono fun _ hb =>
      ((h.tidal hb).inj i).symm)
    nc [h.base.inj p hp i]
  k p hp i := (h.base.k p hp i).congr ((h.base.isOpen.eventually_mem hp).mono fun _ hb =>
    congrFun (h.tidal hb).k.symm i)
  pois p hp := by
    refine NCAt.congr ?_ ((h.base.isOpen.eventually_mem hp).mono fun _ hb => (h.tidal hb).pois.symm)
    have ho : NCConst (Y.omega κ d) := NCAt.of_const (x := (0 : ℝ))
      (NCAt.clm fun _ hx => NCAt.clm fun _ hy => Y.nc_omega (.const hx) (.const hy))
    exact RegSys.Tensor.nc_pair
      (RegSys.Tensor.nc_pair (h.base.pois p hp) ((h.eps hp).smul (.const ho.inverse)))
      (.const (NCConst.canon ℝ).inverse)
  dom := by
    apply isOpen_iff_mem_nhds.mpr
    rintro ⟨p, x⟩ ⟨hp, hx⟩
    obtain ⟨hz, hc⟩ := (h.tidal hp).dom.mp hx
    have ct : ContinuousAt (fun w : A × TidePt κ d =>
        (U w.1, pos w.1 w.2.1.1.1, w.2.1.2)) (p, x) := by
      apply AnalyticAt.continuousAt (𝕜 := ℝ)
      cd [(h.matrix hp).analyticAt, (h.positions hp).analyticAt]
    have cs : ContinuousAt (fun w : A × TidePt κ d => (w.1, w.2.1.1)) (p, x) := by fun_prop
    filter_upwards [ct.eventually (I.isOpen_clear.eventually_mem hc),
      cs.eventually (h.base.dom.eventually_mem ⟨hp, hz⟩)] with w hw hw'
    exact ⟨hw'.1, (h.tidal hw'.1).dom.mpr ⟨hw'.2, hw⟩⟩
  h0 p hp x hx := by
    obtain ⟨hz, hc⟩ := (h.tidal hp).dom.mp hx
    refine NCAt.congr ?_ ((continuousAt_fst.eventually (h.base.isOpen.eventually_mem hp)).mono
      fun _ hb => ((h.tidal hb).h0 _).symm)
    have a : NCAt Prod.fst (p, x) := .fst .id
    have v : NCAt Prod.snd (p, x) := .snd .id
    have M := (h.mass hp).fun_comp a
    have q := ((h.positions hp).fun_comp a).clm_apply v.fst.fst.fst
    refine NCAt.add (.add ?_ ?_) (v.snd.fst.mul ?_)
    · exact (h.base.h0 p hp _ hz).comp
        (f := fun z : A × TidePt κ d => (z.1, z.2.1.1)) (a.pair v.fst.fst)
    · exact (I.ncAt_Ho (h.tidal hp).mass _ hc.1).comp
        (f := fun z : A × TidePt κ d => (m z.1, ε z.1, z.2.1.2))
        (M.pair (((h.eps hp).fun_comp a).pair v.fst.snd))
    · exact (I.ncAt_R _ hc).comp
        (f := fun z : A × TidePt κ d => (m z.1, U z.1, (pos z.1) z.2.1.1.1, z.2.1.2))
        (M.pair (((h.matrix hp).fun_comp a).pair (q.pair v.fst.snd)))

end

lemma tidalFamily (d : ℕ) :
    I.TidalFamily (fun p => p.1) (fun p => p.2.1) (fun p => p.2.2)
      (fun p => s.reg (I.triple p.1) d) (fun p => s.writeQ (I.triple p.1))
      (I.tideFamily s d) {p | p.1.Pos} where
  tidal hp := I.tidal s hp ..
  base := (s.ncFamilyOn d).comp (g := fun p : TideParams ι d => I.triple p.1)
    (Mass.isOpen_pos.preimage continuous_fst)
    (fun _ _ => (I.ncAt_triple _).fun_comp (.fst .id))
    (fun _ hp => I.pos_triple hp)
  mass _ := .fst .id
  eps _ := .fst (.snd .id)
  matrix _ := .snd (.snd .id)
  positions {p} hp := by nc [I.ncAt_triple p.1, s.ncAt_writeQ (I.pos_triple hp) d]

lemma remote_tidalFamily (d : ℕ) :
    I.TidalFamily (fun p => p.1) (fun p => p.2.2.1) (fun p => p.2.2.2)
      (fun p => s.remote (I.triple p.1) p.2.1 d) (fun p => s.remotePos (I.triple p.1) p.2.1)
      (I.remoteFamily s d) {p | p.1.Pos} where
  tidal hp := I.tidal_remote s hp ..
  base := (s.remote_ncFamilyOn d).comp (g := fun p : RemoteParams ι d => (I.triple p.1, p.2.1))
    (Mass.isOpen_pos.preimage continuous_fst)
    (fun p _ => by nc [I.ncAt_triple p.1]) (fun _ hp => I.pos_triple hp)
  mass _ := .fst .id
  eps _ := .fst (.snd (.snd .id))
  matrix _ := .snd (.snd (.snd .id))
  positions {p} hp := (s.ncAt_remotePos (I.pos_triple hp) p.2.1 d).comp
    (f := fun p : RemoteParams ι d => (I.triple p.1, p.2.1)) (by nc [I.ncAt_triple p.1])

lemma tide_ncFamilyOn (d : ℕ) :
    RegSys.NCFamilyOn (I.tideFamily s d) {p | p.1.Pos} :=
  (I.tidalFamily s d).nc

lemma remote_ncFamilyOn (d : ℕ) :
    RegSys.NCFamilyOn (I.remoteFamily s d) {p | p.1.Pos} :=
  (I.remote_tidalFamily s d).nc

lemma tide_familyOn (d : ℕ) :
    RegSys.FamilyOn (I.tideFamily s d) {p | p.1.Pos} :=
  (I.tide_ncFamilyOn s d).familyOn

lemma remote_familyOn (d : ℕ) :
    RegSys.FamilyOn (I.remoteFamily s d) {p | p.1.Pos} :=
  (I.remote_ncFamilyOn s d).familyOn

end StickIdx
end OAI.MathematicalPhysics.NewtonianGravity
