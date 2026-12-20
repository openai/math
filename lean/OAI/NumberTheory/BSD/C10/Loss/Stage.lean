module
public import OAI.NumberTheory.BSD.C10.Loss.Weigh
public import OAI.NumberTheory.BSD.C10.Query.API
public import OAI.NumberTheory.BSD.C10.DSL.Covariance
public import OAI.NumberTheory.BSD.C10.Stage.Power
public import OAI.NumberTheory.BSD.C10.Outer.Grow
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

public section
noncomputable section
open scoped Quaternion Matrix Matrix.Norms.Frobenius

namespace OAI.NumberTheory.BSD.C10
variable {e : Engine} {E : e.P.External}

namespace PConfig
variable [e.Good] [e.N.Master] [e.Queryable] [QueryAPI]
variable (p : PConfig) {X : QHerm p.A} (hX : p.OK X) (b : QCol p.A)
include hX

theorem F_scale {a : ℝ} (ha : 0 < a) (V : Formula e p.cfg E) (t u : ℝ) :
    p.F X (a • b) V (a^2*t) (a^2*u) = a^2 * p.F X b V t u :=
  capCost_scale_strike (sq_nonneg a) (fun t P => p.W_scale hX ha b t P) V t u

theorem F_scale_sqrt {a : ℝ} (ha : 0 < a) (V : Formula e p.cfg E) (t u : ℝ) :
    p.F X (Real.sqrt a • b) V (a*t) (a*u) = a * p.F X b V t u := by
  simpa only [Real.sq_sqrt ha.le] using p.F_scale hX b (Real.sqrt_pos.2 ha) V t u

end PConfig

namespace XStage
variable {I : Idx} {Ω : Sample} (s : XStage I Ω)

theorem shift_W (Z : QHerm I) (hZ : s.Legal Z) (Y : QHerm I)
    (x : QCol I) (t : ℝ) (P : Penalty (Formula e s.cfg E)) :
    (s.shift Z hZ).W Y x t P = s.W (Z + Y) x t P := by
  simp only [W, shift_p, shift_varX, shift_B]

private theorem affine_mean {T S : Type} [NormedAddCommGroup T] [NormedAddCommGroup S]
    [NormedSpace ℝ T] [NormedSpace ℝ S] [FiniteDimensional ℝ T]
    {D : Set T} (hD : IsOpen D) (L : T →ₗ[ℝ] S)
    {f : Ω → S} (hf : Continuous f)
    {g : S → ℝ} {R : Set S} (hg : LocallyLipschitzOn R g)
    (hr : ∀ z ∈ D, ∀ ω, f ω + L z ∈ R) :
    LocallyLipschitzOn D (fun z => Ω.mean (fun ω => g (f ω + L z))) := by
  exact Ω.locallyLipschitzOn_mean hD
    ((hf.comp continuous_snd).add
      (L.toContinuousLinearMap.continuous.comp continuous_fst)).continuousOn
    (fun x => ((LipschitzWith.const (f x)).add L.toContinuousLinearMap.lipschitzWith).lipschitzOnWith) hr hg

variable [e.Good] [e.N.Master] [e.Queryable] [QueryAPI]

theorem W_locallyLipschitzOn (P : Penalty (Formula e s.cfg E)) :
    LocallyLipschitzOn {p : QHerm I × QCol I × ℝ | s.Legal p.1}
      (fun p => s.W p.1 p.2.1 p.2.2 P) := by
  let L : QHerm I × QCol I × ℝ →ₗ[ℝ] QHerm s.A × QCol s.A × ℝ := {
    toFun z := (z.1.cong s.B, s.B*z.2.1, z.2.2)
    map_add' _ _ := Prod.ext (QHerm.cong_add ..) (Prod.ext (Matrix.mul_add ..) rfl)
    map_smul' _ _ := Prod.ext (QHerm.cong_smul ..) (Prod.ext (Matrix.mul_smul ..) rfl)
  }
  rw [show (fun z : QHerm I × QCol I × ℝ => s.W z.1 z.2.1 z.2.2 P) =
      (fun z => Ω.mean fun ω =>
        (fun x => s.p.W x.1 x.2.1 x.2.2 P) ((s.X ω,0)+L z)) by simp [W,varX,L]]
  exact affine_mean (s.isOpen_legal.preimage continuous_fst) L
    (s.cont.prodMk continuous_const) (s.p.W_locallyLipschitz P)
    (fun _ h ω => h ω)

theorem W_continuousOn (P : Penalty (Formula e s.cfg E)) :
    ContinuousOn (fun p : QHerm I × QCol I × ℝ => s.W p.1 p.2.1 p.2.2 P)
      {p | s.Legal p.1} :=
  (s.W_locallyLipschitzOn P).continuousOn

variable {Z : QHerm I} (hZ : s.Legal Z) (x : QCol I)
include hZ

theorem W_scale {r : ℝ} (hr : 0 < r) (t : ℝ) (P : Penalty (Formula e s.cfg E)) :
    s.W Z (r • x) (r^2*t) (P.scale (r^2)) = r^2 * s.W Z x t P := by
  rw [W,W,Matrix.mul_smul,← Sample.mean_const_mul]
  exact Ω.mean_congr fun y => s.p.W_scale (hZ y) hr _ t P

theorem W_continuous_sample (t : ℝ) (P : Penalty (Formula e s.cfg E)) :
    Continuous (fun y => s.p.W (s.varX Z y) (s.B*x) t P) :=
  (s.p.W_locallyLipschitz P).continuousOn.comp_continuous
    ((s.continuous_varX_right Z).prodMk (continuous_const (y := (s.B*x,t)))) hZ

theorem W_antitone {Z' : QHerm I} (h : Z ≤ Z') (t : ℝ) (P : Penalty (Formula e s.cfg E)) :
    s.W Z' x t P ≤ s.W Z x t P :=
  Ω.mean_mono (s.W_continuous_sample (hZ.mono h) ..) (s.W_continuous_sample hZ ..)
    fun y => s.p.W_antitone (hZ y) (s.varX_mono h y) ..

theorem F_scale {a : ℝ} (ha : 0 < a) (V : Formula e s.cfg E) (t u : ℝ) :
    s.F Z (a • x) V (a^2*t) (a^2*u) = a^2 * s.F Z x V t u :=
  capCost_scale_strike (sq_nonneg a) (s.W_scale hZ x ha) V t u

variable [CovarianceLaws]

omit [e.Queryable] [QueryAPI] in
private theorem rc (V : Formula e s.cfg E) :
    Continuous (fun y => s.p.rank (s.varX Z y) V) :=
  (s.p.rank_locallyLipschitzOn V).continuousOn.comp_continuous
    (s.continuous_varX_right Z) hZ

theorem F_continuous_sample (V : Formula e s.cfg E) (t u : ℝ) :
    Continuous (fun y => s.p.F (s.varX Z y) (s.B*x) V t u) :=
  (continuous_const.mul (s.rc hZ V)).sub (s.W_continuous_sample hZ x t _)

theorem W_ok : PressureOK (s.rho (E := E) (e := e) Z) (s.W Z x) :=
  Ω.pressureOK_mean (s.rc hZ) (s.W_continuous_sample hZ x)
    (fun y => s.p.W_ok (hZ y) _)

theorem W_sub_le {Z' : QHerm I} (h : Z ≤ Z') (t : ℝ) (P : Penalty (Formula e s.cfg E)) :
    s.W Z x t P - s.W Z' x t P ≤ P.sum (fun V => s.rho Z V - s.rho Z' V) := by
  simp only [W,rho, ← Sample.mean_sub]
  rw [← Sample.mean_penalty_sum]
  exact Ω.mean_mono
    ((s.W_continuous_sample hZ ..).sub (s.W_continuous_sample (hZ.mono h) ..))
    (P.continuous_summed fun V => (s.rc hZ V).sub (s.rc (hZ.mono h) V))
    fun y => s.p.W_sub_le (hZ y) (s.varX_mono h y) ..

end XStage

namespace XStage.Emb
variable [e.Good] [e.N.Master] [e.Queryable] [QueryAPI]
variable {I : Idx} {Ω : Sample} {s r : XStage I Ω} (f : s.Emb r)
variable {Z : QHerm I} (hZ : r.Legal Z) (x : QCol I) (t : ℝ)
  (P : Penalty (Formula e s.cfg E))
include hZ

theorem W_tr_pt (ω : Ω) :
    r.p.W (r.varX Z ω) (r.B*x) t (P.push (Formula.tr f.hom)) =
      s.p.W (s.varX Z ω) (s.B*x) t P := by
  rw [s.p.W_embed f.emb (hZ ω), f.varX, ← f.B]
  rfl

theorem W_tr :
    r.W Z x t (P.push (Formula.tr f.hom)) = s.W Z x t P :=
  Ω.mean_congr (f.W_tr_pt hZ x t P)

end XStage.Emb
end OAI.NumberTheory.BSD.C10

namespace OAI.NumberTheory.BSD.C10
open ShaFiniteness Stage
open scoped ShaFiniteness.Stage.Transport.External
variable {e : Engine} {E G : e.P.External}
variable [e.Good] [e.N.Master] [e.Queryable] [QueryAPI]

namespace XStage.Aligned
variable {I J : Idx} {Ω Λ : Sample} {s : XStage I Ω} {r : XStage J Λ}
variable {f : s.p.Emb r.p} {π : Λ → Ω}
variable {Z : QHerm J} (hZ : r.Legal Z)
variable (x : QCol J) (t : ℝ) (P : Penalty (Formula e s.cfg E))
include hZ

theorem W_tr_pt {M} (h : s.Aligned r f M π) (ω : Λ) :
    r.p.W (r.varX Z ω) (r.B*x) t (P.push (Formula.tr f.hom)) =
      s.p.W (s.varX (Z.cong M) (π ω)) (s.B*(M*x)) t P := by
  rw [s.p.W_embed f (hZ ω), h.varX, ← Matrix.mul_assoc, ← h.B]
  rfl

theorem W_tr {M} (h : s.Aligned r f M π) :
    r.W Z x t (P.push (Formula.tr f.hom)) = s.W (Z.cong M) (M*x) t P :=
  (Λ.mean_congr (h.W_tr_pt hZ x t P)).trans
    (Λ.mean_pull Ω h.law (Ω.integrable_cont (s.W_continuous_sample (h.legal hZ) (M*x) t P)))

theorem W_tr_sub {a : I → J} (h : s.Aligned r f (qpush a)ᴴ π) :
    r.W Z x t (P.push (Formula.tr f.hom)) = s.W (Z.submatrix a) (x.submatrix a id) t P := by
  rw [h.W_tr hZ, cong_qpushH, qpushH_mul]

end XStage.Aligned

namespace PConfig
variable (p : PConfig) {X : QHerm p.A} (hX : p.OK X) (b : QCol p.A)
include hX

private theorem change_vol (t : ℝ) (P : Penalty (Formula e p.cfg E)) {r s : ℝ}
    (hv : E.lim.vol * r = E.lim.vol * s) :
    p.W X b t P * r = p.W X b t P * s := by
  by_cases h : E.lim.vol = 0
  · have hw := p.W_ok (e := e) (E := E) hX b
    have htop : p.rank X (⊤ : Formula e p.cfg E) = 0 :=
      le_antisymm ((p.rank_le ..).trans_eq h) (p.rank_nonneg ..)
    have : p.W X b t P = 0 :=
      le_antisymm ((hw.le t P).trans_eq (by rw [htop,mul_zero])) (hw.nonneg ..)
    simp only [this,zero_mul]
  · rw [mul_left_cancel₀ h hv]

theorem W_grow (a : E.Slot G) {r : ℝ} (hv : G.lim.vol = E.lim.vol * r)
    (t : ℝ) (P : Penalty (Formula e p.cfg E)) :
    p.W X b t (P.push (Formula.grow a)) = p.W X b t P * r := by
  change p.W X b t (P.push (fun V => (V.cyl a.aux).map a.fac.hom)) = _
  rw [← Penalty.push_push, p.W_iso hX, p.W_cyl hX]
  apply p.change_vol hX
  exact (TensorVol.vol_tens ..).symm.trans (a.fac.lim.vol_eq.trans hv)

theorem W_growLim (a : Slot E.lim G.lim) {r : ℝ} (hv : G.lim.vol = E.lim.vol * r)
    (t : ℝ) (P : Penalty (Formula e p.cfg E)) :
    p.W (E := G) X b t (P.push (Formula.growLim a)) = p.W X b t P * r := by
  change p.W (E := G) X b t (P.push
    (fun V => (V.cyl (.ofLim e.ultra a.aux)).mapLim a.fac.hom)) = _
  rw [← Penalty.push_push, p.W_limIso hX, p.W_cyl hX]
  apply p.change_vol hX
  exact (TensorVol.vol_tens ..).symm.trans (a.fac.vol_eq.trans hv)

end PConfig

namespace XStage
variable {I : Idx} {Ω : Sample} (s : XStage I Ω)
variable {Z : QHerm I} (hZ : s.Legal Z) (x : QCol I)
include hZ

theorem W_grow (a : E.Slot G) {r : ℝ} (hv : G.lim.vol = E.lim.vol * r)
    (t : ℝ) (P : Penalty (Formula e s.cfg E)) :
    s.W Z x t (P.push (Formula.grow a)) = s.W Z x t P * r := by
  rw [W,W,← Sample.mean_mul_const]
  exact Ω.mean_congr fun y => s.p.W_grow (hZ y) _ a hv t P

theorem W_growLim (a : Slot E.lim G.lim) {r : ℝ} (hv : G.lim.vol = E.lim.vol * r)
    (t : ℝ) (P : Penalty (Formula e s.cfg E)) :
    s.W (E := G) Z x t (P.push (Formula.growLim a)) = s.W Z x t P * r := by
  rw [W,W,← Sample.mean_mul_const]
  exact Ω.mean_congr fun y => s.p.W_growLim (hZ y) _ a hv t P

theorem W_cyl (G : e.P.External) (t : ℝ) (P : Penalty (Formula e s.cfg E)) :
    s.W Z x t (P.push (Formula.cyl G)) = s.W Z x t P * G.lim.vol := by
  rw [W,W,← Sample.mean_mul_const]
  exact Ω.mean_congr fun y => s.p.W_cyl (hZ y) _ t G P

theorem W_iso (i : E ≅ₓ G) (t : ℝ) (P : Penalty (Formula e s.cfg E)) :
    s.W Z x t (P.push (Formula.map i.hom)) = s.W Z x t P :=
  Ω.mean_congr fun y => s.p.W_iso (hZ y) _ t i P

theorem W_isoLim (i : E.lim ≅ₒ G.lim) (t : ℝ) (P : Penalty (Formula e s.cfg E)) :
    s.W (E := G) Z x t (P.push (Formula.mapLim i.hom)) = s.W Z x t P :=
  Ω.mean_congr fun y => s.p.W_limIso (hZ y) _ t i P

end XStage
end OAI.NumberTheory.BSD.C10
