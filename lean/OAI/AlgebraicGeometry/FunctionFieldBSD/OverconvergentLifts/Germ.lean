module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.OverconvergentLifts.Kiss
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Qbar

/-!
# Lifting a germ with prescribed discrepancy

Interpolation tube. Given a point based at zero, one can prescribe
the im coefficient of d modulo w, provided this prescription
reduces modulo p to the tangent of the point on the inl side.
Essentially this uses the inf_d axiom of the package.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function DualNumber
open scoped Matrix

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

variable {p : ℕ} {R k : Type} [CommRing R] [CommRing k] {π : R →+* k}
  {A : AGp (Sp k)} {U : A.UVE} {m : Model p π U}
  {X Y V : Probe p π}

namespace Package

variable (c : Package m)

abbrev adv (f : X.Map Y) := c.map f.φ f.s
abbrev src (X : Probe p π) := c.point _ _ X.comm
abbrev dev (X : Probe p π) := c.d X.s X.σ
abbrev trc (X : Probe p π) := c.θ X.s X.δ

lemma adv_adv (f : X.Map Y) (g : Y.Map V) (q : c.Q X.s) :
    c.adv g (c.adv f q) = c.adv (g.comp f) q :=
  (c.mapLaw f).map_map V.good _ _ _

lemma src_adv (f : X.Map Y) (q : c.Q X.s) :
    c.src Y (c.adv f q) = A.mapPt f.ψ f.r (c.src X q) := c.point_map _ _

lemma dev_adv (f : X.Map Y) (q : c.Q X.s) :
    c.dev Y (c.adv f q) = f.φ ∘ c.dev X q :=
  (c.mapLaw f).d_map X.frob Y.frob f.σ _

lemma trc_adv (f : X.Map Y) (q : c.Q X.s) :
    c.trc Y (c.adv f q) = f.φ ∘ c.trc X q :=
  (c.mapLaw f).θ_map _ _ f.δ _

lemma adv_ins (f : X.Map Y) (x : m.Idx → X.T) :
    c.adv f (c.ins X.s x) = c.ins Y.s (f.φ ∘ x) := (c.mapLaw f).map_ins x

end Package

namespace Tube

open Depth AGp
variable [Fact p.Prime] (Z : Tube X) (c : Package m)

abbrev t := Z.q.comp X.s
abbrev b := Z.r.comp X.r

omit [Fact p.Prime] in
lemma comm : Z.res.comp Z.t = Z.b.comp π :=
  RingHom.ext fun i => (Z.r_ρ _).symm.trans (congrArg _ (DFunLike.congr_fun X.comm i))

lemma kissT : Z.kiss.comp Z.probe.s = thickOver Z.t := by
  ext
  · rfl
  · exact map_zero Z.q

lemma kissS : Z.kissRed.comp Z.probe.r = thickOver Z.b := by
  ext
  · rfl
  · exact map_zero Z.r

lemma kissR :
    Z.kissRed.comp Z.probe.ρ = (mapCoeff Z.res).comp Z.kiss := by
  ext <;> exact Z.r_ρ _

def slope : A.atPt Z.probe.r →+ A.TanAt Z.b :=
  (A.tanLogAt Z.b).comp (A.mapPt _ Z.kissS)

lemma im_inl {y : c.Q Z.probe.s} (h : c.adv Z.start y = 0) (i : Fin U.n) :
    Z.res (Z.q (c.dev Z.probe y (.inl i)).im) =
      c.aBasis.coord Z.b (Z.slope (c.src Z.probe y)) i := by
  have ml := c.law.mapLaw Z.probe.good Z.goodDual _ Z.kissT
  have h₁ : c.map _ (red_thickOver Z.t) (c.map _ Z.kissT y) = 0 := by
    calc
      _ = c.map Z.q (show Z.q.comp X.s = Z.t from rfl) (c.adv Z.start y) := by
        unfold Package.adv
        rw [ml.map_map Z.fiber_good,(c.mapLaw Z.start).map_map Z.fiber_good]
        rfl
      _ = 0 := by rw [h,map_zero]
  have h₂ : c.point _ _ (thick_square Z.comm) (c.map _ Z.kissT y) =
      A.mapPt _ Z.kissS (c.src Z.probe y) := by
    simp only [Package.src,QCData.point, AddMonoidHom.comp_apply]
    rw [ml.red_map _ _ Z.probe.comm _ _ (thick_square Z.comm) _ Z.kissS Z.kissR]
    exact AGp.Hom.pt_mapPt ..
  have e := c.inf_d Z.fiber_good Z.reduction Z.comm Z.kissFrob Z.kissσ_eps _ h₁ i
  rw [h₂,ml.d_map Z.probe.frob Z.kissFrob (RingHom.ext Z.kiss_σ)] at e
  exact e

lemma based_exists (x : A.atPt Z.probe.r) (h : A.mapPt _ Z.start.r x = 0) :
    ∃ y : c.Q Z.probe.s, c.adv Z.start y = 0 ∧ c.src Z.probe y = x := by
  obtain ⟨y,hy : c.src Z.probe _ = _⟩ := (c.redLaw Z.probe).point_surjective x
  refine ⟨y - c.adv Z.base (c.adv Z.start y), ?_, ?_⟩
  · rw [map_sub,sub_eq_zero,c.adv_adv]
    exact ((c.locLaw X).map_id _).symm
  · rw [map_sub,c.src_adv,c.src_adv,hy,h,map_zero,sub_zero]

lemma stop_dev {y : c.Q Z.probe.s} (h : c.adv Z.start y = 0) (i : m.Idx) :
    c.dev X (c.adv Z.stop y) i = Z.w * (c.dev Z.probe y i).im := by
  have e := congrFun (c.dev_adv Z.start y) i
  rw [h,map_zero] at e
  rw [c.dev_adv]
  change _ + Z.w * _ = _
  exact add_eq_right.mpr e.symm

lemma stop_trc {y : c.Q Z.probe.s} (h : c.adv Z.start y = 0) (i : m.Idx) :
    Z.w ∣ c.trc X (c.adv Z.stop y) i := by
  have e := congrFun (c.trc_adv Z.start y) i
  rw [h,map_zero] at e
  rw [c.trc_adv]
  exact ⟨_,add_eq_right.mpr e.symm⟩

lemma lift (x : A.atPt Z.probe.r) (h : A.mapPt _ Z.start.r x = 0)
    (t : m.Idx → X.T)
    (ht : ∀ i, Z.res (Z.q (t (.inl i))) = c.aBasis.coord Z.b (Z.slope x) i) :
    ∃ y : c.Q Z.probe.s, c.adv Z.start y = 0 ∧ c.src Z.probe y = x ∧
      ∀ i, Z.w^2 ∣ c.dev X (c.adv Z.stop y) i - Z.w * t i := by
  obtain ⟨y,hy,rfl⟩ := Z.based_exists c x h
  let b (i : m.Idx) := (c.dev Z.probe y i).im - t i
  choose a ha using fun i => Z.res_q (x := b (.inl i))
    (by simp [b,Z.im_inl c hy,ht])
  let u : m.Idx → X.T := Sum.elim a (b ∘ Sum.inr)
  have hu (i : m.Idx) : Z.w ∣ b i - (D p *ᵥ u) i := by
    cases i with
    | inl i => rw [D_mulVec_inl]; exact ha i
    | inr i => simp [u]
  let e (i : m.Idx) : Pair Z.w := ⟨0,u i⟩
  refine ⟨y-c.ins _ e,?_,?_,fun i => ?_⟩
  · rw [map_sub,hy,c.adv_ins,show Z.start.φ ∘ e = 0 from rfl,map_zero,sub_self]
  · rw [map_sub]
    exact sub_eq_self.mpr ((c.redLaw Z.probe).exact.apply_apply_eq_zero e)
  · have es : Z.stop.φ ∘ e = Z.w • u := funext fun _ => zero_add _
    rw [map_sub,c.adv_ins,map_sub,Pi.sub_apply,Z.stop_dev c hy,es]
    have sig : X.σ ∘ (Z.w • u) = Z.w^p • (X.σ ∘ u) := by funext; simp [Z.sig]
    rw [sub_right_comm, ← mul_sub]
    change Z.w^2 ∣ Z.w * b i - c.d _ _ _ i
    rw [(c.locLaw X).d_ins X.frob,sig,Matrix.mulVec_smul,Matrix.mulVec_smul]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rw [← sub_add, ← mul_sub]
    apply dvd_add
    · rw [sq]; exact mul_dvd_mul_left _ (hu i)
    · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Fact.out (p:=p.Prime)).two_le) _

def near : AddSubgroup (c.Q X.s) := (c.adv Z.start).ker.map (c.adv Z.stop)

lemma near_adv (V : Tube Y) (g : X.Map Y) (e : V.w ∣ g.φ Z.w)
    {y} (h : y ∈ Z.near c) : c.adv g y ∈ V.near c := by
  obtain ⟨d,h₁,h₂⟩ := Z.scale_exists V g e
  obtain ⟨y,hy,rfl⟩ := h
  refine ⟨c.adv d y,?_,?_⟩
  · change c.adv V.start _ = 0
    rw [c.adv_adv,h₁,← c.adv_adv, show c.adv _ y = 0 from hy,map_zero]
  · rw [c.adv_adv,c.adv_adv,h₂]

end Tube

lemma Package.src_joint (c : Package m) (y : c.Q X.s)
    {I : Type} (g : I → X.Map Y) (h : Depth.Joint (fun i => (g i).ψ))
    (hy : ∀ i, c.src Y (c.adv (g i) y) = 0) :
    c.src X y = 0 := by
  apply h.agp (t := fun _ => Sp.pt Y.r) (fun i => by rw [Sp.pt_map,(g i).r])
  intro i
  rw [map_zero]
  exact (c.src_adv _ y).symm.trans (hy i)

open Depth

lemma Tube.near_kernel [Fact p.Prime] (Z : Tube X) (c : Package m)
    {y} (h : y ∈ Z.near c) (h₀ : c.src X y = 0) :
    ∃ e, c.ins X.s e = y ∧ ∀ i, Z.w ∣ e i := by
  obtain ⟨y, hy : c.adv _ _ = 0, rfl⟩ := h
  have : c.src Z.probe y = 0 := by
    refine c.src_joint y (Bool.rec Z.start Z.stop)
      (fun _ _ h => Pair.ext Z.rreg (h false) (h true)) ?_
    intro i; cases i
    · exact (congrArg _ hy).trans (map_zero _)
    · exact h₀
  obtain ⟨e,rfl⟩ := ((c.redLaw Z.probe).exact _).mp this
  rw [c.adv_ins,map_eq_zero_iff _ (c.locLaw X).ins_injective] at hy
  exact ⟨_,(c.adv_ins _ e).symm,fun i => ⟨_,add_eq_right.mpr (congrFun hy i)⟩⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
