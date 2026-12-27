module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GalAlt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Hom.GalRel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw.Dial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.Endpoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Action
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Low
import Mathlib.Topology.Homotopy.Product
import Mathlib.Data.ZMod.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Et.Fleet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.BRelative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Adic

/-!
# Galois equivariance via lifted endpoints

For [Dial](Dial.lean) and its explicit period coordinates, via
the pullback along multiplication.

## Vanishing after multiplication on absolute H¹
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

section

namespace BSD.P5.Raw
open OAI.NumberTheory.BirchSwinnertonDyer
open Plate Sing

open _root_.Path.Homotopic Path.Homotopic

variable {G : Type} [TopologicalSpace G] {x : G} (p : PathQ x x)
  {n : ℕ} (a : Betti G (ZMod n))

private lemma congr_eval {f g : G → G} (hf : Continuous f) (hg : Continuous g)
    (e : ∀ t, f t = g t) :
    evalLoop (p.push hf) a = evalLoop (p.push hg) a := by
  obtain rfl := funext e
  rfl

private lemma halve {f : G × G → G} (hf : Continuous f) :
    evalLoop (p.push (hf.comp (continuous_id.prodMk continuous_id))) a =
      evalLoop (p.push (hf.comp (continuous_id.prodMk (continuous_const (y := x))))) a +
      evalLoop (p.push (hf.comp ((continuous_const (y := x)).prodMk continuous_id))) a := by
  have h := comp_prod_eq_prod_comp p (.refl x) (.refl x) p
  simp only [Quotient.trans_refl, Quotient.refl_trans] at h
  have h' := congrArg (fun q => evalLoop (q.push hf) a) h.symm
  rw [PathQ.push_trans, evalLoop_trans] at h'
  induction p using Quotient.ind
  exact h'

variable [AddCommGroup G] [IsTopologicalAddGroup G] (y : G)

private lemma ct (y : G) (m : ℕ) :
    Continuous (fun t => y + m • (t - x)) := by fun_prop

private def mult (m : ℕ) := evalLoop (p.push (ct (x := x) y m)) a

private lemma mult_add (m k : ℕ) :
    mult p a y (m+k) = mult p a y m + mult p a y k := by
  have h : Continuous (fun t : G × G => y + m • (t.1 - x) + k • (t.2 - x)) := by fun_prop
  refine (congr_eval p a _ _ ?_).trans ((halve p a h).trans
    (congrArg₂ (· + ·) (congr_eval p a _ _ ?_) (congr_eval p a _ _ ?_)))
  all_goals simp [add_smul, add_assoc]

lemma drill (h : (Betti G (ZMod n)).Deg 1 a) :
    bPull (continuous_id'.const_smul n) (ZMod n) a = 0 := by
  apply evalLoop_ext_all ((bPull _ _).deg₀ h) (DG.deg_zero ..)
  intro x p
  rw [evalLoop_bPull, map_zero]
  let f := AddMonoidHom.mk' _ (mult_add p a (n • x))
  refine (congr_eval p a _ (ct (x := x) (n • x) n) (by simp [smul_sub])).trans ?_
  change f n = 0
  simpa only [smul_eq_mul, mul_one, nsmul_eq_mul, Nat.cast_id, id_eq,
    ZMod.natCast_self, zero_mul] using map_nsmul f n (1 : ℕ)

end BSD.P5.Raw

end

/-!
## Galois on a pair at a chosen embedding
-/

section

namespace BSD.P5.Raw
open Common Plate Sing CategoryTheory
open scoped Analytic _root_.Matrix

variable {Y X : QP ℚ} (j : Y ⟶ X)
  (r : ℚ →+* Qbar) (σ τ : Qbar →+* ℂ)
  {a b : ℚ →+* ℂ} (ha : σ.comp r = a) (hb : τ.comp r = b)
  (R : Type) [CommRing R] [GalTag R]

def swing :
    (j.relB a R).Hom (j.relB b R) :=
  (Dia.pair j).galAt R r σ τ ha hb

theorem swing_in (y) :
    swing j r σ τ ha hb R (bRelIn (j.cont a) R y) =
      bRelIn _ _ (Y.galAt R r σ τ ha hb y) := by
  subst a b
  exact j.relGal_bRelIn ..

theorem swing_pull {Y' X' : QP ℚ} {k : Y' ⟶ X'} {i : Y ⟶ Y'} {v : X ⟶ X'}
    (sq : j ≫ v = i ≫ k) (x) :
    swing j r σ τ ha hb R (QP.relBMap sq a R x) =
      QP.relBMap sq b R (swing k r σ τ ha hb R x) := by
  subst a b
  exact j.relGal_relBMap ..

end BSD.P5.Raw

end

/-!
## Finite-level equivariance via lifted endpoints
-/

section

namespace BSD.P5.Raw
open Common Plate Sing CategoryTheory
open scoped Analytic _root_.Matrix

namespace Spindle

variable {G : GroupQP ℚ} {a : Shape} {M : OneMotive G.toGS a} (S : Spindle G M)

open OneMotive QP AlgebraicGeometry

variable (n : ℕ)

def wind (G : GroupQP ℚ) (n : ℕ) : G.qp ⟶ G.qp :=
  ⟨(n • 𝟙 G.toGS).space⟩

variable [NeZero n]

lemma smooth : FiberSmooth (wind G n) S.j := by
  have : Etale (wind G n).hom.scheme.left :=
    G.nsmul_etale n (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne _)))
  exact fiberSmooth _ _ inferInstance

abbrev level := fiberProd _ _ (S.smooth n)
abbrev left := fiberFst (S.smooth n)
abbrev right := fiberSnd (S.smooth n)

lemma sq : S.left n ≫ wind G n = S.right n ≫ S.j :=
  (fiberSquare _).comm

def Echo (x : S.j.relB aℂ (ZMod n)) (y : (S.level n).B aℂ (ZMod n)) : Prop :=
  relBMap (S.sq n) _ _ x = bRelIn _ _ y

lemma echo {x} (h : (S.j.relB aℂ (ZMod n)).Deg 1 x) : ∃ y, S.Echo n x y := by
  have hz : bRelOut _ _ (relBMap (S.sq n) _ _ x) = 0 := by
    rw [out_relBMap]
    exact drill (G := G.pt aℂ) _ ((bRelOut _ _).deg₀ h)
  obtain ⟨y, hy⟩ := ((pull _ _).fiber_les.left _).mp hz
  exact ⟨y, hy.symm⟩

lemma response {x y} (he : S.Echo n x y)
    (v : M.shape → ℤ) (i) (hv : M.proj v = flag i)
    (a b : (S.level n).space.pt aℂ)
    (ha : (S.right n).hom.app aℂ a = S.pin none)
    (hb : (S.right n).hom.app aℂ b = S.pin i)
    (hz : (S.left n).hom.app aℂ a = (0 : G.pt aℂ))
    (ht : (S.left n).hom.app aℂ b = G.expOver ℂ ((n : ℂ)⁻¹ • M.perZ v)) :
    S.stitch v i hv x = bAtPt a y - bAtPt b y := by
  revert a b
  rintro ⟨⟨a, ra⟩, ha'⟩ ⟨⟨b, rb⟩, hb'⟩ (ha : ra = _) (hb : rb = _)
  subst ra rb
  intro hz ht
  let p := needle (G.bc aℂ) _ hz ht
  erw [← evalRel_in ((S.left n).cont _) _ _ p, ← he]
  unfold relBMap
  rw [evalRel_pull]
  have h : n • ((n : ℂ)⁻¹ • M.perZ v) = M.perZ v := by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.mpr (NeZero.ne _))]
  exact congrArg (fun q => evalRel (S.j.cont _) (S.pin none) (S.pin i) q x)
    (needle_nsmul (G.bc aℂ) n ((wind G n).cont aℂ) _ _ h hz ht
      ha'.symm hb'.symm S.start (S.finish v i hv)).symm

public abbrev bℚ := algebraMap ℚ Qbar
public abbrev arch0 : Qbar →+* ℂ := qbarComplex.toRingHom
public abbrev archG (g : GalAbs ℚ) := arch g.toAlgHom.toRingHom

lemma addr (σ : Qbar →+* ℂ) : σ.comp bℚ = aℂ := Subsingleton.elim ..

variable [HasEndpoints G.toGS]

def touch (v : M.shape → ℤ) (i) (hv : M.proj v = flag i) :
    (S.level n).space.pt bℚ :=
  ⟨⟨M.endpoint n v, S.mark bℚ i⟩, by
    change n • M.endpoint n v = S.j.hom.app _ _
    rw [M.smul_endpoint (NeZero.ne _), hv, S.apply]; rfl⟩

lemma touch_map (v : M.shape → ℤ) (i) (hv : M.proj v = flag i)
    (σ : Qbar →+* ℂ) :
    (S.right n).hom.app aℂ
      ((S.level n).space.map σ (addr _) (S.touch n v i hv)) = S.pin i := by
  change S.Y.space.map σ (addr _) (S.mark _ i) = S.mark _ i
  unfold Edge.mark
  rw [Sch.map_map]
  exact S.Y.space.map_congr (addr σ) _

lemma response_at {x y} (he : S.Echo n x y)
    (v : M.shape → ℤ) (i) (hv : M.proj v = flag i)
    (σ : Qbar →+* ℂ)
    (w : M.shape → ℤ) (hw : M.proj w = flag i)
    (h : G.map σ (addr _) (M.endpoint n v) =
      G.map arch0 (addr _) (M.endpoint n w)) :
    S.stitch w i hw x =
      bAtPt ((S.level n).space.map σ (addr _) (S.touch n 0 none rfl)) y -
      bAtPt ((S.level n).space.map σ (addr _) (S.touch n v i hv)) y := by
  refine S.response n he w i hw _ _ (S.touch_map ..) (S.touch_map ..) ?_ ?_
  · change G.map σ (addr _) (M.endpoint n 0) = 0
    rw [M.endpoint_zero, map_zero]
  · exact h.trans (M.map_endpoint n w)

omit [HasEndpoints G.toGS] in
lemma echo_swing {x y} (he : S.Echo n x y) (σ τ : Qbar →+* ℂ) :
    S.Echo n (swing S.j bℚ σ τ (addr _) (addr _) _ x)
      ((S.level n).galAt _ bℚ σ τ (addr _) (addr _) y) := by
  rw [Echo, ← swing_pull, he, swing_in]

lemma stitch_transform (g : GalAbs ℚ) {x} (hx : (S.j.relB aℂ (ZMod n)).Deg 1 x)
    (v w) (h : M.Transform g n v w)
    (i) (hv : M.proj v = flag i) (hw : M.proj w = flag i) :
    S.stitch w i hw (swing S.j bℚ arch0 (archG g) (addr _) (addr _) _ x) =
      S.stitch v i hv x := by
  obtain ⟨y, he⟩ := S.echo n hx
  rw [S.response_at n (S.echo_swing n he arch0 (archG g)) v i hv (archG g),
    S.response_at n he v i hv arch0 v hv rfl, bAtPt_galAt, bAtPt_galAt]
  rw [h.endpoint]
  change _ = G.map _ _ (G.map g.toAlgHom.toRingHom (Subsingleton.elim _ _) _)
  rw [GS.map_map]

lemma dial_transform (g : GalAbs ℚ) {x} (hx : (S.j.relB aℂ (ZMod n)).Deg 1 x)
    {X} (h : M.TransformMat g n X) :
    (S.dial (swing S.j bℚ arch0 (archG g) (addr _) (addr _) _ x)) ᵥ*
        (X.map (Int.castRingHom _)) =
      S.dial x := by
  ext j
  have q := S.stitch_transform n g hx _ _ (h.col j) _ (proj_single G M j)
    ((h.col j).proj.trans (proj_single G M j))
  rw [S.stitch_column, dotProduct_comm] at q
  exact q

end Spindle

end BSD.P5.Raw

end

/-!
## Adic endpoint transport
-/

@[expose] public section

namespace BSD.P5.Raw
open Common Plate Sing CategoryTheory
open scoped Analytic _root_.Matrix

namespace Spindle

variable {G : GroupQP ℚ} {a : Shape} {M : OneMotive G.toGS a} (S : Spindle G M)

variable (p : Nat.Primes)

/-- The dial on pair diagrams. -/
abbrev wheel (b : ℚ →+* ℂ) {R : Type} [CommRing R] :
    ((Dia.pair S.j).pt b).B R →ₗ[R] M.shape → R :=
  S.dialAt b

lemma wheel_coeff (b : ℚ →+* ℂ) {R T : Type} [CommRing R] [CommRing T]
    (f : R →+ T) (x) (i) :
    S.wheel b (((Dia.pair S.j).pt b).coeff f x) i = f (S.wheel b x i) := by
  unfold Dia.pt
  rw [Dia.coeff_map_pair]
  exact S.dialAt_coeff ..

variable (g : GalAbs ℚ)

private lemma finite_spin [G.toGS.IsSemiAV] (n : ℕ) [NeZero n]
    (b : ℚ →+* ℂ) (e : arch0.comp bℚ = b) (d : (archG g).comp bℚ = b)
    {x} (hx : (((Dia.pair S.j).pt b).B (ZMod n)).Deg 1 x)
    {X} (h : M.TransformMat g n X) :
    (S.wheel b ((Dia.pair S.j).galAt _ _ _ _ e d x)) ᵥ*
        (X.map (Int.castRingHom _)) = S.wheel b x := by
  obtain rfl : b = aℂ := Subsingleton.elim ..
  exact S.dial_transform n g hx h

abbrev drum := Dia.pair S.j

abbrev gear := S.drum.pt (arch bℚ)

lemma wheel_ext (b : ℚ →+* ℂ) {R T : Type} [CommRing R] [CommRing T]
    (f : R →+* T) (x) :
    S.wheel b ((S.drum.pt b).extB f x) = f ∘ S.wheel b x :=
  funext (S.wheel_coeff b f.toAddMonoidHom x)

variable [G.toGS.IsSemiAV]

private lemma integer_spin {x} (hx : (S.gear.B ℤ_[p]).Deg 1 x) :
    (S.wheel _ (S.drum.gact bℚ _ g x)) ᵥ* M.cof.act p g = S.wheel _ x := by
  ext i
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  obtain ⟨X, h⟩ := M.exists_transformMat g (NeZero.ne (p.val ^ k))
  let f := PadicInt.toZModPow (p := p) k
  change f _ = (f ∘ S.wheel _ x) i
  have hg : g ∈ fixer bℚ := Subsingleton.elim _ _
  rw [f.map_vecMul, OneMotive.act_red h, ← wheel_ext, ← wheel_ext, Dia.extB_gact,
    ← Dia.galAt_eq_gact _ _ _ hg]
  exact congrFun (S.finite_spin _ _ _ _ _ ((S.gear.extB f).deg₀ hx) h) i

lemma spin {x} (hx : (S.gear.B ℚ_[p]).Deg 1 x) :
    (S.wheel _ (S.drum.gact bℚ _ g x)) ᵥ*
      (M.cof.act p g).map (algebraMap ℤ_[p] ℚ_[p]) = S.wheel _ x := by
  let f := algebraMap ℤ_[p] ℚ_[p]
  obtain ⟨k, y, e⟩ := ((Et.ft S.drum _).adic p).rat_span x
  let y' := (S.gear.B ℤ_[p]).part 1 y
  have e' : S.gear.extB f y' = p.val ^ k • x := by
    change S.gear.rational p ((S.gear.B ℤ_[p]).part 1 y) = _
    rw [← DG.Hom.part_apply₀, e, map_nsmul, hx.eq]
  apply smul_right_injective _ (Nat.cast_ne_zero (R := ℚ_[p]) |>.mpr (NeZero.ne (p.val ^ k)))
  simp only [Nat.cast_smul_eq_nsmul]
  erw [← Matrix.smul_vecMul, ← map_nsmul, ← map_nsmul,
    ← map_nsmul, ← e', ← Dia.extB_gact, wheel_ext, wheel_ext]
  ext i
  rw [← f.map_vecMul, S.integer_spin _ _ (DG.deg_part ..)]
  rfl

end Spindle

end BSD.P5.Raw

end

end OAI.NumberTheory.BirchSwinnertonDyer
