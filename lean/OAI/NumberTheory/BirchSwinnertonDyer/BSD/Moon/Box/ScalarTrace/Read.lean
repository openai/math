module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ScalarTrace.Diagonal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Edge.ScalarAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.BC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Chi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ExtractFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.EchoCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.TraceFormula.Relation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactProper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Adic.Fin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.FrConst
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LisseTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Criteria

/-!
# Read out the supertrace

Given a good proper curve, produce a contraction certificate
and thus show that the scalar supertrace equals the rational point count.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ScalarTrace

open CategoryTheory Category Preadditive
open Land

variable {p : Nat.Primes} {X Y Z S : Land}

/-! ## Realize Frobenius pullback on cohomology
-/

section

variable {k : Type} [Field k] [Finite k]
  {g : Y ⟶ spec k} {A : Box (spec k)}

private theorem base_action (e : pull g A ⟶ U p Y) :
    pb g (frEnd A) ≫ e = cov (Frob_over g) e := by
  erw [cov, pb_Frob g e, reindex_trans_assoc]
  exact (id_comp _).symm

theorem Frame.action {f : X ⟶ S} {a : X ⟶ Y} {b : S ⟶ spec k}
    (sq : a ≫ g = f ≫ b)
    (B : Frame p f (pull b A))
    (e : pull g A ⟶ U p Y) (compat : B.e = cov sq e)
    {F : X ⟶ X} (h : F ≫ f = f)
    (w : F ≫ a = a ≫ Frob g) :
    B.Acts h (pb b (frEnd A)) := by
  have d : F ≫ f ≫ b = f ≫ b := by rw [← assoc, h]
  have c : (a ≫ Frob g) ≫ g = f ≫ b := by rw [assoc, Frob_over, sq]
  rw [Acts, compat, pb_pb, ← cov_pre, base_action, cov_cov _ sq _ rfl c]
  exact (cov_cov sq d _ w c).symm

end

/-! ## Certificate for good proper curves
-/

section

variable {k K : Type} [Field k] [Finite k]
  [Field K] [Countable K] [IsAlgClosed K]
  {g : Y ⟶ spec k} {A : Box (spec k)}

theorem proper_cert (hg : Edge.Good g) (v : (spec k).Inv p)
    (base : PBC p g)
    {e : pull g A ⟶ U p Y} (cart : Cart g e)
    (x : (spec K).Pt) (b : spec K ⟶ spec k)
    (frame : HasFrame p (pull b A)) :
    ∃ (X : Land) (f : X ⟶ spec K) (B : Frame p f (pull b A)),
      B.Cert (pb b (frEnd A)) (Nat.card (Moon.Sections g)) := by
  obtain ⟨X, a, f, ext⟩ := hg.proper.ft.pb b
  have hf := hg.proper.bc ext
  obtain ⟨Z, s, t, sq⟩ := hf.ft.pb f
  obtain ⟨F, w, h⟩ := ext.exists_lift (a ≫ Frob g) f (by rw [assoc, Frob_over, ext.w])
  obtain ⟨L, d, off, curve, fix⟩ := Edge.diagonal hg ext F h w sq
  have bc := base (primary_U _ _) ext
  have bc' := (bc.horiz_iff sq.flip.w).mp
    (base (primary_U _ _) (sq.flip.paste_horiz ext))
  obtain ⟨I, fin, u, v', n, eq⟩ := frame
  let B : Frame p f (pull b A) :=
    Frame.mk Frame.discrete_ac _ (bc.cart cart)
      I (p.val^n) (pow_ne_zero _ p.property.ne_zero) u v' eq
  exact ⟨X, f, B, B.cert (v.pull b) x sq hf.ft hf.sepMap bc' h
    (B.action ext.w e rfl h w) _ L d off (fun z hz => curve ⟨z, hz⟩) fix⟩

end

/-! ## Supertrace
-/

section

open Plate

private def tr (p : Nat.Primes) {A : Box S} (x : S.Pt) : (A ⟶ A) →+ ℚ_[p] :=
  (LinearMap.trace _ _).toAddMonoidHom.comp (vm p x)

private theorem enter_odd (x : S.Pt) {A : Box S} (y : U p S ⟶ A) :
    enter x (odd y) = (V p x A).odd (enter x y) := by
  induction y using hom_induction with
  | add => simp [*]
  | deg i y d => rw [d.odd, (d.enter x).odd, map_tw]

theorem Frame.Cert.read {f : X ⟶ S} {A : Box S} {B : Frame p f A}
    {φ : A ⟶ A} {N : ℕ} (cert : B.Cert φ N)
    (x : S.Pt) (fr : HasFrame p A) (ha : Cofin p (A.stalk x).H) :
    schi p x φ = N := by
  obtain ⟨s, w, h, fix⟩ := cert
  let W := ∑ i, s i ≫ w i
  have odd : vm p x W = B.m^2 • (V p x A).twistOdd ℚ_[p] := by
    ext a
    obtain ⟨r, y, rfl⟩ := fr.enter x a
    rw [map_smul, map_smul, ← enter_comp, h, map_nsmul, enter_odd]
    rfl
  have χ : tr p x (φ ≫ W) = B.m^2 • schi p x φ := by
    change LinearMap.trace _ _ (vm p x (φ ≫ W)) = _
    rw [vm_comp, odd, LinearMap.smul_comp, map_nsmul]
    rfl
  have := ha.v_finite
  have : Module.Finite ℚ_[p] (V p x (U p S)) :=
    Module.Finite.equiv (vunitEquiv p x).symm
  have rot i : tr p x (φ ≫ s i ≫ w i) = tr p x (w i ≫ φ ≫ s i) := by
    rw [← assoc]
    simp only [tr, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
    rw [vm_comp, LinearMap.trace_comp_comm', ← vm_comp]
  have dim : tr p x (𝟙 (U p S)) = 1 := by
    change LinearMap.trace _ _ (vm p x _) = _
    rw [vm_id, LinearMap.trace_id, (vunitEquiv p x).finrank_eq]
    simp
  apply smul_right_injective _ (pow_ne_zero 2 B.m_ne)
  change B.m^2 • schi p x φ = B.m^2 • (N : ℚ_[p])
  rw [← χ, comp_sum, map_sum]
  simp only [rot]
  rw [← map_sum, fix, map_nsmul, dim, mul_smul, Nat.smul_one_eq_cast]

/-- Scalar trace identity on a good proper curve.
Only needs full base change along `g` and cofiniteness for this pushforward. -/
theorem proper_trace {k : Type} [Field k] [Finite k]
    {g : Y ⟶ spec k} (hg : Edge.Good g) (v : (spec k).Inv p)
    (base : PBC p g)
    {A : Box (spec k)} {e : pull g A ⟶ U p Y} (cart : Cart g e)
    (x : (spec k).Pt) (ha : Cofin p (A.stalk x).H) :
    chi p (𝟙 A) = Nat.card (Moon.Sections g) := by
  let y := center x.color
  have fr := exists_frame y (pull x.asArrow A) ha
  obtain ⟨_, _, _, cert⟩ := proper_cert hg v base cart y x.asArrow fr
  rw [chi_schi p (x.asArrow y), id_comp, ← schi_pb]
  exact cert.read y fr ha

end

/-! ## Trace formula on curves -/

variable {k : Type} [Field k] [Finite k]

theorem trace_good {f : X ⟶ spec k} (hf : Edge.Good f) (v : (spec k).Inv p) :
    chi p (𝟙 (K! f (U p X))) = Nat.card (Moon.Sections f) := by
  have c := (cartR f _).base₀ ((K_proper v hf.proper).deg (primary_U p X))
  exact proper_trace hf v (pbc v hf.proper) c (pt k)
    (((adic_U _ _).K v hf.proper.compact).cofin _)

theorem curve (v : (spec k).Inv p)
    {f : X ⟶ Y} {g : Y ⟶ affine Unit (spec k)}
    (hf : Et f) (hf' : FinMap f) (hg : Op g) :
    TraceFormula p (f ≫ g ≫ axis Unit (spec k)) (𝟙 (U p X)) := by
  have c := ((axis_compact _ _).pre_op hg).pre_lqf hf.lqf hf.ft hf'.proper.sepMap
  apply TraceFormula.of_connected v c (adic_U _ _) (deg_id _)
  intro W i hop hcl conn
  obtain ⟨C, a, j, ha, integral, dim, hj, e⟩ :=
    Edge.compact (hop.et.comp hf) (hcl.finMap.comp hf') hg
  obtain ⟨Z, b, hb, pair⟩ := hj.complement
  have fin := Edge.complement_finite ha.proper.ft dim hj hb (by rw [pair]; exact disjoint_compl_left)
  have ca := ha.proper.compact
  have closed : TraceFormula p (b ≫ a) (pb b (𝟙 (U p C))) := by
    rw [pb_id]
    exact TraceFormula.of_finMap v fin (adic_U _ _) (deg_id _)
  have t := (TraceFormula.open_iff v ca (adic_U _ _) (deg_id _) hj hb pair closed).mpr
    ((TraceFormula.cnst_iff v ca).mpr (trace_good ha v))
  rw [pb_id, e, assoc] at t
  rw [pb_id]
  exact t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ScalarTrace
