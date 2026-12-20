module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.Nodes
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.Good
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Basis
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.PowFlatBasis
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Twist
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.Layers
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.CornerCodes.Size

/-!
 # Good panel codes
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open Carrier Coding

variable {k : Type} [Field k] {d r m : ℕ} (P : Panel k d) {q : Setup d}

/-- Thin-layer input for code estimates. -/
structure Supports (q : Setup d) (c : ℤ) : Prop where
  small {r : ℕ} {M : (P.D 1).Mod} (h : P.Fit c r M) (j) (hj : j < q.m) :
    (M.twist (P.HD 1 ^ (q.s-j))).SmallSections (P.πD 1) (r * (d * (q.s-j) + q.c))
  lift {r : ℕ} {M : (P.D 1).Mod} (h : P.Fit c r M) (j) (hj : j < q.m)
      (l : Coding.Site d → ℕ) (hl : (∑ a, l a) ≤ d * (q.s-j) - q.c) :
    Node.Interpolates (M.twist (P.HD 1 ^ (q.s-j)))
      (fun a => P.pointD zero_lt_one (siteMark a))
      (fun a => P.F.axisD (siteMark a).1 1 _) l

private lemma incl_point (hm : 0 < m) (b) :
    P.X.thickIncl P.F.x hm (P.pointD zero_lt_one b) = P.pointD hm b := by
  apply (P.ι m).isClosedEmbedding.injective
  rw [P.ι_pointD, ← Scheme.Hom.comp_apply, Scheme.thickIncl_ι, P.ι_pointD]

/-- The thick stalk modulo x and t is k. -/
lemma carrier_approx (hm : 0 < m) (b : BFlag.Mark d)
    (a : (P.D m).Os (P.pointD hm b)) :
    ∃ (c : k) (y z : (P.D m).Os (P.pointD hm b)),
      a = (show (P.D m).Os (P.pointD hm b) from (P.πD m).spStalk _ c) +
        P.F.carrierX m _ * y + P.F.axisD b.1 m _ * z := by
  obtain ⟨a,rfl⟩ := (show Function.Surjective ((P.ι m).map𝒪 _)
    from SurjectiveOnStalks.stalkMap_surjective (P.ι m) _) a
  obtain ⟨c,y,z,e⟩ := P.approximate_point (b := b.1) (P.F.nonunit_D _)
    (fun h => P.nonunit_pointD hm b (h.map ((P.ι m).map𝒪 _))) a
  refine ⟨c,(P.ι m).map𝒪 _ y, (P.ι m).map𝒪 _ z, ?_⟩
  rw [πD, Scheme.Hom.comp_spStalk, sub_eq_iff_eq_add'.mp e,
    map_add, map_add, map_mul, map_mul, add_assoc]
  rfl

variable {P} {c : ℤ}

lemma Good.basis_mark {hm : 0 < m} {M : (P.D m).Mod} (h : P.Good hm c r M) (b) :
    Nonempty (Module.Basis (Fin r) ((P.D m).𝒪 (P.pointD hm b)) (M (P.pointD hm b))) := by
  rw [← incl_point]
  exact h.flat.nonempty_basis (P.F.carrierX_pow m)
    (P.F.reg_x.thickIncl_one hm) (M.isBC_unit _) _ (h.fit.basis b).some

variable {M : (P.D q.m).Mod}

lemma Good.regular_mark (h : P.Good q.mpos c r M) (b) :
    IsSMulRegular (M (P.pointD q.mpos b)) (P.F.axisD b.1 q.m (P.pointD q.mpos b)) := by
  have : Module.Free ((P.D q.m).Os (P.pointD q.mpos b)) (M.stalk (P.pointD q.mpos b)) :=
    Module.Free.of_basis (h.basis_mark b).some
  exact (P.surface.axisD_regular b.1 q.m _).isSMulRegular

lemma Good.corner_size (h : P.Good q.mpos c r M) (a : Coding.Site d) :
    ((P.code q M).corner a).Size q.m q.B r := by
  let b := siteMark a
  change (((P.node q).spotAt a (P.pointD q.mpos b)).corner q.B (M (P.pointD q.mpos b))).Size _ _ _
  have bs := h.basis_mark b
  have gen := P.carrier_approx q.mpos b
  rw [← P.κι_pointK q.mpos q.Bpos b] at bs gen ⊢
  let y := P.pointK q.mpos q.Bpos b
  let i := P.κι b.1 q.m q.B
  let : Algebra k ((P.K b.1 q.m q.B).Os y) := P.algebraK y
  have := Module.Finite.of_basis (P.monomialBasis y)
  let σ : (P.D q.m).Os (i y) →+* (P.K b.1 q.m q.B).Os y := i.map𝒪 y
  refine Spot.size _ bs.some gen σ
    (fun _ => (i.comp_spStalk (P.πD q.m) _ _).symm)
    (SurjectiveOnStalks.stalkMap_surjective i y)
    ((P.F.hypK ..).exact_stalk i.map𝒪.isBC_toMod y)
    ?_
  simpa using! Module.finrank_eq_card_basis (P.monomialBasis y)

/-- Good modules on the thickened panel curve yield good codes.
This is the point at which curve interpolation enters the proof. -/
theorem Good.code [Extraction] (h : P.Good q.mpos c r M) (hp : P.Supports q c) :
    (P.node q).Suitable (M.twist (P.HD q.m ^ q.s)) ∧ (P.code q M).Good q r := by
  let L := P.HD q.m
  let i := P.X.thickIncl P.F.x q.mpos
  let N := (M.pb i).twist (i.lineMap (L ^ q.s))
  have hx : L.Reg (P.F.carrierX q.m) := by
    have e := P.F.reg_x
    rw [P.surface.hx_eq] at e
    exact e.pull _
  have hi := P.F.reg_x.thickIncl_one q.mpos
  let u : ModSh.Map i.map𝒪 (M.twist (L ^ q.s)) N := (M.unit i).twist _
  have hu : u.IsBC := M.isBC_unit i
  let layer (j : ℕ) := N.twist (i.lineMap L ^ (-(j : ℤ)))
  let e (j : ℕ) (hj : j < q.m) :
      ((M.pb i).twist (P.HD 1 ^ (q.s-j))).Equiv (layer j) := by
    refine ((ModSh.twistTwist ..).trans ((M.pb i).twistCongr ?_)).symm
    have : i.lineMap L = P.HD 1 := P.X.thickIncl_lineMap ..
    rw [map_pow, this, mul_comm, zpow_neg, zpow_natCast, mul_inv_eq_iff_eq_mul, ← pow_add,
      Nat.sub_add_cancel (show j ≤ q.s by rw [q.s_eq]; omega)]
  have π : i ≫ P.πD q.m = P.πD 1 := by
    rw [πD, ← Category.assoc, Scheme.thickIncl_ι]
  have small (j : ℕ) (hj : j < q.m) : (layer j).SmallSections (i ≫ P.πD q.m)
      (r * (d * (q.s-j) + q.c)) := by
    rw [π]
    exact (hp.small h.fit j hj).equiv (e j hj)
  have hf := h.flat.twist (L ^ q.s)
  have hs := hf.smallSections hx hi hu _ small
  refine ⟨⟨hs.acyclic, fun a => h.regular_mark _⟩, Extraction.of_layer
    ⟨(P.node q).laws q _ (P.F.carrierX_pow _), h.corner_size, hs.finite, ?_⟩ ?_⟩
  · rw [Finset.mul_sum]
    exact hs.dim
  refine Node.layer (A := P.node q) (fun a => P.pointD zero_lt_one (siteMark a))
    (fun a => P.incl_point ..) hf hx hi hu (fun a ha => (small a ha).acyclic) ?_
  intro j hj l hl
  have ex (a) : i.rawMap ((P.node q).t a) = P.F.axisD (siteMark a).1 1 := by
    change i.rawMap (P.F.axisD _ _) = _
    rw [BFlag.axisD, ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, Scheme.thickIncl_ι]
  have tt : (fun a => i.rawMap ((P.node q).t a) (P.pointD zero_lt_one (siteMark a))) =
      (fun a => P.F.axisD (siteMark a).1 1 (P.pointD zero_lt_one (siteMark a))) :=
    funext fun a => congrFun (ex a) _
  erw [tt]
  exact (hp.lift h.fit j hj l hl).equiv (e j hj)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
