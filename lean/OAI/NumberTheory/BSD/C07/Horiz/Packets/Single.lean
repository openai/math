module

public import OAI.NumberTheory.BSD.C07.Horiz.Packets.Spec
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.PlaceSpec
import OAI.NumberTheory.BSD.C07.Horiz.Packets.JetEst
import OAI.NumberTheory.BSD.C03.Coord.Ker
import OAI.NumberTheory.BSD.C03.Lit.Rank
import OAI.NumberTheory.BSD.C03.Lit.Cost
import OAI.NumberTheory.BSD.C03.Lit.Budget
import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.BSD.Cat.Arrow.Rank
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.C14.Dual.PlaceDefs

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Horiz.Single
open ShaFiniteness Stage Obj HeckeWeil.AR Lit Filter AC
open scoped HeckeWeil.AR.DualLen
open RankCircuits RankCircuits.EC

variable {A : AC} [A.Tensor]

section generic
variable {Ω : Amb} (C : A.Coord Ω)

private theorem rank_obj (X : Space) : (C.obj X).rank = X.rank C.U := by
  have h := C.len_range (X := X) .one
  rw [C.map_one, Hom.range_id, Space.Mat.rank_one] at h
  exact h

private theorem mass_tw_obj (d : Budget Ω) (Y : Space) :
    (C.tw d (C.obj Y)).mass = (C.obj Y).rank * d.degree := by
  change ((C.line d).bundle ⊗ᵦ C.obj Y).mass = _
  rw [Bundle.mass_tens, (C.neutral Y).1, zero_mul, mul_zero, add_zero,
    ← C.mass_line, mul_comm]
  rfl

private theorem split_drange {X Y : Space} {f : X.Mat Y} {d : Budget Ω}
    (hg : X.grade = Y.grade) (hc : f.Cost d)
    {g : Y.Mat X} (h : f * g = 1) :
    (C.obj X).DGood (C.map f).drange ∧
    len (C.map f).drange = (C.obj Y).rank ∧
    (C.obj X).fee (C.map f).drange ≤ (C.obj Y).rank * d.degree := by
  have hrk : (C.map f).rk = (C.obj Y).rank := by
    rw [Hom.rk_eq, C.len_range (hc.good hg), rank_obj]
    refine le_antisymm (f.rank_le_target C.large hg) ?_
    rw [← Space.Mat.rank_one, ← h]
    exact Space.Mat.rank_mul_le_left _ _ C.large hg.symm
  let f' := (C.integral hg hc).lift
  have hr : f'.fiber.range = ⊤ :=
    eq_of_len_eq le_top hrk
  refine ⟨f'.good_ker, ?_, ?_⟩
  · rw [DCut.len_def, Hom.ofDual_drange, ← Hom.rk_eq_sub, hrk]
  · rw [← mass_tw_obj]
    refine sub_le_iff_le_add'.mpr ?_
    have h := f'.mass_le_price
    rw [hr, Bundle.price_top] at h
    exact h

private theorem unary_rank (w : ℝ) :
    (C.obj (unarySpace w)).rank = max w 0 :=
  (rank_obj C _).trans (rank_unarySpace _ C.large)

end generic

variable [AG.JetMatAPI] (C : A.Coord ⊤) {E : Geo} {w : ℚ} {F : Amb} [NumberField F] {P : Pt}

private theorem drange_jet_mono (hw : 0 < w) {G : Amb} [NumberField G]
    (hP : P ∈ Defined E F) (hQ : P ∈ Defined E G)
    (p q : Nat.Primes) {r s : ℝ} (h : r ≤ s) :
    (C.map (jet E w F P p r)).drange ≤
      (C.map (jet E w G P q s)).drange := by
  refine C.ker_map_mono (Literal.jet_good hw hQ q s) (Literal.jet_good hw hP p r)
    (Eventually.of_forall fun D x hx => ?_)
  rw [← Literal.jet_factor hP hQ w p q h,
    Space.Mat.mul_apply, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]

private theorem pkt_eq_drange (hw : 0 < w)
    (hP : P ∈ Defined E F) (p : Nat.Primes) (r : ℝ) :
    pkt C E w P r = (C.map (jet E w F P p r)).drange := by
  have ha := Defined.algebraic F hP
  obtain ⟨hn, hQ⟩ := (exists_defined ha).choose_spec
  rw [pkt_init C w ha]
  exact le_antisymm (drange_jet_mono C hw hQ hP _ _ le_rfl)
    (drange_jet_mono C hw hP hQ _ _ le_rfl)

private theorem pkt_est (hw : 0 < w) (hP : P ∈ Algebraic E) (r : ℝ) :
    (Z C w).DGood (pkt C E w P r) ∧
    len (pkt C E w P r) = max (min r w) 0 ∧
    (Z C w).fee (pkt C E w P r) ≤
      max (min r w) 0 * jetAllowance E w P (max (min r w) 0) := by
  obtain ⟨G, _, hQ⟩ := exists_defined hP
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have h := split_drange C (by rfl) (Literal.jet_cost hw hQ p r) (Literal.jet_mul_unjet hQ w p r)
  rw [unary_rank, jetBudget, Budget.degree_smul, Budget.degree_rat, mul_one] at h
  rw [pkt_eq_drange C hw hQ p]
  exact h

theorem pktAPI : PktAPI where
  jetCost_nn := AG.jetCost_nonneg
  unarySpace_rank := unary_rank
  jet_cost hw _ _ _ hP := Literal.jet_cost hw hP
  pkt_eq C _ _ hw _ _ _ hP := pkt_eq_drange C hw hP
  pkt_mono C _ _ hw _ hP := by
    obtain ⟨G, _, hQ⟩ := exists_defined hP
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    intro r s h
    rw [pkt_eq_drange C hw hQ p, pkt_eq_drange C hw hQ p]
    exact drange_jet_mono C hw hQ hQ p p h
  pkt_len C _ _ hw _ hP r := (pkt_est C hw hP r).2.1
  pkt_dgood C _ _ hw _ hP r := (pkt_est C hw hP r).1
  pkt_fee C _ _ hw _ hP r := (pkt_est C hw hP r).2.2

variable [Coord.LocalAPI] [C.HasPlaces]

private theorem onto (hw : 0 < w)
    (hP : P ∈ Defined E F)
    {p : Nat.Primes} {R : Region ⊤} (hR : R ≤ .rat p) (t r : ℝ) :
    Function.Surjective (C.lmap R t (jet E w F P p r)) := by
  have h := C.lmap_mul t (by rfl) (by rfl)
    (Literal.jet_localCost hw hP hR r) (Literal.unjet_localCost hP w hR r)
  rw [Literal.jet_mul_unjet hP, C.lmap_one] at h
  exact fun y => ⟨_, DFunLike.congr_fun h.symm y⟩

omit [AG.JetMatAPI] in
private theorem sp_eq {X Y : Space} {f : X.Mat Y} {R : Region ⊤}
    (hg : f.Good ⊤) (h : f.LocalCost R 0)
    (t : ℝ) (hs : Function.Surjective (C.lmap R t f))
    {U : (C.obj X).DCut} (hU : (C.obj X).DGood U) (he : U = (C.map f).drange)
    (hl : len U = (C.obj Y).rank) :
    (C.here R).sp t (C.obj X) (OrderDual.ofDual U) = (C.lmap R t f).ker := by
  let v := C.here R
  have hb : (C.here R).sp t (C.obj Y) ⊥ = ⊥ := by
    rw [BarePlace.sp, Bundle.sat_bot, AddFun.cut_bot]
  have hi := C.map_sp_lmap_le t hg h hU.good (C.obj Y).good_bot (by
    rw [he, Hom.map_le, Hom.ofDual_drange]
    exact fun _ h => h)
  rw [hb, Hom.map_le] at hi
  let g := v.wrapRHom t (C.obj X) t (C.obj Y) (C.lmap R t f)
  have hd : g.drange = v.dsp t (C.obj X) U := by
    refine eq_of_len_eq ?_ ?_
    · exact hi
    rw [v.len_dsp t hU, hl, DCut.len_def, Hom.ofDual_drange, ← Hom.rk_eq_sub,
      Hom.rk_of_surjective (show Function.Surjective g from hs), v.vol_RL]
  exact (v.wrapR _ _).injective (congrArg OrderDual.ofDual hd.symm)

theorem pktPlaceAPI : PktPlaceAPI where
  jet_localCost hw _ _ _ hP _ _ hR := Literal.jet_localCost hw hP hR
  jet_lmap_surjective C _ _ _ hw _ _ _ hP _ _ hR := onto C hw hP hR
  sp_pkt C _ _ _ hw _ _ _ hP p _ hR t r := by
    obtain ⟨hg,hl,-⟩ := pkt_est C hw (Defined.algebraic _ hP) r
    exact sp_eq C (Literal.jet_good hw hP p r) (Literal.jet_localCost hw hP hR r)
      t (onto C hw hP hR t r) hg (pkt_eq_drange C hw hP p r)
      (hl.trans (unary_rank C _).symm)

end OAI.NumberTheory.BSD.Horiz.Single
