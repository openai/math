module

public import OAI.NumberTheory.BSD.C13.Renew.Rays
public import OAI.NumberTheory.BSD.C12.Test.DegreeAPI
public import OAI.NumberTheory.BSD.C12.Gram.Pool
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
public import OAI.NumberTheory.BSD.C06.XP.Stage
public import OAI.NumberTheory.BSD.C06.XP.Existence
import OAI.NumberTheory.BSD.C12.Gram.Split
import OAI.NumberTheory.BSD.C12.BLex.BoxJoin
import OAI.NumberTheory.BSD.C12.BLex.Reassociate

/-!
# Assembling the horizontal bank

Semistability uses the clone principle with copies on fresh spare axes.
Reference orientations are preserved on adding any number of horizontal
factors to a pair, by the Euler probe formula with the spectator product of
base rank one and mass zero. Vertical moment pricing on arbitrary layouts
only needs singleton and pair scores: peel off the other spectators from
the external product, then combine using the lamp Gram formula.
-/

open scoped Quaternion RealInnerProductSpace
open MeasureTheory

section
open OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.C13.Lamp

variable {G : PhaseGroup} (l : Lamp) (P : Profile G) {E : Geo} {A : AC}

theorem score_eq_integral (F : BLex (widthChart E l.scope) A)
    (he : ∀ i ∈ l.scope, i.color = .E)
    {r c : ℝ} (hm : r = c * P.mass)
    (hl : r * F.pair l.lam.row l.lam.row = c * P.comass)
    (hx : ∀ i ∈ l.refs, r * F.pair l.lam.row i.row =
      c * ∫ z, ⟪z.mark, qb (l.mark i)⟫ ∂((LayerLaw.haar G).project P))
    (hr : ∀ i ∈ l.refs, ∀ j ∈ l.refs,
      F.pair i.row j.row = if l.mark i = l.mark j then 1 else 0)
    {W : Width} (hw : W.In l.scope) :
    r * F.score W = c * ∫ z, l.g z.mark W ∂((LayerLaw.haar G).project P) := by
  have pair (i : Axis) (hi : i ∈ l.scope) (j : Axis) (hj : j ∈ l.scope) :
      r * F.pair i.row j.row =
      c * ∫ z, ⟪l.vec z.mark i, l.vec z.mark j⟫ ∂((LayerLaw.haar G).project P) := by
    simp only [scope, Finset.mem_union, Finset.mem_singleton] at hi hj
    rcases hi with rfl|hi <;> rcases hj with rfl|hj
    · simp only [hl, vec_lam, real_inner_self_eq_norm_sq, Z.norm_mark, Z.rho_sq]
      rw [← LayerLaw.comass_haar]
      rfl
    · simp only [hx j hj, vec_lam, l.vec_ref _ hj]
    · rw [F.pair_comm]
      simp only [hx i hi, vec_lam, l.vec_ref _ hi,
        real_inner_comm (qb (l.mark i))]
    · simp only [hr i hi j hj, hm, l.vec_ref _ hi, l.vec_ref _ hj, integral_const,
        qb.inner_eq_ite, smul_eq_mul, LayerLaw.project_real_univ,
        LayerLaw.mass_haar, mul_assoc]
  have cv (i : Axis) : Continuous fun z : Z G => l.vec z.mark i :=
    (continuous_apply i).comp (l.continuous_vec.comp Z.continuous_mark)
  have integrab (i j : Axis) : Integrable
      (fun z => (W i j).re * ⟪l.vec z.mark i, l.vec z.mark j⟫) ((LayerLaw.haar G).project P) := by
    apply IntegrableOn.integrable_of_ae_notMem_eq_zero (s := tsupport P)
    · exact (continuous_const.mul ((cv i).inner (cv j))).continuousOn.integrableOn_compact
        P.compact
    filter_upwards [(LayerLaw.haar G).ae_project P] with z hz
    exact fun h' => (h' (subset_tsupport P hz.ne')).elim
  simp only [F.score_sum_real he, g, gram_eq_sum _ hw]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => integrab i j)),
      Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ (fun j _ => integrab i j), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mul_left_comm, pair i hi j hj, integral_const_mul, mul_left_comm]

end OAI.NumberTheory.BSD.C13.Lamp
end

namespace OAI.NumberTheory.BSD.C13.Rays
open BSD.Mixed

variable {X : Case} {S : ArithSys} {F : Seed X S} {P : Probes X.E S.A.N}
variable {u v w : Scope}
local notation "BLL" u:arg => BLex (widthChart X.E u) S.A

/-! ## Atom data and semistability -/

lemma same_left {i j : Axis} (hij : i ≠ j) :
    FParts₂ ({i} : Scope) {j} ({i} ∪ {j}) := .of_disjoint (by simpa using hij)

lemma atom_line (h : Rays P F) (hu : Uniform u .E) {i} (hi : i ∈ u) :
    (F.atom i).IsLine S.k :=
  h.line i (hu.1 hi) (hu.2 hi)

lemma atom_self (h : Rays P F) {i : Axis} (ci : i.color = .E) (di : i.div = true) :
    (F.atom i).pair i.row i.row = ⟪vec X i, vec X i⟫ := by
  rw [h.norm i ci di, inner_vec, ite_eq_left rfl]

lemma fresh (X : Case) (i : Axis) (t : Scope) :
    ∃ j ∉ t, (j.color = .E ∧ j.div = true) ∧ vec X j = vec X i := by
  obtain ⟨m, hm⟩ := exists_fresh_spare X (label X i).1 (label X i).2 t
  exact ⟨_, hm, ⟨color_spare .., div_spare ..⟩, vec_eq (label_spare ..)⟩

section
variable [LexCogenAPI] [LexMod.XPAPI] [LexMod.XPStageAPI]

lemma atom_pair (hp : P.DegreeRules S.k) (h : Rays P F)
    {i j : Axis} (ci : i.color = .E) (di : i.div = true)
    (cj : j.color = .E) (dj : j.div = true) (hij : i ≠ j) :
    ((F.atom i).box ({i} ∪ {j}) (F.atom j)).pair i.row j.row = ⟪vec X i, vec X j⟫ := by
  have hb := (h.line i ci di).box (h.line j cj dj) (same_left hij)
  rw [← hp.dH_entry_re hb (by simp) (by simp) di dj (ci.trans cj.symm)]
  change (P.pair (F.atom i) (F.atom j)).re = _
  rw [h.pair i j ci di cj dj hij, inner_vec]
  generalize label X i = a, label X j = b
  cases a; cases b
  split
  · rename_i e
    rw [← Quaternion.inner_def, qb.inner_eq_ite]
    dsimp only at e
    simp only [Prod.mk.injEq, e, true_and]
  · rename_i e
    rw [ite_eq_right (fun h => e (congrArg Prod.fst h))]
    rfl

/-- Outputs of the pool/semistability argument. -/
structure Yard (P : Probes X.E S.A.N) (F : Seed X S) : Prop extends Rays P F where
  probes : P.DegreeRules S.k
  aux {u : Scope} (hu : Uniform u .E) : (F.aux u).IsLine S.k
  bank : ∃ B : Bank X S, B.toSeed = F

lemma yard [BLex.ScoreAPI] [BLex.PoolAPI] (hp : P.DegreeRules S.k) (h : Rays P F) :
    Yard P F := by
  let axis := fun i : Axis => i.color = .E ∧ i.div = true
  have H : BLex.Lines S.k axis F.atom (vec X) :=
    ⟨fun _ hi => hi.symm,
     fun i hi => h.line i hi.1 hi.2,
     fun _ hi => h.atom_self hi.1 hi.2,
     fun _ _ hi hj => h.atom_pair hp hi.1 hi.2 hj.1 hj.2⟩
  have ok {u} (hu : Uniform u .E) (i) (hi : i ∈ u) : axis i :=
    ⟨hu.1 hi, hu.2 hi⟩
  exact ⟨h, hp, fun hu => H.boxes (ok hu),
    ⟨⟨F, fun hu _ hw => H.semi (ok hu) (fun i _ => fresh X i) hw,
         fun hu _ _ => (H.boxes (ok hu)).rank_eval _⟩, rfl⟩⟩

end

namespace Yard

/-! ## External products on an initial factor and a bank -/

lemma erase {u : Scope} {i} (hi : i ∈ u) :
    FParts₂ {i} (u.erase i) u :=
  ⟨by simp, by rw [Finset.singleton_union, Finset.insert_erase hi]⟩

lemma parts (p : FParts₂ u v w) {j} (hj : j ∈ v) :
    FParts₂ u {j} (u ∪ {j}) ∧ FParts₂ (u ∪ {j}) (v.erase j) w := by
  have h := (erase hj).swap.assoc p.swap
  rw [Finset.union_comm] at h
  exact ⟨h.1.swap, h.2.swap⟩

section
variable [BLex.ScoreAPI]

lemma dH_left (hp : P.DegreeRules S.k) (p : FParts₂ u v w)
    {B : BLL u} {C : BLL v} {H : BLL w}
    (hb : B.IsLine S.k) (hc : C.IsLine S.k) (x : BLex.IsBox₂ B C H)
    {i j} (hi : i ∈ u) (hj : j ∈ u) :
    (P.dH H 0).entry i j = (P.dH B 0).entry i j := by
  have a := hp.dH_box_left x p hb.regular hc.regular .zero .zero hi hj
  rwa [hc.rankEuler, hc.degreeEuler, map_zero, one_smul, zero_smul, add_zero, add_zero] at a

end

variable [LexCogenAPI] [LexMod.XPAPI] [LexMod.XPStageAPI]

lemma box0 (h : Yard P F) (hu : Uniform u .E) :
    Nonempty (BLex.IsBox (fun i : u => F.atom i.val) (F.aux u)) :=
  ⟨((FParts.singletons _).canBBox S.k
    (fun i : u => (h.atom_line hu i.property).linear)).isBox⟩

lemma peel0 (h : Yard P F) (hu : Uniform u .E) {i} (hi : i ∈ u) :
    Nonempty (BLex.IsBox₂ (F.atom i) (F.aux (u.erase i)) (F.aux u)) := by
  have hv := hu.mono (erase hi).right
  obtain ⟨x⟩ := h.box0 hu
  obtain ⟨z⟩ := h.box0 hv
  exact ⟨x.peel (erase hi) z (h.atom_line hu hi).linear (h.aux hv).linear (h.aux hu).linear⟩

lemma diag_aux [BLex.ScoreAPI] (h : Yard P F) (hu : Uniform u .E) {i} (hi : i ∈ u) :
    (P.dH (F.aux u) 0).entry i i = 1 := by
  obtain ⟨x⟩ := h.peel0 hu hi
  have ha := h.atom_line hu hi
  have i1 := Finset.mem_singleton_self i
  rw [dH_left h.probes (erase hi) ha (h.aux (hu.mono (erase hi).right)) x i1 i1,
    h.probes.dH_diag_entry ha.regular .zero i1 (hu.2 hi), ha.degreeEuler_grad,
    ← BLex.pair_self_axis, h.norm i (hu.1 hi) (hu.2 hi), Quaternion.coe_one]

variable [AG.stage.GradeAPI] [AG.stage.SetupAPI] [LexMod.XPUpgradeAPI] [AG.EncodeAPI] [MarkAPI]

/-- Peel the j-th ray out of the bank and couple it with B. -/
lemma peel (h : Yard P F) (p : FParts₂ u v w) (hv : Uniform v .E)
    {B : BLL u} {H : BLL w} (hb : B.IsLinear S.k)
    (x : BLex.IsBox₂ B (F.aux v) H) {j} (hj : j ∈ v) :
    Nonempty (BLex.IsBox₂ (B.box (u ∪ {j}) (F.atom j)) (F.aux (v.erase j)) H) := by
  obtain ⟨y⟩ := h.peel0 hv hj
  obtain ⟨q, r⟩ := parts p hj
  have a : LexMod.BoxAssoc u {j} (v.erase j) (u ∪ {j}) v w :=
    ⟨q, erase hj, r, p⟩
  exact ⟨a.assocLeftB (q.canBBox _ hb (h.atom_line hv hj).linear).isBox y x⟩

variable [BLex.ScoreAPI]

/-- Pair with a ray, unaffected by the other spectators. -/
lemma pair_right (h : Yard P F) (p : FParts₂ u v w)
    (hv : Uniform v .E) {B : BLL u} {H : BLL w} (hb : B.IsLinear S.k) (hex : B.Exact)
    (x : BLex.IsBox₂ B (F.aux v) H) {i j} (hi : i ∈ u) (hj : j ∈ v) :
    H.pair i.row j.row = (B.box (u ∪ {j}) (F.atom j)).pair i.row j.row := by
  obtain ⟨y⟩ := h.peel p hv hb x hj
  obtain ⟨q, r⟩ := parts p hj
  have hr := h.aux (hv.mono (erase hj).right)
  have hj := h.atom_line hv hj
  have hl := (q.canBBox _ hb hj.linear).isBox.box_exact q hex hj.exact
  apply (y.agree_left r hl hr.exact hr.rank_pos).row
  · exact q.left hi
  · exact q.right (Finset.mem_singleton_self _)

/-! ## Oriented readings -/

lemma pair_aux (h : Yard P F) (hu : Uniform u .E) {i j} (hi : i ∈ u) (hj : j ∈ u)
    (hij : i ≠ j) :
    (P.dH (F.aux u) 0).entry i j = P.pair (F.atom i) (F.atom j) := by
  obtain ⟨x⟩ := h.peel0 hu hi
  have ha := h.atom_line hu hi
  have hu' := hu.mono (erase hi).right
  have hj' := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  obtain ⟨y⟩ := h.peel (erase hi) hu' ha.linear x hj'
  obtain ⟨q, r⟩ := parts (erase hi) hj'
  exact dH_left h.probes r (ha.box (h.atom_line hu hj) q)
    (h.aux (hu'.mono (erase hj').right)) y (q.left (by simp)) (q.right (by simp))

variable {d : ℕ} (L : Layout X d)

lemma oriented (h : Yard P F) {i j} (hi : i ∈ L.refs) (hj : j ∈ L.refs) :
    (P.dH (F.aux L.refs) 0).entry i j = qb (tag X i) * star (qb (tag X j)) := by
  have u := L.refs_uniform
  by_cases e : i = j
  · subst j
    rw [h.diag_aux u hi, qb_mul_star_qb]
  · rw [h.pair_aux u hi hj e, h.pair i j (u.1 hi) (u.2 hi) (u.1 hj) (u.2 hj) e,
      L.label_ref hi, L.label_ref hj, ite_eq_left rfl]

lemma dot (h : Yard P F) {i j} (hi : i ∈ L.refs) (hj : j ∈ L.refs) :
    (F.aux L.refs).pair i.row j.row = if tag X i = tag X j then 1 else 0 := by
  have u := L.refs_uniform
  rw [← h.probes.dH_entry_re (h.aux u) hi hj (u.2 hi) (u.2 hj)
        ((u.1 hi).trans (u.1 hj).symm),
    h.oriented L hi hj, ← Quaternion.inner_def, qb.inner_eq_ite]

theorem supports (h : Yard P F) : Supports P F where
  bank := h.bank
  refs d L i q := by
    rw [h.oriented L (L.parts_refs.right (L.extra_mem q)) (L.parts_refs.left (L.mu_mem i)),
      L.tag_extra, L.tag_mu, qb_zero, star_one, mul_one]
  diag _ L _ hi := h.diag_aux L.refs_uniform hi
  moment L D V lin ex pos r c hm hl hx _ hw := by
    have hu := L.refs_uniform
    have ha := h.aux hu
    let x := (L.parts_free.canBBox _ lin ha.linear).isBox
    have left := x.agree_left L.parts_free ex ha.exact ha.rank_pos
    have right := x.agree_right L.parts_free ex ha.exact pos
    have hm' := Finset.mem_singleton_self (lam X)
    apply L.lamp.score_eq_integral D _ _ hm _ _ _ hw
    · exact fun _ hi => L.stage_uniform.1 (L.parts_stage'.right hi)
    · exact (congrArg (r * ·) (left.row hm' hm')).trans hl
    · intro i hi
      exact (congrArg (r * ·) (h.pair_right L.parts_free hu lin ex x hm' hi)).trans (hx i hi)
    · intro i hi j hj
      exact (right.row hi hj).trans (h.dot L hi hj)

end Yard

end OAI.NumberTheory.BSD.C13.Rays

namespace OAI.NumberTheory.BSD.C13

public theorem raysAPI
    [Probes.DegreeAPI] [BLex.PoolAPI] [BLex.ScoreAPI]
    [LexCogenAPI] [LexMod.XPAPI] [LexMod.XPStageAPI] [LexMod.XPUpgradeAPI]
    [AG.stage.GradeAPI] [AG.stage.SetupAPI] [AG.EncodeAPI] [MarkAPI] : RaysAPI where
  supports hp h := (h.yard hp.degree).supports

end OAI.NumberTheory.BSD.C13
