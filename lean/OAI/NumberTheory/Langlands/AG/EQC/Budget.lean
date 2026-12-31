module

public import OAI.NumberTheory.Langlands.AG.EQC.Exterior
public import OAI.NumberTheory.Langlands.AG.Equiv
public import OAI.NumberTheory.Langlands.AG.WeakCut
import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic

/-!
# Budgets for equivariant bundles

A positivity certificate controlling determinants of all quotients after
arbitrary pullback to perfect groupoids. We keep track separately of a
rational class `c` providing actual sections (after taking powers), and
the more flexible amount of funding, expressed in the weak cone.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.EQC

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

/-- Budget for `M`: a rational class which buys the determinant of
any quotient. We require trivial determinant for `M` itself. -/
structure Budget (M : EQC G) (c : EPicR G) : Prop where
  rank : ∃ n : ℕ, M.val.HasRank n
  det {n : ℕ} (hM : M.val.HasRank n) : EPicR.cls (M.det hM) = 0
  rational : RealCoeff.Rational c
  weak : c ∈ G.weak
  quot {Y : Space k} {H : GD Y} [PerfectLocal p Y] [PerfectLocal p H.arr] {x}
    (hx : H.PrincipalPoint x)
    {f} (F : GD.Map H G f) {n : ℕ} {Q : EQC H} (hQ : Q.val.HasRank n)
    (q : (pull F).obj M ⟶ Q) (hq : QC.Surjective q.hom) :
    ∃ U, x ∈ U ∧ EPicR.Shade (EPicR.pull F c + EPicR.cls (Q.det hQ)) U


/-- `K` funds `M` with margin `δ`, i.e. it pays for that fraction
of some budget for `M`. -/
def Funds (M : EQC G) (K : EPicR G) (δ : ℝ) : Prop :=
  ∃ c, M.Budget p c ∧ K - δ • c ∈ G.weak

variable {p} {M M' : EQC G} {c K K' : EPicR G} {δ : ℝ}

section empty
variable (e : ∀ ⦃A⦄, X A → Subsingleton A)

include e
lemma iso_empty (M M' : EQC G) : Nonempty (M ≅ M') := by
  have sub (Q : EQC G) {A} (x : X A) (u v : Q.val.obj x) : u = v := by
    have := e x
    rw [← one_smul A u, ← one_smul A v, Subsingleton.elim (1 : A) 0, zero_smul, zero_smul]
  exact ⟨{
    hom := ⟨0, fun _ _ => sub M' ..⟩
    inv := ⟨0, fun _ _ => sub M ..⟩
    hom_inv_id := hom_ext (QC.hom_ext fun _ _ _ => sub M ..)
    inv_hom_id := hom_ext (QC.hom_ext fun _ _ _ => sub M' ..) }⟩

end empty

lemma det_cls_unique {n m : ℕ} (h : M.val.HasRank n) (h' : M.val.HasRank m) :
    (M.det h).cls = (M.det h').cls := by
  by_cases e : n = m
  · cases e; rfl
  apply (ELine.cls_eq_iff ..).mpr
  apply iso_empty
  intro A x
  exact (subsingleton_or_nontrivial A).resolve_right
    (fun _ => e ((h x).unique (h' x)))

lemma Budget.pull (h : M.Budget p c) {f} (F : GD.Map H G f) :
    ((pull F).obj M).Budget p (EPicR.pull F c) where
  rank := h.rank.imp fun _ hn => hn.pull f
  det hn := by
    obtain ⟨_, hm⟩ := h.rank
    rw [EPicR.cls,det_cls_unique hn (hm.pull f)]
    change EPicR.cls ((M.det hm).pull F) = _
    rw [← EPicR.pull_cls, h.det, map_zero]
  rational := h.rational.map _
  weak := GD.weak_pull F h.weak
  quot hx _ a _ _ hQ q hq := by
    rw [← EPicR.pull_comp]
    exact h.quot hx _ hQ q hq

lemma Funds.pull (h : M.Funds p K δ) {f} (F : GD.Map H G f) :
    ((pull F).obj M).Funds p (EPicR.pull F K) δ := by
  obtain ⟨c, b, h⟩ := h
  refine ⟨_, b.pull F, ?_⟩
  rw [← map_smul, ← map_sub]
  exact GD.weak_pull F h

lemma Funds.mono (h : M.Funds p K δ) (hK : K' - K ∈ G.weak) :
    M.Funds p K' δ := by
  obtain ⟨c, b, h⟩ := h
  exact ⟨_, b, (sub_add_sub_cancel K' K _).symm ▸ G.weak.add_mem hK h⟩


lemma Funds.smaller (h : M.Funds p K δ) {δ' : ℝ} (hδ : δ' ≤ δ) :
    M.Funds p K δ' := by
  obtain ⟨c, b, h⟩ := h
  have s := G.weak.smul_mem (sub_nonneg.mpr hδ) b.weak
  rw [sub_smul] at s
  exact ⟨_, b, (sub_add_sub_cancel K _ _).symm ▸ G.weak.add_mem h s⟩

lemma Funds.weak (h : M.Funds p K δ) (hδ : 0 ≤ δ) : K ∈ G.weak := by
  obtain ⟨c, _, h⟩ := h.smaller hδ
  simpa only [zero_smul, sub_zero] using h

lemma Budget.iso (h : M.Budget p c) (e : M ≅ M') : M'.Budget p c where
  rank := h.rank.imp fun _ hm _ x =>
    (hm x).equiv (QC.appEquiv ((forget G).mapIso e) x)
  det {n} hn := by
    have hm : M.val.HasRank n := fun _ x =>
      (hn x).equiv (QC.appEquiv ((forget G).mapIso e.symm) x)
    rw [EPicR.cls, ← det_congr e hm hn]; exact h.det hm
  rational := h.rational
  weak := h.weak
  quot hx _ F _ _ hQ q hq :=
    h.quot hx F hQ ((EQC.pull F).map e.hom ≫ q)
      ((QC.Surjective.of_isIso ((forget _).map ((EQC.pull F).map e.hom))).comp hq)

lemma Funds.iso (h : M.Funds p K δ) (e : M ≅ M') : M'.Funds p K δ := by
  obtain ⟨c,b,h⟩ := h
  exact ⟨_, b.iso e, h⟩

end OAI.NumberTheory.Langlands.AG.EQC
