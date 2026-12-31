module

public import OAI.NumberTheory.Langlands.AG.Reliquary
public import OAI.NumberTheory.Langlands.AG.Op.Transport
public import OAI.NumberTheory.Langlands.AG.Excision

/-! Compatibility with operations and certificates. -/

namespace OAI.NumberTheory.Langlands.AG.Reliquary

open _root_.CategoryTheory Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
variable {X X' : Space k} {A : Port X} {B : Port X'} {h : X ⟶ X'}
variable {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

private lemma operations
    [ChowModelAPI k] [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]
    [Good X] [Good X'] [Good A.Z] [Good B.Z]
    (L : Leg p A B h) [Good L.M] :
    ∃ e, Acts L e ∧ (∀ α d, e (α.part d) = (e α).part d) ∧
      ∀ α β, e α = β ↔ α.post L.m L.branch_eq = β.base L.branch_sq := by
  have w : A.f ≫ h = (L.m ≫ L.a) ≫ B.f := by
    rw [← L.branch_eq, Category.assoc, Category.assoc, L.branch_sq.w]
  obtain ⟨e, ep, ea⟩ := Op.equivalence_of_pe L.h_pe L.ma_pe w
  refine ⟨e, ?_, ep, ?_⟩
  · intro Y Y' W W' _ _ t t' a b a' b' q q' g hg eg
    obtain ⟨d, da, db⟩ := q'.exists_lift (a ≫ L.m ≫ L.a) (b ≫ g) (by
      rw [Category.assoc, Category.assoc b, ← w, ← Category.assoc, q.w,
        Category.assoc, eg])
    obtain ⟨hd, eq⟩ := ea q q' hg eg da db
    have gW := BRep.of_good A.f q
    have gW' := BRep.of_good B.f q'
    exact ⟨d, da, db, gW, gW', bequiv_of_model hg, hd, bequiv_of_model hd, eq⟩
  have hm := bequiv_of_model L.m_pe
  have rf := BRep.of_good L.f
  have forward (α : Op A.f) : α.post L.m L.branch_eq = (e α).base L.branch_sq := by
    apply Op.ext
    intro T U _ t v r s y
    obtain ⟨V, a, b, sq⟩ := obtain_pb L.m v
    have q : IsPullback a (b ≫ r) A.f t := by
      rw [← L.branch_eq]
      exact sq.paste_vert s
    have hi : PerfectEquiv p (𝟙 T) := .of_isIso _ _
    have eq := (ea q (s.paste_horiz L.branch_sq) hi (Category.id_comp _)
      (d := b) (by rw [← Category.assoc, ← Category.assoc, sq.w]) (by rw [Category.comp_id])).2 α y
    rw [push_id] at eq
    rw [Op.post_act α hm.proper rf s sq rfl q, Op.base_act, eq]
  intro α β
  obtain ⟨γ, rfl⟩ := e.surjective β
  rw [← forward, e.injective.eq_iff]
  exact (Op.post_bijective rf hm L.branch_eq).injective.eq_iff.symm
variable [ChowCharge k] [ChargeAPI k]

private lemma base_charge {Z W : Space k} {i : Z ⟶ X} {j : W ⟶ X'}
    {f : X' ⟶ X} {g : W ⟶ Z} {s : Set X.Pt} {t : Set X'.Pt}
    (hi : Carries i s) (sq : IsPullback g j i f)
    (st : ptMap f ⁻¹' s = t) (x : WK s) :
    charge j t (WK.pull f st.le x) = (charge i s x).base sq := by
  subst t
  exact (charge_base hi sq x).symm

private lemma post_charge {Z W : Space k} {i : Z ⟶ X} {j : W ⟶ X} {s : Set X.Pt}
    (hi : Carries i s) (hj : Carries j s) (f : Z ⟶ W) (eq : f ≫ j = i) (x : WK s) :
    (charge i s x).post f eq = charge j s x := by
  have ex : WK.enlarge Set.Subset.rfl x = x := by
    induction x using WK.inductionOn <;> simp [*]
  rw [charge_post hi hj f eq Set.Subset.rfl, ex]

variable [Orientation k] [CarrierAPI k] [BranchExcisionAPI k]

omit [ChargeAPI k] in
public lemma sound [Good X] (A : Port X) : A.Sound := by
  have hf := BranchExcisionAPI.proper A.classified.branch
  refine ⟨inferInstance, hf.rep.source, hf, CarrierAPI.carries A.classified.closedImm, fun H => ?_⟩
  have q := A.classified.toIsEnvelope.bijective_pick
  obtain ⟨α, h⟩ := q.surjective (charge A.i _ H)
  exact ⟨α, h.symm, fun _ h' => q.injective (h'.symm.trans h.symm)⟩

variable [FlatBasic k] [ChowModelAPI k] [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]

public lemma transport [Good X] [Good X'] (L : Leg p A B h) :
    ∃ e, Transport L e := by
  have sa := sound A
  have sb := sound B
  have := sa.source
  have := sb.source
  have hf := BranchExcisionAPI.proper L.classified.branch
  have gm := hf.rep.source
  have hm := bequiv_of_model L.m_pe
  obtain ⟨e, ea, ep, eb⟩ := operations L
  refine ⟨e, gm, hf, hm, ea, ep, eb, fun α H => ?_⟩
  have forward {α} (hc : B.Certifies H (e α)) :
      A.Certifies (WK.pull L.v L.support_preimage.le H) α := by
    have ci : Carries L.i A.support :=
      L.support ▸ CarrierAPI.carries L.classified.closedImm
    apply (Op.post_bijective L.classified.closedImm.bproper.rep hm L.mark_eq).injective
    dsimp only
    unfold Port.Certifies at hc
    rw [post_charge sa.mark ci, base_charge sb.mark L.mark_sq L.support_preimage, hc,
      Op.pick_base (e α) _ sb.proper.rep B.classified.diagonal _ L.branch_sq
        L.classified.w L.classifier_sq.w,
      ← (eb α (e α)).mp rfl,
      Op.post_pick α L.classified.w hf.rep L.classified.diagonal hm.proper L.branch_eq
        A.classified.w L.mark_eq]
  refine ⟨forward, fun hc => ?_⟩
  obtain ⟨β, hβ⟩ := (sb.certifies H).exists
  obtain ⟨γ, rfl⟩ := e.surjective β
  have : γ = α := (sa.certifies _).unique (forward hβ) hc
  exact this ▸ hβ

end OAI.NumberTheory.Langlands.AG.Reliquary
