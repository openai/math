module

public import OAI.NumberTheory.Langlands.AG.SpreadAPI
public import OAI.NumberTheory.Langlands.AG.Finite
public import OAI.NumberTheory.Langlands.AG.QcqsMap

/-! # Basic tools for spreading -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.InvSystem
open Space _root_.CategoryTheory Filter

variable {k : Type} [CommRing k] {X Y Z A B C L : Space k}
variable {ι : Type} [Preorder ι] {i j : ι} {s : InvSystem k ι}
variable {π : (i : ι) → L ⟶ s.obj i}

lemma takePB (f : X ⟶ Z) (g : Y ⟶ Z) : ∃ W : Space k, ∃ a : W ⟶ X, ∃ b, IsPullback a b f g :=
  ⟨_, _, _, pb.isPullback f g⟩

/-- Split a base change through an intermediate base. -/
lemma splitPB {f : X ⟶ A} {g : B ⟶ A} {h : C ⟶ A} {p : Y ⟶ B} {q : Z ⟶ C}
    {a : Y ⟶ X} {b : Z ⟶ X} (big : IsPullback a p f g) (sml : IsPullback b q f h)
    (w : B ⟶ C) (e : w ≫ h = g) :
    ∃ l, IsPullback l p q w ∧ l ≫ b = a := by
  subst g
  obtain ⟨l, rfl, t⟩ := sml.exists_lift a (p ≫ w) (by rw [big.w, Category.assoc])
  exact ⟨l, .of_right big t sml, rfl⟩

/-- Eventual property on pullbacks. -/
def Ev (P : MorProp k) (f : X ⟶ s.obj i) : Prop :=
  ∀ᶠ j in atTop, ∀ (a : i ≤ j) ⦃Z : Space k⦄ ⦃b : Z ⟶ X⦄ ⦃r : Z ⟶ s.obj j⦄,
    IsPullback b r f (s.map a) → P r

lemma Ev.of_step [IsDirectedOrder ι] (P : MorProp k) [BaseStable P]
    {f : X ⟶ s.obj i} {g : Y ⟶ s.obj j} {a : i ≤ j} {b : Y ⟶ X}
    (sml : IsPullback b g f (s.map a)) (hg : P g) : Ev P f := by
  refine (eventually_ge_atTop j).mono fun _ e _ _ _ _ big => ?_
  obtain ⟨_, sq, -⟩ := splitPB big sml _ (s.map_trans a e)
  exact BaseStable.base (P := P) hg sq

/-- There is a model of finite presentation with the given property. -/
def Descends (s : InvSystem k ι) (π : (i : ι) → L ⟶ s.obj i) (P : MorProp k)
    (g : Y ⟶ L) : Prop :=
  ∃ (i : ι) (X : Space k) (a : Y ⟶ X) (f : X ⟶ s.obj i),
    IsPullback a g f (π i) ∧ FinitePresentation f ∧ P f

lemma IsAffineLimit.preIso (h : s.IsAffineLimit π) (e : X ≅ L) :
    s.IsAffineLimit (fun i => e.hom ≫ π i) where
  comm a := by rw [Category.assoc, h.comm]
  lift x hx := by
    obtain ⟨y, hy⟩ := h.lift x hx
    exact ⟨e.inv.app y, fun i => by rw [← comp_app, e.inv_hom_id_assoc, hy]⟩
  uniq _ _ eq := app_injective e.hom (h.uniq _ _ eq)
  stage := h.stage
  transition := h.transition

variable [Nonempty ι] [IsDirectedOrder ι] [AffineLimitLaw]

lemma IsAffineLimit.branch (h : s.IsAffineLimit π)
    {p : X ⟶ s.obj i} (hx : QcqsScheme X) {g : Y ⟶ L} {a : Y ⟶ X}
    (m : IsPullback a g p (π i)) :
    ∃ (t : InvSystem k (Set.Ici i)) (ρ : (j : Set.Ici i) → Y ⟶ t.obj j)
      (u : ∀ j, t.obj j ⟶ X),
      t.IsAffineLimit ρ ∧
      (∀ j, ρ j ≫ u j = a) ∧
      (∀ ⦃j j'⦄ (e : j ≤ j'), t.map e ≫ u j = u j') ∧
      ∀ j, ∃ q, IsPullback (u j) q p (s.map j.property) ∧
          IsPullback (ρ j) g q (π j.val) := by
  let e := IsPullback.isoIsPullback _ _ m.flip (pb.isPullback (π i) p)
  have E (j) : (e.hom ≫ h.baseChangeProj p j) ≫ pb.snd _ _ = a :=
    IsPullback.isoIsPullback_hom_snd _ _ m.flip (pb.isPullback (π i) p)
  refine ⟨_, _, _, (h.law.baseChange p hx).preIso e, E, fun _ _ _ => rfl, fun j => ?_⟩
  have sq := (pb.isPullback (s.map j.property) p).flip
  refine ⟨_, sq, .of_right ?_ ?_ sq⟩
  · erw [E, h.comm]; exact m
  · exact (Category.assoc e.hom (pb.fst (π i) p) _).symm.trans
      (congrArg (· ≫ _) (IsPullback.isoIsPullback_hom_fst _ _ _ _))

namespace IsAffineLimit
variable (h : s.IsAffineLimit π) {p : X ⟶ s.obj i} (hx : QcqsScheme X)
  {g : Y ⟶ L} {a : Y ⟶ X}
include h hx

lemma step_lift (m : IsPullback a g p (π i)) {w : A ⟶ B}
    (hw : LocallyFinitePresentation w) (v : Y ⟶ A) (u : X ⟶ B)
    (e : v ≫ w = a ≫ u) :
    ∃ (j : ι) (b : i ≤ j) (Z : Space k) (c : Z ⟶ X) (q : Z ⟶ s.obj j)
      (d : Y ⟶ Z) (l : Z ⟶ A),
      IsPullback c q p (s.map b) ∧ IsPullback d g q (π j) ∧ d ≫ c = a ∧
      d ≫ l = v ∧ l ≫ w = c ≫ u := by
  obtain ⟨t, ρ, r, ht, h1, h2, h3⟩ := h.branch hx m
  obtain ⟨j, b, l, hl, hl'⟩ := (ht.law.approx_lfp hw).lift v (r ⟨i, le_rfl⟩ ≫ u)
    (by rw [← Category.assoc, h1, e])
  obtain ⟨q, sq, sq'⟩ := h3 j
  rw [← Category.assoc, h2] at hl'
  exact ⟨j, j.property, _, _, _, _, _, sq, sq', h1 j, hl, hl'⟩

lemma step_eq (m : IsPullback a g p (π i)) {w : A ⟶ B}
    (hw : LocallyFinitePresentation w) (u v : X ⟶ A) (e : u ≫ w = v ≫ w)
    (eq : a ≫ u = a ≫ v) :
    ∃ (j : ι) (b : i ≤ j) (Z : Space k) (c : Z ⟶ X) (q : Z ⟶ s.obj j),
      IsPullback c q p (s.map b) ∧ c ≫ u = c ≫ v := by
  obtain ⟨t, ρ, r, ht, h1, h2, h3⟩ := h.branch hx m
  obtain ⟨j, b, hj⟩ := (ht.law.approx_lfp hw).uniq (r ⟨i, le_rfl⟩ ≫ u) (_ ≫ v)
    (by rw [Category.assoc, Category.assoc, e])
    (by rw [← Category.assoc, ← Category.assoc, h1, eq])
  obtain ⟨q, sq, -⟩ := h3 j
  rw [← Category.assoc, ← Category.assoc, h2] at hj
  exact ⟨j, j.property, _, _, _, sq, hj⟩

end IsAffineLimit

section Relative

variable (P : MorProp k)
variable (h : s.IsAffineLimit π) {p : X ⟶ s.obj i}
include h

/-- Spread a property of arrows over a given model. -/
lemma step_relative (hp : Spreads k P) (hx : QcqsScheme X)
    {g : Y ⟶ L} {a : Y ⟶ X} (m : IsPullback a g p (π i))
    {f : A ⟶ X} (hf : FinitePresentation f) {b : B ⟶ A} {l : B ⟶ Y}
    (r : IsPullback b l f a) (hl : P l) :
    ∃ (j : ι) (d : i ≤ j) (Z : Space k) (c : Z ⟶ X) (q : Z ⟶ s.obj j)
      (C : Space k) (v : C ⟶ A) (w : C ⟶ Z),
      IsPullback c q p (s.map d) ∧ IsPullback v w f c ∧ P w := by
  obtain ⟨t, ρ, u, ht, h1, h2, h3⟩ := h.branch hx m
  let o : Set.Ici i := ⟨i, le_rfl⟩
  obtain ⟨_, v, w, r₀⟩ := takePB f (u o)
  obtain ⟨_, s₀, -⟩ := splitPB r r₀ _ (h1 o)
  obtain ⟨j, d, hj⟩ := ((eventually_ge_atTop o).and (hp ht (hf.base r₀) s₀ hl)).exists
  obtain ⟨_, v', _, sj⟩ := takePB w (t.map d)
  have rj := sj.paste_horiz r₀
  rw [h2] at rj
  obtain ⟨_, sq, -⟩ := h3 j
  exact ⟨j, j.property, _, _, _, _, _, _, sq, rj, hj d sj⟩

end Relative

omit [Nonempty ι] [IsDirectedOrder ι] [AffineLimitLaw] in
lemma IsAffineLimit.source (h : s.IsAffineLimit π) {f : X ⟶ s.obj i}
    (hf : FinitePresentation f) : QcqsScheme X := by
  have := h.stage i
  exact hf.qcqsMap.scheme

lemma spreads_isIso : Spreads k (fun f => IsIso f) := by
  intro _ _ _ _ s L π h i X f hf Y a g m hg
  obtain ⟨j, d, b, hb, hf'⟩ := (h.law.approx_lfp hf.1).lift (inv g ≫ a) (𝟙 (s.obj i))
    (by rw [Category.assoc, m.w, IsIso.inv_hom_id_assoc, Category.comp_id])
  rw [Category.comp_id] at hf'
  obtain ⟨Z, c, q, sq⟩ := takePB f (s.map d)
  obtain ⟨u, r, e⟩ := splitPB m sq _ (h.comm d)
  -- After refinement c=q≫b, so q is iso.
  obtain ⟨j', d', _, c', q', sq', eq⟩ := h.step_eq (h.source (hf.base sq)) r hf.1 c (q ≫ b)
    (by rw [sq.w, Category.assoc, hf']) (by rw [e, ← Category.assoc, r.w, Category.assoc, hb,
      IsIso.hom_inv_id_assoc])
  rw [← Category.assoc, sq'.w, Category.assoc] at eq
  have pb := sq'.paste_horiz sq
  obtain ⟨v, v₁, v₂⟩ :=
    pb.exists_lift (s.map d' ≫ b) (𝟙 _) (by rw [Category.assoc, hf', Category.id_comp])
  rw [s.map_trans] at pb
  apply Ev.of_step (fun f => IsIso f) pb
  exact ⟨v, pb.hom_ext (by rw [Category.assoc, v₁, Category.id_comp, eq])
    (by rw [Category.assoc, v₂, Category.comp_id, Category.id_comp]), v₂⟩

section Compare
variable (h : s.IsAffineLimit π) {g : Z ⟶ L} {p : X ⟶ s.obj i} {q : Y ⟶ s.obj j}
  {a : Z ⟶ X} {b : Z ⟶ Y}
include h

private lemma compare_high (hx : FinitePresentation p) (hy : FinitePresentation q)
    (x : IsPullback a g p (π i)) (y : IsPullback b g q (π j)) (e : j ≤ i) :
    ∃ (k' : ι) (d : i ≤ k') (C : Space k) (r : C ⟶ s.obj k')
      (u : C ⟶ X) (v : C ⟶ Y) (c : Z ⟶ C),
      IsPullback u r p (s.map d) ∧ IsPullback v r q (s.map (e.trans d)) ∧
      IsPullback c g r (π k') ∧ c ≫ u = a ∧ c ≫ v = b := by
  obtain ⟨n, d, A, u, r, c, v, m, t, eu, ev, w⟩ := h.step_lift (h.source hx) x hy.1 b (p ≫ s.map e)
    (by rw [y.w, ← Category.assoc, x.w, Category.assoc, h.comm])
  rw [← Category.assoc, m.w, Category.assoc, s.map_trans] at w
  obtain ⟨B, v₁, p₁, m₁⟩ := takePB q (s.map (e.trans d))
  obtain ⟨l, rfl, rfl⟩ := m₁.exists_lift v r w
  have fp₁ := hy.base m₁
  have fl := (hx.base m).of_comp fp₁.finiteType.1 fp₁.3
  have t₁ : IsPullback (c ≫ l) g p₁ (π n) :=
    .of_right (by rw [Category.assoc, ev, h.comm]; exact y)
      (by rw [Category.assoc, t.w]) m₁
  have t₀ : IsPullback c (𝟙 _) l (c ≫ l) :=
    .of_bot (by rw [Category.id_comp]; exact t) (Category.id_comp _).symm t₁
  obtain ⟨k', d', _, c₁, q₁, C, u₁, l₁, sq, sq', il₁⟩ :=
    step_relative _ h spreads_isIso (h.source fp₁) t₁ fl t₀ inferInstance
  change IsIso l₁ at il₁
  have sa := sq'.paste_vert sq
  have sb : IsPullback (u₁ ≫ l) (l₁ ≫ q₁) p₁ (s.map d') := by
    rw [sq'.w]
    exact sq.of_iso (asIso l₁).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp)
      (by simp) (by simp) (by simp)
  obtain ⟨z, t', ez⟩ := splitPB t sa _ (h.comm d')
  have qx := sa.paste_horiz m
  have qy := sb.paste_horiz m₁
  rw [s.map_trans] at qx qy
  exact ⟨_, d.trans d', _, _, _, _, _, qx, qy, t', by rw [← Category.assoc, ez, eu],
    by rw [Category.assoc u₁, ← Category.assoc, ez, ev]⟩

/-- Two fp models have a common refinement. -/
lemma IsAffineLimit.compare (hx : FinitePresentation p) (hy : FinitePresentation q)
    (x : IsPullback a g p (π i)) (y : IsPullback b g q (π j)) :
    ∃ (k' : ι) (d : i ≤ k') (e : j ≤ k') (C : Space k) (r : C ⟶ s.obj k')
      (u : C ⟶ X) (v : C ⟶ Y) (c : Z ⟶ C),
      IsPullback u r p (s.map d) ∧ IsPullback v r q (s.map e) ∧
      IsPullback c g r (π k') ∧ c ≫ u = a ∧ c ≫ v = b := by
  obtain ⟨_, d, e⟩ := exists_ge_ge i j
  obtain ⟨_, _, _, m⟩ := takePB p (s.map d)
  obtain ⟨_, t, rfl⟩ := splitPB x m _ (h.comm d)
  obtain ⟨_, d', _, _, _, _, _, m', n', t', e', f⟩ := compare_high h (hx.base m) hy t y e
  have := m'.paste_horiz m
  rw [s.map_trans] at this
  exact ⟨_, _, _, _, _, _, _, _, this, n', t', by rw [← Category.assoc, e'], f⟩

lemma Descends.ev (P : MorProp k) [BaseStable P]
    (hx : FinitePresentation p) (x : IsPullback a g p (π i))
    (d : Descends s π P g) : Ev P p := by
  obtain ⟨_, _, _, _, y, hy, hP⟩ := d
  obtain ⟨_, _, _, _, _, _, _, _, m, n, -⟩ := h.compare hx hy x y
  exact Ev.of_step P m (BaseStable.base (P := P) hP n)

omit [AffineLimitLaw] in
lemma Spreads.descends (P : MorProp k) (hp : Spreads k P) (hg : P g)
    (d : Descends s π (fun _ => True) g) : Descends s π P g := by
  obtain ⟨j, _, _, f, m, fp, -⟩ := d
  obtain ⟨_, e, he⟩ := ((eventually_ge_atTop j).and (hp h fp m hg)).exists
  obtain ⟨_, _, _, r⟩ := takePB f (s.map e)
  obtain ⟨_, t, -⟩ := splitPB m r _ (h.comm e)
  exact ⟨_, _, _, _, t, fp.base r, he e r⟩

end Compare
end OAI.NumberTheory.Langlands.AG.InvSystem
