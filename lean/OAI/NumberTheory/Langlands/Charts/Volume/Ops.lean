module

public import OAI.NumberTheory.Langlands.SeamPPRank

/-!
# Linear operations on expressions

We construct charts, projection (by split epimorphism), restriction along the right
summand, transport, and block sum as PP expressions. We also calculate the initial
volume on chart projections and its behavior under grading.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Charts.Volume
open scoped Ac

universe u
variable {C : Ac.{u}} [Tensor C] [Rows C] {H : Charts C} {V : H.Volume}
  {A B D E : Row C}

variable (V)

theorem val_fst (h : A.Same B) (x : H A) (y : H B) :
    V.val (H.sum h x y) (.fst h) = V.val x (.refl _) := by
  apply le_antisymm
  · exact V.pre (V.theory.fst ..) _ _ (Mor.seq_aid _).symm
  · exact V.pre (V.theory.inl ..) _ _ (bip.inl_fst ..).symm

/-- Present a projected chart: the equations are dummy variables. -/
def Pres.projected (x : H A) (p : A.Proj B) : V.Pres B where
  src := (Row.Same.refl A).sum
  eqn := A
  x := H.sum .rfl x x
  same := p.same
  π := (.refl _ : A.Proj A).sum p _ _

theorem has_projected (x : H A) (p : A.Proj B) (M : V.Model) (b) :
    (Pres.projected V x p).has M b ↔ ∃ a ∈ M.interp x, M.act p.hom a = b := by
  unfold Pres.projected
  simp only [Pres.has, rc_chase, pp_chase]
  simp only [M.pair_interp_sum]
  constructor
  · rintro ⟨_, a, ⟨_, ha⟩, _, e⟩; exact ⟨a, ha, e⟩
  · rintro ⟨a, ha, e⟩; exact ⟨0, a, ⟨zero_mem _, ha⟩, rfl, e⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem vol_projected (x : H A) (p : A.Proj B) :
    (Pres.projected V x p).vol = V.val x p := by
  simp only [Pres.projected, Pres.vol, Pres.equation, V.sum]
  rw [← val_fst V .rfl x x]
  refine (sub_eq_iff_eq_add').mpr ?_
  congr 2
  apply Row.Proj.ext
  simp [rc_chase]

/-- A chart as term. -/
def chart (x : H A) := (Pres.projected V x (.refl A)).term

instance : Zero (V.Term A) := ⟨V.chart (H.origin A)⟩

@[simp] theorem chart_origin (A : Row C) : V.chart (H.origin A) = 0 := rfl

@[rc_chase] theorem has_chart (x : H A) (M : V.Model) (a) :
    (V.chart x).has M a ↔ a ∈ M.interp x := by
  simp [chart, Term.has_term, has_projected, rc_chase]

@[simp] theorem vol_chart (x : H A) : vol (V.chart x) = V.val x (.refl A) := by
  rw [chart, vol_term, vol_projected]

@[simp] theorem vol_zero (A : Row C) : vol (0 : V.Term A) = 0 := by
  rw [← chart_origin, vol_chart, V.origin]

variable {V}

attribute [rc_chase] iff_self Term.eq_iff Term.le_iff Term.zero_has Term.has_neg

def Pres.map (p : V.Pres A) (f : A.Proj B) : V.Pres B where
  src := p.src
  eqn := p.eqn
  x := p.x
  same := p.same.trans f.same
  π := p.π.seq ((Row.Proj.refl _).sum f _ _)

theorem Pres.has_map (p : V.Pres A) (f : A.Proj B) (M : V.Model) (b) :
    (p.map f).has M b ↔ ∃ a, p.has M a ∧ M.act f.hom a = b := by
  unfold map
  simp only [has, rc_chase, pp_chase]
  constructor
  · rintro ⟨v, hv, e, u⟩
    exact ⟨_, ⟨v, hv, e, rfl⟩, u⟩
  · rintro ⟨_, ⟨v, hv, e, rfl⟩, u⟩
    exact ⟨v, hv, e, u⟩

/-- Project along a split epi. -/
def proj (f : A.Proj B) (x : V.Term A) := (x.rep.map f).term

@[rc_chase] theorem has_proj (f : A.Proj B) (x : V.Term A) (M : V.Model) (b) :
    (proj f x).has M b ↔ ∃ a, x.has M a ∧ M.act f.hom a = b := by
  simp [proj, Term.has_term, Pres.has_map]

@[simp] theorem Pres.term_map (p : V.Pres A) (f : A.Proj B) :
    (p.map f).term = proj f p.term := by
  simp only [rc_chase, Term.has_term, has_map]

set_option backward.isDefEq.respectTransparency.types false in
theorem vol_proj (p : V.Pres A) (f : A.Proj B) :
    vol (proj f p.term) =
      V.val p.x (p.π.seq ((Row.Proj.refl _).sum f _ (p.same.trans f.same))) -
      V.val p.x p.equation := by
  rw [← p.term_map, vol_term]
  simp only [Pres.map, Pres.vol, Pres.equation]
  congr 2
  apply Row.Proj.ext
  simp [rc_chase]

@[simp] theorem vol_proj_chart (f : A.Proj B) (x : H A) :
    vol (proj f (V.chart x)) = V.val x f := by
  have : proj f (V.chart x) = (Pres.projected V x f).term := by
    simp only [rc_chase, Term.has_term, has_projected]
  rw [this, vol_term, vol_projected]

/-- Transport. -/
def act (e : A.Iso B) := proj (V := V) e.proj

@[rc_chase] theorem has_act (e : A.Iso B) (x : V.Term A) (M : V.Model) (b) :
    (act e x).has M b ↔ x.has M (M.act e.inv b) := by
  rw [act, has_proj, proj_hom]
  constructor
  · rintro ⟨_, ha, rfl⟩; rwa [M.act_inv_hom]
  · exact fun h => ⟨_, h, M.act_hom_inv ..⟩

@[simp] theorem vol_act (e : A.Iso B) (x : V.Term A) : vol (act e x) = vol x := by
  obtain ⟨p, rfl⟩ := x.exists_rep
  rw [act, vol_proj, vol_term, Pres.vol]
  exact congrArg (· - _) (V.post _ _ ((Row.Iso.refl _).sum e p.same))

def Pres.res (h : A.Same B) (p : V.Pres h.sum) : V.Pres B where
  src := p.src
  eqn := (p.same.trans h.left.symm).sum
  x := p.x
  same := (p.same.trans h.left.symm).sumLeft h
  π := p.π.seq (Row.Iso.sumAssoc _ h).symm.proj

theorem Pres.has_res (h : A.Same B) (p : V.Pres h.sum) (M : V.Model) (b) :
    (p.res h).has M b ↔ p.has M (M.pair 0 b) := by
  unfold res
  simp only [has, rc_chase, pp_chase, and_assoc]

/-- Restrict along the right summand. -/
def res (h : A.Same B) (x : V.Term h.sum) := (x.rep.res h).term

@[rc_chase] theorem has_res (h : A.Same B) (x : V.Term h.sum) (M : V.Model) (b) :
    (res h x).has M b ↔ x.has M (M.pair 0 b) := by
  rw [res, Term.has_term, Pres.has_res, Term.has_rep]

set_option backward.isDefEq.respectTransparency.types false in
theorem vol_grade (h : A.Same B) (x : V.Term h.sum) :
    vol x = vol (proj (.fst h) x) + vol (res h x) := by
  obtain ⟨p, rfl⟩ := x.exists_rep
  have : res h p.term = (p.res h).term := by
    simp only [rc_chase, Term.has_term, Pres.has_res]
  rw [this, vol_proj, vol_term, vol_term]
  simp only [Pres.res, Pres.vol, Pres.equation, V.post]
  rw [sub_add_eq_add_sub]
  congr 1
  rw [← sub_eq_iff_eq_add']
  congr 2
  apply Row.Proj.ext
  apply Mor.model_ext
  simp only [rc_chase, pp_chase]

theorem Pres.factor (p : V.Pres A) :
    p.term = Volume.res p.same (proj p.π (V.chart p.x)) := by
  simp only [rc_chase, Term.has_term, Pres.has]

def shuffle (h : A.Same B) (k : B.Same D) (l : D.Same E) :
    ((h.sumLeft k).sumRight l).sum.Iso
      (((h.trans k).sumLeft k.symm).sumRight (k.trans l)).sum :=
  (Row.Iso.sumAssoc h _).trans <|
  ((Row.Iso.refl _).sum
    ((Row.Iso.sumAssoc k l).symm.trans <|
      ((Row.Iso.sumComm k).sum (.refl E) _).trans (.sumAssoc k.symm _)) _).trans <|
  (Row.Iso.sumAssoc _ _).symm

def Pres.block (h : A.Same B) (p : V.Pres A) (q : V.Pres B) : V.Pres h.sum where
  src := (p.out.same.trans (h.trans q.out.same.symm)).sum
  eqn := (p.same.trans (h.trans q.same.symm)).sum
  x := H.sum _ p.x q.x
  same := (p.same.trans (h.trans q.same.symm)).left.symm.trans (p.same.trans h.left)
  π := (p.π.sum q.π _ _).seq (shuffle p.same (h.trans q.same.symm) q.same).proj

theorem Pres.has_block (h : A.Same B) (p : V.Pres A) (q : V.Pres B) (M : V.Model) (a b) :
    (p.block h q).has M (M.pair a b) ↔ p.has M a ∧ q.has M b := by
  unfold block
  simp only [has, shuffle, rc_chase, pp_chase]
  simp only [M.pair_interp_sum]
  constructor
  · rintro ⟨_, _, ⟨u, v⟩, ⟨i, j⟩, r, s⟩
    exact ⟨⟨_, u, i, r⟩, _, v, j, s⟩
  · rintro ⟨⟨_, u, i, r⟩, _, v, j, s⟩
    exact ⟨_, _, ⟨u, v⟩, ⟨i, j⟩, r, s⟩

/-- Independent sum. -/
def block (h : A.Same B) (x : V.Term A) (y : V.Term B) := (x.rep.block h y.rep).term

theorem pair_has_block (h : A.Same B) (x : V.Term A) (y : V.Term B) (M : V.Model) (a b) :
    (block h x y).has M (M.pair a b) ↔ x.has M a ∧ y.has M b := by
  simp [block, Term.has_term, Pres.has_block]

@[rc_chase] theorem has_block (h : A.Same B) (x : V.Term A) (y : V.Term B) (M : V.Model) (v) :
    (block h x y).has M v ↔ x.has M (M.act bip.fst v) ∧ y.has M (M.act bip.snd v) := by
  rw [← pair_has_block, M.pair_eta]

@[simp] theorem proj_fst_block (h : A.Same B) (x : V.Term A) (y : V.Term B) :
    proj (.fst h) (block h x y) = x := by
  simp only [rc_chase, pp_chase]
  intro M a
  constructor
  · rintro ⟨_, _, ⟨m, _⟩, rfl⟩; exact m
  · exact fun m => ⟨_, _, ⟨m, y.zero_has M⟩, rfl⟩

@[simp] theorem res_block (h : A.Same B) (x : V.Term A) (y : V.Term B) :
    res h (block h x y) = y := by simp only [rc_chase, pp_chase]

theorem chart_sum (h : A.Same B) (x : H A) (y : H B) :
    V.chart (H.sum h x y) = block h (V.chart x) (V.chart y) := by
  simp only [rc_chase, pp_chase]
  exact fun M a b => M.pair_interp_sum ..

/-! ### Coherences -/

@[simp] theorem act_refl (x : V.Term A) : act (.refl A) x = x := by
  simp only [rc_chase, pp_chase]

theorem act_trans (e : A.Iso B) (f : B.Iso D) (x : V.Term A) :
    act (e.trans f) x = act f (act e x) := by simp only [rc_chase, pp_chase]

@[simp] theorem act_symm_act (e : A.Iso B) (x : V.Term A) :
    act e.symm (act e x) = x := by simp [← act_trans]

@[simp] theorem act_act_symm (e : A.Iso B) (x : V.Term B) :
    act e (act e.symm x) = x := by simp [← act_trans]

theorem act_sum (e : A.Iso D) (f : B.Iso E) (h : A.Same B) (x : V.Term A) (y : V.Term B) :
    act (e.sum f h) (block h x y) = block (h.via e f) (act e x) (act f y) := by
  simp only [rc_chase, pp_chase]

theorem act_sumComm (h : A.Same B) (x : V.Term A) (y : V.Term B) :
    act (.sumComm h) (block h x y) = block h.symm y x := by
  simp only [rc_chase, pp_chase, and_comm]

theorem act_sumAssoc (h : A.Same B) (k : B.Same D)
    (x : V.Term A) (y : V.Term B) (z : V.Term D) :
    act (.sumAssoc h k) (block (h.sumLeft k) (block h x y) z) =
      block (h.sumRight k) x (block k y z) := by
  simp only [rc_chase, pp_chase, and_assoc]

@[simp] theorem proj_refl (x : V.Term A) : proj (.refl A) x = x := act_refl x

theorem proj_seq (p : A.Proj B) (q : B.Proj D) (x : V.Term A) :
    proj (p.seq q) x = proj q (proj p x) := by
  simp only [rc_chase, pp_chase]
  intro M d
  constructor
  · rintro ⟨_, m, e⟩; exact ⟨_, ⟨_, m, rfl⟩, e⟩
  · rintro ⟨_, ⟨_, m, rfl⟩, e⟩; exact ⟨_, m, e⟩

theorem proj_mono (p : A.Proj B) : Monotone (proj (V := V) p) := by
  intro x y h
  simp only [rc_chase]
  rintro M b ⟨_, m, e⟩; exact ⟨_, h m, e⟩

theorem act_mono (e : A.Iso B) : Monotone (act (V := V) e) := proj_mono _

theorem res_mono (h : A.Same B) : Monotone (res (V := V) h) := by
  intro x y k
  simp only [rc_chase]
  exact fun _ _ m => k m

theorem block_mono (h : A.Same B) {x x' : V.Term A} {y y' : V.Term B}
    (k : x ≤ x') (l : y ≤ y') :
    block h x y ≤ block h x' y' := by
  simp only [rc_chase]
  exact fun _ _ m => ⟨k m.1, l m.2⟩

/-- Semantic witness relation. -/
def Maps (x : V.Term A) (f : Mor A.obj B.obj) (y : V.Term B) : Prop :=
  ∀ ⦃M a⦄, x.has M a → y.has M (M.act f a)

variable {x x' : V.Term A} {y : V.Term B} {z : V.Term D}
  {f : Mor A.obj B.obj} {g : Mor B.obj D.obj}

@[simp] theorem maps_aid : Maps x (aid _) x' ↔ x ≤ x' := by
  simp [Maps, Term.le_iff]

theorem Maps.id (x : V.Term A) : Maps x (aid _) x := maps_aid.mpr le_rfl

theorem Maps.seq (h : Maps x f y) (k : Maps y g z) : Maps x (f ≫ₐ g) z := by
  intro M a m
  rw [M.act_seq]
  exact k (h m)

theorem Maps.chart (s : A.Same B) {a : H A} {b : H B} (w : V.W a f b) :
    Maps (V.chart a) f (V.chart b) := by
  simp only [Maps, rc_chase]
  exact fun M _ => M.respects s w

theorem Maps.zero (s : A.Same B) (f : Mor A.obj B.obj) :
    Maps (0 : V.Term A) f (0 : V.Term B) :=
  Maps.chart s (V.theory.origin s f)

theorem proj_le_iff {p : A.Proj B} : proj p x ≤ y ↔ Maps x p.hom y := by
  simp only [rc_chase]
  constructor
  · exact fun h _ _ m => h _ _ ⟨_, m, rfl⟩
  · rintro h _ _ ⟨_, m, rfl⟩; exact h m

theorem Maps.proj (p : A.Proj B) (x : V.Term A) : Maps x p.hom (Volume.proj p x) :=
  proj_le_iff.mp le_rfl

theorem le_res_iff {h : A.Same B} {z : V.Term h.sum} :
    y ≤ res h z ↔ Maps y bip.inr z := by
  simp only [Maps, rc_chase, pp_chase]

theorem Maps.res (h : A.Same B) (z : V.Term h.sum) : Maps (Volume.res h z) bip.inr z :=
  le_res_iff.mp le_rfl

theorem act_le_iff {e : A.Iso B} : act e x ≤ y ↔ Maps x e.hom y := proj_le_iff

theorem le_act_iff {e : A.Iso B} : y ≤ act e x ↔ Maps y e.inv x := by
  simp only [Maps, rc_chase]

theorem act_eq {e : A.Iso B} (h : Maps x e.hom y) (k : Maps y e.inv x) :
    act e x = y :=
  le_antisymm (act_le_iff.mpr h) (le_act_iff.mpr k)

theorem Maps.act (e : A.Iso B) (x : V.Term A) : Maps x e.hom (Volume.act e x) :=
  act_le_iff.mp le_rfl

theorem Maps.of_act (e : A.Iso B) (x : V.Term A) : Maps (Volume.act e x) e.inv x :=
  le_act_iff.mp le_rfl

theorem act_chart_eq {e : A.Iso B} {a : H A} {b : H B} (w : V.W.Iso a e b) :
    act e (V.chart a) = V.chart b :=
  act_eq (Maps.chart e.same w.1) (Maps.chart e.same.symm w.2)

theorem chart_eq {a b : H A} (w : V.W.Iso a (.refl _) b) : V.chart a = V.chart b := by
  simpa using act_chart_eq w

theorem chart_act (e : A.Iso B) (a : H A) :
    V.chart (H.act e a) = act e (V.chart a) :=
  (act_chart_eq (V.theory.act e a)).symm

@[simp] theorem proj_zero (p : A.Proj B) : proj p (0 : V.Term A) = 0 := by
  apply le_antisymm (proj_le_iff.mpr (Maps.zero p.same _))
  obtain ⟨g, e⟩ := p.split
  exact maps_aid.mp (e ▸ (Maps.zero p.same.symm g).seq (Maps.proj p 0))

@[simp] theorem act_zero (e : A.Iso B) : act e (0 : V.Term A) = 0 := proj_zero _

@[simp] theorem block_zero_zero (h : A.Same B) : block h (0 : V.Term A) 0 = 0 := by
  have := chart_eq (V.theory.sum_origin h)
  rwa [chart_sum] at this

@[simp] theorem res_zero (h : A.Same B) : res h (0 : V.Term h.sum) = 0 := by
  rw [← block_zero_zero h, res_block]

end OAI.NumberTheory.Langlands.Charts.Volume
