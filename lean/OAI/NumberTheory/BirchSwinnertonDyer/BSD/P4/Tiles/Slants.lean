module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Carpet
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Split covers from complementary pairs

Use the batch operations of `Carpet`. In batch notation write

* d : A → D the base inclusion;
* b : B → D column-wise inclusions of pieces, at batch level;
* c : C → D complementary inclusions, also at batch level.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tiles

open CategoryTheory

section
variable {P : Type*} [Category* P] {A B C D : P}

def Lands (f : A ⟶ D) (b : B ⟶ D) : Prop := ∃ g, g ≫ b = f

lemma Lands.pre {f : A ⟶ D} {b : B ⟶ D} (h : Lands f b) (l : C ⟶ A) :
    Lands (l ≫ f) b :=
  let ⟨_,e⟩ := h
  ⟨_ , (Category.assoc ..).trans (congrArg (l ≫ ·) e)⟩

lemma Lands.pull {a : A ⟶ B} {b : B ⟶ D} {a' : A ⟶ C} {c : C ⟶ D}
    (h : IsPullback a a' b c) {X : P} {f : X ⟶ D} (hb : Lands f b) (hc : Lands f c) :
    Lands f (a ≫ b) := by
  obtain ⟨g,hg⟩ := hb
  obtain ⟨k,hk⟩ := hc
  exact ⟨h.lift g k (hg.trans hk.symm), by rw [← Category.assoc, IsPullback.lift_fst,hg]⟩

lemma Lands.ret {f : A ⟶ D} {b : B ⟶ D} (h : Lands f b) {r : D ⟶ B} (hr : b ≫ r = 𝟙 _) :
    f ≫ r ≫ b = f := by
  obtain ⟨g,rfl⟩ := h
  rw [Category.assoc,← Category.assoc b,hr,Category.id_comp]

variable [Preadditive P]

lemma Lands.sub {f g : A ⟶ D} {b : B ⟶ D} (hf : Lands f b) (hg : Lands g b) : Lands (f-g) b := by
  obtain ⟨l,rfl⟩ := hf
  obtain ⟨k,rfl⟩ := hg
  exact ⟨_,Preadditive.sub_comp ..⟩

lemma Lands.sum {ι : Type*} (s : Finset ι) {f : ι → (A ⟶ D)} {b : B ⟶ D}
    (h : ∀ i ∈ s, Lands (f i) b) : Lands (∑ i ∈ s, f i) b := by
  choose! g hg using h
  exact ⟨∑ i ∈ s, g i, by rw [Preadditive.sum_comp]; exact Finset.sum_congr rfl hg⟩

/-- Pick a piece-map via binary disjointness. -/
lemma pick {a : A ⟶ B} {a' : A ⟶ C} {b : B ⟶ D} {c : C ⟶ D}
    (h : IsPushout a a' b c) [IsSplitMono a] :
    ∃ q, Lands (𝟙 _ - q ≫ b) c := by
  let q := h.desc (𝟙 _ - retraction a ≫ a) 0 (by simp [Preadditive.comp_sub])
  refine ⟨q, h.desc (retraction a ≫ a') (𝟙 _) (by simp), ?_⟩
  apply h.hom_ext
  · simp [q, Preadditive.comp_sub, Preadditive.sub_comp, h.w]
  · simp [q, Preadditive.comp_sub]

end

section
variable {U P : Type*} [Category* U] [Preadditive U] [Category* P] [Preadditive P]
    {F : U ⥤ P} [F.Additive] {A B C D : P}
    {w : Rig F A} {x : Rig F B} {y : Rig F C} {z : Rig F D}
    {a : w.rep ⟶ x.rep} {a' : w.rep ⟶ y.rep}
    {b : x.rep ⟶ z.rep} {c : y.rep ⟶ z.rep}

lemma pick_lift (h : IsPushout a a' b c) [IsSplitMono a] :
    ∃ q, z.Lift x q ∧ Lands (𝟙 _ - q ≫ x.ap z b) (y.ap z c) := by
  obtain ⟨q,f,hf⟩ := pick h
  exact ⟨_, z.lift_ap x q, z.ap y f, by rw [← Rig.ap_comp,hf, ← Rig.ap_comp]; simp⟩

end

section
variable {P Q : Type*} [Category* P] [Preadditive P] [Category* Q] [Preadditive Q]
    {p : P ⥤ Q} {t : Q ⥤ P} (adj : BatchAdj p t)
    {A D : P} {B C : Q} {d : A ⟶ D} {b : B ⟶ p.obj D} {c : C ⟶ p.obj D}

variable (d b c) in
def Residual : Prop := ∀ q, Lands (𝟙 _ - q ≫ b) c → Lands (𝟙 _ - adj.sum (q ≫ b)) d

variable [p.Additive]

private lemma sum_add (x y : p.obj D ⟶ p.obj D) :
    adj.sum (x+y) = adj.sum x + adj.sum y := by
  have e : adj.desc (x+y) = adj.desc x + adj.desc y := by
    apply adj.incl_ext
    simp [Preadditive.comp_add]
  rw [BatchAdj.sum, ← BatchAdj.desc_eq, e, Preadditive.comp_add]
  simp [BatchAdj.sum,BatchAdj.desc_eq]

/-- One set of choices suffices if we control intersections
of complementary pieces even at batch level. -/
lemma residual_of_one
    (hi : ∀ f : p.obj D ⟶ p.obj D, Lands f b → Lands f c → Lands f (p.map d))
    (g : p.obj D ⟶ B)
    (hg : Lands (𝟙 _ - g ≫ b) c)
    (h : Lands (𝟙 _ - adj.sum (g ≫ b)) d) :
    Residual adj d b c := by
  intro q hq
  have hdiff : Lands (adj.sum (q ≫ b - g ≫ b)) d := by
    obtain ⟨r,e⟩ := hi (q ≫ b - g ≫ b)
      ⟨_, Preadditive.sub_comp ..⟩ (by simpa using hg.sub hq)
    rw [← e,← adj.sum_post]
    exact ⟨_,rfl⟩
  rw [show q ≫ b = g ≫ b + (q ≫ b - g ≫ b) by simp, sum_add, ← sub_sub]
  exact h.sub hdiff

variable {adj} {a : p.obj A ⟶ B}

lemma Residual.correct
    (h : Residual adj d b c) {r : D ⟶ A} (hr : d ≫ r = 𝟙 _)
    (ha : a ≫ b = p.map d) {q} (hq : Lands (𝟙 _ - q ≫ b) c)
    {w : p.obj A ⟶ p.obj A} (hw : adj.sum w = 𝟙 _) :
    adj.sum ((q + p.map ((𝟙 _ - adj.sum (q ≫ b)) ≫ r) ≫ w ≫ a) ≫ b) = 𝟙 _ := by
  rw [Preadditive.add_comp,sum_add,Category.assoc, Category.assoc,
    ha, ← adj.sum_pre, ← adj.sum_post, hw, Category.id_comp,
    Category.assoc, (h q hq).ret hr, add_sub_cancel]

lemma Residual.cover
    {S T : Type*} [Category* S] [Preadditive S] [Category* T] [Preadditive T]
    {F : S ⥤ P} [F.Additive] {G : T ⥤ Q} [G.Additive]
    (h : Residual adj d b c)
    {u : Rig F A} {v : Rig F D} {U : Rig G (p.obj A)} {V : Rig G (p.obj D)} {W : Rig G B}
    (hd : u.LSM v d) (ha : a ≫ b = p.map d)
    {q} (hq : Lands (𝟙 _ - q ≫ b) c)
    (la : U.Lift W a) (lb : W.Lift V b) (lq : V.Lift W q)
    (hw : Rig.Cover adj U U (𝟙 _))
    (s : Rig.Resums adj v v V V)
    (lift : ∀ f, v.Lift u f → V.Lift U (p.map f)) :
    Rig.Cover adj W V b := by
  obtain ⟨r,lr,hr⟩ := hd.exists_ret
  obtain ⟨w,lw,ew⟩ := hw.section_
  rw [Category.comp_id] at ew
  refine ⟨lb, _, ?_, h.correct hr ha hq ew⟩
  exact lq.add ((lift _ (((v.lift_id).sub (s _ (lq.comp lb))).comp lr)).comp (lw.comp la))

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tiles
