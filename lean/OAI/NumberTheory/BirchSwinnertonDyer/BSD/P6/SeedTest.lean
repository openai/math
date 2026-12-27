module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Minor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PCat.EvalFlag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.ShortSlack.DiskDetection
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RM.Tails

/-!
# Seed test

Given a seed in PCat and a flagged invariant subquotient.
On any given disk and precision, we identify:
1. image of the projector on cohomology via the formal
   evaluation (into growth germs on propagators);
2. image at fixed levels with slack, in the *original*
   depth grading (after forgetting the fast summand, and
   using the Stage projector);
3. the packet (image of projector on growth cohomology) of
   the corresponding target in *reduced* depths.

(We also allow exact whole-value postcomposition.)

Use the depth principle and rapid projector factorization.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSD.Depth

namespace BSD.P6

open P3 Vol FlagBan Precision Germ

namespace Route.Seed

/-- Speed between 1/4 and 4. -/
structure Setting where
  val : Speed
  lo : 1/4 ≤ (val : ℝ)
  hi : (val : ℝ) ≤ 4

lemma Setting.slack (s t : Setting) :
    s.val * Real.exp (-10 / 2) < (t.val : ℝ) := by
  have e : Real.exp (-10 / 2) < 1/16 := by
    rw [neg_div, Real.exp_neg, ← one_div]
    refine one_div_lt_one_div_of_lt (by norm_num) ?_
    calc
      16 < (2:ℝ)^5 := by norm_num
      _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp 1]) _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  calc
    _ ≤ 4 * Real.exp (-10/2) :=
      mul_le_mul_of_nonneg_right s.hi (Real.exp_pos _).le
    _ < 1/4 := by linarith only [e]
    _ ≤ _ := t.lo

structure Levels where
  a : Setting
  b : Setting
  c : Setting
  ab : a.val < b.val
  bc : b.val < c.val


variable {R : Probe} [R.Saturated] (W : FlagBan ℝ R)
    {b : PBase W.obj Unit} (h : (b.S () : Set _) ⊆ flagOps W)

abbrev point := PCat.evalFlagEntire W b () h

variable (R) in
abbrev extend : EntCat (FlagBan ℝ R) ⥤ EntCat (Ban ℂ R) :=
  entQ ℝ R ⋙ EntCat.complexify R

section
variable {X Y : PCat b} {f : X ⟶ Y}

abbrev raw (f : X ⟶ Y) := (extend R).map ((point W h).map f).f

lemma raw_slack {a : ℝ} (hf : Del a f) {s t : Speed}
    (k : s * Real.exp (-a/2) < (t : ℝ)) :
    SpeedSlack (raw W h f) s t :=
  let h₁ := DNCat.del_iff.mp (PCat.flag_del W () h hf)
  let h₂ := (h₁.map (Q_preserves ℝ R).pentire).map (EntCat.complexify_preserves R)
  h₂.slack (X.l ()).pShape_nonneg (Y.l ()).pShape_nonneg k

lemma gentle (hf : Forward f) {s t : Speed} (k : s < t) :
    SpeedSlack (raw W h f) s t :=
  raw_slack W h hf.del (by simpa using (show (s : ℝ) < t from k))

lemma severe (hf : Del 10 f) (s t : Setting) :
    SpeedSlack (raw W h f) s.val t.val :=
  raw_slack W h hf (s.slack t)

end

lemma raw_boundary {X Y Z : PCat b} {p : Y ⟶ Y}
    {d : X ⟶ Y} {e : Y ⟶ Z} {l : Y ⟶ X} {r : Z ⟶ Y}
    (k : p ≫ p - p = l ≫ d + e ≫ r) :
    raw W h p ≫ raw W h p - raw W h p =
      raw W h l ≫ raw W h d + raw W h e ≫ raw W h r := by
  have q := congrArg (point W h).map k
  rw [Functor.map_sub,Functor.map_comp,Functor.map_add,
    Functor.map_comp,Functor.map_comp] at q
  unfold raw
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
    ← Functor.map_add, ← Functor.map_sub]
  exact congrArg (extend R).map (congrArg FKar.Hom.f q)


variable {A : CochainComplex (PCat b) ℤ} {k : ℤ} {p : PMor k A A}
    (X : Seed A p) (m : ℤ) (hm : m+1 ≤ k)

abbrev old (A : CochainComplex (PCat b) ℤ) (m : ℤ) :=
  (extend R).mapShortComplex.obj (FKar.Loose
    ((point W h).mapShortComplex.obj (PMor.run A m (m+1) (m+1+1))))

abbrev oldMap (p : PMor k A A) (m : ℤ) (hm : m+1 ≤ k) :
    old W h A m ⟶ old W h A m :=
  (extend R).mapShortComplex.map (FKar.loose
    ((point W h).mapShortComplex.map (p.three m hm)))

abbrev oldH := raw W h (X.homotopy.h.v (m+1) m (by simp))

lemma oldH_eq :
    (oldMap W h p m hm).τ₂ ≫ (oldMap W h p m hm).τ₂ - (oldMap W h p m hm).τ₂ =
      (oldH W h X m ≫ (old W h A m).f : (old W h A m).X₂ ⟶ _) +
      ((old W h A m).g ≫ oldH W h X (m+1) : _ ⟶ (old W h A m).X₂) := by
  have q := X.homotopy.comm (m+1) m (m+1+1) (by omega) (by omega) hm
  rw [PMor.comp_f] at q
  exact raw_boundary W h q.symm

lemma oldH_slack (s t : Setting) :
    SpeedSlack (oldH W h X m) s.val t.val :=
  severe W h (X.idem.choose_spec ..) s t


variable (L : Levels)

include X in
lemma short : ShortSlack (old W h A m) L.a.val L.b.val L.c.val :=
  ⟨gentle W h (X.forward m _) L.ab, gentle W h (X.forward (m+1) _) L.bc⟩

include X in
lemma endSlack : EndSlack (oldMap W h p m hm) L.a.val L.b.val L.c.val :=
  ⟨severe W h (X.delayed m) L.a L.a,
   severe W h (X.delayed (m+1)) L.b L.b,
   severe W h (X.delayed (m+1+1)) L.c L.c⟩

abbrev fixed :=
  (short W h X m L).stageP (endSlack W h X m hm L)

variable (i : Index) (D : Disk)

lemma fixed_idem :
    ShortSlack.IdempotentOnH ((O i D).mapShortComplex.map (fixed W h X m hm L)) :=
  (short W h X m L).stage_idempotent _ _
    (oldH_slack W h X m L.b L.a)
    (oldH_slack W h X (m+1) L.c L.b) (oldH_eq W h X m hm)

def fixedIso : Stamp (O i D) (fixed W h X m hm L) ≅
    Stamp (growth (O i D)) (oldMap W h p m hm) :=
  (short W h X m L).diskImageIso _ i D
    (oldH_slack W h X m L.b L.a)
    (oldH_slack W h X (m+1) L.c L.b) (oldH_eq W h X m hm)

end Route.Seed

namespace Target
open ShortComplex

private lemma crossing {E : Type*} [Category* E] [Abelian E]
    {A B : E} {p : A ⟶ A} {q : B ⟶ B}
    (m : A ⟶ B) (n : B ⟶ A) (em : m ≫ n = p) (en : n ≫ m = q)
    (ei : p ≫ p = p) (ej : q ≫ q = q) :
    Nonempty (image p ≅ image q) := by
  have id : (image.ι p ≫ m) ≫ n ≫ factorThruImage p = 𝟙 _ := by
    rw [← cancel_epi (factorThruImage p), ← cancel_mono (image.ι p)]
    simp only [Category.assoc, Category.comp_id, image.fac_assoc, image.fac]
    rw [← Category.assoc m, em,ei,ei]
  have := mono_of_mono_fac id
  have := epi_of_epi_fac id
  have := strongEpi_of_epi (n ≫ factorThruImage p)
  refine ⟨image.isoStrongEpiMono (n ≫ factorThruImage p) (image.ι p ≫ m) ?_⟩
  rw [Category.assoc,image.fac_assoc, ← em, Category.assoc, en, ← Category.assoc,en,ej]

variable {R : Probe} [R.Saturated] {W : Ban ℝ R}

private abbrev extC {X Y : RList} (f : RM W X Y) :=
  f.map (PropCat.complexify_preserves R)

/-- Taking the packet on growth or at level zero (the floor).
Rapid P factors through the floor. -/
private lemma compare (T : Target W) (i : Index) (D : Disk)
    {f : T.X₁.floor W.complex ⟶ T.X₂.floor W.complex}
    {g : T.X₂.floor W.complex ⟶ T.X₃.floor W.complex}
    (z : f ≫ g = 0)
    (p : ShortComplex.mk f g z ⟶ ShortComplex.mk f g z)
    (hf : (extC T.d).EmitsFloor f)
    (hg : (extC T.e).EmitsFloor g)
    (hp₁ : (extC T.P₁).EmitsFloor p.τ₁)
    (hp₂ : (extC T.P₂).EmitsFloor p.τ₂)
    (hp₃ : (extC T.P₃).EmitsFloor p.τ₃)
    (id : ShortSlack.IdempotentOnH ((O i D).mapShortComplex.map p)) :
    Nonempty (Stamp (O i D) p ≅ T.packet i D) := by
  have h₁ : (extC T.P₁).Rapid := T.flat₁.rapid.map _
  have h₂ : (extC T.P₂).Rapid := T.flat₂.rapid.map _
  have h₃ : (extC T.P₃).Rapid := T.flat₃.rapid.map _
  let F : Entire (Ban ℂ R) ⥤ _ := O i D
  let B := EntCat.complexify R
  let m : F.mapShortComplex.obj (.mk f g z) ⟶ T.panel i D :=
    homMk _ _ _ (RList.start_naturality F (f := (extC T.d).place) hf.emits)
      (RList.start_naturality F (f := (extC T.e).place) hg.emits)
  let q := B.mapShortComplex.map T.arrow
  let n : T.panel i D ⟶ F.mapShortComplex.obj (.mk f g z) :=
    homMk _ _ _
      (h₁.back_naturality F h₂ (u := (extC T.d).place) (v := (extC T.d).place) hf.emits q.comm₁₂)
      (h₂.back_naturality F h₃ (u := (extC T.e).place) (v := (extC T.e).place) hg.emits q.comm₂₃)
  have mn : m ≫ n = F.mapShortComplex.map p :=
    hom_ext _ _
      ((h₁.start_back F).trans (congrArg F.map hp₁.operator_eq))
      ((h₂.start_back F).trans (congrArg F.map hp₂.operator_eq))
      ((h₃.start_back F).trans (congrArg F.map hp₃.operator_eq))
  have nm : n ≫ m = (growth F).mapShortComplex.map q :=
    hom_ext _ _ (h₁.back_start F) (h₂.back_start F) (h₃.back_start F)
  exact crossing (homologyMap m) (homologyMap n)
    (by rw [← homologyMap_comp,mn]) (by rw [← homologyMap_comp,nm]; rfl) id (T.read_idem i D)

end Target

open Real
namespace RList

variable (X : RList)

private lemma level_old (s : Speed) (i : X) :
    X.pShape.level s i = s * √(X.d i) := by
  change s.atDepth ((X.d i : ℤ) : ℝ) = _
  push_cast
  rw [Speed.atDepth_nonneg s (by positivity)]

end RList

namespace Route.Seed

private def settingOf (x : Slope) : Setting :=
  ⟨⟨x.val, zero_lt_one.trans_le x.prop.1⟩,
    le_trans (by norm_num) x.prop.1, x.prop.2.trans (by norm_num)⟩

variable {R : Probe} [R.Saturated] (W : FlagBan ℝ R)
    {b : PBase W.obj Unit} (h : (b.S () : Set _) ⊆ flagOps W)

section
variable {U V : PCat b} {f : U ⟶ V}

private abbrev slice {x y : Slope} (hf : Fit x y f) :=
  hf.rm.flagged W (hf.supported.mono h)

private lemma slice_eq {x y : Slope} (hf : Fit x y f) (j i) :
    slice W h hf j i = Real.exp (x * √((U.l ()).d i) - y * √((V.l ()).d j)) •
      ((point W h).map f).f j i := by
  apply (Formal.map (FlagBan.U ℝ R)).map_injective
  exact hf.apply j i

private lemma rescale {C : Type*} [Category* C] [Preadditive C] [Linear ℝ C]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : C, ContinuousConstSMul ℝ (X ⟶ Y)]
    [HasTower C] {X Y : DSeq C} {p : X.ι → ℝ} {q : Y.ι → ℝ}
    {M : Mat X Y} {g : X.tower ⟶ Y.tower} (hg : Emits M p q g)
    (N : Mat X Y) (e : ∀ y x, N y x = exp (p x - q y) • M y x) :
    Emits N 0 0 g := by
  intro y
  rw [show g ≫ Y.rProj 0 y = exp (-q y) • (g ≫ Y.rProj q y) by
    simp [DSeq.rProj, Linear.comp_smul,smul_smul, ← exp_add]]
  refine ((hg y).const_smul (exp (-q y))).congr_fun fun x => ?_
  rw [e,DSeq.rProj,DSeq.rProj,Pi.zero_apply,exp_zero,one_smul,
    Linear.comp_smul,Linear.smul_comp,smul_smul,←exp_add]
  rw [neg_add_eq_sub]

/-- The stage operator is already the floor operator: same coefficients,
rescaled as prescribed by the tilt. -/
private lemma aligned {x y : Slope} (hf : Fit x y f)
    {g} (hg : Acts (raw W h f) (settingOf x).val (settingOf y).val g) :
    (Target.extC (hf.rm.minor W (hf.supported.mono h))).EmitsFloor g := by
  refine rescale hg.emits ⟨((extend R).map (slice W h hf)).mat⟩ ?_
  intro j i
  change _ = exp ((U.l ()).pShape.level (settingOf x).val i -
    (V.l ()).pShape.level (settingOf y).val j) • _
  rw [RList.level_old,RList.level_old]
  let F := Formal.map (Q ℝ R) ⋙ Formal.map (Ban.complexify R)
  exact (congrArg F.map (slice_eq W h hf j i)).trans (F.map_smul _ _)

end

/-- The levels for the chosen target tilt. -/
private def tiltSettings (m : ℤ) : Levels :=
  ⟨settingOf (ramp 0 m), settingOf (ramp 0 (m+1)), settingOf (ramp 0 (m+1+1)),
   ramp_strictMono 0 (show m < m+1 by omega),
   ramp_strictMono 0 (show m+1 < m+1+1 by omega)⟩

variable {A : CochainComplex (PCat b) ℤ} {k : ℤ} {p : PMor k A A}
    (X : Seed A p) (m : ℤ) (hm : m+1 ≤ k)
    (i : Index) (D : Disk)

abbrev minor := (X.target m hm).minor W ((X.supported m hm).mono h)

theorem old_test :
    Nonempty (Stamp (growth (O i D)) (oldMap W h p m hm) ≅
      (minor W h X m hm).packet i D) := by
  let T := minor W h X m hm
  have a := short W h X m (tiltSettings m)
  have u := endSlack W h X m hm (tiltSettings m)
  obtain ⟨e⟩ := Target.compare T i D a.stage.zero (fixed W h X m hm (tiltSettings m))
    (aligned W h (X.fit_d m) a.f.acts)
    (aligned W h (X.fit_d (m+1)) a.g.acts)
    (aligned W h (X.fit_P m) u.τ₁.acts)
    (aligned W h (X.fit_P (m+1)) u.τ₂.acts)
    (aligned W h (X.fit_P (m+1+1)) u.τ₃.acts)
    (fixed_idem W h X m hm (tiltSettings m) i D)
  exact ⟨(fixedIso W h X m hm (tiltSettings m) i D).symm ≪≫ e⟩

/-- The packet may equivalently be computed at fixed levels
(original coefficients). -/
theorem fixed_test (L : Levels) :
    Nonempty (Stamp (O i D) (fixed W h X m hm L) ≅
      (minor W h X m hm).packet i D) :=
  let ⟨e⟩ := old_test W h X m hm i D
  ⟨fixedIso W h X m hm L i D ≪≫ e⟩


variable {E : Type*} [Category* E] [Abelian E]

/-- The packet gives projected cohomology via the original
seed in its own coordinates. -/
theorem test (K : (i.site R).RAb ⥤ E) [K.Additive] [K.PreservesHomology]
    (U : FKar (EntCat (FlagBan ℝ R)) ⥤ E) [U.Additive]
    (e : FKar.of _ ⋙ U ≅ extend R ⋙ growth (O i D) ⋙ K) :
    Nonempty (image ((p.map (point W h ⋙ U)).H hm) ≅
      K.obj ((minor W h X m hm).packet i D)) :=
  let ⟨d⟩ := old_test W h X m hm i D
  ⟨p.stampThree m hm (point W h ⋙ U) ≪≫
    FKar.looseStamp ((point W h).mapShortComplex.map (p.three m hm)) U e ≪≫
    Stamp.push (oldMap W h p m hm) (growth (O i D)) K ≪≫
    K.mapIso d⟩

end Route.Seed
end BSD.P6

end OAI.NumberTheory.BirchSwinnertonDyer
