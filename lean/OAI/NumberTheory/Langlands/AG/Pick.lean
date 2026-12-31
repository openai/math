module

public import OAI.NumberTheory.Langlands.AG.ChowFlat
public import OAI.NumberTheory.Langlands.AG.Op.Post
public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
import OAI.NumberTheory.Langlands.AG.Diagonal

/-!
# Picking a sheet of a correspondence
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k : Type} [Field k]
variable {X Y Z : Space k}
variable {E : Space k} {f : Z ⟶ X} {i : Z ⟶ E} {p : E ⟶ X}

/-- Graph of the indicated lift. -/
def pickGraph (w : i ≫ p = f) : Z ⟶ pb f p :=
  pb.lift (𝟙 _) i (by rw [Category.id_comp,w])

lemma openImm_pickGraph (w : i ≫ p = f) (d : OpenImm (Space.diagonal p)) :
    OpenImm (pickGraph w) :=
  Diag.graph OpenImm d w.symm

variable [ChowBM k] [Biv (Space k)] [Orientation k]

lemma BSmooth.cancel_diag [FlatBasic k] {n} (h : BSmooth (i ≫ p) n)
    (d : OpenImm (Space.diagonal p)) : BSmooth i n := by
  have r := (openImm_pickGraph (i := i) rfl d).bsmooth.comp (h.base (pb.isPullback ..))
  rw [zero_add] at r
  exact r

namespace Op

/-- Restriction to a picked sheet along a morphism with open diagonal.
For a correspondence with several branches, combined with étale localization
on the base, this lets us select a single branch. -/
def pick (α : Op f) (w : i ≫ p = f) : Op i :=
  (α.base (pb.isPullback f p)).thenAs (flatOp (pickGraph w)) rfl

def pickₗ (w : i ≫ p = f) : Op f →ₗ[ℚ] Op i :=
  ((thenAsₗ (by rfl)).flip (flatOp (pickGraph w))).comp (baseₗ (pb.isPullback f p))

@[simp] lemma pickₗ_apply (w : i ≫ p = f) (α : Op f) : pickₗ w α = α.pick w := rfl

variable [FlatBasic k]

lemma rep_pick (w : i ≫ p = f) (hf : BRep f) (d : OpenImm (Space.diagonal p)) : BRep i :=
  (openImm_pickGraph w d).bsmooth.rep.comp (hf.base (pb.isPullback ..))

lemma HasDegree.pick {α : Op f} {n : ℤ} (h : α.HasDegree n) (w : i ≫ p = f)
    (d : OpenImm (Space.diagonal p)) : (α.pick w).HasDegree n := by
  simpa [Op.pick] using (h.base (pb.isPullback ..)).thenAs
    (openImm_pickGraph w d).bsmooth.flat.degree (k := i) rfl

variable {Z' E' : Space k} {i' : Z' ⟶ E'} {a : Z' ⟶ Z} {v : E' ⟶ E}

/-- Formula for any base change of the picked operation.
Pull to the full correspondence, then restrict to the graph sheet.
Includes an `OpenImm` assertion for that restriction map. -/
lemma pick_base_any (α : Op f) (w : i ≫ p = f) (hf : BRep f)
    (d : OpenImm (Space.diagonal p)) (s : IsPullback a i' i v)
    {x : Y ⟶ Z} {q : Y ⟶ E'} {u : E' ⟶ X}
    (t : IsPullback x q f u) (ev : v ≫ p = u)
    (g : Z' ⟶ Y) (ea : g ≫ x = a) (eq : g ≫ q = i') :
    OpenImm g ∧ (α.pick w).base s = (α.base t).thenAs (flatOp g) eq := by
  subst u
  let b := pb.lift x (q ≫ v) (f := f) (g := p) (by rw [t.w,Category.assoc])
  have r : IsPullback b q (pb.snd f p) v := .of_right (by exact t) rfl (pb.isPullback ..)
  have r' : IsPullback a g (pickGraph w) b :=
    .of_bot (by rw [eq]; exact s) (by
      apply (pb.isPullback ..).hom_ext
      · exact ea.symm
      · exact s.w.trans (congrArg (· ≫ v) eq.symm)) r
  have o := openImm_pickGraph w d
  refine ⟨o.base r',?_⟩
  erw [pick, thenAs_base _ _ (hf.base (pb.isPullback ..)) o.bsmooth.rep r r' eq,
    base_base, flatOp_base o.bsmooth.flat]
  rfl

/-- Naturality when lifting over a base change. -/
lemma pick_base (α : Op f) (w : i ≫ p = f) (hf : BRep f)
    (d : OpenImm (Space.diagonal p)) (s : IsPullback a i' i v)
    {f' : Z' ⟶ Y} {g : Y ⟶ X} (t : IsPullback a f' f g)
    {p' : E' ⟶ Y} (w' : i' ≫ p' = f') (ev : v ≫ p = p' ≫ g) :
    (α.pick w).base s = (α.base t).pick w' := by
  rw [(α.pick_base_any w hf d s ((pb.isPullback ..).paste_horiz t)
    ev (pickGraph w') rfl rfl).2]
  rw [pick,base_base]

/-- Picking sheets twice. -/
lemma pick_pick (α : Op f) (w : i ≫ p = f) (hf : BRep f)
    (d : OpenImm (Space.diagonal p))
    {j : Z ⟶ Y} {q : Y ⟶ E} (w' : j ≫ q = i) (d' : OpenImm (Space.diagonal q))
    (wf : j ≫ q ≫ p = f := by rw [← Category.assoc,w',w]) :
    (α.pick w).pick w' = α.pick wf := by
  let g := pb.lift (pb.fst i q) (pb.snd ..) (f := f) (g := q ≫ p)
    (by rw [← Category.assoc,← pb.condition,Category.assoc,w])
  have hg : pickGraph w' ≫ g = pickGraph wf := rfl
  obtain ⟨o,e⟩ := α.pick_base_any w hf d (pb.isPullback i q)
    (pb.isPullback ..) rfl g rfl rfl
  have o' := openImm_pickGraph w' d'
  erw [pick,e,assoc _ _ _ (hf.base (pb.isPullback ..)) o.bsmooth.rep o'.bsmooth.rep
    _ _ hg (by rfl), flatOp_thenAs o.bsmooth.flat o'.bsmooth.flat hg]
  rfl

lemma flat_then_pick (α : Op f) (w : i ≫ p = f) (hf : BRep f)
    {n} (hp : BFlat p n) (d : OpenImm (Space.diagonal p)) :
    (flatOp p).thenAs (α.pick w) w = α := by
  have o := openImm_pickGraph w d
  have e : pickGraph w ≫ pb.fst f p = 𝟙 _ := rfl
  have b : pickGraph w ≫ pb.fst f p ≫ f = f := by rw [← Category.assoc,e,Category.id_comp]
  have s := pb.isPullback f p
  erw [pick,
    ← assoc _ _ _ hp.rep (hf.base s) o.bsmooth.rep s.w.symm b,
    interchange α _ hf hp.rep s rfl s.w.symm,
    flatOp_base hp s.flip,
    assoc _ _ _ hf (hp.base s.flip).rep o.bsmooth.rep _ b e (Category.id_comp _),
    flatOp_thenAs (hp.base s.flip) o.bsmooth.flat e,
    flatOp_id,thenAs_unit α hf]

end Op

lemma Op.bijective_pick_smooth [FlatAPI k] (w : i ≫ p = f) (hf : BRep f)
    (hp : BSmooth p 0) (d : OpenImm (Space.diagonal p)) :
    Function.Bijective fun α : Op f => α.pick w := by
  rw [← Function.Bijective.of_comp_iff' (hp.strong.bijective (Op.rep_pick w hf d) w)]
  convert (Function.bijective_id (α := Op f)) using 1
  exact funext fun α => α.flat_then_pick w hf hp.flat d


omit [ChowBM k] [Biv (Space k)] [Orientation k] in
private lemma pickGraph_factor (w : i ≫ p = f)
    {a : Y ⟶ Z} {g : Y ⟶ X} {j : Y ⟶ E} (ef : a ≫ f = g)
    (w' : j ≫ p = g) (ei : a ≫ i = j) :
    ∃ b : pb g p ⟶ pb f p,
      IsPullback (pb.fst g p) b a (pb.fst f p) ∧
      b ≫ pb.snd f p = pb.snd g p ∧
      IsPullback a (pickGraph w') (pickGraph w) b := by
  let b := pb.lift (pb.fst g p ≫ a) (pb.snd ..)
    (f := f) (g := p) (by rw [Category.assoc,ef,pb.condition])
  have s : IsPullback (pb.fst g p) b a (pb.fst f p) :=
    .of_bot (by rw [ef]; exact pb.isPullback ..) rfl (pb.isPullback ..)
  exact ⟨b,s,rfl,.of_bot (by exact IsPullback.of_id_snd (f := a))
    ((pb.isPullback ..).hom_ext rfl ei) s.flip⟩

variable [FlatBasic k] {a : Y ⟶ Z} {g : Y ⟶ X} {j : Y ⟶ E}

/-- Picking commutes with proper pushforward. -/
lemma Op.post_pick (α : Op g) (w : i ≫ p = f) (hf : BRep f)
    (d : OpenImm (Space.diagonal p))
    (ha : BProper a) (ef : a ≫ f = g) (w' : j ≫ p = g) (ei : a ≫ i = j) :
    (α.post a ef).pick w = (α.pick w').post a ei := by
  obtain ⟨b,t,eb,r⟩ := pickGraph_factor w ef w' ei
  have o := openImm_pickGraph w d
  erw [pick,post_base α ha hf _ t eb (pb.isPullback ..),
    post_thenAs _ _ (ha.base t) (hf.base (pb.isPullback ..)) o.bsmooth.rep r _ _ (by rfl) ei,
    flatOp_base o.bsmooth.flat r]
  rfl

/-- Picking commutes with further composition. -/
lemma Op.thenAs_pick (α : Op f) (β : Op a) (w : i ≫ p = f) (hf : BRep f)
    (d : OpenImm (Space.diagonal p))
    (ha : BRep a) (ef : a ≫ f = g) (w' : j ≫ p = g) (ei : a ≫ i = j) :
    (α.thenAs β ef).pick w' = (α.pick w).thenAs β ei := by
  obtain ⟨b,t,eb,r⟩ := pickGraph_factor w ef w' ei
  have o := (openImm_pickGraph w d).bsmooth
  have ha' : (β.base t).base r.flip = β := by
    rw [base_base]
    exact base_id _
  erw [pick,pick, thenAs_base _ _ hf ha (pb.isPullback ..) t eb,
    assoc _ _ _ (hf.base (pb.isPullback ..)) (ha.base t) (openImm_pickGraph w' d).bsmooth.rep
      _ _ r.w.symm (by rw [Category.assoc]; exact ei),
    ← flatOp_base o.flat r, interchange (flatOp _) _ o.rep (ha.base t) r rfl r.w.symm, ha',
    ← assoc _ _ _ (hf.base (pb.isPullback ..)) o.rep ha (by rfl) ei]

end OAI.NumberTheory.Langlands.AG
