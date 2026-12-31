module

public import OAI.NumberTheory.Langlands.AG.Bank
import OAI.NumberTheory.Langlands.AG.ColoringTint

public import OAI.NumberTheory.Langlands.AG.Focus
public import OAI.NumberTheory.Langlands.AG.BlowupDefect
import OAI.NumberTheory.Langlands.AG.Pick

/-!
# Focus: through-cut factorization; base change
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Set _root_.CategoryTheory AG Space locus

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [FlatBasic k]

/-- Picking preserves a through-cut factorization: the first factor pulls,
the second stays on the same source space. -/
lemma Op.pick_through {X Y Z P D : Space k} {j : Y ⟶ X} {f : Z ⟶ Y}
    (rj : BRep j) (rf : BRep f)
    {r : P ⟶ X} (dr : OpenImm (Space.diagonal r))
    {i : Z ⟶ P} (w : i ≫ r = f ≫ j)
    {u : D ⟶ Y} {d : D ⟶ P} (sq : IsPullback u d j r)
    (α : Op j) (β : Op f) :
    ∃ g : Z ⟶ D, ∃ e : g ≫ d = i, ∃ γ : Op g,
      ((α.thenOp β).pick w) = (α.base sq).thenAs γ e := by
  obtain ⟨g,gf,gi⟩ := sq.exists_lift f i w.symm
  let t := pb.isPullback f u
  obtain ⟨v,vf,vg⟩ := t.exists_lift (𝟙 _) g (by rw [Category.id_comp, gf])
  have vi : v ≫ pb.snd f u ≫ d = i := by rw [← Category.assoc, vg, gi]
  obtain ⟨o,k⟩ := (α.thenOp β).pick_base_any w (rf.comp rj) dr (.id_horiz i)
    (t.paste_vert sq) (Category.id_comp _) v vf vi
  rw [Op.base_id, Op.thenOp, Op.thenAs_base _ _ rj rf sq t rfl] at k
  exact ⟨g, gi, _, k.trans (Op.assoc _ _ _ (rj.base sq) (rf.base t)
    o.bsmooth.rep _ _ vg gi)⟩

variable [CycleAPI k]

omit [Orientation k] [FlatBasic k] in
lemma SupOp.through {P Z : Space k} {s t : Set P.Pt} (hs : IsClosed s) (ht : IsClosed t)
    {i : Z ⟶ P} {z : Z ⟶ locus s} {g : Z ⟶ locus t}
    (pz : BProper z) (ez : z ≫ incl s = i) (eg : g ≫ incl t = i)
    (α : SupOp t) (β : Op g) :
    ∃ γ, SupOp.bind (s := s) Set.Subset.rfl α γ = (α.thenAs β eg).post z ez := by
  have sq := (locus.pb (incl t) s).flip
  obtain ⟨a,rfl,ea⟩ := sq.exists_lift z g (ez.trans eg.symm)
  have ps := (Carries.of_closed hs).proper
  have pt := (Carries.of_closed ht).proper
  have pm := pt.base sq.flip
  have pa := BProper.of_comp pz pm.rep
  have ew : a ≫ incl _ ≫ incl t = i := by rw [← Category.assoc, ea, eg]
  refine ⟨β.post a ea, ?_⟩
  rw [SupOp.bind_apply, Op.thenOp, Op.thenAs_post _ _ pt.rep pa (ps.base sq).rep _ _ eg ew]
  exact Op.post_post _ pa pm ps.rep _ _ ez

namespace palette.Wrap

lemma focus_cut [ChowModelAPI k]
    {Z X S T : Space k} {f : Z ⟶ X} (w : Wrap f) (rf : BRep f)
    (hs : IsClosed (cap f Unit))
    {j : S ⟶ X} {z : T ⟶ Z} {f' : T ⟶ S}
    (pj : BProper j) (sq : IsPullback z f' f j)
    {t : Set (palette f Unit).Pt} (ht : IsClosed t) {u : locus t ⟶ S}
    (d : IsPullback u (incl t) j (proj f Unit)) (α : Op j) (β : Op f') :
    ∃ γ, SupOp.bind Set.Subset.rfl (α.base d) γ = w.focus (α.cutPush sq β) := by
  have pz := pj.base sq.flip
  have rep := (Carries.of_closed hs).proper.rep
  have pe : BProper w.embark :=
    BProper.of_comp w.classifier.closedImm.bproper rep
  have lift : (z ≫ w.embark) ≫ incl _ = z ≫ w.mark := rfl
  have a : (z ≫ w.mark) ≫ proj f Unit = f' ≫ j := by
    rw [Category.assoc, w.comm, sq.w]
  obtain ⟨g,eg,δ,e⟩ := Op.pick_through pj.rep (rf.base sq) w.classifier.diagonal a d α β
  rw [w.focus_apply, Op.cutPush, Op.post_pick _ _ rf w.classifier.diagonal pz sq.w a rfl,
    Op.post_post _ pz pe rep _ _ lift, e]
  exact SupOp.through hs ht (pz.comp pe) lift eg _ _

lemma focus_bank [ChowModelAPI k] {X Y Z W : Space k}
    {a : W ⟶ Z} {b : Y ⟶ X} {p : Z ⟶ X} {q : W ⟶ Y}
    (rp : BRep p) (hp : IsClosed (cap p Unit)) (hq : IsClosed (cap q Unit))
    (cp : Colorable p) (s : IsPullback a q p b)
    (w : Wrap p) (v : Wrap q) (x : Op p) :
    SupOp.enlarge (cap_bank cp s Unit).subset
      (SupOp.pull (bank cp s Unit) rfl (w.focus x)) = v.focus (x.base s) := by
  have e : IsPullback a v.mark w.mark (bank cp s Unit) := by
    refine IsPullback.of_bot ?_ ?_ (pb_bank cp s Unit)
    · rw [v.comm,w.comm]
      exact s
    · exact hom_ext fun _ y => Picked.ext (w.picked _) ((picked_bank ..).mpr ⟨y,v.picked y,rfl⟩)
  rw [w.focus_apply, v.focus_apply,
    SupOp.lax_post hp hq w.classifier.closedImm.bproper _ _ e v.embark_incl,
    Op.pick_base x w.comm rp w.classifier.diagonal e s v.comm (bank_proj cp s Unit)]

end OAI.NumberTheory.Langlands.AG.palette.Wrap
