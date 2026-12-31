module

public import OAI.NumberTheory.Langlands.AG.Pick
import OAI.NumberTheory.Langlands.AG.Diagonal

/-!
# Base changes of picked operations onto sectors

Basic bivariant calculation. A chosen branch lies in a specified
subbranch (sector) which lies étale over an auxiliary stage.
The operation is known on the sector as an operation to the stage,
followed by the flat move onto that sector.
Thus, on a test where the chosen sheet is identified with the test's
stage via this étale lift, picking the operation evaluates simply as
the operation to the stage.
-/

public section

namespace OAI.NumberTheory.Langlands.AG

open Space _root_.CategoryTheory

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [FlatBasic k]
variable {X M P C V S A B D : Space k}

private lemma tail {q : V ⟶ C} (u : Op q) (hq : BRep q)
    {z : S ⟶ V} (hz : BFlat z 0)
    {s : S ⟶ C} (e : z ≫ q = s)
    {b : B ⟶ C} {d : D ⟶ B}
    {V' : Space k} {v : V' ⟶ V} {r : V' ⟶ B} (t : IsPullback v r q b)
    {j : D ⟶ pb s b} (hj : BFlat j 0) (jd : j ≫ pb.snd _ _ = d)
    {w : D ⟶ V'} (wv : w ≫ v = (j ≫ pb.fst _ _) ≫ z)
    (wr : w ≫ r = d) :
    ((u.thenAs (flatOp z) e).base (pb.isPullback s b)).thenAs (flatOp j) jd =
      (u.base t).thenAs (flatOp w) wr := by
  obtain ⟨a,av,ar⟩ := t.exists_lift (pb.fst s b ≫ z) (pb.snd s b)
    (by rw [Category.assoc,e,pb.condition])
  have sq : IsPullback (pb.fst s b) a z v :=
    .of_bot (by rw [ar,e]; exact pb.isPullback ..) av.symm t
  have ja : j ≫ a = w := t.hom_ext
    (by rw [Category.assoc,av,wv,Category.assoc]) (by rw [Category.assoc,ar,wr,jd])
  rw [Op.thenAs_base _ _ hq hz.rep t sq ar,
    flatOp_base hz, Op.assoc _ _ _ (hq.base t) (hz.base sq).rep hj.rep _ jd ja wr,
    flatOp_thenAs (hz.base sq) hj]

/-- Stage formula for picking. -/
lemma Op.pick_stage
    {f : M ⟶ X} {μ : M ⟶ P} {π : P ⟶ X}
    (x : Op f) (w : μ ≫ π = f) (hf : BRep f) (hp : OpenImm (diagonal π))
    {i : C ⟶ X} {r : V ⟶ M} {q : V ⟶ C} (v : IsPullback r q f i)
    {z : S ⟶ V} (hz : BFlat z 0)
    {m : A ⟶ C} (u : Op m) (hm : BRep m)
    {l : S ⟶ A} (hl : BFlat l 0) (diag : OpenImm (diagonal l))
    {s : S ⟶ C} (zs : z ≫ q = s) (ls : l ≫ m = s)
    (matchOp : (x.base v).thenAs (flatOp z) zs = u.thenAs (flatOp l) ls)
    {g : B ⟶ P} {b : B ⟶ C} (gb : g ≫ π = b ≫ i)
    {k : D ⟶ S} {d : D ⟶ B}
    (am : IsPullback (k ≫ l) d m b)
    (sel : IsPullback ((k ≫ z) ≫ r) d μ g) :
    (x.pick w).base sel = u.base am := by
  have ks : k ≫ s = d ≫ b := by rw [← am.w,Category.assoc,ls]
  let j := pb.lift _ _ ks
  have hj : BFlat j 0 := by
    obtain ⟨p,pl,pd⟩ := am.exists_lift (pb.fst s b ≫ l) (pb.snd s b)
      (by rw [Category.assoc,ls,pb.condition])
    have t : IsPullback (pb.fst s b) p l (k ≫ l) :=
      .of_bot (by rw [pd,ls]; exact pb.isPullback ..) pl.symm am
    have jp : j ≫ p = 𝟙 _ :=
      am.hom_ext (by rw [Category.assoc,pl,Category.id_comp]; rfl)
        (by rw [Category.assoc,pd,Category.id_comp]; rfl)
    have op : OpenImm (j ≫ p) := by rw [jp]; exact .of_isIso _
    exact (Diag.cancel OpenImm op (Diag.base _ diag t)).bsmooth.flat
  let z' := pb.lift (f := q) (g := b) (k ≫ z) d (by rw [Category.assoc,zs,ks])
  rw [(x.pick_base_any w hf hp sel ((pb.isPullback q b).paste_horiz v) gb z' rfl rfl).2,
    ← base_base _ v (pb.isPullback ..),
    ← tail _ (hf.base v) hz zs _ hj (by rfl) (by rfl) (by rfl),
    matchOp, tail _ hm hl ls am hj (by rfl) (w := 𝟙 _) (by rw [Category.id_comp]; rfl)
      (Category.id_comp _),
    flatOp_id, thenAs_unit _ (hm.base am)]

end OAI.NumberTheory.Langlands.AG
