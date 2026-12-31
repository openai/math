module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Basin
public import OAI.NumberTheory.Langlands.LatticeModifications.CrossWind
import OAI.NumberTheory.Langlands.LatticeModifications.OrientationLaws
import OAI.NumberTheory.Langlands.AG.Op.Wind.WindProd

/-!
# Strong cover in context
-/

@[expose] public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Op.Wind
open Space

variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)]
  {X Y Z B P : Space k} {p : P ⟶ B} {f : X ⟶ Y} {b : X ⟶ B} {d e : ℤ}

def Splice (p : P ⟶ B) (b : X ⟶ B) (f : X ⟶ Y) (d : ℤ) :=
  Wind (pb.snd p b ≫ f) d

lemma Splice.id {f : B ⟶ Y} (h : Wind (p ≫ f) d) :
    Splice p (𝟙 _) f d :=
  h.base ((pb.isPullback ..).paste_vert (.id_horiz f))

lemma Splice.post (h : Splice p b f d) {g : Y ⟶ Z} (h' : Wind g e) :
    Splice p b (f ≫ g) (d+e) := Wind.comp h h'

omit [BM (Space k)] [Biv (Space k)] in
private lemma slide (p : P ⟶ B) (b : X ⟶ B) (g : Z ⟶ X) :
    ∃ u, IsPullback u (pb.snd p (g ≫ b)) (pb.snd p b) g :=
  ⟨pb.lift (pb.fst ..) (_ ≫ g) (pb.condition ..),
    .of_right (pb.isPullback ..) rfl (pb.isPullback ..)⟩

lemma Splice.pre (h : Splice p b f d) {g : Z ⟶ X} (h' : Wind g e) :
    Splice p (g ≫ b) (g ≫ f) (e+d) := by
  obtain ⟨u,s⟩ := slide p b g
  unfold Splice
  rw [← s.w_assoc]
  exact (h'.base s.flip).comp h

lemma Splice.base (h : Splice p b f d) {X' Y' : Space k}
    {u : X' ⟶ X} {f' : X' ⟶ Y'} {v : Y' ⟶ Y}
    (s : IsPullback u f' f v) :
    Splice p (u ≫ b) f' d := by
  obtain ⟨q,t⟩ := slide p b u
  exact Wind.base h (t.paste_vert s)

end OAI.NumberTheory.Langlands.AG.Op.Wind

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
open AG Space

variable {R : Roster} [BM (Space R.k)] [Biv (Space R.k)]
  [ChainOrientation R.p R.k R.n R.E] [ChainOrientationLaws R.p R.k R.n R.E]
  {S : Shape R} (r : S.Rattle)

private lemma chainWind (w : List (Step R.n R.E)) :
    Op.Wind (chain.src R.p R.k w) (wordDim w) :=
  (chain.orient_strong _ _ w).wind

variable [CrossWind R.p R.k R.n R.E]

variable {r} in
lemma Hot.slotWind (z : r.Hot) {w : List (Step R.n R.E)}
    (hw : w = z.a.pre ++ ([z.a.x,z.a.y] ++ z.a.post)) :
    Op.Wind.Splice z.inlet (z.midAs hw) (chain.src ..) (wordDim w) := by
  subst w
  rw [wordDim_append, wordDim_append,Nat.cast_add,Nat.cast_add,add_comm,
    add_comm (wordDim [z.a.x,z.a.y] : ℤ)]
  exact
    (((Op.Wind.Splice.id (CrossWind.wind z.a.rx z.a.ry)).pre
       ((chainWind z.a.post).base
        (chain.isPullback _ _ [z.a.x,z.a.y] z.a.post).flip)).base
       (chain.isPullback _ _ z.a.pre _).flip).post (chainWind z.a.pre)

variable {r} in
lemma Hot.fstUpWind (z : r.Hot) :
    Op.Wind (gear.fst R.p R.k z.a.pre [z.a.x,z.a.y] [z.a.y,z.a.x] z.a.post ≫ chain.src ..)
      (wordDim (z.a.pre ++ ([z.a.x,z.a.y] ++ z.a.post))) :=
  z.slotWind rfl

lemma poolWind_of_aux
    (a : ℤ) (ea : Op.Wind S.auxiliary.toPt a)
    (ha : (S.dim : ℤ) = a + ∑ i, (wordDim (S.profile i).word : ℤ)) :
    Op.Wind.Splice r.flow r.footWells S.footing (S.dim : ℤ) := by
  let b : pi S.arenaSlot ⟶ r.rivers :=
    pi.lift fun z => pi.π S.arenaSlot z.i ≫ z.well
  have slots : Op.Wind.Splice r.flow b (pi.map (fun _ => pb.snd ..))
      (∑ i, (wordDim (S.profile i).word : ℤ)) :=
    Op.Wind.replace (fun _ _ => Hot.ext) Hot.well (pb.isPullback ..)
      (fun i => (chainWind _).base (pb.isPullback ..))
      (fun z => (z.slotWind _).base (pb.isPullback ..))
  rw [ha]
  exact slots.pre (ea.base (prod.isPullback _ _).flip)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
