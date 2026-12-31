module

public import OAI.NumberTheory.Langlands.AG.Vapor
public import OAI.NumberTheory.Langlands.AG.Op.Tributary
public import OAI.NumberTheory.Langlands.LatticeModifications.CrossGap
public import OAI.NumberTheory.Langlands.LatticeModifications.Transpose
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hot.Anthem
import OAI.NumberTheory.Langlands.AG.QC.DualIso

/-!
## Recognition test
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.QIdeal.Stamp

variable {k : Type} [CommRing k] {X : Space k}

open QC
lemma sameSec_ofSec (u : Stamp X) (L : Line X) (s : L.sheaf.Sec)
    (h : ∃ e : (ofSec L s).L.sheaf ≅ u.L.sheaf, e.hom ≫ u.e = (ofSec L s).e) :
    ∃ i : u.L.dual.sheaf ≅ L.sheaf, u.sec.map i.hom = s := by
  obtain ⟨e,he⟩ := h
  let q := dualIso u.L.bund L.dual.bund e.symm
  have w : u.sec.map q.hom = s.map (bidualIso L.bund).hom := by
    refine Sec.ext fun A x => LinearMap.ext fun m => ?_
    exact congrArg (fun g => Hom.app g x m) he
  refine ⟨q ≪≫ (bidualIso L.bund).symm, ?_⟩
  change u.sec.map (q.hom ≫ (bidualIso L.bund).inv) = _
  rw [Sec.map_comp, w, ← Sec.map_comp, Iso.hom_inv_id, Sec.map_id]

end OAI.NumberTheory.Langlands.AG.QIdeal.Stamp

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hot
open AG Space QIdeal

variable {R : Roster} {S : Shape R} {r : S.Rattle}
variable (z : r.Hot)

abbrev pier := pair R.p R.k [z.a.x,z.a.y] [z.a.y,z.a.x]

abbrev river := chain R.p R.k [z.a.x,z.a.y]

abbrev inlet : z.pier ⟶ z.river := pair.fst ..

abbrev trackInk : QC.Line z.pier :=
  ⟨pair.bottle .., pair.bottle_rank R.p R.k z.a.x z.a.y z.a.y.down z.a.ry⟩

abbrev traceInk : z.trackInk.sheaf.Sec := pair.blot ..

def cipher : Stamp z.pier :=
  .ofSec _ z.traceInk

def Scent {U : Space R.k} (g : U ⟶ z.pier) (v : Stamp U) : Prop :=
  ∃ e : (z.cipher.pull g).L.sheaf ≅ v.L.sheaf,
    e.hom ≫ v.e = (z.cipher.pull g).e

variable {z}

lemma Scent.pull {X Y : Space R.k} {g : X ⟶ z.pier} {u : Stamp X}
    (w : z.Scent g u) (f : Y ⟶ X) :
    z.Scent (f ≫ g) (u.pull f) := by
  obtain ⟨i,e⟩ := w
  exact ⟨(QC.pull f).mapIso i, congrArg ((QC.pull f).map ·) e⟩

section
variable {m l l' : ℕ∞} {X Y : Space R.k} {G : GD X}
  {p : Y ⟶ X} {f : X ⟶ S.atlas l} {f' : Y ⟶ r.dst.atlas l'}

  {F : G.Map (S.gd l) f} {F' : (G.restrict p).Map (r.dst.gd l') f'}
  {e : EStamp G} {k : S.Fits m l} {k' : r.dst.Fits m l'}

lemma Anthem.scent (u : z.Anthem F F' e k k') :
    z.Scent (u.map ≫ uGear.core ..) e.stamp := by
  obtain ⟨i,h⟩ := u.equal
  exact ⟨(EQC.forget G).mapIso i, congrArg ((EQC.forget G).map ·) h⟩
end

variable (z)
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Crossing R.p R.k R.n R.E] [PairProper R.p R.k R.n R.E]
  [CycleAPI R.k] [FlatAPI R.k] [TotalChowAPI R.k] [EulerOnAPI R.k]
  [CrossGap R.p R.k R.n R.E]

abbrev trade : Op z.inlet := Corr.bare ..

lemma Scent.vapor
    {U X : Space R.k} [Good U] [Good X]
    {i : U ⟶ X} {C : Set X.Pt} (ci : Carries i C)
    {I : Op i} (hI : I.post i (Category.comp_id _) = 0)
    {v : Stamp X} (hv : v.sec.zeroSet ⊆ C)
    {B P : Space R.k} [Good B] {g : U ⟶ P}
    {a : P ⟶ z.pier} {p : P ⟶ B} {b : B ⟶ z.river}
    (sq : IsPullback a p z.inlet b)
    (w : z.Scent (g ≫ a) (v.pull i))
    (pg : BProper (g ≫ p)) (x : CH X) :
    push g (I.eval x) =
      (z.trade.base sq).eval (push (g ≫ p) (I.eval x)) := by
  obtain ⟨e,he⟩ := (v.pull i).sameSec_ofSec
    (z.trackInk.pull (g ≫ a)) (z.traceInk.pull (g ≫ a)) w
  exact Op.UGap.vapor ci hI v.L.dual.isLine v.sec hv z.trackInk.isLine
    z.traceInk (pair.fst_proper ..) (CrossGap.gap _ _ z.a.rx z.a.ry)
    sq e he pg x


lemma Scent.feeds
    {U X : Space R.k} [Good U] [Good X]
    {i : U ⟶ X} {C : Set X.Pt} (ci : Carries i C)
    {I : Op i} (hI : I.post i (Category.comp_id _) = 0)
    {v : Stamp X} (hv : v.sec.zeroSet ⊆ C)
    {w : U ⟶ z.pier} (s : z.Scent w (v.pull i))
    (x : CH X) :
    z.trade.Feeds (I.eval x) w := by
  intro B' P' _ g a p b sq e pg
  rw [← Op.base_eval]
  exact Scent.vapor z ci hI hv sq (e.symm ▸ s) pg x

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hot
