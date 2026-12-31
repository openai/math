module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio

/-!
# Moving around the active audience
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] (c : Trio)
  {X Y Z : c.A.N} {t : ℝ}

def post (f : Mor X Y) : Sb (c.EV t X) → Sb (c.EV t Y) :=
  ((c.EV t).map f).push

def pre (f : Mor X Y) : Sb (c.EV t Y) → Sb (c.EV t X) :=
  ((c.EV t).map f).pull

variable (f : Mor X Y) (g : Mor Y Z) (p q : Sb (c.EV t X))

lemma post_seq : c.post (f ≫ₐ g) p = c.post g (c.post f p) := by
  rw [post, AF.map_seq, Mor.seq_push]; rfl

lemma pre_seq (r : Sb (c.EV t Z)) : c.pre (f ≫ₐ g) r = c.pre f (c.pre g r) := by
  rw [pre, AF.map_seq, Mor.seq_pull]; rfl

lemma post_mono : Monotone (c.post (t := t) f) := Mor.push_mono _
lemma pre_mono : Monotone (c.pre (t := t) f) := Mor.pull_mono _

lemma post_id : c.post (aid _) p = p := by rw [post, AF.map_aid, Mor.aid_push]

lemma post_le {s} : c.post f p ≤ s ↔ p ≤ c.pre f s := Mor.push_le_iff

lemma cyl_post (Z) :
    c.A.R.cyl Z (c.post f p) = c.post (f ▷ₐ Z) (c.A.R.cyl Z p) := by
  rw [post,c.A.R.cyl_push,Active.wr_passive]; rfl

lemma post_dist : dist (c.post f p) (c.post f q) ≤ dist p q :=
  Mor.dist_push_le ..

lemma cyl_dist (Z) :
    dist (c.A.R.cyl Z p) (c.A.R.cyl Z q) = dist p q * c.A.W.rank Z := by
  change rdist _ _ = rdist _ _ * _
  rw [rdist_eq, rdist_eq, ← c.A.R.cyl_sup, ← c.A.R.cyl_inf, sub_mul]
  exact congrArg₂ _ (c.A.R.sb_cyl ..) (c.A.R.sb_cyl ..)

variable (i : IsoA X Y)

lemma post_inv : c.post i.inv (c.post i.hom p) = p := by
  rw [← post_seq,i.hom_inv,post_id]

lemma post_le_iff : c.post i.hom p ≤ c.post i.hom q ↔ p ≤ q :=
  ((c.EV t).iso i).hom_monic.push_le_push

lemma post_inj : Function.Injective (c.post (t := t) i.hom) :=
  (show Function.LeftInverse _ _ from fun _ => c.post_inv _ i).injective

lemma post_pre (r : Sb (c.EV t Y)) : c.post i.inv r = c.pre i.hom r := by
  apply c.post_inj i
  exact (c.post_inv r i.symm).trans (((c.EV t).iso i).hom_epic.push_pull _).symm

lemma post_rank : rk (c.post i.hom p) = rk p :=
  (len _).sb_push_monic ((c.EV t).iso i).hom_monic _

lemma lcyl_ker (Z) :
    c.post (tBraid X Z).hom (c.A.R.cyl Z ((c.EV t).map f).ker) =
      ((c.EV t).map (Z ◁ₐ f)).ker := by
  rw [c.A.R.cyl_ker,Active.wr_passive]
  have e : ((c.EV t).map (f ▷ₐ Z)).ker =
      c.pre (tBraid X Z).hom ((c.EV t).map (Z ◁ₐ f)).ker := by
    rw [pre, ← Mor.ker_seq, ← AF.map_seq, ← tBraid_nat, AF.map_seq, Mor.ker_seq,
      show ((c.EV t).map (tBraid Y Z).hom).ker = ⊥ from
        ((c.EV t).iso _).hom_monic.ker, Mor.pull_bot]
  rw [e, ← c.post_pre, ← post_seq]
  simp [post_id]

lemma post_down {s} (h : s ≤ t) :
    (c.A.W.down h Y).push (c.post f p) = c.post f ((c.A.W.down h X).push p) := by
  rw [post,post,← Mor.seq_push,← Mor.seq_push,c.A.W.down_nat]

lemma post_free (hp : c.A.R.SupportsSb ⊥ p) : c.A.R.SupportsSb ⊥ (c.post f p) := by
  intro m n h
  rw [post, c.A.R.moveSb_push, c.A.R.moveSb_push, hp h,
    Stored.move_passive, Stored.move_passive]

lemma cyl_free (hp : c.A.R.SupportsSb ⊥ p) (Z) :
    c.A.R.SupportsSb ⊥ (c.A.R.cyl Z p) := by
  intro m n h
  rw [c.A.R.moveSb_cyl,c.A.R.moveSb_cyl,hp h]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
