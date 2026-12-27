module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.DoubleSharp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Words
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpsAvail

/-!
# Maps of one-coordinate words

For single coordinate words, we keep track of sensor matrix
entries by commutation with the **tone**, i.e. scalar Betti
matrix entry. Given a key, words become quasiordered by existence
of an operation at cost zero compatible this way. We also
pack operations paying costs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Tune
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat

structure Note (I : Type) where
  word : Wrd I
  uniq : Unique word.ι

namespace Note
attribute [local instance 100] Note.uniq

variable {I : Type}

instance : One (Note I) := ⟨⟨1,Unique.mk' Unit⟩⟩
instance : Mul (Note I) :=
  ⟨fun x y => ⟨x.word * y.word, Unique.mk' (x.word.ι × y.word.ι)⟩⟩

@[simp] lemma word_one : (1 : Note I).word = 1 := rfl
@[simp] lemma word_mul (x y : Note I) : (x * y).word = x.word * y.word := rfl

abbrev majors (i : I) (c : ℝ) : Note I := ⟨C i c, by infer_instance⟩
abbrev minors (i : I) (c : ℝ) : Note I := ⟨.ins minus i c, by infer_instance⟩

variable (x y : Note I) (p : Nat.Primes) (g : I → GQ)

def tone : ℤ_[p] :=
  x.word.act (fun a l => a.coeff.act p (ArchSector.ofRep (g l.1)).gal) default default

lemma tone_weave (w : WW.Weave x.word y.word) :
    y.tone p g = x.tone p g := by
  unfold tone
  rw [← w.act, Subsingleton.elim (w.e default) default]

@[simp] lemma tone_one : (1 : Note I).tone p g = 1 :=
  Matrix.one_apply_eq ..

@[simp] lemma tone_mul : (x*y).tone p g = x.tone p g * y.tone p g := by
  unfold tone
  rw [Subsingleton.elim (default : (x*y).word.ι) (default,default)]
  rfl

lemma tone_ne : x.tone p g ≠ 0 := by
  let D (a : Letter) (l : I × ℝ) := a.coeff.act p (ArchSector.ofRep (g l.1)).gal
  let E (a : Letter) (l : I × ℝ) := a.coeff.act p (ArchSector.ofRep (g l.1)).gal⁻¹
  have e : x.word.act D * x.word.act E = 1 := by
    rw [← WW.act_muls, ← x.word.act_ones]
    refine WW.act_congr fun a l _ => ?_
    dsimp only [D, E]
    erw [← map_mul (a.coeff.act p), mul_inv_cancel, map_one]
  have s := congrArg (fun M => M default default) e
  simp [Matrix.mul_apply] at s
  exact left_ne_zero_of_mul_eq_one s

lemma tone_pair (i : I) (c : ℝ) :
    (majors i c).tone p g * (minors i c).tone p g = 1 := by
  let a := (ArchSector.ofRep (g i)).gal
  let h := (plus.coeff.act p)
  change h a () () * (plus.coeff.dual.act p a () ()) = 1
  rw [Coeff.dual_act, Matrix.transpose_apply]
  have s : h a * h a⁻¹ = 1 := by
    erw [← map_mul h, mul_inv_cancel, map_one]
  have e := congrArg (fun M => M () ()) s
  let _ : Unique plus.coeff.ι := inferInstanceAs (Unique Unit)
  simp [Matrix.mul_apply] at e
  exact e


variable {p}

structure Plays (k : WKey I) (d : STw p I) (f : WOp x.word y.word) : Prop where
  paid : f.Paid k d
  hears (g : I → GQ) (hg : k.Labels g) (i j) :
    y.tone p g * f.mat p g i j = x.tone p g

namespace Plays
variable {x y}
variable {z : Note I} {k : WKey I} {d e : STw p I}
variable {f f' : WOp x.word y.word} {t : WOp y.word z.word}

lemma mat_eq (hf : Plays x y k d f) (hf' : Plays x y k e f') (hg : k.Labels g) :
    f.mat p g = f'.mat p g :=
  Matrix.ext fun i j => mul_left_cancel₀ (y.tone_ne p g)
    ((hf.hears _ hg i j).trans (hf'.hears _ hg i j).symm)

lemma id : Plays x x k (0 : STw p I) (.id _) := by
  refine ⟨⟨by simp,by simp,by simp⟩,fun g _ i j => ?_⟩
  rw [Subsingleton.elim j i,WOp.mat_id,Matrix.one_apply_eq,mul_one]

lemma relax (hf : Plays x y k d f) (h : d ≤ e) : Plays x y k e f :=
  ⟨hf.paid.relax h,hf.hears⟩

lemma comp (hf : Plays x y k d f) (ht : Plays y z k e t) :
    Plays x z k (d+e) (f.comp t) := by
  refine ⟨hf.paid.comp ht.paid,fun g hg i j => ?_⟩
  rw [WOp.mat_comp,Matrix.mul_apply,Fintype.sum_unique,← mul_assoc,ht.hears g hg,hf.hears g hg]

lemma left (hf : Plays x y k d f) (z : Note I) :
    Plays (z*x) (z*y) k d (f.left _) := by
  refine ⟨hf.paid.left _,fun g hg i j => ?_⟩
  rw [tone_mul,tone_mul,WOp.mat_left]
  change _ * ((1 : Matrix z.word.ι _ ℤ_[p]) i.1 j.1 * f.mat p g i.2 j.2) = _
  rw [Subsingleton.elim j.1 i.1,Matrix.one_apply_eq,one_mul,mul_assoc,hf.hears g hg]

lemma right (hf : Plays x y k d f) (z : Note I) :
    Plays (x*z) (y*z) k d (f.right _) := by
  refine ⟨hf.paid.right _,fun g hg i j => ?_⟩
  rw [tone_mul,tone_mul,WOp.mat_right]
  change _ * (f.mat p g i.1 j.1 * (1 : Matrix z.word.ι _ ℤ_[p]) i.2 j.2) = _
  rw [Subsingleton.elim j.2 i.2,Matrix.one_apply_eq,mul_one,mul_right_comm,hf.hears g hg]

end Plays

/-- The comparison at a given cost. -/
def Grants (k : WKey I) (d : STw p I) : Prop :=
  ∃ f, Plays x y k d f

namespace Grants
variable {x y}
variable {z : Note I} {k : WKey I} {d e : STw p I}

lemma refl : x.Grants x k (0 : STw p I) := ⟨_,Plays.id⟩

lemma relax (a : x.Grants y k d) (h : d ≤ e) : x.Grants y k e :=
  let ⟨_,h₀⟩ := a; ⟨_,h₀.relax h⟩

lemma comp (a : x.Grants y k d) (b : y.Grants z k e) :
    x.Grants z k (d+e) :=
  let ⟨_,a⟩ := a; let ⟨_,b⟩ := b; ⟨_,a.comp b⟩

lemma pre (b : y.Grants z k d) (a : x.Grants y k (0 : STw p I)) :
    x.Grants z k d :=
  (a.comp b).relax (zero_add _).le

lemma post (a : x.Grants y k d) (b : y.Grants z k (0 : STw p I)) :
    x.Grants z k d :=
  (a.comp b).relax (add_zero _).le

lemma left (a : x.Grants y k d) (z : Note I) : (z*x).Grants (z*y) k d :=
  let ⟨_,a⟩ := a; ⟨_,a.left _⟩

lemma right (a : x.Grants y k d) (z : Note I) : (x*z).Grants (y*z) k d :=
  let ⟨_,a⟩ := a; ⟨_,a.right _⟩

lemma weave (w : WW.Weave x.word y.word) :
    x.Grants y k (0 : STw p I) := by
  refine ⟨.weave w,⟨by simp [WOp.Single], WOp.weave_avail w,by simp⟩,fun g _ i j => ?_⟩
  rw [tone_weave x y p g w, WOp.mat_weave]
  change _ * Int.cast (w.mat i j) = _
  rw [w.mat_apply,ite_eq_left (Subsingleton.elim ..),Int.cast_one,mul_one]

lemma swap (x y : Note I) : (x*y).Grants (y*x) k (0 : STw p I) :=
  weave (.swap ..)

lemma ev (i : I) (c : ℝ) :
    (minors i c * majors i c).Grants 1 k (0 : STw p I) := by
  have h : (WOp.ev (majors i c).word).Paid k (0 : STw p I) :=
    ⟨by rw [WOp.Single,WOp.keys_ev]; simp, WOp.ev_ins_avail plus i c,
      by rw [WOp.cost_ev,map_zero]⟩
  refine ⟨_,h, fun g _ u v => ?_⟩
  rw [tone_one,one_mul,tone_mul,mul_comm,tone_pair]
  change (WOp.ev (majors i c).word).mat p g u v = _
  rw [WOp.mat_ev]
  exact (Matrix.evalMat_apply _ (majors i c).word.ι u v).trans (ite_eq_left (Subsingleton.elim ..))

lemma coev (i : I) (c : ℝ) :
    (1 : Note I).Grants (majors i c * minors i c) k (0 : STw p I) := by
  have h : (WOp.coev (majors i c).word).Paid k (0 : STw p I) :=
    ⟨by rw [WOp.Single,WOp.keys_coev]; simp, WOp.coev_ins_avail plus i c,
      by rw [WOp.cost_coev,map_zero]⟩
  refine ⟨_,h, fun g _ u v => ?_⟩
  rw [tone_one,tone_mul,tone_pair,one_mul]
  change (WOp.coev (majors i c).word).mat p g u v = _
  rw [WOp.mat_coev]
  exact (Matrix.coevalMat_apply _ (majors i c).word.ι u v).trans (ite_eq_left (Subsingleton.elim ..))

lemma unit (x : Note I) : (x*1).Grants x k (0 : STw p I) :=
  weave (WW.Weave.rUnit _)
lemma unit' (x : Note I) : x.Grants (x*1) k (0 : STw p I) :=
  weave (WW.Weave.rUnit _).symm

lemma assoc (x y z : Note I) : (x*y*z).Grants (x*(y*z)) k (0 : STw p I) :=
  weave (WW.Weave.assoc ..)
lemma assoc' (x y z : Note I) : (x*(y*z)).Grants (x*y*z) k (0 : STw p I) :=
  weave (WW.Weave.assoc ..).symm

variable {i : I} {c : ℝ}

lemma augment (a : (majors i c).Grants y k d) (x : Note I) :
    x.Grants (x * y * minors i c) k d :=
  (((a.right _).pre (coev i c)).left x |>.pre (unit' _)).post (assoc' ..)

lemma drop (a : y.Grants (majors i c) k d) (x : Note I) :
    (x * y * minors i c).Grants x k d :=
  ((((a.right _).post (swap ..)).post (ev i c)).left x |>.post (unit _)).pre (assoc ..)

lemma augment' (a : (majors i c).Grants x k d) (y : Note I) :
    y.Grants (x * y * minors i c) k d :=
  (a.augment y).post ((swap ..).right _)

lemma drop' (a : x.Grants (majors i c) k d) (y : Note I) :
    (x * y * minors i c).Grants y k d :=
  (a.drop y).pre ((swap ..).right _)

end Grants


variable {R : Realization} [R.World] [Finite I] [LinearOrder I]

namespace Grants

variable {x y} {k : WKey I} {d e : STw p I}
variable {f : WOp x.word y.word} {S : Sense R p I} {ps}
variable (h : x.Grants y k d) (hk : k.Covers S ps)

def op : WOp x.word y.word := h.choose

omit [Finite I] [LinearOrder I] in
lemma plays : Plays x y k d h.op := h.choose_spec

def sat (_ : k.Covers S ps) : Sat (S.slot x.word ps) (S.slot y.word ps) d :=
  h.plays.paid.sat _ _

lemma sat_eq (hf : Plays x y k d f) :
    h.sat hk = hf.paid.sat _ _ :=
  h.plays.paid.eq hf.paid hk (fun _ => h.plays.mat_eq _ hf)

lemma sat_relax (l : d ≤ e) : (h.relax l).sat hk = (h.sat hk).relax l :=
  (h.relax l).sat_eq hk (h.plays.relax l)

lemma sat_comp {z} (h' : y.Grants z k e) :
    (h.comp h').sat hk = (h.sat hk).comp (h'.sat hk) := by
  rw [(comp h h').sat_eq hk (h.plays.comp h'.plays)]
  exact h.plays.paid.sat_comp _ _ h'.plays.paid

lemma sat_eq_id (h : x.Grants x k d) (l : 0 ≤ d) :
    h.sat hk = (Sat.id _).relax l :=
  h.sat_eq hk (Plays.id.relax l)

lemma inverted (h' : y.Grants x k e) (l : 0 ≤ d+e) :
    (h.sat hk).InvertedBy (h'.sat hk) := by
  refine ⟨l,?_,?_⟩
  · rw [← sat_comp, sat_eq_id _ _ l]
  · rw [← sat_comp, sat_eq_id _ _ ((add_comm ..).ge.trans' l)]

lemma descend {qs} (l : S.Restr ps qs) :
    (h.sat hk).descend (l _) (l _) = h.sat ⟨hk.wf,hk.restr.trans l⟩ :=
  h.plays.paid.descend hk l

abbrev arrow {t u : STw p I} (l : t + d ≤ u) :=
  (h.sat hk).Γ.app t u l

variable {z : Note I} {t u v : STw p I}

/-- Any such chains give the same operation when the costs compare. -/
lemma chain (h' : y.Grants z k e) (l : t + d ≤ u) (m : u + e ≤ v)
    {c} (g : x.Grants z k c) (le : d + e ≤ c) (tv : t + c ≤ v) :
    h.arrow hk l ≫ h'.arrow hk m = g.arrow hk tv := by
  have s : g.sat hk = ((h.sat hk).comp (h'.sat hk)).relax le := by
    rw [← sat_comp, ← sat_relax]
  unfold arrow
  rw [s,Sat.Γ_relax,Sat.Γ_comp,Sat.relax_app,Sat.comp_app _ _ l m]

lemma square {z' : Note I} {d' e' u' : STw p I}
    (h' : y.Grants z k e) (f : x.Grants z' k d') (f' : z'.Grants z k e')
    (l : t + d ≤ u) (m : u + e ≤ v) (l' : t + d' ≤ u') (m' : u' + e' ≤ v) :
    h.arrow hk l ≫ h'.arrow hk m = f.arrow hk l' ≫ f'.arrow hk m' := by
  have c : d + e ≤ v - t :=
    (le_sub_iff_add_le'.mpr ((add_assoc ..).ge.trans ((add_le_add l le_rfl).trans m)))
  have c' : d' + e' ≤ v - t :=
    (le_sub_iff_add_le'.mpr ((add_assoc ..).ge.trans ((add_le_add l' le_rfl).trans m')))
  have g := (h.comp h').relax c
  have le : t + (v - t) ≤ v := by simp
  rw [chain _ _ _ _ _ g c le, chain _ _ _ _ _ g c' le]

end Grants
end Note
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Tune
