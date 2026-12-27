module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Cuts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Distance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Inverted
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.StepFee
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.High

/-!
# Exact sensor shifts

In a sensor, increasing a Tate cutoff is precisely multiplication
by a leg. We record operations that realize such precise shifts,
and (more generally) operations that admit an inverse paying a
given shift. These properties hold even on sensor slots with
additional cuts.

We will use precise shifts in the two projectors to read off
inclusions via thin contact, and sequences computing
leg restrictions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.SharedCat.Sat

open _root_.CategoryTheory CategoryTheory Limits
open scoped Cut

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

section
variable [Category* C] {F G : T ⥤ C} {v : Sat F G 0} {q s : Cut T}

/-- Cost-zero transformation is in fact a homogeneous isomorphism of cost `-q`. -/
def Gains (v : Sat F G 0) (q : Cut T) : Prop :=
  ∃ (f : Sat F G (-q.val)) (g : Sat G F q), f.InvertedBy g ∧
    v = f.relax (neg_nonpos.mpr q.2)

lemma Gains.cheaper (h : v.Gains q) (d : Slides G (q.val - s.val) s) :
    ∃ f : Sat F G (-s.val), f.relax (neg_nonpos.mpr s.2) = v := by
  obtain ⟨f,_,_,rfl⟩ := h
  refine ⟨(d.slide f).relax (by rw [← add_sub_assoc]; simp), ?_⟩
  exact congrArg (fun a => a.relax (show -q.val + _ + _ ≤ (0 : T) by
    rw [add_assoc, sub_add_cancel, neg_add_cancel])) (d.slide_refines f).eq_relax

end

open P2 QSlot
variable {I : Type*} [Finite I] [LinearOrder I] [Category* C] [Abelian C]
variable {F G : Sh I T C} {v : Sat F G 0} {q : Cut T} {t : T}

lemma Gains.ses (h : v.Gains q) (r : Reg G q) (c : Concentrated F t) :
    IsSES (v.Γ.app t t (add_zero t).le)
      ((Γmap (π G [q])).app t) := by
  obtain ⟨f,g,h,rfl⟩ := h
  have eq : t + -q.val = t - q := (sub_eq_add_neg ..).symm
  have := h.iso_app_zero (neg_add_cancel _).le eq.le eq.ge
  let e := asIso (f.app _ _ eq.le)
  have c' : Concentrated G (t - q) := by
    rw [concentrated_iff] at c ⊢
    let i : (RΓ F).obj t ≅ (RΓ G).obj (t - q) := (cech I).cochainFunctor.mapIso e
    exact CochainComplex.isLE_of_iso i _
  let j : (P2.Γ F).obj t ≅ (P2.Γ G).obj (t - q) := (sections I C).mapIso e
  refine (r.ses_sections c').of_iso j.symm (.refl _) (.refl _) ?_ (by simp)
  simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id, Iso.inv_comp_eq]
  exact (f.Γ.post eq.le _).symm

end BSD.SharedCat.Sat

namespace BSD.P4

open _root_.CategoryTheory CategoryTheory P2 SharedCat
open scoped Cut

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type}

structure WKey.Covers [Finite I] [LinearOrder I] (k : WKey I)
    (S : Sense R p I) (ps : List (Cut (STw p I))) : Prop where
  wf : k.WFAt p
  restr : S.Restr (k.scuts p) ps

lemma WKey.Covers.glob [Finite I] [LinearOrder I] {S : Sense R p I} {ps} :
    WKey.glob.Covers S ps :=
  ⟨by simp, S.restr_nil _⟩

namespace WOp

variable {k : WKey I} {d e : STw p I} {q s : Cut (STw p I)}
variable {x y z u v : Wrd I} {f f' : WOp x y} {g : WOp y z} {j : WOp u v}

/-- Available at sensor cost d. -/
structure Paid (f : WOp x y) (k : WKey I) (d : STw p I) : Prop where
  single : f.Single k
  avail : f.Avail
  fee : STw.ofTT p f.cost ≤ d

/-- Zero ordinary fee, invertible paying q. -/
structure Rebates (f : WOp x y) (k : WKey I) (q : Cut (STw p I)) : Prop where
  fair : f.Fair k
  rebate : ∃ g : WOp y x, g.Paid k q.val ∧
    (∀ l, k.Labels l → g.mat p l * f.mat p l = 1) ∧
    (∀ l, k.Labels l → f.mat p l * g.mat p l = 1)

/-- Zero ordinary fee, sharp shift. -/
structure Sharp (f : WOp x y) (k : WKey I) (q : Cut (STw p I)) : Prop
    extends Rebates f k q where
  sharp : ∃ f' : WOp x y, f'.Paid k (-q.val) ∧
    ∀ l, k.Labels l → f'.mat p l = f.mat p l


lemma Fair.paid (hf : f.Fair k) : f.Paid k (0 : STw p I) :=
  ⟨hf.single,hf.avail,hf.fee⟩

lemma Fair.left (hf : f.Fair k) (w : Wrd I) : (f.left w).Fair k :=
  ⟨hf.single.left _, hf.avail.left _, by simpa using hf.cost⟩

lemma Paid.relax (hf : f.Paid k d) (h : d ≤ e) : f.Paid k e :=
  ⟨hf.single,hf.avail,hf.fee.trans h⟩

lemma Paid.left (hf : f.Paid k d) (w : Wrd I) : (f.left w).Paid k d :=
  ⟨hf.single.left _, hf.avail.left _, by simpa using hf.fee⟩

lemma Paid.right (hf : f.Paid k d) (w : Wrd I) : (f.right w).Paid k d :=
  ⟨hf.single.right _, hf.avail.right _, by simpa using hf.fee⟩

lemma Paid.comp (hf : f.Paid k d) (hg : g.Paid k e) : (f.comp g).Paid k (d+e) :=
  ⟨hf.single.comp hg.single, hf.avail.comp hg.avail, by simpa using add_le_add hf.fee hg.fee⟩

lemma Rebates.left (hf : f.Rebates k q) (w : Wrd I) : (f.left w).Rebates k q := by
  obtain ⟨r,h,a,b⟩ := hf.rebate
  refine ⟨hf.fair.left _,_,h.left _, fun l hl => ?_, fun l hl => ?_⟩ <;>
    rw [mat_left, mat_left, ← Matrix.mul_kronecker_mul]
  · simp [a l hl]
  · simp [b l hl]

lemma Sharp.left (hf : f.Sharp k q) (w : Wrd I) : (f.left w).Sharp k q := by
  obtain ⟨r,h,a⟩ := hf.sharp
  exact ⟨hf.toRebates.left _,_,h.left _, fun l hl => by rw [mat_left, mat_left, a l hl]⟩

lemma Rebates.right (hf : f.Rebates k q) (w : Wrd I) : (f.right w).Rebates k q := by
  obtain ⟨r,h,a,b⟩ := hf.rebate
  refine ⟨hf.fair.right _,_,h.right _, fun l hl => ?_, fun l hl => ?_⟩ <;>
    rw [mat_right, mat_right, ← Matrix.mul_kronecker_mul]
  · simp [a l hl]
  · simp [b l hl]

lemma Sharp.right (hf : f.Sharp k q) (w : Wrd I) : (f.right w).Sharp k q := by
  obtain ⟨r,h,a⟩ := hf.sharp
  exact ⟨hf.toRebates.right _,_,h.right _, fun l hl => by rw [mat_right, mat_right, a l hl]⟩

lemma Rebates.comp (hf : f.Rebates k q) (hg : g.Rebates k s) : (f.comp g).Rebates k (q+s) := by
  obtain ⟨f',h,a,b⟩ := hf.rebate
  obtain ⟨g',i,c,d⟩ := hg.rebate
  refine ⟨hf.fair.comp hg.fair,_, (i.comp h).relax (add_comm ..).le, fun l hl => ?_, fun l hl => ?_⟩
  · rw [mat_comp, mat_comp, Matrix.mul_assoc, ← Matrix.mul_assoc (g'.mat p l),
      c l hl, Matrix.one_mul, a l hl]
  · rw [mat_comp, mat_comp, Matrix.mul_assoc, ← Matrix.mul_assoc (f.mat p l),
      b l hl, Matrix.one_mul, d l hl]

lemma Sharp.comp (hf : f.Sharp k q) (hg : g.Sharp k s) : (f.comp g).Sharp k (q+s) := by
  obtain ⟨f',h,a⟩ := hf.sharp
  obtain ⟨g',i,b⟩ := hg.sharp
  exact ⟨hf.toRebates.comp hg.toRebates,_, (h.comp i).relax (neg_add ..).ge,
    fun l hl => by rw [mat_comp, mat_comp, a l hl, b l hl]⟩

lemma Sharp.tensor (hf : f.Sharp k q) (hj : j.Sharp k s) : (f.tensor j).Sharp k (q+s) :=
  (hf.right _).comp (hj.left _)

open LegTwist

/-- Tate cutoff change exactly matches its leg. -/
lemma sharp_cutoff (j : I) {c d : ℝ} (h : c ≤ d) :
    (cutoff (.plus Primary.tate) j c d).Sharp .glob
      (legCut j ⟨Leg.band c d,Leg.band_nonneg.mpr h⟩ : Cut (STw p I)) := by
  have i (c d : ℝ) : (rollFee (.plus Primary.tate) j c d (Letter.plus Primary.tate).height).Paid .glob
      (oneLeg j (Leg.band c d) : STw p I) :=
    ⟨by simp, rollFee_height_avail j (.inr rfl), by simp⟩
  refine ⟨⟨fair_cutoff j h, _, i c d, by simp, by simp⟩, _, (i d c).relax ?_, by simp⟩
  change _ ≤ -(oneLeg j (Leg.band c d) : STw p I)
  rw [← map_neg, Leg.neg_band]


variable [Finite I] [LinearOrder I]

namespace Paid

variable (S : Sense R p I) (ps : List (Cut (STw p I)))

def sat (hf : f.Paid k d) : Sat (S.slot x ps) (S.slot y ps) d :=
  (f.eval S ps).relax hf.fee

lemma sat_comp (hf : f.Paid k d) (hg : g.Paid k e) :
    (hf.comp hg).sat S ps = (hf.sat S ps).comp (hg.sat S ps) := by
  unfold sat
  rw [eval_comp, Sat.relax_relax, Sat.relax_comp]

lemma sat_relax (hf : f.Paid k d) (h : d ≤ e) :
    (hf.relax h).sat S ps = (hf.sat S ps).relax h := rfl

variable {S ps}

lemma admits (hf : f.Paid k d) (hk : k.Covers S ps) : f.Admits S ps :=
  (hf.single.admits (hf.avail.ready S)).res hk.restr

lemma descend (hf : f.Paid k d) (hk : k.Covers S ps) {qs} (h : S.Restr ps qs) :
    (hf.sat S ps).descend (h x) (h y) = hf.sat S qs := by
  unfold sat
  rw [Sat.descend_relax, (hf.admits hk).descend h]


lemma eq (hf : f.Paid k d) (hf' : f'.Paid k d) (hk : k.Covers S ps)
    (he : ∀ l, k.Labels l → f.mat p l = f'.mat p l) :
    hf.sat S ps = hf'.sat S ps := by
  have c : k.Covers S (k.scuts p) := ⟨hk.wf, by simp⟩
  have e : hf.sat S (k.scuts p) = hf'.sat S (k.scuts p) :=
    hf.single.eval_eq hf'.single hk.wf (hf.avail.ready S) (hf'.avail.ready S) hf.fee hf'.fee
      (fun l hl => by rw [testMat, testMat, he l hl])
  rw [← hf.descend c hk.restr, ← hf'.descend c hk.restr, e]

lemma eq_id {f : WOp x x} (hf : f.Paid k d) (hk : k.Covers S ps) (h : 0 ≤ d)
    (he : ∀ l, k.Labels l → f.mat p l = 1) :
    hf.sat S ps = (Sat.id _).relax h := by
  have i : (id x).Paid k d := ⟨by simp, by simp, by simpa⟩
  rw [hf.eq i hk (by simpa)]
  exact rfl


lemma invertedBy {g : WOp y x} (hf : f.Paid k d) (hg : g.Paid k e)
    (hk : k.Covers S ps) (h : 0 ≤ d + e)
    (l : ∀ l, k.Labels l → g.mat p l * f.mat p l = 1)
    (r : ∀ l, k.Labels l → f.mat p l * g.mat p l = 1) :
    (hf.sat S ps).InvertedBy (hg.sat S ps) := by
  refine ⟨h, ?_, ?_⟩
  · rw [← sat_comp]
    exact (hf.comp hg).eq_id hk h (by simpa)
  · rw [← sat_comp]
    exact (hg.comp hf).eq_id hk _ (by simpa)

end Paid

abbrev Fair.sat (hf : f.Fair k) (S : Sense R p I) (ps) :=
  hf.paid.sat S ps

variable {S : Sense R p I} {ps : List (Cut (STw p I))}

lemma Fair.eq (hf : f.Fair k) (hf' : f'.Fair k) (hk : k.Covers S ps)
    (he : ∀ l, k.Labels l → f.mat p l = f'.mat p l) :
    hf.sat S ps = hf'.sat S ps :=
  hf.paid.eq hf'.paid hk he

lemma Fair.descend (hf : f.Fair k) (hk : k.Covers S ps) {qs} (h : S.Restr ps qs) :
    (hf.sat S ps).descend (h x) (h y) = hf.sat S qs :=
  hf.paid.descend hk h


lemma Rebates.cash (hf : f.Rebates k q) (hk : k.Covers S ps) :
    ∃ g : Sat (S.slot y ps) (S.slot x ps) q, (hf.fair.sat S ps).InvertedBy g :=
  let ⟨_,h,a,b⟩ := hf.rebate
  ⟨_, hf.fair.paid.invertedBy h hk (by simpa using q.2) a b⟩

lemma Sharp.gains (hf : f.Sharp k q) (hk : k.Covers S ps) :
    (hf.fair.sat S ps).Gains q := by
  obtain ⟨_,h,a,b⟩ := hf.rebate
  obtain ⟨_,i,c⟩ := hf.sharp
  refine ⟨_,_,i.invertedBy h hk (neg_add_cancel _).ge
    (fun l hl => by rw [c l hl, a l hl])
    (fun l hl => by rw [c l hl, b l hl]), ?_⟩
  rw [← Paid.sat_relax]
  exact ((i.relax (neg_nonpos.mpr q.2)).eq hf.fair.paid hk c).symm

end WOp
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
