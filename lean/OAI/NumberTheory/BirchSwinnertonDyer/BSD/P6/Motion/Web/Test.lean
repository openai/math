module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Web.Quiet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-! Rank criterion and related zero test helpers. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Web
open _root_.CategoryTheory CategoryTheory P3.Vol Ban _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open scoped ENNReal

variable {P : Probe.{0}} [P.Saturated]
variable {I K D : Type} (G : Web P D) {X Y Z : I × D → Ban ℝ P}

def commutator (f : VH X Y) (a : G.EOp X X) (b : G.EOp Y Y) :
    G.EOp X Y := G.post a f - G.pre f b

variable {G} {u s : I → ℝ} {R : Rate I}

lemma Pass.rank (f : VH X Y) (a : G.EOp X X) (b : G.EOp Y Y)
    (h : ∀ x, rk (f x) ≤ rankFee (s x.1)) :
    G.Pass u R s (G.commutator f a b) := by
  let S : Cuts X := fun x => ker (f (foot x))
  let T : Cuts Y := fun x => range (f (foot x))
  refine ⟨S,T,?_,0,fun _ _ => ⟨⟨_,_,rfl,h _⟩, h _⟩⟩
  rw [show G.trim S T (G.commutator f a b) = 0 from ?_]
  · exact .zero
  · funext x
    simp only [trim,S,T,commutator,Pi.sub_apply,Web.pre,Web.post,Preadditive.sub_comp,
      Category.assoc, Preadditive.comp_sub,Pi.zero_apply]
    apply sub_eq_zero.mpr
    trans 0
    · erw [←comp_over,range_comp_π]
      simp
    · erw [←Category.assoc,←comp_over,ker_ι_comp]
      simp

lemma Pass.rank_approx (f g : VH X Y) (a : G.EOp X X) (b : G.EOp Y Y)
    (hg : G.Pass u R (fun i => s i + 1) (G.commutator g a b))
    (h : ∀ x, rk (f x - g x) ≤ rankFee (s x.1 + 1)) :
    G.Pass u R s (G.commutator f a b) := by
  rw [show G.commutator f a b = G.commutator (f-g) a b + G.commutator g a b from by
    simp [commutator]; abel]
  exact (Pass.rank _ _ _ h).add hg

lemma Quiet.rank_approx (f : VH X Y) (a : G.EOp X X) (b : G.EOp Y Y)
    {w : I × ℕ → ℝ} (hw : Poly (fun x => |u x.1| + x.2) w)
    (g : VH (fun p => X (rerow Prod.fst p)) (fun p => Y (rerow Prod.fst p)))
    (hg : G.Quiet w (R.pull Prod.fst)
      (G.commutator g (G.pull Prod.fst a) (G.pull Prod.fst b)))
    (B : Growth) {c : ℝ} (hc : 0 < c)
    (h : ∀ i k d, rk (f (i,d) - g ((i,k),d)) ≤ rankFee (c * k - B |u i|)) :
    G.Quiet u R (G.commutator f a b) := by
  intro L r v hr t ht
  let y (j : L) := (t j + 1 + B |u (r j)|)/c
  let r' (j : L) := (r j, ⌈y j⌉₊)
  have hy : Poly v y := by
    unfold y
    change Poly v (fun j => u (r j)) at hr
    growth_bound
  have hz : Poly v (fun j => ⌈y j⌉₊) := by
    apply (hy.abs.add (Poly.const (c := 1) ..)).of_le
    intro j
    rw [abs_of_nonneg (by positivity)]
    exact (Nat.cast_le.mpr (Nat.ceil_mono (le_abs_self _))).trans
      ((Nat.ceil_lt_add_one (abs_nonneg _)).le.trans (le_abs_self _))
  have hr' : Poly v (w ∘ r') :=
    (hr.abs.add hz).trans (hw.comp r')
  rw [show G.pull r (G.commutator f a b) =
    G.commutator (fun i => f (rerow r i)) (G.pull r a) (G.pull r b) from rfl]
  apply Pass.rank_approx _ (fun i => g (rerow r' i))
  · rw [show G.commutator (fun i => g (rerow r' i)) (G.pull r a) (G.pull r b) =
      G.pull r' (G.commutator g (G.pull Prod.fst a) (G.pull Prod.fst b)) from rfl]
    exact hg r' hr' _ (ht.add (Poly.const ..))
  · rintro ⟨i,d⟩
    refine (h (r i) ⌈y i⌉₊ d).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg ?_)))
    exact le_sub_iff_add_le.mpr ((div_le_iff₀' hc).mp (Nat.le_ceil (y i)))

section
variable {W : I × D → Ban ℝ P}

def defect (G : Web P D) (a : G.EOp X Y) (b : G.EOp Z W)
    (f : VH X Z) (f' : VH Y W) := G.post a f' - G.pre f b

abbrev vCheap (u : I → ℝ) (R : Rate I) (f : VH X Y) : Prop :=
  vwt u R.w f ∧ (R.strict = true → f = 0)

lemma vCheap.pre {f : VH X Y} (h : vCheap u R f) {a : G.EOp Y Z} (ha : G.wt u 0 a) :
    G.Quiet u R (G.pre f a) := by
  apply Cheap.quiet
  exact ⟨by simpa using ha.pre_add h.1, fun e => by simp [h.2 e]⟩

lemma vCheap.post {f : VH Y Z} (h : vCheap u R f) {a : G.EOp X Y} (ha : G.wt u 0 a) :
    G.Quiet u R (G.post a f) := by
  apply Cheap.quiet
  exact ⟨by simpa using ha.post_add h.1, fun e => by simp [h.2 e]⟩

lemma Quiet.weaken_defect {a : G.EOp X Y} {b : G.EOp Z W}
    (ha : G.wt u 0 a) (hb : G.wt u 0 b)
    {f g : VH X Z} {f' g' : VH Y W}
    (hf : vCheap u R (f-g)) (hf' : vCheap u R (f'-g'))
    (h : G.Quiet u R (G.defect a b g g')) :
    G.Quiet u R (G.defect a b f f') := by
  have k := ((hf'.post ha).sub (hf.pre hb)).add h
  rw [post_sub_v,pre_sub_v,sub_sub_sub_comm,defect,sub_add_cancel] at k
  exact k

variable (β : I → Type) [∀ i, Fintype (β i)]
variable (hβ : Moderate u (fun i => Fintype.card (β i)))

abbrev vSig (X : I × D → Ban ℝ P) (p : Sigma β × D) := X (p.1.1,p.2)

abbrev vBatch (f : VH (vSig β X) (vSig β Y)) : VH X Y :=
  fun p => ∑ j, f (⟨p.1,j⟩,p.2)

lemma batch_defect (a : G.EOp X Y) (b : G.EOp Z W)
    (f : VH (vSig β X) (vSig β Z)) (f' : VH (vSig β Y) (vSig β W)) :
    G.batch β (G.defect (G.pull Sigma.fst a) (G.pull Sigma.fst b) f f') =
      G.defect a b (vBatch β f) (vBatch β f') := by
  funext x
  simp only [batch, defect, Pi.sub_apply, pre, post, pull, vBatch, sum_over,
    Preadditive.comp_sum, Preadditive.sum_comp]
  rw [← Finset.sum_sub_distrib]

include hβ in
lemma Quiet.batch_of_defect {a : G.EOp X Y} {b : G.EOp Z W}
    {f : VH (vSig β X) (vSig β Z)} {f' : VH (vSig β Y) (vSig β W)}
    (h : G.Quiet (u ∘ Sigma.fst) (R.pull Sigma.fst)
      (G.defect (G.pull Sigma.fst a) (G.pull Sigma.fst b) f f')) :
    G.Quiet u R (G.defect a b (vBatch β f) (vBatch β f')) := by
  rw [← batch_defect]
  exact h.batch β hβ

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Web
