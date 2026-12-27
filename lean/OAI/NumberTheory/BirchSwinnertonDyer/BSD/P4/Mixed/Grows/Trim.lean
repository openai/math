module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Growth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Develop
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Bench
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Supplies.Supply


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed
open P2 P3 Log Germ BSD.Bound SharedCat _root_.CategoryTheory CategoryTheory Filter

public lemma Grows.offers {R : Realization} [R.World] {U : Scope}
    {a : Letter} {δ : Matrix a.ι a.ι ℤ} {g : ℝ}
    (h : Grows U g (Plays R (twig a) δ)) (hg : 0 ≤ g) :
    Germ.Offers R U a δ g := by
  refine Supplies.iff_issue.mpr ?_
  intro α b B hb hB c hc y sy my ly ry hw M n C p d he
  refine ry.of_high ?_
  intro A
  obtain ⟨t, htape, tA, tg, tL, tH⟩ :
      ∃ t, (∀ r : Reel α, r.Center t → r.OK U g → Plays R (twig a) δ α r) ∧
        A ≤ t ∧ g ≤ t ∧ -a.lo ≤ t ∧ a.hi ≤ t := by
    apply Eventually.exists (f := atTop)
    unfold Grows at h
    filter_upwards [h, eventually_ge_atTop A, eventually_ge_atTop g,
      eventually_ge_atTop (-a.lo), eventually_ge_atTop a.hi] with t hh ha hb hc hd
    exact ⟨hh,ha,hb,hc,hd⟩

  let x := hc.mult t
  have v : Box (-g) g t := ⟨neg_le_neg tg, neg_le_self hg,tg⟩
  let r := v.run B hc
  let s : Cut (Ctrl b.u ℝ) := r.s
  let m : Cut (Ctrl b.u ℝ) := r.m
  let l : Cut (Ctrl b.u ℝ) := r.l
  have k := v.range B hc
  obtain ⟨z,plays⟩ := htape r (v.center ..) ⟨hb,hB,hc,k⟩
  refine ⟨x,s,m,l,hc.mult.monotone' tA,fun _ => le_rfl,fun _ => le_rfl,
    add_le_add le_rfl (hc.mult.monotone' tA), ?_⟩

  have lo (i) : -a.lo * Real.exp (c i) ≤ x i := hc.mult.monotone' tL i
  have hi (i) : x i + a.hi * Real.exp (c i) ≤ l.val i :=
    add_le_add le_rfl (hc.mult.monotone' tH i)

  exact develop (p := p) (d := d) hw
    (aligned_heft x l) (aligned_heft x s) (aligned_heft x m) k.sm k.ml
    (heft_split R B (w := fun i => Wrd.ins a () (c i)) (h := x) (t := l)
      (fun i => by simpa [neg_mul] using lo i)
      (fun i => by simpa using hi i))
    z.f z.tidy.over z.tidy.good (funext z.idem) z.range (funext z.keep)
    (by rw [← Category.assoc]; exact funext z.tail)
    (by rw [he]; exact funext plays)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed
