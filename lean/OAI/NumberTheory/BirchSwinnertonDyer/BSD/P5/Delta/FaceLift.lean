module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.FamilySplit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Completion.API


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open P3.Stars P4 Slice CategoryTheory Limits Preadditive

variable {P : Rope.Config} {I : Finset ℕ} {r : ℕ}

section Grid

private def addr (I : Finset ℕ) (r : ℕ) (x : ℕ → ℝ) (i : I) : ℤ :=
  ⌊x i - x r⌋

private def grid (r) (k : I → ℤ) := {x | addr I r x = k}

private lemma sector (hr : r ∈ I) (k : I → ℤ) : IsSector I (grid r k) := by
  have : grid r k = ⋂ i : I, {x | x i - x r ∈ Set.Ico (k i : ℝ) (k i + 1 : ℝ)} := by
    ext
    simp [grid,addr,funext_iff,Int.floor_eq_iff,Set.mem_Ico]
  rw [this]
  exact .iInter fun i => .Ico i.property hr _ _

private def bigger (n : ℕ) (w : Window) : Window where
  toFun y := n * w y
  nonneg' y := mul_nonneg (Nat.cast_nonneg _) (w.nonneg y)
  smooth' := contDiff_const.mul w.smooth
  compact' := w.compact.mul_left

private lemma thick (P : Rope.Config) (hr : r ∈ I) (k : I → ℤ) :
    ∃ t : Tower (Rope.short P) I r, Thick I r (grid r k) t.test := by
  let lo (i) := if h : i ∈ I then (k ⟨i,h⟩ : ℝ) else 0
  let v (i) := Window.plateau (lo i - 1) (lo i + 1 + 1) 1
  let a (n) : Rope.Test P :=
    ⟨⟨I,r,hr,fun i _ => bigger n (v i)⟩,
      ⟨fun _ _ => trivial, fun _ => Rope.base.palette.const _⟩,
      by
        intro i _
        refine ⟨lo i - 1 - 1,lo i + 1 + 1 + 1, by linarith [P.large], ?_⟩
        intro _ y hy
        apply Set.Ioo_subset_Icc_self
        apply (Window.plateau_pos one_pos).mp
        exact pos_of_mul_pos_right hy (Nat.cast_nonneg _)⟩
  let t : Tower (Rope.short P) I r :=
    ⟨a,fun _ => rfl,fun _ => rfl, fun n => {
      sub := Finset.Subset.rfl
      center := rfl
      face := rfl
      wind := fun i _ _ =>
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n.le_succ) ((v i).nonneg _)
    }⟩
  refine ⟨t,fun i => Window.plateau (lo i) (lo i + 1) 1,
    fun _ _ => Window.plateau_le_one ..,?_,?_⟩
  · intro x hx i hi _
    dsimp only
    rw [show lo i = _ from _root_.dite_eq_left hi]
    exact Window.plateau_one one_pos (Set.Ico_subset_Icc_self
      (Int.floor_eq_iff.mp (congrFun hx ⟨i,hi⟩)))
  · intro M
    obtain ⟨n,hn⟩ := exists_nat_ge M
    refine ⟨n,fun i _ _ y hy => ?_⟩
    have : v i y = 1 := Window.plateau_one one_pos
      (Set.Ioo_subset_Icc_self ((Window.plateau_pos one_pos).mp hy))
    change M ≤ n * v i y
    rwa [this,mul_one]

private lemma cover (a : Rope.Test P) (fa : a.face = I) (ra : a.center = r) :
    ∃ s : Finset (I → ℤ), ∀ x ∈ a.times, addr I r x ∈ s := by
  subst I r
  have b (i : a.face) : ∃ s : Finset ℤ, ∀ x ∈ a.times, addr a.face a.center x i ∈ s := by
    by_cases h : i.val = a.center
    · exact ⟨{0}, by simp [addr,h]⟩
    have l : a.Leaf i := ⟨i.property,h⟩
    obtain ⟨u,v,-,e⟩ := a.property.2 i l
    refine ⟨Finset.Icc ⌊u⌋ ⌊v⌋, fun x hx => ?_⟩
    obtain ⟨i,j⟩ := e () _ (hx i l)
    exact Finset.mem_Icc.mpr ⟨Int.floor_mono i,Int.floor_mono j⟩
  choose s hs using b
  exact ⟨Fintype.piFinset s, fun x hx =>
    Fintype.mem_piFinset.mpr (fun i => hs i x hx)⟩

end Grid

variable {ι : Type*} [Fintype ι] {C : Type*} [Category* C] [Preadditive C]

private lemma dp (P : Rope.Config) : Domain Rope.base (Rope.short P) :=
  .short _ (by linarith [P.large])

variable {X : ι → P4.Slice (Rope.short P) C} {Y Z : P4.Slice (Rope.short P) C}
    {l : ∀ i, (X i).Laws} {m : Y.Laws} {o : Z.Laws}
variable (L : ∀ i, Completion (X := X i) (l i)) (M : Completion (X := Y) m) (N : Completion (X := Z) o)
    {f : ∀ i, X i ⟶ Y} {g : Y ⟶ Z}
    (h : ∀ a, FamilySplit (fun i => (f i).app a) (g.app a)) (e : ∀ i, (X i).Split)

include h e in
private lemma walk (t : Tower (Rope.short P) I r) :
    ∃ y : ∀ n, N.diagram.obj I ⟶ Y.obj (t.test n),
      (∀ n, y (n+1) ≫ Y.arr (t.step n).le = y n) ∧
      ∀ n, y n ≫ g.app _ = N.eval _ (t.face n).ge := by
  let A (n) := {y // y ≫ g.app _ = N.eval _ (t.face n).ge}
  have := (h (t.test 0)).split
  let start : A 0 := ⟨N.eval _ (t.face 0).ge ≫ section_ (g.app _), by simp⟩
  have step (n) (y : A n) : ∃ w : A (n+1), w.val ≫ Y.arr (t.step n).le = y.val := by
    obtain ⟨w,hw,k⟩ := (h (t.test (n+1))).fill (h (t.test n))
      _ (fun i => e i (t.step n)) (fun i => (f i).arr _) (g.arr _)
      (N.eval _ (t.face (n+1)).ge) y.val (by rw [N.eval_arr,y.property])
    exact ⟨⟨w,hw⟩,k⟩
  let u := Nat.rec (motive := A) start (fun n y => (step n y).choose)
  exact ⟨_,fun n => (step n (u n)).choose_spec,fun n => (u n).property⟩

include h e in
private lemma one (hr : r ∈ I) (k : I → ℤ) :
    ∃ y, y ≫ (M.morph N g).app I = (N.sector I).cut (grid r k) ∧
      y ≫ (M.sector I).cut (grid r k) = y := by
  obtain ⟨t,ht⟩ := thick P hr k
  obtain ⟨y,p,q⟩ := walk N h e t
  have s := sector hr k
  have s' (n) := s.mono (t.face n).ge
  obtain ⟨v,a,b⟩ := (M.tower_limit (dp P) t s ht).lift
    (fun n => y n ≫ Y.cut _ (grid r k))
    (fun n => by rw [Category.assoc, m.cut_arr _ (s' _), ← Category.assoc,p])
    (fun n => by rw [Category.assoc,m.cut_idem (s' n)])
  refine ⟨v,(N.tower_limit (dp P) t s ht).ext ?_ ((N.sector I).idem s) ?_,a⟩
  · rw [Category.assoc,← M.sector_morph _ s,← Category.assoc,a]
  · intro n
    rw [Category.assoc,M.morph_eval,N.sector_eval s,← Category.assoc,b,
      Category.assoc,g.cut (s' n),← Category.assoc,q]

open Filter

include h e in
private lemma glue (hr : r ∈ I) : IsSplitEpi ((M.morph N g).app I) := by
  choose y a b using one M N h e hr
  let z (s : Finset (I → ℤ)) := ∑ k ∈ s, y k
  have localLift (u : Rope.Test P) (fu : u.face = I) (ru : u.center = r) :
      ∃ p, (∀ᶠ s in atTop, z s ≫ M.eval u fu.ge = p) ∧
        p ≫ g.app _ = N.eval u fu.ge := by
    obtain ⟨t,ht⟩ := cover u fu ru
    refine ⟨z t ≫ M.eval u fu.ge, ?_, ?_⟩
    · filter_upwards [eventually_ge_atTop t] with s hs
      unfold z
      rw [sum_comp, sum_comp]
      refine (Finset.sum_subset hs ?_).symm
      intro k _ ne
      rw [← b k,Category.assoc,M.sector_eval_zero (sector hr k),comp_zero]
      exact Set.disjoint_left.mpr fun _ e f => ne (e ▸ ht _ f)
    · rw [Category.assoc,← M.morph_eval N g,← Category.assoc]
      simp only [z,sum_comp,a]
      rw [← sum_comp,← (N.sector I).biUnion (fun k _ => sector hr k)]
      · apply N.sector_eval_self (.biUnion (fun k _ => sector hr k))
        exact fun x hx => Set.mem_iUnion₂.mpr ⟨_,ht x hx,rfl⟩
      · exact fun _ _ _ _ ne =>
          Set.disjoint_left.mpr fun _ x y => ne (Eq.trans (Eq.symm x) y)
  choose p c d using localLift
  obtain ⟨w,hw⟩ := M.fixed_exists (dp P) hr p (by
    intro u v i fu ru fv rv
    obtain ⟨s,x,y⟩ := ((c u fu ru).and (c v fv rv)).exists
    rw [← x,← y,Category.assoc,M.eval_arr])
  exact .mk' ⟨w,N.fixed_ext (dp P) hr (fun u fu ru => by
    rw [Category.id_comp,Category.assoc,M.morph_eval,← Category.assoc,
      hw u fu ru,d])⟩

include h e in
public theorem FamilySplit.face (I) :
    FamilySplit (fun i => ((L i).morph M (f i)).app I) ((M.morph N g).app I) := by
  obtain rfl | ⟨r,hr⟩ := I.eq_empty_or_nonempty
  · exact .of_zero (fun i => (L i).empty) M.empty N.empty
  refine ⟨?_,?_,?_,glue M N h e hr⟩
  · intro i
    apply N.eval_ext
    intro a fa
    rw [Category.assoc,M.morph_eval,(L i).morph_eval_assoc,
        (h a).zero,comp_zero,zero_comp]
  · intro W x x' u
    funext i
    refine (L i).eval_ext (fun a fa => congrFun ((h a).inj
      (x := fun i => x i ≫ (L i).eval a fa.ge)
      (x' := fun i => x' i ≫ (L i).eval a fa.ge) ?_) i)
    simpa only [sum_comp,Category.assoc,Completion.morph_eval] using
      congrArg (· ≫ M.eval a fa.ge) u
  · intro W y u
    choose x v using fun a (fa : Slice.Test.face a = I) =>
      (h a).lift (y ≫ M.eval a fa.ge) (by
        rw [Category.assoc,← M.morph_eval N g,← Category.assoc,u,zero_comp])
    choose w z using fun i =>
      (L i).fixed_exists (dp P) hr (fun a fa _ => x a fa i) (by
        intro a b s fa _ fb _
        refine congrFun ((h b).inj (x := fun i => x a fa i ≫ (X i).arr s.le)
          (x' := x b fb) ?_) i
        rw [v b fb,← M.eval_arr fa.ge s.le,← Category.assoc,← v a fa]
        simp only [sum_comp,Category.assoc,Hom.arr])
    refine ⟨w,M.fixed_ext (dp P) hr (fun a fa ra => ?_)⟩
    rw [sum_comp, ← v a fa]
    exact Finset.sum_congr rfl (fun i _ => by
      rw [Category.assoc,(L i).morph_eval,← Category.assoc,z i a fa ra])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
