module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.Plateau

/-!
# Proofs: bbox tower and evaluation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Internal

open P3.Stars CategoryTheory Limits
universe v u

variable {ι : Type} {p : Aster ι Unit → Prop}
variable {C : Type u} [Category.{v} C]

variable {B : Base ι Unit} {I : Finset ι} {r : ι} {s : Set (ι → ℝ)}

/-- Clip all the `(I,r)` tests, monotonically, unchanged on `s`, to
shrinks of tower tests. -/
def Replete (t : Tower p I r) (s : Set (ι → ℝ)) : Prop :=
  ∃ f : Test p → Test p,
    (∀ ⦃a b⦄, Test.Shrink a b → f a ≤ f b) ∧
    (∀ a : Test p, a.face = I → a.center = r → a.Clip (f a) s) ∧
    (∀ a : Test p, a.face = I → a.center = r → ∃ n, t.test n ≤ f a)

section
variable [Preadditive C] {X : Slice p C} {l : X.Laws}
variable (F : Completion l) (t : Tower p I r)

private lemma lift_sector_value (l : X.Laws) (hs : IsSector I s)
    {Z : C} (x : ∀ n, Z ⟶ X.obj (t.test n))
    (compat : ∀ n, x (n+1) ≫ X.arr (t.step n).le = x n)
    (fixed : ∀ n, x n ≫ X.cut (t.test n) s = x n)
    {a b : Test p} (c : a.Clip b s) (dom : ∃ n, t.test n ≤ b) :
    ∃ y : Z ⟶ X.obj a, y ≫ X.cut a s = y ∧
      ∀ n (h : t.test n ≤ b), y ≫ X.arr c.le = x n ≫ X.arr h := by
  obtain ⟨k,hk⟩ := dom
  refine ⟨x k ≫ X.arr hk ≫ X.inv c, ?_, fun n h => ?_⟩
  · rw [Category.assoc,Category.assoc,l.inv_sector,
      l.arr_cut_assoc hk (hs.mono (t.face k).ge),← Category.assoc,fixed]
  · rw [Category.assoc,Category.assoc,l.inv_arr,
      l.arr_cut hk (hs.mono (t.face k).ge),← Category.assoc,fixed]
    rw [← t.compat l x compat (le_max_left k n),← t.compat l x compat (le_max_right k n),
      Category.assoc,Category.assoc,l.arr_arr,l.arr_arr]

private lemma replete_limit (dp : Domain B p) (hs : IsSector I s)
    (rep : Replete t s) : TowerLimit F t s := by
  obtain ⟨u,mono,clip,dom⟩ := rep
  constructor
  · intro Z f g hf hg agree
    refine F.fixed_ext dp t.mem (fun a ha ra => l.arr_ext (clip a ha ra)
      ((F.sector_fixed_iff hs _).mp hf _ _) ((F.sector_fixed_iff hs _).mp hg _ _) ?_)
    rw [Category.assoc,F.eval_arr,Category.assoc,F.eval_arr]
    obtain ⟨n,h⟩ := dom a ha ra
    rw [← F.eval_arr (t.face n).ge h,← Category.assoc,agree,Category.assoc]
  · intro Z x compat fixed
    choose y fixedY read using fun a ha ra =>
      lift_sector_value t l hs x compat fixed (clip a ha ra) (dom a ha ra)
    obtain ⟨f,hf⟩ := F.fixed_exists dp t.mem y (by
      intro a b ab ha ra hb rb
      apply l.arr_ext (clip b hb rb) _ (fixedY b hb rb)
      · obtain ⟨n,h⟩ := dom a ha ra
        rw [Category.assoc,l.arr_arr,l.arr_trans (clip a ha ra).le (mono ab),
          ← Category.assoc,read a ha ra n h,Category.assoc,l.arr_arr,
          read b hb rb n (h.trans (mono ab))]
      · rw [Category.assoc,l.arr_cut ab.le (clip a ha ra).sector,← Category.assoc,fixedY])
    refine ⟨f,F.fixed_ext dp t.mem (fun a ha ra => ?_),fun n => ?_⟩
    · rw [Category.assoc,F.sector_eval hs,← Category.assoc,hf a ha ra,fixedY]
    · rw [hf _ (t.face n) (t.center n)]
      let c := clip _ (t.face n) (t.center n)
      exact l.arr_ext c (fixedY _ _ _) (fixed n) (read _ _ _ n c.le)

end

private lemma bound (a : Test p) :
    ∃ M : ℝ, ∀ i ∈ a.face, ∀ y, a.wind i y ≤ M := by
  choose m hm using fun i =>
    (a.wind i).smooth.continuous.bddAbove_range_of_hasCompactSupport (a.wind i).compact
  exact ⟨a.face.sup' a.val.nonempty m, fun i hi y =>
    (hm i ⟨y,rfl⟩).trans (Finset.le_sup' _ hi)⟩

private lemma thick_replete (dp : Domain B p) (t : Tower p I r)
    (hs : IsSector I s) (ht : Thick I r s t.test) :
    Replete t s := by
  obtain ⟨u,small,one,grow⟩ := ht
  let crop (a : Test p) : Aster ι Unit :=
    { a.val with wind := fun i _ => a.wind i * u i }
  have shrink (a) (i) : (crop a).wind i () ≤ a.wind i := by
    intro y
    exact mul_le_of_le_one_right ((a.wind i).nonneg y) (small i y)
  have good (a) : p (crop a) := by
    obtain ⟨_,_,rfl|⟨_,_,rfl⟩⟩ := dp
    · exact ⟨a.property.1, fun _ => B.palette.const _⟩
    · exact ⟨⟨a.property.1.1, fun _ => B.palette.const _⟩,
        fun i hi => (a.property.2 i hi).of_le (fun _ => shrink a i)⟩
  refine ⟨fun a => ⟨crop a,good a⟩, ?_, ?_, ?_⟩
  · intro a b ab
    exact Aster.le_root ab.sub ab.center (fun i hi _ y =>
      mul_le_mul_of_nonneg_right (ab.wind hi y) ((u i).nonneg y))
  · rintro a rfl rfl
    refine {
      face := rfl
      center := rfl
      sub := Finset.Subset.rfl
      wind := fun i _ => shrink a i
      sector := hs
      plateau := ?_
    }
    intro x hx i hi
    change _ * u i (x i - x a.center) = _
    rw [one x hx i hi.1 hi.2,mul_one]
  · rintro a rfl rfl
    obtain ⟨M,hM⟩ := bound a
    obtain ⟨k,hk⟩ := grow M
    refine ⟨k,Aster.le_root (t.face k).le (t.center k) ?_⟩
    intro i hi _ y
    have hi₁ := (t.face k).le hi.1
    have hi₂ : i ≠ a.center := fun eq => hi.2 (eq.trans (t.center k).symm)
    obtain eq|pos := ((u i).nonneg y).eq_or_lt
    · change a.wind i y * u i y ≤ (t.test k).wind i y
      rw [← eq,mul_zero]
      exact Window.nonneg _ _
    · exact (shrink a i y).trans ((hM i hi₁ y).trans (hk i hi₁ hi₂ y pos))

variable [Preadditive C] {X : Slice p C} {l : X.Laws}

theorem tower_limit (F : Completion l) (dp : Domain B p)
    (t : Tower p I r) (hs : IsSector I s) (ht : Thick I r s t.test) :
    TowerLimit F t s :=
  replete_limit F t dp hs (thick_replete dp t hs ht)

/-- Even in a system of all stars, a given star can be handled
as short with a star-dependent span bound. -/
private lemma choose_span (dp : Domain B p) (a : Test p) :
    ∃ L : ℝ, B.Short L ≤ p ∧ B.Short L a.val := by
  obtain ⟨_,_,rfl|⟨L,_,rfl⟩⟩ := dp
  · choose x hx using fun i => (a.wind i).compact.isCompact.bddBelow
    choose y hy using fun i => (a.wind i).compact.isCompact.bddAbove
    let M := a.face.sup' a.val.nonempty (fun i => y i - x i)
    refine ⟨M+1,fun _ h => h.1,a.property, fun i hi => ?_⟩
    have le : y i - x i ≤ M := Finset.le_sup' (fun i => y i - x i) hi.1
    refine ⟨x i,y i,le.trans_lt (lt_add_one _),fun _ t ht => ?_⟩
    have support := subset_tsupport (a.wind i) ht.ne'
    exact ⟨hx i support,hy i support⟩
  · exact ⟨_,le_rfl,a.property⟩

private def bump (w v : Window) (n : ℕ) : Window where
  toFun y := w y + n * v y
  nonneg' _ := add_nonneg (w.nonneg _) (mul_nonneg (Nat.cast_nonneg _) (v.nonneg _))
  smooth' := w.smooth.add (contDiff_const.mul v.smooth)
  compact' := w.compact.add (v.compact.mul_left (f := fun _ => (n : ℝ)))

private lemma exists_tower (dp : Domain B p) (a : Test p) :
    ∃ (t : Tower p a.face a.center) (s : Set (ι → ℝ)), IsSector a.face s ∧
      Thick a.face a.center s t.test ∧ a.times ⊆ s ∧ (t.test 0).Shrink a := by
  classical
  obtain ⟨L,inc,short⟩ := choose_span dp a
  choose! x y width supp using fun i (hi : a.Leaf i) => short.2 i hi
  let d := fun i => (L - (y i - x i)) / 8
  have pos (i) (hi : a.Leaf i) : 0 < d i := by unfold d; linarith [width i hi]
  let v := fun i => Window.plateau (x i - d i) (y i + d i) (d i)
  let A (n : ℕ) : Aster ι Unit :=
    { a.val with wind := fun i _ => bump (a.wind i) (v i) n }
  have good (n) : p (A n) := by
    refine inc _ ⟨⟨short.1.1,fun _ => B.palette.const _⟩,fun i hi => ?_⟩
    refine ⟨x i - d i - d i,y i + d i + d i,by unfold d; linarith [width i hi], ?_⟩
    intro _ t ht
    change 0 < a.wind i t + n * v i t at ht
    by_cases h : 0 < v i t
    · exact Set.Ioo_subset_Icc_self ((Window.plateau_pos (pos i hi)).mp h)
    · have e := le_antisymm (le_of_not_gt h) ((v i).nonneg _)
      rw [e,mul_zero,add_zero] at ht
      obtain ⟨l,r⟩ := supp i hi () t ht
      constructor <;> linarith [pos i hi]
  let t : Tower p a.face a.center := {
    test := fun n => ⟨A n,good n⟩
    face := fun _ => rfl
    center := fun _ => rfl
    step := fun n => {
      face := rfl
      center := rfl
      sub := Finset.Subset.rfl
      wind := fun i _ z => by
        change a.wind i z + n * v i z ≤ a.wind i z + ↑(n+1 : ℕ) * v i z
        push_cast
        linarith [(v i).nonneg z]
    }
  }
  let leaves := a.face.erase a.center
  have mem (i) : i ∈ leaves ↔ a.Leaf i := Finset.mem_erase.trans and_comm
  let s := ⋂ i ∈ leaves, {z : ι → ℝ | z i - z a.center ∈ Set.Icc (x i) (y i)}
  refine ⟨t,s,?_,?_,?_,?_⟩
  · exact IsSector.biInter fun i hi => .Icc ((mem i).mp hi).1 a.mem _ _
  · refine ⟨fun i => Window.plateau (x i) (y i) (d i),
      fun _ _ => Window.plateau_le_one .., ?_, ?_⟩
    · intro z hz i hi ne
      exact Window.plateau_one (pos i ⟨hi,ne⟩)
        (Set.mem_iInter₂.mp hz i ((mem i).mpr ⟨hi,ne⟩))
    · intro M
      obtain ⟨n,hn⟩ := exists_nat_gt M
      refine ⟨n,fun i hi ne z hz => ?_⟩
      have pd := pos i ⟨hi,ne⟩
      have eq : v i z = 1 := Window.plateau_one pd
        (Set.Ioo_subset_Icc_self ((Window.plateau_pos pd).mp hz))
      change M ≤ a.wind i z + n * v i z
      rw [eq,mul_one]
      exact hn.le.trans (le_add_of_nonneg_left ((a.wind i).nonneg z))
  · intro z hz
    refine Set.mem_iInter₂.mpr fun i hi => ?_
    have leaf := (mem i).mp hi
    exact supp i leaf () _ (hz i leaf)
  · exact {
      face := rfl
      center := rfl
      sub := Finset.Subset.rfl
      wind := fun i _ z => by
        change a.wind i z ≤ a.wind i z + ↑(0 : ℕ) * v i z
        simp
    }

private lemma eval_factor (F : Completion l) (a : Test p)
    (t : Tower p a.face a.center) (hs : IsSector a.face s)
    (tl : TowerLimit F t s)
    (cover : a.times ⊆ s) (sm : (t.test 0).Shrink a)
    {Z : C} (x : ∀ n, Z ⟶ X.obj (t.test n))
    (compat : ∀ n, x (n+1) ≫ X.arr (t.step n).le = x n) :
    ∃ f : Z ⟶ F.diagram.obj a.face, f ≫ F.eval a le_rfl = x 0 ≫ X.arr sm.le := by
  have ht (n) := hs.mono (t.face n).ge
  obtain ⟨f,-,hf⟩ := tl.lift (fun n => x n ≫ X.cut (t.test n) s)
    (fun n => by rw [Category.assoc,l.cut_arr _ (ht _),← Category.assoc,compat])
    (fun n => by rw [Category.assoc,l.cut_idem (ht _)])
  refine ⟨f,?_⟩
  rw [← F.eval_arr (t.face 0).ge sm.le,← Category.assoc,hf,
    Category.assoc,l.cut_arr _ (ht _),l.cut_eq_id hs cover,Category.comp_id]

theorem eval_split (F : Completion l) (dp : Domain B p) (e : X.Split)
    (a : Test p) (h : a.face = I) : IsSplitEpi (F.eval a h.ge) := by
  subst I
  obtain ⟨t,s,hs,ht,cover,sm⟩ := exists_tower dp a
  have := e sm
  have hall (n) : IsSplitEpi (X.arr (t.step n).le) := e (t.step n)
  let x : ∀ n, X.obj a ⟶ X.obj (t.test n) :=
    Nat.rec (section_ (X.arr sm.le)) (fun n y => y ≫ section_ (X.arr (t.step n).le))
  obtain ⟨f,hf⟩ := eval_factor F a t hs (tower_limit F dp t hs ht) cover sm x (fun n => by
    change (x n ≫ section_ _) ≫ _ = x n
    rw [Category.assoc,IsSplitEpi.id,Category.comp_id])
  exact .mk' ⟨f,hf.trans (IsSplitEpi.id _)⟩

variable [HasLimitsOfShape ℕᵒᵖ C] [(lim (J := ℕᵒᵖ) (C := C)).PreservesEpimorphisms]

open Opposite

omit [Preadditive C] in
private lemma tower_epi (D : ℕᵒᵖ ⥤ C)
    (h : ∀ ⦃i j⦄ (f : i ⟶ j), Epi (D.map f)) :
    Epi (limit.π D (op 0)) := by
  let E := (Functor.const ℕᵒᵖ).obj (D.obj (op 0))
  let last (i : ℕᵒᵖ) : i ⟶ op 0 := (homOfLE (Nat.zero_le i.unop)).op
  let η : D ⟶ E := {
    app := fun i => D.map (last i)
    naturality := fun i j f =>
      (D.map_comp f (last j)).symm.trans (Category.comp_id (D.map (last i))).symm
  }
  have eη : Epi η := @NatTrans.epi_of_epi_app _ _ _ _ _ _ _ (fun i => h (last i))
  have eL : Epi (limMap η) := inferInstanceAs (Epi (lim.map η))
  let c : Cone E := { pt := D.obj (op 0), π := 𝟙 E }
  have : IsSplitEpi (limit.π E (op 0)) :=
    .mk' ⟨limit.lift E c,limit.lift_π c _⟩
  have eq : limMap η ≫ limit.π E (op 0) = limit.π D (op 0) := by
    rw [limMap_π]
    change _ ≫ D.map (𝟙 _) = _
    rw [D.map_id,Category.comp_id]
  rw [← eq]
  exact epi_comp (limMap η) (limit.π E (op 0))

theorem eval_epi (F : Completion l) (dp : Domain B p) (e : X.Epic)
    (a : Test p) (h : a.face = I) : Epi (F.eval a h.ge) := by
  subst I
  obtain ⟨t,s,hs,ht,cover,sm⟩ := exists_tower dp a
  let D : ℕᵒᵖ ⥤ C := {
    obj n := X.obj (t.test n.unop)
    map g := X.arr (t.shrink g.unop.le).le
    map_id _ := l.arr_refl _
    map_comp f g := l.arr_trans (t.shrink f.unop.le).le (t.shrink g.unop.le).le
  }
  have epi := tower_epi D (fun _ _ f => e (t.shrink f.unop.le))
  obtain ⟨f,hf⟩ := eval_factor F a t hs (tower_limit F dp t hs ht) cover sm
    (fun n => limit.π D (op n))
    (fun n => limit.w D (homOfLE (Nat.le_succ n)).op)
  have := e sm
  have : Epi (f ≫ F.eval a le_rfl) := by rw [hf]; infer_instance
  exact epi_of_epi f _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Internal
