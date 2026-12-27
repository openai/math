module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Bench
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Rod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OddArch

/-! # It's enough to solve the universal family -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed
open P2 BSD.Bound Log Filter SharedCat _root_.CategoryTheory CategoryTheory Category

variable {R : Realization} [R.World] {M : ModelPlan}
    {α : Type} {lo hi t : ℝ}

private structure Copy {X Y : Type} (R : Realization) [R.World] (u : Reel X) (v : Reel Y) where
  take : ∀ {a}, Tape R u a → Tape R v a
  plays {a b} {x : Tape R u a} {y : Tape R u b} {m} :
    x.Plays y m → (take x).Plays (take y) m

section
variable {x s t k d : ℝ} {m : BSD.Shape}
  (f : R.archL x m s t ⟶ R.archL x m s t)

private lemma prefix_of (le : d ≤ k)
    (h : f ≫ R.cropL x m s t s k = R.cropL x m s t s k) :
    f ≫ R.cropL x m s t s d = R.cropL x m s t s d := by
  rw [← R.cropL_comp (s' := s) (t' := k) (fun _ i => ⟨i.2.1, i.2.2.trans_le le⟩),
    ← assoc,h]

private abbrev T (d : ℝ) : R.archL x m s t ⟶ R.archL x m s t :=
  R.cropL x m s t s d ≫ R.cropL x m s d s t

private lemma tail_of (le : k ≤ d) (mid : d ≤ t)
    (h : T k ≫ f = f) : T d ≫ f = f := by
  rw [← h, ← assoc]
  apply congrArg (· ≫ f)
  unfold T
  rw [assoc,
    R.cropL_comp_assoc (t' := t) (b := k)
      (fun _ i => ⟨i.1.1,i.1.2.trans_le mid⟩),
    R.cropL_comp_assoc (t' := d) (b := k)
      (fun _ i => ⟨i.2.1, i.2.2.trans_le le⟩)]

end

private lemma copy (v : Box lo hi t) (r : Reel α)
    (center : r.Center t)
    (light : r.b.Light) (allow : ∀ i, M.Allows (r.B i)) (lin : Lin r.b.u r.c)
    (bound : Germ.Range lo hi r.c r.h r.s r.m r.l) :
    Nonempty (Copy R (Bench.reel M v) r) := by
  rcases r with ⟨b, B, c, h, s, m, l⟩
  change Lin b.u c at lin
  let u := v.run B lin
  have eh : h = u.h := Ctrl.ext (funext center.high)
  subst h
  have el : l = u.l := by
    refine Subtype.ext (Ctrl.ext (funext fun i => ?_))
    exact add_left_cancel ((center.far i).trans ((v.center B lin).far i).symm)
  subst l
  let j (i) : Bench M := (⟨_, (allow i).mem ()⟩, c i)
  have le : ((Bench.cost M).comp j).Le b :=
    (Budget.Le.of_same_scale (b := (Bench.cost M).comp j) (b' := .basic b.u) lin.poly rfl).trans light.basic_linLe.le
  let take {a} (x : Tape R (Bench.reel M v) a) :
      Tape R ⟨b, B, c, u.h, s, m, u.l⟩ a :=
    { f i := x.f (j i)
      tidy := (x.tidy.reindex j le).enlarge (fun i => R.live.mono ((allow i).pool ()))
      keep i := prefix_of _ (add_le_add le_rfl (bound.short i)) (x.keep (j i))
      tail i := tail_of _ (add_le_add le_rfl (bound.detect i)) (add_le_add le_rfl (bound.ml i))
        (x.tail (j i))
      idem i := x.idem _
      range i := x.range _ }
  exact ⟨⟨take, fun e i => e (j i)⟩⟩

private lemma seeded {P} (h : Seeded M lo hi P)
    (f : ∀ {X Y : Type} {u : Reel X} {v : Reel Y}, Copy R u v → P X u → P Y v)
    {g} (l : -g ≤ lo) (k : hi ≤ g) :
    Grows M.Allows g P := by
  unfold Grows
  filter_upwards [h.2, Box.eventual h.1] with t ht v α r c o
  exact f (copy v r c o.light o.blocks o.lin (o.bound.mono l k)).some (ht v)

public lemma Seeded.grows {a} (h : Seeded M lo hi (Solo R a))
    {g} (l : -g ≤ lo) (k : hi ≤ g) : Grows M.Allows g (Solo R a) :=
  seeded (R := R) h (fun f => Nonempty.map f.take) l k

public lemma Seeded.grows_suite {a b c : UW} {s : Rod a b c}
    (h : Seeded M lo hi (s.Suite R)) {g} (l : -g ≤ lo) (k : hi ≤ g) :
    Grows M.Allows g (s.Suite R) :=
  seeded (R := R) h
    (fun f ⟨_,_,_,i,p⟩ => ⟨_,_,_,f.plays i,f.plays p⟩) l k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed
