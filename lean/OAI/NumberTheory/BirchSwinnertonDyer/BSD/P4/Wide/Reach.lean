module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.BandMapTame

/-!
## Reaching high and low; pulling back and lifting via bands

Quantitative versions of the width changes of Inc.lean. Also:
every high inclusion is split mono in the presence of a frame,
and band reads are split epic for appropriate anchors.
-/

@[expose] public section
noncomputable section

universe v u₀

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound

namespace BSD.P4.Wide

variable {V I J : Type} {C : Type u₀} [Category.{v} C] [Preadditive C]
variable (T : TameSys C) (h : V → ℝ) (u : I → ℝ)

variable {T h u}

def raiseTo (q : ℝ) (a : Pole V) (v : V) : Pole V :=
  a.update v (max ((q - deg a)+a v) (a v))

def lowerTo (q : ℝ) (a : Pole V) (v : V) : Pole V :=
  a.update v (min ((q - deg a)+a v) (a v))

section
variable (q : ℝ) (a : Pole V) (v : V)

theorem raiseTo_deg : q ≤ deg (raiseTo q a v) := by
  rw [raiseTo, deg_update, ← sub_le_iff_le_add', le_sub_iff_add_le]
  exact le_max_left ..

theorem raiseTo_bump : Bump v a (raiseTo q a v) := Bump.update (le_max_right ..)

theorem lowerTo_deg : deg (lowerTo q a v) ≤ q := by
  rw [lowerTo, deg_update, ← le_sub_iff_add_le', sub_le_iff_le_add]
  exact min_le_left ..

theorem lowerTo_bump : Bump v (lowerTo q a v) a := Bump.of_update (min_le_right ..)

end

section
variable {q : I → ℝ} {a : I → Pole V} {v : I → V}

theorem SmallPole.raiseTo (ma : SmallPole h u a) (mq : Moderate u q)
    (mv : Moderate u (fun i => h (v i))) :
    SmallPole h u (fun i => raiseTo (q i) (a i) (v i)) :=
  ma.update mv (((mq.sub ma.degree).add (ma.eval v)).max (ma.eval v))

theorem SmallPole.lowerTo (ma : SmallPole h u a) (mq : Moderate u q)
    (mv : Moderate u (fun i => h (v i))) :
    SmallPole h u (fun i => lowerTo (q i) (a i) (v i)) :=
  ma.update mv (((mq.sub ma.degree).add (ma.eval v)).min (ma.eval v))

theorem SmallPole.anchor (ma : SmallPole h u a) (mv : Moderate u (fun i => h (v i)))
    (mq : Moderate u q) : SmallPole h u (fun i => anchor (a i) (v i) (q i)) :=
  ma.update mv mq.neg

end

section
variable [Nontrivial V]
open Classical in
def other (v : V) : V :=
  let x := Classical.arbitrary V
  if v = x then (exists_ne x).choose else x

theorem other_ne (v : V) : other v ≠ v := by
  unfold other; dsimp
  split
  · subst v; exact (exists_ne _).choose_spec
  · exact Ne.symm (by assumption)

theorem moderate_other (h : V → ℝ) (u : I → ℝ) (v : I → V) :
    Moderate u (fun i => h (other (v i))) := by
  classical
  simp only [other, apply_ite h]
  exact Moderate.ite _ (Moderate.const ..) (Moderate.const ..)

end

section pointwise

variable {X : Wide V C} (F : X.Frame) {a b : Pole V} {v : V} {k l : ℝ}

def Frame.bump' (ha : X.High a) (hab : Bump v a b)
    (hk : k = -b v) (hl : l = -a v) :
    Splitting (X.inc ha hab.le) (X.read v l (ha.mono hab.le) hk.le) := by
  subst k l; exact F.bump ha hab

def Frame.detect' (ha : X.Low a) (hb : X.High b) (hab : Bump v a b)
    (hk : k = -b v) (hl : l = -a v) :
    SplitMono (X.read v l hb hk.le) := by
  subst k l; exact F.detect ha hb hab

/-- Pull high sections back to a lower (still high) pole, using
the frame and one chosen place. -/
def Frame.pull (ha : X.High a) (ab : a ≤ b) (v : V) : SplitMono (X.inc ha ab) :=
  let c := lowerTo X.floor a v
  let d := F.detect (lowerTo_deg ..) ha (lowerTo_bump _ a v)
  let s := (F.band v).suffix (neg_le_neg (ab v)) (-c v)
  ⟨X.read v (-c v) (ha.mono ab) le_rfl ≫ s.retraction ≫ d.retraction, by
    rw [X.inc_read_assoc, ← X.read_tr v ha le_rfl (neg_le_neg (ab v)) (le_refl (-c v)),
        Category.assoc, s.id_assoc]
    exact d.id⟩

def Frame.lift (ha : X.High a) (hab : Bump v a b) (hk : k = -b v) (hl : l ≤ -a v) :
    SplitEpi (X.read v l (ha.mono hab.le) hk.le) :=
  let p := (F.band v).prefix k hl
  let s := F.bump' ha hab hk rfl
  ⟨p.section_ ≫ s.s, by
    rw [Category.assoc, ← X.read_tr v (ha.mono hab.le) hk.le le_rfl hl, s.s_p_assoc]
    exact p.id⟩

end pointwise

namespace Frame

variable {X : I → Wide V C} {F : ∀ i, (X i).Frame}
variable {a b : I → Pole V} {v : I → V} {k l : I → ℝ}

section
variable (hF : Test T h u F) (mv : Moderate u (fun i => h (v i)))
  (ma : SmallPole h u a) (mb : SmallPole h u b)
include hF mv ma mb

theorem Test.bump' (ha : ∀ i, (X i).High (a i))
    (hab : ∀ i, Bump (v i) (a i) (b i))
    (hk : ∀ i, k i = -b i (v i)) (hl : ∀ i, l i = -a i (v i)) :
    Splitting.Tame T u (fun i => (F i).bump' (ha i) (hab i) (hk i) (hl i)) := by
  have := funext hk; have := funext hl; subst k l
  exact hF.bump mv ma mb ha hab

theorem Test.detect' (ha : ∀ i, (X i).Low (a i)) (hb : ∀ i, (X i).High (b i))
    (hab : ∀ i, Bump (v i) (a i) (b i))
    (hk : ∀ i, k i = -b i (v i)) (hl : ∀ i, l i = -a i (v i)) :
    T.GoodMap u (fun i => ((F i).detect' (ha i) (hb i) (hab i) (hk i) (hl i)).retraction) := by
  have := funext hk; have := funext hl; subst k l
  exact hF.detect mv ma mb ha hb hab

end

namespace Tame

variable [T.Law] (hF : Frame.Tame T h u F) (mv : Moderate u (fun i => h (v i)))
include hF mv

theorem pull (ma : SmallPole h u a) (mb : SmallPole h u b)
    (ha : ∀ i, (X i).High (a i)) (ab : ∀ i, a i ≤ b i) :
    T.GoodMap u (fun i => ((F i).pull (ha i) (ab i) (v i)).retraction) :=
  have mc := ma.lowerTo hF.obj.here.floor mv
  (hF.obj.here.read mv mb (mb.eval v).neg (mc.eval v).neg
    (fun i => (ha i).mono (ab i)) (fun _ => le_rfl)).comp
    (((hF.band mv).suffix (ma.eval v).neg (mc.eval v).neg (mb.eval v).neg _).comp
      (hF.here.detect mv mc ma _ ha _))

theorem lift (ma : SmallPole h u a) (mb : SmallPole h u b) (ml : Moderate u l)
    (ha : ∀ i, (X i).High (a i)) (hab : ∀ i, Bump (v i) (a i) (b i))
    (hk : ∀ i, k i = -b i (v i)) (hl : ∀ i, l i ≤ -a i (v i)) :
    T.GoodMap u (fun i => ((F i).lift (ha i) (hab i) (hk i) (hl i)).section_) :=
  ((hF.band mv).prefix ((mb.eval v).neg.congr fun i => (hk i).symm) (ma.eval v).neg ml hl).comp
    (hF.here.bump' mv ma mb ha hab hk (fun _ => rfl)).s

/-- Any moderate band has a tame split lift by reading from
an appropriately high, moderate pole. -/
theorem exists_lift [Nontrivial V]
    (mk : Moderate u k) (ml : Moderate u l) {q} (mq : Moderate u q) :
    ∃ b, SmallPole h u b ∧ (∀ i, q i ≤ deg (b i)) ∧
      ∃ (hb : ∀ i, (X i).High (b i)) (hk : ∀ i, k i = -b i (v i))
        (s : ∀ i, SplitEpi ((X i).read (v i) (l i) (hb i) (hk i).le)),
        T.GoodMap u (fun i => (s i).section_) := by
  let a (i) := raiseTo ((X i).ceil ⊔ q i) (anchor 0 (v i) (k i ⊔ l i)) (other (v i))
  have av (i) : a i (v i) = -(k i ⊔ l i) :=
    ((raiseTo_bump ..).away (other_ne _).symm).symm.trans (anchor.same ..)
  let b (i) := anchor (a i) (v i) (k i)
  have ma : SmallPole h u a :=
    ((SmallPole.zero h u).anchor mv (mk.max ml)).raiseTo (hF.obj.here.ceil.max mq)
      (moderate_other ..)
  have ha (i) : (X i).High (a i) := le_sup_left.trans (raiseTo_deg ..)
  have ab (i) : Bump (v i) (a i) (b i) :=
    Bump.update ((av i).le.trans (neg_le_neg le_sup_left))
  have hl (i) : l i ≤ -a i (v i) := by rw [av, neg_neg]; exact le_sup_right
  exact ⟨b,ma.anchor mv mk,
    fun i => (le_sup_right.trans (raiseTo_deg ..)).trans (deg_mono (ab i).le),
    fun i => (ha i).mono (ab i).le, fun _ => anchor.depth .., _,
    hF.lift mv ma (ma.anchor mv mk) ml ha ab (fun _ => anchor.depth ..) hl⟩

end Tame
end Frame
end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
