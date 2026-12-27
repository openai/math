module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Cup.Calibration

/-!
# Controlling vessels from one puncture
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

/-!
## A two-place formula for propagating estimates

Suppose the contribution from *one* sufficiently long band
is controlled, with controlled section. Then all contributions
are controlled, with controlled sections whenever high. In fact
to any two bands, second sufficiently long, we can attach a matrix
controlled by the frame; the contribution from the first is given
by it followed by the contribution from the second.

The bridge itself never sees the cup. Thus it's also an
independence-of-choice tool.
-/

namespace BSD.P4.Wide.Cup

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {V I : Type} {C : Type*} [Category* C] [Preadditive C]

/-- A band contributing at the pole. -/
structure Spout (a : Pole V) where
  v : V
  b : Pole V
  bump : Bump v a b
  k : ℝ
  l : ℝ
  hk : k = -b v
  hl : l = -a v

namespace Spout
section
variable {X : Wide V C} {a : Pole V} (p q : Spout a)

lemma le : p.k ≤ p.l := by rw [p.hk,p.hl]; exact neg_le_neg (p.bump.le _)

abbrev B (X : Wide V C) := (X.localData p.v).B p.k p.l

variable {U : C} (J : X.Cup a U)
abbrev sip : p.B X ⟶ U := J.pour p.v p.hl p.le

abbrev read (hp : X.High p.b) : X.E p.b ⟶ p.B X := X.read _ _ hp p.hk.le

lemma split (hp : X.High p.b) : Splits (p.read hp) (p.sip J) :=
  J.split' _ hp p.bump p.hk p.hl p.le

/-- The double-place cap. -/
abbrev pair := anchor q.b p.v p.k

lemma pair_start : p.k = -(p.pair q) p.v := anchor.depth ..

variable (F : X.Frame) (hq : X.High q.b) (ne : p.v ≠ q.v)

include ne
lemma pair_stop : p.l = -q.b p.v := by rw [p.hl,q.bump.away ne]

lemma pair_bump : Bump p.v q.b (p.pair q) :=
  Bump.update (le_neg.mpr ((p.pair_stop q ne) ▸ p.le))

lemma pair_at : q.k = -(p.pair q) q.v := by
  rw [← (p.pair_bump q ne).away ne.symm,← q.hk]

include hq in
lemma pair_high : X.High (p.pair q) := hq.mono (p.pair_bump q ne).le

/-- Lift the first, then read at the second, with a minus sign. -/
def step : p.B X ⟶ q.B X :=
  -((F.bump' hq (p.pair_bump q ne) (p.pair_start q) (p.pair_stop q ne)).s ≫
    X.read q.v q.l (p.pair_high q hq ne) (p.pair_at q ne).le)

lemma ash_pair :
    X.read _ _ (p.pair_high q hq ne) (p.pair_start q).le ≫ p.sip J +
      X.read _ _ (p.pair_high q hq ne) (p.pair_at q ne).le ≫ q.sip J = 0 := by
  classical
  have high := p.pair_high q hq ne
  have le := q.bump.le.trans (p.pair_bump q ne).le
  have c : Covers {p.v, q.v} a (p.pair q) := by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hw
    exact ((q.bump.away hw.2).trans ((p.pair_bump q ne).away hw.1)).ge
  have t := J.ash high le (Finset.insert_nonempty ..) c
  rw [Finset.sum_pair ne,
    ← J.soot p.v high le (p.pair_start q) p.hl p.le,
    ← J.soot q.v high le (p.pair_at q ne) q.hl q.le] at t
  exact t

lemma step_sip : p.step q F hq ne ≫ q.sip J = p.sip J := by
  have t := p.ash_pair q J hq ne
  rw [step, Preadditive.neg_comp, Category.assoc, ← Preadditive.comp_neg,
    ← eq_neg_of_add_eq_zero_left t, Splitting.s_p_assoc]

end

/-- Home spout at a place, high by construction. -/
def home (X : Wide V C) (a : Pole V) (v : V) : Spout a :=
  ⟨v,_,raiseTo_bump X.ceil a v,_,_,rfl,rfl⟩

lemma home_high (X : Wide V C) (a : Pole V) (v : V) : X.High (home X a v).b := raiseTo_deg ..

section Third

variable [Infinite V]

open Classical in
def third (p q : V) : V :=
  let e := Infinite.natEmbedding V
  if p ≠ e 0 ∧ q ≠ e 0 then e 0
  else if p ≠ e 1 ∧ q ≠ e 1 then e 1 else e 2

lemma third_ne (p q : V) : p ≠ third p q ∧ q ≠ third p q := by
  classical
  let e := Infinite.natEmbedding V
  have h : e 0 ≠ e 1 := e.injective.ne (by decide)
  have h' : e 0 ≠ e 2 := e.injective.ne (by decide)
  have h'' : e 1 ≠ e 2 := e.injective.ne (by decide)
  unfold third
  dsimp only
  split_ifs <;> grind

lemma third_moderate (h : V → ℝ) (u : I → ℝ) (v w : I → V) :
    Moderate u (fun i => h (third (v i) (w i))) := by
  classical
  simp only [third,apply_ite h]
  exact Moderate.ite _ (.const ..) (.ite _ (.const ..) (.const ..))

variable {X : Wide V C} {a : Pole V} (p q : Spout a) (F : X.Frame) (hq : X.High q.b)

/-- From any band into a band reaching high. -/
def bridge : p.B X ⟶ q.B X :=
  p.step (home X a (third p.v q.v)) F (home_high ..) (third_ne ..).1 ≫
    (home X a (third p.v q.v)).step q F hq (third_ne ..).2.symm

lemma bridge_sip {U : C} (J : X.Cup a U) : p.bridge q F hq ≫ q.sip J = p.sip J := by
  rw [bridge,Category.assoc,step_sip,step_sip]

end Third

variable {a : I → Pole V} {X : I → Wide V C} {F : ∀ i, (X i).Frame}
  {p q : ∀ i, Spout (a i)}
  {T : TameSys C} {h : V → ℝ} {u : I → ℝ}

/-- Small spouts. -/
structure Small (h : V → ℝ) (u : I → ℝ) (p : ∀ i, Spout (a i)) : Prop where
  place : Moderate u (fun i => h (p i).v)
  cap : SmallPole h u (fun i => (p i).b)

lemma Small.start (mp : Small h u p) : Moderate u (fun i => (p i).k) :=
  (mp.cap.eval _).neg.congr (fun i => (p i).hk.symm)

lemma stop (ma : SmallPole h u a) (p : ∀ i, Spout (a i)) :
    Moderate u (fun i => (p i).l) :=
  (ma.eval _).neg.congr (fun i => (p i).hl.symm)

variable (hF : Frame.Test T h u F) (ma : SmallPole h u a)
include hF ma

lemma small_home {v : I → V} (mv : Moderate u (fun i => h (v i))) :
    Small h u (fun i => home (X i) (a i) (v i)) :=
  ⟨mv,ma.raiseTo hF.obj.ceil mv⟩

variable [T.Law]
variable (mp : Small h u p) (mq : Small h u q) (hq : ∀ i, (X i).High (q i).b)
include mp mq

lemma good_step (ne : ∀ i, (p i).v ≠ (q i).v) :
    T.GoodMap u (fun i => (p i).step (q i) (F i) (hq i) (ne i)) :=
  have m := mq.cap.anchor mp.place mp.start
  ((hF.bump' mp.place mq.cap m hq _ _ _).s.comp
    (hF.obj.read mq.place m mq.start (stop ma q) _ _)).neg

lemma good_bridge [Infinite V] :
    T.GoodMap u (fun i => (p i).bridge (q i) (F i) (hq i)) :=
  have m := small_home hF ma (third_moderate h u (fun i => (p i).v) (fun i => (q i).v))
  (good_step hF ma mp m _ _).comp (good_step hF ma m mq hq _)

end Spout

variable {a : I → Pole V} {X : I → Wide V C} {F : ∀ i, (X i).Frame} {U : I → C}
  {J : ∀ i, (X i).Cup (a i) (U i)} {q : ∀ i, Spout (a i)}
  {T : TameSys C} {h : V → ℝ} {u : I → ℝ}

open Spout

/-- Soundness criterion using any spout reaching high. -/
lemma Sound.of_one [Infinite V] [T.Law]
    (hF : Frame.Test T h u F) (ma : SmallPole h u a)
    (mq : Small h u q) (hq : ∀ i, (X i).High (q i).b)
    (gU : T.GoodObj u U)
    (gq : T.GoodMap u (fun i => (q i).sip (J i)))
    {s} (hs : ∀ i, s i ≫ (q i).sip (J i) = 𝟙 _) (gs : T.GoodMap u s) :
    Sound T h u J := by
  refine ⟨gU, ?_⟩
  intro v k l mv mk ml hl hk
  let p i : Spout (a i) :=
    ⟨v i, anchor (a i) (v i) (k i), Bump.update (le_neg.mpr ((hk i).trans_eq (hl i))),
      k i, l i, anchor.depth .., hl i⟩
  have mp : Small h u p := ⟨mv,ma.anchor mv mk⟩
  refine ⟨((good_bridge hF ma mp mq hq).comp gq).congr (fun i =>
    (p i).bridge_sip (q i) (F i) (hq i) (J i)), ?_⟩
  intro b hb bump ek
  have hp (i) : (X i).High (p i).b := by
    have e : (p i).b = b i := by
      ext w
      by_cases n : w = v i
      · subst w
        exact neg_injective ((p i).hk.symm.trans (ek i))
      · exact ((p i).bump.away n).symm.trans ((bump i).away n)
    rw [e]; exact hb i
  refine ⟨_, ?_, gs.comp (good_bridge hF ma mq mp hp)⟩
  intro i
  change _ ≫ (p i).sip (J i) = _
  rw [Category.assoc,bridge_sip,hs]

lemma Sound.sip (hJ : Sound T h u J) (ma : SmallPole h u a) (mq : Small h u q) :
    T.GoodMap u (fun i => (q i).sip (J i)) :=
  (hJ.test mq.place mq.start (stop ma q) (fun i => (q i).hl) (fun i => (q i).le)).1

lemma Sound.section_sip (hJ : Sound T h u J) (ma : SmallPole h u a) (mq : Small h u q)
    (hq : ∀ i, (X i).High (q i).b) :
    ∃ s, (∀ i, s i ≫ (q i).sip (J i) = 𝟙 _) ∧ T.GoodMap u s :=
  (hJ.test mq.place mq.start (stop ma q) (fun i => (q i).hl) (fun i => (q i).le)).2
    hq (fun i => (q i).bump) (fun i => (q i).hk)

end BSD.P4.Wide.Cup

/-!
## Normalized vessels and splittings

The low model will use the packed complement of detection at
one place. Existence of a cup implies existence of one on this
object with the specific quotient as contribution there, so
soundness follows from the bridge criterion without any estimates
on the input cup.

Also choose splittings at low bumps by normalizing with respect
to detection. The choice is tame for any sound cups, and in particular
for the normalized model.
-/

namespace BSD.P4.Wide.Cup

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound TameSys

variable {V I : Type} {C : Type*} [Category* C] [Preadditive C]

namespace Shade
variable {A B : C} {i : A ⟶ B} (m : SplitMono i)

def e : B ⟶ B := 𝟙 _ - m.retraction ≫ i

lemma plus : m.retraction ≫ i + e m = 𝟙 _ := by rw [e]; abel

@[reassoc] lemma left : i ≫ e m = 0 := by
  rw [e, Preadditive.comp_sub, SplitMono.id_assoc, Category.comp_id, sub_self]

lemma idem : e m ≫ e m = e m := by
  nth_rw 1 [e]
  rw [Preadditive.sub_comp, Category.id_comp, Category.assoc,left, Limits.comp_zero, sub_zero]

/-- Normalize the splitting so the retraction equals the given one. -/
def fix {U} {p : B ⟶ U} (h : Splits i p) : Splitting i p where
  r := m.retraction
  s := h.some.s ≫ e m
  zero := h.some.zero
  i_r := m.id
  s_p := by
    rw [Category.assoc,e,Preadditive.sub_comp,Category.id_comp,
      Category.assoc,h.some.zero, Limits.comp_zero, sub_zero,h.some.s_p]
  total := by rw [h.some.factor_p _ (left m), plus]

lemma fix_s {U} {p : B ⟶ U} (h : Splits i p) (s : U ⟶ B) (hs : s ≫ p = 𝟙 _) :
    s ≫ e m = (fix m h).s :=
  calc
    _ = s ≫ p ≫ h.some.s ≫ e m := by rw [h.some.factor_p _ (left m)]
    _ = _ := by rw [← Category.assoc,hs,Category.id_comp]; rfl

variable (P : Pack C)

abbrev quot := P.im (e m) (idem m)
abbrev out : B ⟶ quot m P := P.proj _ _
abbrev back : quot m P ⟶ B := P.incl _ _

lemma splits : Splits i (out m P) :=
  ⟨{ r := m.retraction
     s := back m P
     zero := by
      rw [out, ← cancel_mono (P.incl _ _), Category.assoc, Pack.proj_incl, left, Limits.zero_comp]
     i_r := m.id
     s_p := P.incl_proj ..
     total := by rw [out,back,Pack.proj_incl,plus] }⟩

end Shade

section
variable {X : Wide V C} {a : Pole V} {U U' : C} (J : X.Cup a U)

def rename (e : U ≅ U') : X.Cup a U' where
  pour v _ _ hl hk := J.pour v hl hk ≫ e.hom
  tr := by intros; rw [← Category.assoc,J.tr]
  ash {_} hb h _ hs cs := by
    simp_rw [← Category.assoc, ← Preadditive.sum_comp, J.ash hb h hs cs, Limits.zero_comp]
  split v _ hb h := by
    obtain ⟨t⟩ := J.split _ hb h
    refine ⟨⟨t.r,e.inv ≫ t.s,?_,t.i_r,?_,?_⟩⟩
    · simp [t.zero_assoc]
    · simp [t.s_p_assoc]
    · simp [t.total]

def Available (X : Wide V C) (a : Pole V) : Prop := ∃ U, Nonempty (X.Cup a U)

namespace Spout
variable (p : Spout a) (F : X.Frame) (ha : X.Low a) (hp : X.High p.b)

def detect : SplitMono (p.read hp) := F.detect' ha hp p.bump p.hk p.hl

/-- Fixed splitting, with the prescribed retraction. -/
def one : Splitting (p.read hp) (p.sip J) :=
  Shade.fix (p.detect F ha hp) (p.split J hp)

variable (P : Pack C)

/-- Low model, the complement in one long band. -/
abbrev low := Shade.quot (p.detect F ha hp) P

lemma grail_exists (av : Available X a) :
    ∃ K : X.Cup a (p.low F ha hp P),
      p.sip K = Shade.out (p.detect F ha hp) P := by
  obtain ⟨_,K⟩ := av
  obtain ⟨K⟩ := K
  obtain ⟨e,g,_⟩ := (p.split K hp).exists_unique_iso (Shade.splits (p.detect F ha hp) P)
  exact ⟨K.rename e,g⟩

def grail (av : Available X a) : X.Cup a (p.low F ha hp P) :=
  (p.grail_exists F ha hp P av).choose

lemma sip_grail (av : Available X a) :
    p.sip (p.grail F ha hp P av) = Shade.out (p.detect F ha hp) P :=
  (p.grail_exists F ha hp P av).choose_spec

end Spout
end

open Spout

variable {X : I → Wide V C} {a : I → Pole V} {U : I → C}
  {T : TameSys C} {h : V → ℝ} {u : I → ℝ}
  {F : ∀ i, (X i).Frame} (hF : Frame.Test T h u F)
  {p : ∀ i, Spout (a i)}
  (ma : SmallPole h u a) (mp : Small h u p)

include hF ma mp

namespace Spout

lemma good_B : T.GoodObj u (fun i => (p i).B (X i)) :=
  (hF.obj.band mp.place).B mp.start (stop ma p)

lemma good_read (hp : ∀ i, (X i).High (p i).b) :
    T.GoodMap u (fun i => (p i).read (hp i)) :=
  hF.obj.read mp.place mp.cap mp.start (stop ma p) hp _

end Spout

variable (ha : ∀ i, (X i).Low (a i)) (hp : ∀ i, (X i).High (p i).b)

lemma Spout.good_detect : T.GoodMap u (fun i =>
    ((p i).detect (F i) (ha i) (hp i)).retraction) :=
  hF.detect' mp.place ma mp.cap ha hp _ _ _

variable [T.Law]

lemma Spout.good_e : T.GoodMap u (fun i => Shade.e ((p i).detect (F i) (ha i) (hp i))) :=
  (good_B hF ma mp).id.sub ((good_detect hF ma mp ha hp).comp (good_read hF ma mp hp))

lemma Sound.one {J : ∀ i, (X i).Cup (a i) (U i)} (hJ : Sound T h u J) :
    Splitting.Tame T u (fun i => (p i).one (J i) (F i) (ha i) (hp i)) := by
  obtain ⟨s,hs,gs⟩ := hJ.section_sip ma mp hp
  refine ⟨good_detect hF ma mp ha hp,(gs.comp (good_e hF ma mp ha hp)).congr ?_⟩
  intro i
  exact Shade.fix_s _ ((p i).split (J i) (hp i)) _ (hs i)

lemma Sound.grail [Infinite V] (P : Pack C) [T.Packs P] (av : ∀ i, Available (X i) (a i)) :
    Sound T h u (fun i => (p i).grail (F i) (ha i) (hp i) P (av i)) := by
  have b := good_B hF ma mp
  have e := good_e hF ma mp ha hp
  refine of_one hF ma mp hp (Packs.im _ b e) ?_ ?_ (Packs.incl _ b e)
  · exact (Packs.proj (P:=P) (fun _ => Shade.idem _) b e).congr (fun i => (sip_grail ..).symm)
  · intro i; rw [sip_grail]; exact P.incl_proj ..

end BSD.P4.Wide.Cup

end OAI.NumberTheory.BirchSwinnertonDyer
