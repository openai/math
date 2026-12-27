module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Cup.Flight

/-!
# Mixed splittings at low caps

For a finite list of changed places with low bottom, we build
a split sequence for high top (HL) and also one for low top (LL).
Choose an auxiliary spare place and raise to high using this place.
The corresponding HL or LL claim then follows from the mixed
high-high theorem together with **single-place** data at the
auxiliary place, by an explicit diagram chase.

The estimates allow growing lists; here we have
prepared for that by not successively multiplying a matrix per
place, using instead just one mixed high-high splitting plus a few
operations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4.Wide.Cup

variable {V : Type} {C : Type*} [Category* C] [Preadditive C]

/-! The diagram chase. Think:

    A → D → K
    ‖   ↓   ↓
    A → W → U

both rows split exact, second square anticommuting.
K is the whole package of bands. W is only one auxiliary band.
We know the middle vertical map to be part of a split exact
sequence (to its left or right depending on the case). We deduce
the analogous splitting for the right vertical map.
-/

variable {A D K W U B : C}
  {i : A ⟶ D} {p : D ⟶ K} {j : A ⟶ W} {q : W ⟶ U} {g : D ⟶ W} {δ : K ⟶ U}

structure Chase (i : A ⟶ D) (p : D ⟶ K) (j : A ⟶ W) (q : W ⟶ U)
    (g : D ⟶ W) (δ : K ⟶ U) where
  k : Splitting i p
  l : Splitting j q
  ig : i ≫ g = j
  minus : p ≫ δ = -(g ≫ q)

namespace Chase

open Preadditive
variable (c : Chase i p j q g δ)
include c

def rect := c.k.s - c.k.s ≫ g ≫ c.l.r ≫ i

@[reassoc] lemma delta_eq : δ = -(c.k.s ≫ g ≫ q) := by
  rw [← comp_neg, ← c.minus,c.k.s_p_assoc]

lemma rect_p : c.rect ≫ p = 𝟙 _ := by
  simp [rect, sub_comp, c.k.zero, c.k.s_p]

@[reassoc] lemma rect_g : c.rect ≫ g = -(δ ≫ c.l.s) := by
  rw [rect, sub_comp, c.delta_eq_assoc, neg_comp, neg_neg]
  apply sub_eq_of_eq_add'
  simp only [Category.assoc,c.ig]
  rw [← comp_add,c.l.into]

@[reassoc] lemma p_rect : p ≫ c.rect = 𝟙 _ - g ≫ c.l.r ≫ i := by
  have z : i ≫ (𝟙 _ - g ≫ c.l.r ≫ i) = 0 := by
    rw [comp_sub, ← Category.assoc,c.ig,c.l.i_r_assoc,Category.comp_id,sub_self]
  simpa [comp_sub,rect] using c.k.factor_p _ z

def hl {b : B ⟶ D} (m : Splitting b g) {f : B ⟶ K} (hf : b ≫ p = f) :
    Splitting f δ where
  r := c.rect ≫ m.r
  s := -(c.l.s ≫ m.s ≫ p)
  zero := by rw [← hf, Category.assoc,c.minus,comp_neg,m.zero_assoc]; simp
  i_r := by
    rw [← hf, Category.assoc,c.p_rect_assoc, ← Category.assoc, comp_sub, m.zero_assoc]
    simp [m.i_r]
  s_p := by
    rw [neg_comp, Category.assoc, Category.assoc,c.minus,comp_neg,m.s_p_assoc]
    simp [c.l.s_p]
  total := by
    have t := m.into c.rect =≫ p
    rw [c.rect_g_assoc,add_comp,neg_comp,neg_comp,c.rect_p] at t
    simpa [← hf] using t

def ll {b : W ⟶ B} (m : Splitting g b) {u : U ⟶ B} (hu : q ≫ u = b) :
    Splitting δ u where
  r := -(c.l.s ≫ m.r ≫ p)
  s := m.s ≫ q
  zero := by
    rw [c.delta_eq_assoc,neg_comp, Category.assoc,Category.assoc,hu,m.zero]
    simp
  i_r := by
    rw [comp_neg, ← Category.assoc, ← neg_comp, ← c.rect_g, Category.assoc,
      m.i_r_assoc,c.rect_p]
  s_p := by rw [Category.assoc,hu,m.s_p]
  total := by
    have t := m.into c.l.s =≫ q
    have r : c.l.s ≫ b = u := by
      exact ((c.l.s ≫= hu).symm.trans (c.l.s_p_assoc _))
    rw [← Category.assoc c.l.s b, r, add_comp,c.l.s_p] at t
    rw [neg_comp, Category.assoc,Category.assoc,c.minus]
    simpa using t

end Chase

section

/-! Mixed splitting with flexible notation for endpoints. -/

variable {X : Wide V C} (P : Pack C) {s : Finset V} {a b : Pole V}

abbrev rimFn (a : Pole V) (v : s) := -a v

abbrev span (X : Wide V C) (k l : s → ℝ) :=
  P.sum (fun v : s => (X.localData v).B (k v) (l v))

def gather (k l : s → ℝ) (hb : X.High b) (ek : k = rimFn b) :
    X.E b ⟶ span P X k l :=
  P.lift fun v => X.read v _ hb (congrFun ek v).le

def liftSpan [Nonempty V] (F : X.Frame) (k l : s → ℝ)
    (ha : X.High a) (ab : a ≤ b) (hs : Covers s a b)
    (ek : k = rimFn b) (el : l = rimFn a) :
    Splitting (X.inc ha ab) (gather P k l (ha.mono ab) ek) := by
  subst k l; exact F.bumpAll P s ha ab hs

/-- Mixed connecting map, assembled from the single-place ones. -/
def pourAll (J : X.Cup a U) (s : Finset V) (h : a ≤ b) :
    X.mixParts P s a b ⟶ U :=
  P.desc fun v => J.pour v rfl (neg_le_neg (h v))

lemma ι_pourAll (J : X.Cup a U) (s : Finset V) (h : a ≤ b) (v : s) :
    P.ι _ v ≫ J.pourAll P s h = J.pour v rfl (neg_le_neg (h v)) :=
  P.ι_desc ..

end

structure Swell (X : Wide V C) (s : Finset V) (a b : Pole V) where
  le : a ≤ b
  covers : Covers s a b
  v : V
  fresh : v ∉ s

namespace Swell

variable {X : Wide V C} {s : Finset V} {a b : Pole V}
variable (r : Swell X s a b)

abbrev port := Spout.home X a r.v
abbrev c := r.port.b
abbrev d := anchor b r.v r.port.k

lemma ac : Bump r.v a r.c := r.port.bump

lemma high : X.High r.c := Spout.home_high ..

lemma at_v : a r.v = b r.v := (r.le _).antisymm (r.covers r.fresh)

abbrev starboard : Spout b :=
  have e : r.port.l = -b r.v := by rw [← r.at_v]; exact r.port.hl
  ⟨r.v,r.d,Bump.update (le_neg.mp (r.port.le.trans_eq e)),
    r.port.k,r.port.l,anchor.depth ..,e⟩

lemma bd : Bump r.v b r.d := r.starboard.bump

lemma equal : r.c r.v = r.d r.v :=
  neg_injective (r.port.hk.symm.trans r.starboard.hk)

lemma cd : r.c ≤ r.d := by
  intro w; by_cases n : w = r.v
  · subst w; exact r.equal.le
  · rw [← r.ac.away n, ← r.bd.away n]; exact r.le w

lemma covers' : Covers s r.c r.d := by
  intro w hw; by_cases n : w = r.v
  · subst w; exact r.equal.ge
  · rw [← r.ac.away n, ← r.bd.away n]; exact r.covers hw

lemma high' : X.High r.d := r.high.mono r.cd

lemma away (w : s) : (w:V) ≠ r.v := fun e => r.fresh (e ▸ w.property)

lemma rim_ac : (rimFn a : s → ℝ) = rimFn r.c :=
  funext fun w => congrArg Neg.neg (r.ac.away (r.away w))

lemma rim_bd : (rimFn b : s → ℝ) = rimFn r.d :=
  funext fun w => congrArg Neg.neg (r.bd.away (r.away w))

variable (P : Pack C) (J : X.Cup a U)

abbrev full : X.E r.d ⟶ X.mixParts P s a b :=
  gather P _ _ r.high' r.rim_bd

lemma inc_full (hb : X.High b) : X.inc hb r.bd.le ≫ r.full P = X.readAll P s a hb := by
  apply P.π_ext
  intro w
  rw [Category.assoc,full,gather,Pack.lift_π, X.inc_read, readAll_π]

lemma minus :
    r.full P ≫ J.pourAll P s r.le = -(r.starboard.read r.high' ≫ r.port.sip J) := by
  classical
  have cs : Covers (insert r.v s) a r.d := by
    intro w hw
    simp only [Finset.mem_insert,not_or] at hw
    rw [← r.bd.away hw.1]; exact r.covers hw.2
  have ad := r.le.trans r.bd.le
  have t := J.ash r.high' ad (Finset.insert_nonempty ..) cs
  rw [Finset.sum_insert r.fresh, ← J.soot _ r.high' ad r.starboard.hk r.port.hl r.port.le,
    ← Finset.sum_attach] at t
  refine Eq.trans ?_ (eq_neg_of_add_eq_zero_right t)
  rw [pourAll,Pack.desc,Preadditive.comp_sum]
  refine Finset.sum_congr ?_ fun w _ => ?_
  · exact Finset.ext fun _ => by simp
  rw [full,gather, Pack.lift_π_assoc]
  exact J.soot _ r.high' ad (congrFun r.rim_bd w) rfl _

variable [Nontrivial V] (F : X.Frame)

def chase (ha : X.Low a) :
    Chase (X.inc r.high r.cd) (r.full P)
      (r.port.read r.high) (r.port.sip J)
      (r.starboard.read r.high') (J.pourAll P s r.le) where
  k := liftSpan P F _ _ r.high r.cd r.covers' r.rim_bd r.rim_ac
  l := r.port.one J F ha r.high
  ig := X.inc_read ..
  minus := r.minus P J

/-- Low-high mixed splitting. -/
def upper (ha : X.Low a) (hb : X.High b) :
    Splitting (X.readAll P s a hb) (J.pourAll P s r.le) :=
  (r.chase P J F ha).hl (F.bump' hb r.bd r.starboard.hk r.starboard.hl) (r.inc_full P hb)

/-- Low-low mixed splitting. -/
def lower (ha : X.Low a) (hb : X.Low b) (L : X.Cup b B) :
    Splitting (J.pourAll P s r.le) (J.rise L r.le) :=
  (r.chase P J F ha).ll (r.starboard.one L F hb r.high')
    (J.rise_edge L r.le r.port.hl r.starboard.hl r.port.le)

end Swell
end BSD.P4.Wide.Cup

namespace BSD.P4.Wide.Cup

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Spout

variable {V I : Type} {C : Type*} [Category* C] [Preadditive C]
  {T : TameSys C} {h : V → ℝ} {u : I → ℝ}

namespace Chase

variable {A D K W U : I → C}
  {i : ∀ n, A n ⟶ D n} {p : ∀ n, D n ⟶ K n} {j : ∀ n, A n ⟶ W n}
  {q : ∀ n, W n ⟶ U n} {g : ∀ n, D n ⟶ W n} {δ : ∀ n, K n ⟶ U n}

structure Good (T : TameSys C) (u : I → ℝ)
    (c : ∀ n, Chase (i n) (p n) (j n) (q n) (g n) (δ n)) : Prop where
  k : Splitting.Tame T u (fun n => (c n).k)
  l : Splitting.Tame T u (fun n => (c n).l)
  left : T.GoodMap u i
  top : T.GoodMap u p
  bottom : T.GoodMap u q
  middle : T.GoodMap u g

variable [T.Law] {c : ∀ n, Chase (i n) (p n) (j n) (q n) (g n) (δ n)}

lemma Good.delta (hc : Good T u c) : T.GoodMap u δ :=
  (hc.k.s.comp (hc.middle.comp hc.bottom)).neg.congr (fun n => (c n).delta_eq.symm)

lemma Good.rect (hc : Good T u c) : T.GoodMap u (fun n => (c n).rect) :=
  hc.k.s.sub (hc.k.s.comp (hc.middle.comp (hc.l.r.comp hc.left)))

end Chase

variable {X : I → Wide V C} {s : I → Finset V} {a b : I → Pole V} {F : ∀ i, (X i).Frame}

structure Swell.Small (h : V → ℝ) (u : I → ℝ)
    (r : ∀ i, Swell (X i) (s i) (a i) (b i)) : Prop where
  left : SmallPole h u a
  right : SmallPole h u b
  set : SmallSet h u s
  place : Moderate u (fun i => h (r i).v)

variable (hF : Frame.Tame T h u F) {r : ∀ i, Swell (X i) (s i) (a i) (b i)}
include hF

lemma Swell.Small.port (mr : Swell.Small h u r) : Spout.Small h u (fun i => (r i).port) :=
  small_home hF.here mr.left mr.place

lemma Swell.Small.star (mr : Swell.Small h u r) : Spout.Small h u (fun i => (r i).starboard) :=
  ⟨mr.place,mr.right.anchor mr.place (mr.port hF).start⟩

variable [Nontrivial V] (P : Pack C) [T.Law] [T.Packs P]

lemma span_tame
    (ms : SmallSet h u s) (ma : SmallPole h u a) (mb : SmallPole h u b)
    (ha : ∀ i, (X i).High (a i)) (ab : ∀ i, a i ≤ b i)
    (hs : ∀ i, Covers (s i) (a i) (b i))
    {k l : ∀ i, s i → ℝ}
    (ek : ∀ i, k i = rimFn (b i)) (el : ∀ i, l i = rimFn (a i)) :
    Splitting.Tame T u
      (fun i => liftSpan P (F i) _ _ (ha i) (ab i) (hs i) (ek i) (el i)) ∧
    T.GoodMap u (fun i => gather P (k i) (l i) ((ha i).mono (ab i)) (ek i)) := by
  obtain rfl := funext ek
  obtain rfl := funext el
  exact ⟨hF.bumpAll P ms ma mb ha ab hs,hF.obj.readAll P ms ma mb _⟩

variable {U B : I → C} {J : ∀ i, (X i).Cup (a i) (U i)}
  (mr : Swell.Small h u r)
  (ha : ∀ i, (X i).Low (a i)) (hJ : Sound T h u J)
include mr hJ

lemma Sound.chase : Chase.Good T u (fun i => (r i).chase P (J i) (F i) (ha i)) :=
  have m := mr.port hF
  have n := mr.star hF
  have s := span_tame hF P mr.set m.cap n.cap (fun i => (r i).high)
    (fun i => (r i).cd) (fun i => (r i).covers')
    (fun i => (r i).rim_bd) (fun i => (r i).rim_ac)
  ⟨s.1, hJ.one hF.here mr.left m ha _, hF.obj.here.inc m.cap n.cap _ _, s.2,
    hJ.sip mr.left m, good_read hF.here mr.right n _⟩

include ha in
lemma Sound.pourAll : T.GoodMap u (fun i => (J i).pourAll P (s i) (r i).le) :=
  (hJ.chase hF P mr ha).delta

lemma Sound.upper (hb : ∀ i, (X i).High (b i)) :
    Splitting.Tame T u (fun i => (r i).upper P (J i) (F i) (ha i) (hb i)) :=
  have c := hJ.chase hF P mr ha
  have m := hF.here.bump' mr.place mr.right (mr.star hF).cap hb (fun i => (r i).bd)
    (fun i => (r i).starboard.hk) (fun i => (r i).starboard.hl)
  ⟨c.rect.comp m.r,(c.l.s.comp (m.s.comp c.top)).neg⟩

lemma Sound.lower {L : ∀ i, (X i).Cup (b i) (B i)} (hb : ∀ i, (X i).Low (b i))
    (hL : Sound T h u L) :
    Splitting.Tame T u (fun i => (r i).lower P (J i) (F i) (ha i) (hb i) (L i)) :=
  have c := hJ.chase hF P mr ha
  have m := hL.one hF.here mr.right (mr.star hF) hb (fun i => (r i).high')
  ⟨(c.l.s.comp (m.r.comp c.top)).neg,m.s.comp c.bottom⟩

end BSD.P4.Wide.Cup

end OAI.NumberTheory.BirchSwinnertonDyer
