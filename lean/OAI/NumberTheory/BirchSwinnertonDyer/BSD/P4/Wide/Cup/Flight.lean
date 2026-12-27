module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Cup.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.MapTame

/-!
# Action at low poles

Whenever a wide map allows the poles of two cups, it induces a
unique arrow of their objects compatible with the band actions.
Taking restrictions and identities in particular, this gives
change-of-vessel and the low-to-low transition.

The idea is the same as the independence given by the bridge:
compatibility around a pair of places.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4.Wide.Cup

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {V : Type} {C : Type*} [Category* C] [Preadditive C]
  {X Y Z : Wide V C} {a a' a'' : Pole V} {U U' U'' : C}

private structure Flight (a a' : Pole V) (f : X ⟶ Y) where
  v : V
  k : ℝ
  k' : ℝ
  hk : k ≤ -a v
  hk' : k' ≤ -a' v
  x : (f.localMap v).Allows k k'

namespace Spout
private lemma pair_epi (p q : Spout a) (hq : X.High q.b) (ne : p.v ≠ q.v) :
    Epi (X.read _ p.l (p.pair_high q hq ne) (p.pair_start q).le) := by
  have aux {k l : ℝ} (hk : k = -(p.pair q) p.v) (hl : l = -q.b p.v) :
      Epi (X.read p.v l (p.pair_high q hq ne) hk.le) := by
    subst k l; exact (X.exact.bump hq (p.pair_bump q ne)).epi
  exact aux (p.pair_start q) (p.pair_stop q ne)

private abbrev atK (v : V) {k} (hk : k ≤ -a v) : Spout a :=
  ⟨v, anchor a v k, Bump.update (le_neg.mp hk), k, _, anchor.depth .., rfl⟩

private lemma exists_high (X : Wide V C) (a : Pole V) (v : V) (z : ℝ) :
    ∃ k, k ≤ z ∧ ∃ hk : k ≤ -a v, X.High (atK (a:=a) v hk).b := by
  let p := home X a v
  let k := min z p.k
  have hk : k ≤ -a v := (min_le_right ..).trans p.le
  refine ⟨k,min_le_left ..,hk,(home_high X a v).mono ?_⟩
  intro w
  by_cases e : w = v
  · subst w
    exact neg_le_neg_iff.mp ((atK (a:=a) v hk).hk.symm.trans_le ((min_le_right ..).trans_eq p.hk))
  · exact ((p.bump.away e).symm.trans ((atK (a:=a) v hk).bump.away e)).le

end Spout

variable {f : X ⟶ Y}

namespace Flight
variable (m : Flight a a' f)

private abbrev p : Spout a := Spout.atK m.v m.hk
private abbrev t : Spout a' := Spout.atK m.v m.hk'
private abbrev High := X.High m.p.b ∧ Y.High m.t.b

private lemma exists_high (f : X ⟶ Y) (a a') (v : V) :
    ∃ m : Flight a a' f, m.v = v ∧ m.High := by
  obtain ⟨k,_,hk,g⟩ := Spout.exists_high X a v 0
  obtain ⟨z,h⟩ := (f.localMap v).low k
  obtain ⟨k',l,hk',g'⟩ := Spout.exists_high Y a' v z
  exact ⟨⟨v,k,k',hk,hk',h.mono le_rfl l⟩,rfl,g,g'⟩

variable (h : f.Allows a a')

private abbrev map : m.p.B X ⟶ m.t.B Y := (f.localMap _).app m.x (h _)

include h in
private lemma allows : f.Allows m.p.b m.t.b := by
  intro w
  by_cases e : w = m.v
  · subst w
    exact m.x.mono m.p.hk.le m.t.hk.ge
  · rw [← m.p.bump.away e, ← m.t.bump.away e]
    exact h w

variable (J : X.Cup a U) (J' : Y.Cup a' U')

private abbrev Comm (u : U ⟶ U') := m.p.sip J ≫ u = m.map h ≫ m.t.sip J'

private lemma init (g : m.High) : ∃ u, m.Comm h J J' u := by
  apply (m.p.split J g.1).ses.cokernel
  rw [Spout.read, map, f.read_app'_assoc g.1 g.2 (m.allows h) _ _ m.t.hk.le,
    (m.t.split J' g.2).ses.zero, Limits.comp_zero]

variable {h J J'} {u : U ⟶ U'}

private lemma compare (n : Flight a a' f) (g : n.High) (ne : m.v ≠ n.v)
    (e : n.Comm h J J' u) : m.Comm h J J' u := by
  have x := m.p.pair_high n.p g.1 ne
  have y := m.t.pair_high n.t g.2 ne
  have z : f.Allows (m.p.pair n.p) (m.t.pair n.t) := by
    intro w
    by_cases c : w = m.v
    · subst w
      exact m.x.mono (m.p.pair_start _).le (m.t.pair_start _).ge
    · rw [← (m.p.pair_bump n.p ne).away c, ← (m.t.pair_bump n.t ne).away c]
      exact n.allows h w
  have := m.p.pair_epi n.p g.1 ne
  have e₁ := eq_neg_of_add_eq_zero_left (m.p.ash_pair n.p J g.1 ne)
  have e₂ := eq_neg_of_add_eq_zero_left (m.t.ash_pair n.t J' g.2 ne)
  unfold Comm
  rw [← cancel_epi (X.read _ m.p.l x (m.p.pair_start n.p).le),
    ← Category.assoc, e₁, Preadditive.neg_comp, Category.assoc, e,
    map, map, f.read_app'_assoc x y z _ _ (m.t.pair_start _).le,
    f.read_app'_assoc x y z _ _ (m.t.pair_at n.t ne).le,
    e₂, Preadditive.comp_neg]

end Flight

public section

variable [Nontrivial V]
variable {J : X.Cup a U} {J' : Y.Cup a' U'} {J'' : Z.Cup a'' U''}

lemma Carries.unique {u u' : U ⟶ U'} (k : J.Carries J' f u)
    (k' : J.Carries J' f u') : u = u' := by
  obtain ⟨m,_,g⟩ := Flight.exists_high f a a' (Classical.arbitrary V)
  have := (m.p.split J g.1).ses.epi
  exact (cancel_epi (m.p.sip J)).mp
    ((k.app rfl m.hk rfl m.hk' m.x (k.allows _)).trans
      (k'.app rfl m.hk rfl m.hk' m.x (k'.allows _)).symm)

variable (J J' J'')

lemma exists_carries (h : f.Allows a a') : ∃ u, J.Carries J' f u := by
  obtain ⟨v,w,c⟩ := exists_pair_ne V
  obtain ⟨m,rfl,g⟩ := Flight.exists_high f a a' v
  obtain ⟨n,rfl,g'⟩ := Flight.exists_high f a a' w
  obtain ⟨u,e⟩ := m.init h J J' g
  have e' := n.compare m g c.symm e
  refine ⟨u,h,?_⟩
  rintro v k l k' l' rfl hk rfl hk' x y
  let p : Flight a a' f := ⟨v,k,k',hk,hk',x⟩
  by_cases t : p.v = m.v
  · exact p.compare n g' (t ▸ c) e'
  · exact p.compare m g t e

/-- Push forward along a wide arrow, covariantly in the pole. -/
def send (h : f.Allows a a') : U ⟶ U' := (J.exists_carries J' h).choose

lemma carries_send (h : f.Allows a a') : J.Carries J' f (J.send J' h) :=
  (J.exists_carries J' h).choose_spec

lemma send_id : J.send J (Hom.Allows.id X le_rfl) = 𝟙 _ := by
  apply (J.carries_send J _).unique
  refine carries_of_some (Hom.Allows.id X le_rfl) ?_
  intro v k hk
  refine ⟨_,hk,Band.Hom.Allows.id _ le_rfl,?_⟩
  simp

variable {g : Y ⟶ Z}

omit [Nontrivial V] in
private lemma leg (f : X ⟶ Y) (v : V) (k l' : ℝ) :
    ∃ k' ≤ l', (f.localMap v).Allows k k' :=
  let ⟨t,h⟩ := (f.localMap v).low k
  ⟨min t l',min_le_right ..,h.mono le_rfl (min_le_left ..)⟩

lemma send_comp (h : f.Allows a a') (h' : g.Allows a' a'') :
    J.send J' h ≫ J'.send J'' h' = J.send J'' (h.comp h') := by
  symm
  apply (J.carries_send J'' _).unique
  refine carries_of_some (h.comp h') ?_
  intro v k hk
  obtain ⟨k',hk',x⟩ := leg f v k (-a' v)
  obtain ⟨k'',hk'',y⟩ := leg g v k' (-a'' v)
  refine ⟨_,hk'',x.comp y,?_⟩
  rw [← Category.assoc, (J.carries_send J' h).app rfl hk rfl hk' x (h v),
    Category.assoc, (J'.carries_send J'' h').app rfl hk' rfl hk'' y (h' v),
    Band.Hom.app_app_assoc]
  rfl

lemma send_congr {f' : X ⟶ Y} (e : f = f') (h : f.Allows a a') :
    J.send J' h = J.send J' (e ▸ h : f'.Allows a a') := by
  subst f'; rfl

/-- Restrict to a higher pole. -/
abbrev rise (K : X.Cup a' U') (h : a ≤ a') : U ⟶ U' :=
  J.send K (Hom.Allows.id X h)

lemma rise_edge (K : X.Cup a' U') (h : a ≤ a') {v k l}
    (hl : l = -a v) (hl' : l = -a' v) (hk : k ≤ l) :
    J.pour v hl hk ≫ J.rise K h = K.pour v hl' hk := by
  rw [rise, (J.carries_send K _).app hl hk hl' hk
    (Band.Hom.Allows.id _ le_rfl) (Band.Hom.Allows.id _ le_rfl)]
  simp

/-- Changing vessel. -/
@[expose] def compare (K : X.Cup a U') : U ≅ U' where
  hom := J.rise K le_rfl
  inv := K.rise J le_rfl
  hom_inv_id := by rw [rise,rise,send_comp,send_congr _ _ (Category.id_comp _), send_id]
  inv_hom_id := by rw [rise,rise,send_comp,send_congr _ _ (Category.id_comp _), send_id]

lemma sip_compare (K : X.Cup a U') (p : Spout a) :
    p.sip J ≫ (J.compare K).hom = p.sip K :=
  J.rise_edge K le_rfl ..

lemma compare_send {A A' : C} (K : X.Cup a A) (K' : Y.Cup a' A')
    (h : f.Allows a a') :
    J.send J' h ≫ (J'.compare K').hom = (J.compare K).hom ≫ K.send K' h := by
  change _ ≫ J'.send K' (Hom.Allows.id _ le_rfl) = J.send K (Hom.Allows.id _ le_rfl) ≫ _
  rw [send_comp,send_comp,send_congr _ _ (Category.id_comp _),
    send_congr _ _ (Category.comp_id _)]

end
end BSD.P4.Wide.Cup

public section
namespace BSD.P4.Wide.Cup

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Spout

variable {V I : Type} {C : Type*} [Category* C] [Preadditive C]
  {X Y : I → Wide V C} {a a' : I → Pole V} {U U' : I → C}
  {J : ∀ i, (X i).Cup (a i) (U i)}
  {T : TameSys C} {h : V → ℝ} {u : I → ℝ}
variable [Nontrivial V] [T.Law] {F : ∀ i, (X i).Frame}

lemma Sound.send {J' : ∀ i, (Y i).Cup (a' i) (U' i)}
    (hJ : Sound T h u J) (hJ' : Sound T h u J') (hF : Frame.Test T h u F)
    (ma : SmallPole h u a) (ma' : SmallPole h u a')
    {f : ∀ i, X i ⟶ Y i} (hf : MapTest T h u f)
    {d} (md : Fee.Test h u d) (fits : ∀ i, (f i).Fits (d i))
    (e : ∀ i, (f i).Allows (a i) (a' i)) :
    T.GoodMap u (fun i => (J i).send (J' i) (e i)) := by
  let v := Classical.arbitrary V
  have mv := Moderate.const u (h v)
  let p i := home (X i) (a i) v
  have m : Small h u p := small_home hF ma mv
  obtain ⟨s,hs,gs⟩ := hJ.section_sip ma m (fun _ => home_high ..)
  have l := (ma'.eval (fun _ => v)).neg
  have k := ((md.toll mv).edge m.start).min l
  have g := (hf.localMap mv).app m.start (stop ma p) k l
    (fun i => (fits i v).allows (min_le_left ..)) (fun i => e i v)
  refine (gs.comp (g.comp (hJ'.test mv k l (fun _ => rfl) (fun _ => min_le_right ..)).1)).congr ?_
  intro i
  erw [← ((J i).carries_send _ (e i)).app rfl (p i).le, ← Category.assoc, hs, Category.id_comp]

lemma Sound.rise {K : ∀ i, (X i).Cup (a' i) (U' i)}
    (hJ : Sound T h u J) (hK : Sound T h u K) (hF : Frame.Tame T h u F)
    (ma : SmallPole h u a) (ma' : SmallPole h u a')
    (e : ∀ i, a i ≤ a' i) :
    T.GoodMap u (fun i => (J i).rise (K i) (e i)) :=
  hJ.send hK hF.here ma ma' (.id hF) (Fee.Tame.one h u).here (fun _ => Hom.Fits.id _) _

lemma Sound.compare {K : ∀ i, (X i).Cup (a i) (U' i)}
    (hJ : Sound T h u J) (hK : Sound T h u K) (hF : Frame.Tame T h u F)
    (ma : SmallPole h u a) :
    T.GoodMap u (fun i => ((J i).compare (K i)).hom) ∧
    T.GoodMap u (fun i => ((J i).compare (K i)).inv) :=
  ⟨hJ.rise hK hF ma ma (fun _ => le_rfl), hK.rise hJ hF ma ma (fun _ => le_rfl)⟩

end BSD.P4.Wide.Cup

end
end OAI.NumberTheory.BirchSwinnertonDyer
