module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Scatter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Cup

/-!
# Calibration at a sample point: every boundary arrow

In a wire layout choose a low cap. In degree-one coordinates the
boundaries from the various marker sequences yield pointwise arrows.
In this file we show that each is determined by just:

* the fixed data (including layout and low cap),
* the sample point,
* the value of the marker place and endpoints at that point.

Indeed, hold up the cap at another marker so as to be high, and use
the two-marker sequence to see that readings followed by boundary
arrows cancel in pairs. And every value of marker and endpoints arises,
so this defines local contributions from all bands — the “pour” of a cup.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.WX.WireBox.Records

open Log P2 Limits

variable {C : Context} {W : WX C} {x : W.WireBox} {X : W.α → TreeWire C}
variable (hx : x.Records X) {v w : W.Plc} {a b c : W.Cap} {k l r t : W.Depth}

lemma pot_same (ha : x.Low a) (s : v.Shot a b k l) (s' : v.Shot a c k l) :
    hx.pot ha s = hx.pot ha s' := by
  obtain rfl := s.set_eq.symm.trans s'.set_eq
  rfl

lemma ash_vp {J : Type} [Fintype J] (s : W.Scatter J) (ha : x.Low s.a) (hb : x.High s.b) :
    ∑ j, hx.read (s.v j) (s.l j) hb (s.start' j).le ≫ hx.pot ha (s.shot j) = 0 := by
  obtain ⟨z⟩ := hx.scatter_upper s ha hb
  exact biproduct.lift_desc.symm.trans z.zero

lemma ash_point {J : Type} [Fintype J] (s : W.Scatter J) (ha : x.Low s.a)
    (hb : x.High s.b) (i : W.α) :
    ∑ j, (X i).wide.read (s.v j i) (s.l j i) ((hx.high _).mp hb i) ((s.start' j).le i)
      ≫ (hx.pot ha (s.shot j)).raw i = 0 := by
  have h := congrArg (VP.eval i).map (hx.ash_vp s ha hb)
  rw [Functor.map_sum,Functor.map_zero] at h
  exact h

section Pair
variable (s : v.Shot a b k l) (u : w.Shot a c r t) (ne : ∀ i, v i ≠ w i)

include s u ne in
private lemma also :
    v.Shot c (v.set c (-k)) k l :=
  .put ((show v.get c = v.get a from Ctrl.ext (funext fun i =>
    ((u.bump i).away (ne i)).symm)).trans s.stop) s.valid

private def duo : W.Scatter Bool where
  a := a
  b := v.set c (-k)
  le := u.le.trans (also s u ne).le
  v := (cond · v w)
  distinct i := by
    rintro (_|_) (_|_) e
    · rfl
    · exact (ne i e.symm).elim
    · exact (ne i e).elim
    · rfl
  away i _ h := ((u.bump i).away (h false)).trans
    (((also s u ne).bump i).away (h true))
  k := (cond · k r)
  l := (cond · l t)
  start
    | true => (also s u ne).start
    | false => Eq.trans (show w.get _ = w.get c from Ctrl.ext (funext fun i =>
        (((also s u ne).bump i).away (ne i).symm).symm)) u.start
  stop
    | true => s.stop
    | false => u.stop

end Pair

lemma epi_at (s : v.Shot c b k l) (hc : x.High c)
    (hb : x.High b) (i : W.α) :
    Epi ((X i).wide.read (v i) (l i) ((hx.high _).mp hb i) (s.start'.le i)) := by
  have hk := s.start'
  have hl := s.stop'
  subst k l
  obtain ⟨z⟩ := hx.splits_bump hc s.bump
  exact (z.map (VP.eval i)).ses.epi

variable (ha : x.Low a) (i : W.α)

/-- Test φ against all bands coming from a high override in a *different*
place. The test cap uses just the override and the given place-band. -/
private def Checks (q : Place ℚ) (m n : ℝ)
    (φ : ((X i).wide.localData q).B m n ⟶ (hx.valid.cupU ha).raw i) : Prop :=
  ∃ v : W.Plc, v i = q ∧
    ∀ {w : W.Plc}, (∀ j, v j ≠ w j) →
      ∀ {c r t} (u : w.Shot a c r t), x.High c →
        let d := (c i).update q (-m)
        ∃ (hd : (X i).High d) (hm : m ≤ -d q) (hr : r i ≤ -d (w i)),
          Epi ((X i).wide.read q n hd hm) ∧
          (X i).wide.read q n hd hm ≫ φ +
            ((X i).wide.read (w i) (t i) hd hr ≫ (hx.pot ha u).raw i) = 0

private lemma checks_raw (s : v.Shot a b k l) :
    Checks hx ha i (v i) (k i) (l i) ((hx.pot ha s).raw i) := by
  refine ⟨v,rfl,?_⟩
  intro w ne c r t u hc
  let p := duo s u ne
  have hd : x.High p.b := hc.trans (Ctrl.deg_mono (also s u ne).le)
  refine ⟨(hx.high _).mp hd i, (p.start' true).le i, (p.start' false).le i,
    hx.epi_at (also s u ne) hc hd i, ?_⟩
  rw [hx.pot_same ha s (p.shot true), hx.pot_same ha u (p.shot false)]
  have h := hx.ash_point p ha hd i
  rw [Fintype.sum_bool] at h
  exact h

private lemma third (v v' : W.Plc) :
    ∃ w : W.Plc, (∀ i, v i ≠ w i) ∧ (∀ i, v' i ≠ w i) := by
  have h i : ∃ q : Place ℚ, q.size ≤ 3 ∧ v i ≠ q ∧ v' i ≠ q := by
    obtain ⟨p,q,mp,mq,n,hp,hq⟩ := Place.two_spares (v i)
    by_cases e : v' i = p
    · subst p; exact ⟨q,mq,hq.symm,n⟩
    · exact ⟨p,mp,hp.symm,e⟩
  choose q mq h h' using h
  refine ⟨⟨q,(Bound.ExpLin.const W.b.u 3).of_le' ?_⟩,h,h'⟩
  intro i
  simp only [Place.sizeR, Nat.abs_cast]
  exact_mod_cast mq i

private lemma Checks.unique {q m n} {φ φ'}
    (h : Checks hx ha i q m n φ) (h' : Checks hx ha i q m n φ') :
    φ = φ' := by
  obtain ⟨v,_,h⟩ := h
  obtain ⟨v',_,h'⟩ := h'
  obtain ⟨w,e,e'⟩ := third v v'
  have u := w.shotBump a x.ceil
  have high := w.high_bump a x.ceil
  obtain ⟨hd,hm,_,ep,h⟩ := h e u high
  obtain ⟨_,_,_,_,h'⟩ := h' e' u high
  rw [← cancel_epi ((X i).wide.read q n hd hm)]
  exact add_right_cancel (h.trans h'.symm)

/-- Extend a depth below a given family of depths. -/
lemma under (i : W.α) (l : W.Depth) (m : ℝ) (h : m ≤ l i) :
    ∃ k : W.Depth, k i = m ∧ k ≤ l :=
  ⟨l ⊓ Ctrl.const _ m, min_eq_right h, inf_le_left⟩

/-- Extend a band at point i to a marker. -/
lemma marker (i : W.α) (a : W.Cap) (v : W.Plc) (m n : ℝ)
    (hn : n = -a i (v i)) (hm : m ≤ n) :
    ∃ (b : W.Cap) (k l : W.Depth), k i = m ∧ l i = n ∧ v.Shot a b k l := by
  subst n
  obtain ⟨k,ek,hk⟩ := under i (-v.get a) m hm
  exact ⟨_,k,_,ek,rfl,.put (neg_neg _).symm hk⟩

private lemma Checks.exists_ms (q : Place ℚ) (m n : ℝ)
    (hn : n = -a i q) (hm : m ≤ n) :
    ∃ φ, Checks hx ha i q m n φ := by
  obtain ⟨b,k,l,rfl,rfl,s⟩ := marker i a (.const _ q) m n hn hm
  exact ⟨_, checks_raw hx ha i s⟩

/-- Pointwise contribution from the band. -/
def pour (q : Place ℚ) {m n : ℝ} (hn : n = -a i q) (hm : m ≤ n) :
    ((X i).wide.localData q).B m n ⟶ (hx.valid.cupU ha).raw i :=
  (Checks.exists_ms hx ha i q m n hn hm).choose

lemma pour_raw (s : v.Shot a b k l) :
    hx.pour ha i (v i) (congrArg (fun d : W.Depth => d i) s.stop') (s.valid i) =
      (hx.pot ha s).raw i :=
  Checks.unique hx ha i (Checks.exists_ms hx ha i (v i) _ _
    (congrArg (fun d : W.Depth => d i) s.stop') (s.valid i)).choose_spec (checks_raw hx ha i s)

lemma pour_tr (q : Place ℚ) {m' m n : ℝ}
    (hn : n = -a i q) (hm : m ≤ n) (h : m' ≤ m) :
    ((X i).wide.localData q).tr h le_rfl ≫ hx.pour ha i q hn (h.trans hm) =
      hx.pour ha i q hn hm := by
  let v : W.Plc := .const _ q
  change ((X i).wide.localData (v i)).tr h le_rfl ≫ hx.pour ha i (v i) hn (h.trans hm) =
      hx.pour ha i (v i) hn hm
  obtain ⟨b,k,l,rfl,rfl,s⟩ := marker i a v m n hn hm
  obtain ⟨k',rfl,hk⟩ := under i k m' h
  have s' := Places.Shot.put s.stop (hk.trans s.valid)
  rw [hx.pour_raw ha i s', hx.pour_raw ha i s]
  exact congrArg (VP.eval i).map (hx.pot_tr ha s s' hk)

/- Put an upper cap and given set of changes into a family in this window. -/
include hx in
private lemma lift_cap {d : Wide.Pole (Place ℚ)} (hd : (X i).High d) (ad : a i ≤ d)
    {s : Finset (Place ℚ)} (ne : s.Nonempty) (h : Wide.Covers s (a i) d) :
    ∃ b : W.Cap, b i = d ∧ x.High b ∧ a ≤ b ∧
      ∀ j q, q ∉ s → a j q = b j q := by
  obtain ⟨q,hq⟩ := ne
  let v : W.Plc := .const _ q
  let c := a + Ctrl.const _ (d - a i)
  have ci : c i = d := by simp [c]
  have ac : a ≤ c := fun j => le_add_of_nonneg_right (sub_nonneg.mpr ad)
  refine ⟨v.bump c x.ceil, ?_, v.high_bump _ _, ac.trans (v.le_bump _ _), ?_⟩
  · have hi : x.ceil i ≤ Wide.deg d := hx.ceil i ▸ hd
    simp [Places.bump,ci,hi]
  · intro j p np
    have pq : p ≠ q := by rintro rfl; contradiction
    have dp := le_antisymm (h np) (ad p)
    simp [Places.bump,c,v,pq,dp]

lemma pour_split (q : Place ℚ) {d : Wide.Pole (Place ℚ)}
    (hd : (X i).wide.High d) (h : Wide.Bump q (a i) d) :
    Wide.Splits ((X i).wide.read q (-a i q) hd le_rfl)
      (hx.pour ha i q rfl (neg_le_neg (h.le q))) := by
  obtain ⟨b,rfl,hb,ab,e⟩ := lift_cap hx i hd h.le (Finset.singleton_nonempty q)
    (fun _ hw => (h.away (by simpa using hw)).ge)
  let v : W.Plc := .const _ q
  have z : v.Bump a b := fun j => ⟨ab j,fun ne => e j _ (by simpa [v] using ne)⟩
  have s := Places.Shot.of_bump z
  obtain ⟨m⟩ := hx.pot_upper ha hb s
  have sr := hx.pour_raw ha i s
  change hx.pour ha i q rfl (neg_le_neg (h.le q)) = _ at sr
  rw [sr]
  exact ⟨m.map (VP.eval i)⟩

lemma pour_ash {d : Wide.Pole (Place ℚ)} (hd : (X i).wide.High d) (ad : a i ≤ d)
    {s : Finset (Place ℚ)} (ne : s.Nonempty) (h : Wide.Covers s (a i) d) :
    ∑ q ∈ s, (X i).wide.read q (-a i q) hd le_rfl ≫
      hx.pour ha i q rfl (neg_le_neg (ad q)) = 0 := by
  obtain ⟨b,rfl,hb,ab,e⟩ := lift_cap hx i hd ad ne h
  let v (q : s) : W.Plc := .const _ q
  let m : W.Scatter s :=
    { a := a
      b := b
      le := ab
      v := v
      distinct := fun _ => Subtype.val_injective
      away := fun j p h => e j p (fun hp => h ⟨p,hp⟩ rfl)
      k := fun q => -(v q).get b
      l := fun q => -(v q).get a
      start := fun _ => (neg_neg _).symm
      stop := fun _ => (neg_neg _).symm }
  rw [← Finset.sum_attach]
  refine Eq.trans ?_ (hx.ash_point m ha hb i)
  refine Finset.sum_congr rfl fun q _ => ?_
  exact congrArg (_ ≫ ·) (hx.pour_raw ha i (m.shot q))

/-- Pointwise cup (in particular usable in any unit of depth via rescaling). -/
@[expose] def pointCup : (X i).wide.Cup (a i) ((hx.valid.cupU ha).raw i) where
  pour := hx.pour ha i
  tr := hx.pour_tr ha i
  split := hx.pour_split ha i
  ash := hx.pour_ash ha i

lemma carries
    {y : W.WireBox} {Y : W.α → TreeWire C}
    (hy : y.Records Y) (hb : y.Low b)
    (f : (X i).wide ⟶ (Y i).wide)
    (m : hx.valid.cupU ha ⟶ hy.valid.cupU hb)
    (h : f.Allows (a i) (b i))
    (test : ∀ (v : W.Plc) {d k} (s : v.Shot a d k (-v.get a)),
      ∃ (d' : W.Cap) (k' : W.Depth) (s' : v.Shot b d' k' (-v.get b)) (e : (f.localMap (v i)).Allows (k i) (k' i)),
        (hx.pot ha s).raw i ≫ m.raw i =
          (f.localMap (v i)).app e (h (v i)) ≫ (hy.pot hb s').raw i) :
    (hx.pointCup ha i).Carries (hy.pointCup hb i) f (m.raw i) := by
  apply Wide.Cup.carries_of_some h
  intro q p hp
  let v : W.Plc := .const _ q
  obtain ⟨k,rfl,hk⟩ := under i (-v.get a) p hp
  have s : v.Shot a _ k (-v.get a) := .put (neg_neg _).symm hk
  obtain ⟨d',k',s',e,he⟩ := test v s
  refine ⟨k' i,s'.valid i,e,?_⟩
  exact Eq.trans (congrArg (· ≫ m.raw i) (hx.pour_raw ha i s))
    (he.trans (congrArg (_ ≫ ·) (hy.pour_raw hb i s').symm))

open Wide.Band.Hom in
lemma carries_rise (hb : x.Low b) (ab : a ≤ b) :
    (hx.pointCup ha i).Carries (hx.pointCup hb i) (𝟙 _)
      ((hx.valid.cupRise ha hb ab).raw i) := by
  refine hx.carries _ _ hx _ _ _ (fun q => Allows.id _ (neg_le_neg (ab i q))) ?_
  intro v d k s
  let k' := k ⊓ -v.get b
  have hk : k' ≤ k := inf_le_left
  have hl : -v.get b ≤ -v.get a := neg_le_neg (v.get_mono ab)
  have s' : v.Shot b _ k' (-v.get b) := .put (neg_neg _).symm inf_le_right
  refine ⟨_,_,s',Allows.id _ (hk i), ?_⟩
  exact (congrArg (VP.eval i).map (hx.pot_rise ha hb s s' ab hk hl).symm).trans
    (app_id_assoc ((X i).wide.band (v i)) (hk i) (hl i) ((hx.pot hb s').raw i)).symm

end BSD.P4.WX.WireBox.Records

end OAI.NumberTheory.BirchSwinnertonDyer
