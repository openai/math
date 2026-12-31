module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Light
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Gleam
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Cross

/-!
# Vanishing range and estimates for the rays

Two free leaves force the total for a bucket to be acyclic,
by the square law for critical Ast and row decomposition.
For the others, combine mass bound and Ast length bounds.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


variable {E : Point} {X : Sys E.R Area} {D : Deck} {A : Pack D}

namespace Cloud

variable {i j k l : Tab D} (u v : Cloud X A)

private lemma entry (p : j ≤ i) (a : A.U ⊆ i.face) {x}
    (hx : x ∈ (u.quo v i).num) :
    (u.band v).res p ((u.quo v i).cls x) = (u.quo v j).cls (rp X (Tab.inc p) x) := by
  rw [res u v p hx,gate,ite_eq_left a]

lemma patch
    (p : j ≤ i) (q : k ≤ i) (s : l ≤ j) (t : l ≤ k)
    (ac : A.U ⊆ i.face)
    {x : SQ E.R (ambient X i.face)} {y : SQ E.R (ambient X j.face)}
    {z : SQ E.R (ambient X k.face)} {w : SQ E.R (ambient X l.face)}
    (ax : (u.quo v i).Attached x)
    (ay : (u.quo v j).Attached y)
    (az : (u.quo v k).Attached z)
    (aw : (u.quo v l).Attached w)
    (dp : ∀ b ∈ x.den, rp X (Tab.inc p) b ∈ y.den)
    (dq : ∀ b ∈ x.den, rp X (Tab.inc q) b ∈ z.den)
    (ds : ∀ b ∈ y.den, rp X (Tab.inc s) b ∈ w.den)
    (dt : ∀ b ∈ z.den, rp X (Tab.inc t) b ∈ w.den)
    (h : SQ.Joint (Tab.inc p) (Tab.inc q) (Tab.inc s) (Tab.inc t) x y z w) :
    (u.band v).Patch p q s t := by
  have aj := ac.trans (Tab.inc p)
  have ak := ac.trans (Tab.inc q)
  constructor
  · intro a
    obtain ⟨b,hb,rfl⟩ := (u.quo v i).exists_cls a
    rw [entry u v p ac hb, entry u v q ac hb,
      (u.quo v j).cls_eq_zero (v.send p ac hb),
      (u.quo v k).cls_eq_zero (v.send q ac hb),
      (u.quo v i).cls_eq_zero hb]
    exact fun e f => ax.inj _ hb (h.left b (ax.num hb) (ay.den e) (az.den f))
  · intro a b
    obtain ⟨c,hc,rfl⟩ := (u.quo v j).exists_cls a
    obtain ⟨d,hd,rfl⟩ := (u.quo v k).exists_cls b
    rw [entry u v s aj hc, entry u v t ak hd,
      (u.quo v l).cls_eq (v.send s aj hc) (v.send t ak hd)]
    intro g
    obtain ⟨a,ha,e,f⟩ := h.middle c (ay.num hc) d (az.num hd) (aw.den g)
    obtain ⟨b,hb,r⟩ := ax.lift a ha
    refine ⟨(u.quo v i).cls b,?_⟩
    rw [entry u v p ac hb, entry u v q ac hb,
      (u.quo v j).cls_eq (v.send p ac hb) hc,
      (u.quo v k).cls_eq (v.send q ac hb) hd]
    refine ⟨ay.inj _ ((v.k j).sub_mem (v.send p ac hb) hc) ?_,
      az.inj _ ((v.k k).sub_mem (v.send q ac hb) hd) ?_⟩
    · simpa using y.den.add_mem (dp _ r) e
    · simpa using z.den.add_mem (dq _ r) f
  · intro a
    obtain ⟨b,hb,rfl⟩ := (u.quo v l).exists_cls a
    obtain ⟨_,hc,_,hd,r⟩ := h.right b (aw.num hb)
    obtain ⟨c,hc',e⟩ := ay.lift _ hc
    obtain ⟨d,hd',f⟩ := az.lift _ hd
    have diff := (v.k l).sub_mem (v.send s aj hc') (v.send t ak hd')
    refine ⟨(u.quo v j).cls c,(u.quo v k).cls d,?_⟩
    rw [entry u v s aj hc', entry u v t ak hd',
      ← (u.quo v l).cls_sub (v.send s aj hc') (v.send t ak hd'),
      (u.quo v l).cls_eq diff hb]
    refine aw.inj _ ((v.k l).sub_mem diff hb) ?_
    have := w.den.sub_mem (ds _ e) (dt _ f)
    rw [map_sub,map_sub,sub_sub_sub_comm] at this
    simpa using w.den.add_mem this r

end Cloud

open Finset Bucket

lemma Bucket.toggle {b : Bucket A} {d : Dial D} {s : Finset ℕ}
    (sub : s ⊆ b.free d) (I) :
    b.Live d (I ∪ s) ↔ b.Live d I :=
  ⟨fun h => ⟨fun _ i => (mem_union.mp (h.1 i)).resolve_right
    (fun j => free_not_core (sub j) i), subset_union_left.trans h.2⟩,
    fun h => ⟨h.1.trans subset_union_left, union_subset h.2
      (sub.trans subset_union_right)⟩⟩

namespace Run

variable {c : Run X D} {a : Seat D c.toll} {o : Bool}
  {s : Set (Bucket A)} {b : Bucket A}

lemma gloss_tight (c : Run X D) (b : Bucket A) {i : Tab D} :
    Tight c.a.h i.face A.r b.gloss :=
  fun k _ => c.spot_short A k _

lemma blackout (h : a.Next o s b) (many : 1 < (b.free a.d).card) (z) :
    (film h).total.Van z := by
  have ad : a.d.Admits o b := h.mem
  obtain ⟨m,hm,n,hn,lt⟩ : ∃ m ∈ b.free a.d, ∃ n ∈ b.free a.d, m < n := by
    obtain ⟨m,hm,n,hn,e⟩ := one_lt_card.mp many
    exact e.lt_or_gt.elim (fun l => ⟨_,hm,_,hn,l⟩) (fun l => ⟨_,hn,_,hm,l⟩)
  refine (film h).double lt (b.Live a.d)
    (fun _ live => ⟨⟨_,live.root⟩,live.sub⟩) (fun _ => film_off h)
    (fun I _ sub => toggle (sub.trans (insert_subset hm (singleton_subset_iff.mpr hn))) I) ?_ z
  intro i j k l p q r t hi hj hk hl u v e f g
  let flag : Flag i.face j.face k.face l.face A.r b.gloss b.matte :=
    ⟨m,n,hi.root,lt.ne,u,v,gloss_mass hm,gloss_mass hn,
      matte_free hm,matte_free hn,e,f,g⟩
  have crit := c.critical l.sub flag (c.gloss_tight b)
    (by rw [gloss_eq hl,matte_eq hl]; exact Query.thinner)
    (fun ne => ⟨(eye_paired ad hl ne).upper,(eye_paired ad hl ne).lower⟩)
    (eye_high ad hl)
  refine Cloud.patch _ _ p q r t (ad.pack.trans hi.1)
    (film_attach h hi) (film_attach h hj) (film_attach h hk) (film_attach h hl)
    ?_ ?_ ?_ ?_ crit
  all_goals
    intro y hy
    exact c.clear.ky_rp _ (c.gloss_tight b) (c.gloss_tight b) .refl hy

lemma film_clear (h : a.Next o s b) (g : a.Fixed) :
    (film h).Clear := by
  intro z l
  rcases lt_or_ge 1 (b.free a.d).card with many|few
  · exact blackout h many z
  refine Board.total_far _ _ (fun i e => film_off h (fun live => ?_))
  have ad : a.d.Admits o b := h.mem
  have := ad.card live
  unfold Seat.Fixed at g
  omega

def price (c : Run X D) (a : Seat D c.toll) (b : Bucket A) :=
  if (b.free a.d).card ≤ 1 then 2^D.n * (D.rate c.toll * b.mass) else 0

lemma face_price (h : a.Next o s b) (g : a.Counting) (i : Tab D) :
    E.length ((film h).val i) ≤ ENNReal.ofReal (D.rate c.toll * b.mass) := by
  by_cases hl : b.Live a.d i.face
  swap
  · have := film_off h hl
    rw [E.length_subsingleton]
    exact bot_le
  have ad : a.d.Admits o b := h.mem
  obtain ⟨r,e,le⟩ : ∃ r : ℝ, c.eye a b = ↑r ∧ r ≤ D.threshold c.toll := by
    rw [eye,g.1]
    exact ⟨_,rfl,(A.rd_le c.nonneg _ _).trans (A.high_bounds (D.threshold_ge c.nonneg)).2⟩
  have lo : c.toll ≤ r := WithTop.coe_le_coe.mp (e ▸ eye_high ad hl)
  refine (film_attach h hl).length.trans ?_
  rw [e]
  refine (c.crackle.bound hl.root (eye_paired ad hl (by simp [e])) lo).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [mass_eq hl,Deck.rate]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl le) c.nonneg) b.mass_nonneg

lemma film_light (h : a.Next o s b) (g : a.Counting) :
    (film h).Light (c.price a b) := by
  have l := Board.light (mul_nonneg (D.rate_nonneg c.nonneg) b.mass_nonneg)
    (face_price h g)
  unfold price
  split
  · exact l
  · exact .zero l.dry (blackout h (by omega))

private lemma sum_price (g : a.Counting) (A : Pack D) (o) :
    ∑ b ∈ (a.d.finite_admits o A).toFinset, c.price a b ≤ c.dust := by
  simp only [price, ← sum_filter, ← mul_sum, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Bucket.sum_mass (a.base g.finite).budget.le g.2
    (fun _ k => (a.d.finite_admits o A).mem_toFinset.mp (mem_filter.mp k).1)
    (fun _ k => (mem_filter.mp k).2))
    (mul_nonneg (by positivity) (D.rate_nonneg c.nonneg))

lemma twilight (c : Run X D) : c.Twilight := by
  classical
  have start (A : Pack D) : ∀ i, Subsingleton (((⊤:Cloud X A).band ⊤).val i) :=
    fun _ => Cloud.zero _ _ le_rfl
  constructor
  · intro A a g o
    rw [rays, ← haze_set]
    refine Segments.induct (a.d.finite_admits o A)
      (fun s => ∀ h : a.Cut o s, ((haze h).band ⊤).Clear)
      (fun _ => ?_)
      (fun _ _ h ih _ => (Cloud.exact (haze_le h) le_top).clear_mid
        (film_clear h g) (ih h.old))
      _
    rw [haze_empty]
    exact fun _ _ => Board.trivial (start A) _
  · intro A a g o
    refine Board.Light.mono ?_ (sum_price g A o)
    rw [rays, ← haze_set]
    refine Segments.induct (a.d.finite_admits o A)
      (fun s => ∀ (h : a.Cut o s) (f : s.Finite),
        ((haze h).band ⊤).Light (∑ b ∈ f.toFinset, c.price a b))
      ?_ ?_ _ _
    · intro _ _
      rw [haze_empty,Set.Finite.toFinset_empty,sum_empty]
      refine .zero (fun i => ?_) (Board.trivial (start A))
      have := start A i
      rw [E.length_subsingleton]
      exact ENNReal.zero_ne_top
    · intro s b h ih _ f
      have fin : s.Finite := f.subset (Set.subset_insert _ _)
      have e : f.toFinset = insert b fin.toFinset := by ext; simp
      rw [e,sum_insert (by simpa using h.fresh)]
      exact (Cloud.exact (haze_le h) le_top).light_mid (film_light h g) (ih h.old fin)

end Run

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
