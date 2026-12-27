module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Stencil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardBasic

/-!
# Finite-place mask generators
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Set Filter Topology

namespace Guard

open scoped ENNReal Classical

variable {F : Level} {G : Fence}

namespace Stencil

section Slide

variable {w : FPlace F} {b d c : F.Time}

private abbrev cloud (w : FPlace F) (b : F.Time) := points (orbit w b)
private abbrev loc (w : FPlace F) (b : F.Time) := b.g • Place.finite w
private abbrev bill (w : FPlace F) (b : F.Time) := finiteSum w (loc w b) (orbit w b)

private def shift (c : F.Time) : Point F ≃ Point F :=
  Equiv.optionCongr (Equiv.mulLeft c)

private abbrev ratio (c : F.Time) := radius (some c)

private lemma M_shift (c : F.Time) (x y) :
    M w (shift c x) (shift c y) = ratio c * M w x y := by
  have hr z : radius (some (c*z)) = ratio c * radius (some z) := by
    simp [ratio,radius_some,TimeType.R,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]
  cases x <;> cases y <;> simp only [shift,Equiv.optionCongr_apply, Option.map_none,
    Option.map_some,Equiv.coe_mulLeft]
  · rw [M_self,ENNReal.mul_top (radius_ne_zero _)]
  · rw [M_none,M_none,hr]; ac_rfl
  · rw [M_none',M_none',hr]; ac_rfl
  exact M_mul_left ..

structure Slide (G : Fence) (w : FPlace F) (b d c : F.Time) : Prop where
  orbit : SameOrbit w d (c*b)
  g : c.g = 1
  co {x} : SameOrbit w b x → G.Co x.t (c*x).t

private lemma slide_exists (r : G.Repeats (period w)) {x y}
    (hx : SameOrbit w b x) (hy : SameOrbit w d y)
    (he : x.g = y.g) (co : G.Co x.t y.t) : ∃ c, Slide G w b d c := by
  let c := y * x⁻¹
  have ec : c*x = y := by simp [c]
  refine ⟨c,?_,by simp [c,he], ?_⟩
  · exact hy.trans (ec ▸ hx.symm.mul_left c)
  intro z hz t ht
  obtain ⟨k,e,_⟩ := (sameOrbit_iff w).mp (hx.symm.trans hz)
  have : c.t + x.t = y.t := congrArg TimeType.t ec
  change _ ∧ c.t+z.t < t ∨ _ ∧ t < c.t+z.t
  rcases co (t-k*period w) ((r k _).mp (by rwa [sub_add_cancel])) with h|h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

namespace Slide

variable (s : Slide G w b d c)
include s

private lemma cloud_iff (x) : shift c x ∈ cloud w d ↔ x ∈ cloud w b := by
  unfold cloud
  rw [s.orbit.orbit_eq]
  cases x
  · exact iff_of_true (none_mem_points _) (none_mem_points _)
  · rename_i x
    change some (c*x) ∈ _ ↔ _
    simp [mem_orbit]

private lemma occupies {x} (hx : x ∈ cloud w b) (i : Pane F G) :
    i.Occupies (loc w d) (shift c x) ↔ i.Occupies (loc w b) x := by
  have he : loc w d = loc w b := s.orbit.place'.trans (by simp [s.g,loc])
  rw [he]
  rcases x with _|x
  · rfl
  rcases i with _|⟨I,sl⟩
  · rfl
  have h := s.co (show SameOrbit w b x from (mem_orbit _).mp (some_mem_points.mp hx))
  change c*x ∈ I.core ↔ x ∈ I.core
  change (_ ∧ c.g * x.g = I.g) ↔ _ ∧ _
  rw [s.g,one_mul]
  refine and_congr ?_ Iff.rfl
  have := h _ sl.left
  have := h _ sl.right
  rw [mem_Ioo,mem_Ioo]
  grind only

variable {m : Stencil F G}

private lemma depth_eq {x} (hx : x ∈ cloud w b) (a : Set m.Tiles) :
    depth (loc w d) (m.ink a) (shift c x) = depth (loc w b) (m.ink a) x := by
  simp only [m.depth_ink, s.occupies hx]

private lemma active (a : Set m.Tiles) (x) :
    shift c x ∈ finPts w d (m.ink a) ↔ x ∈ finPts w b (m.ink a) :=
  by
    change (shift c x ∈ cloud w d ∧ 0 < depth (loc w d) (m.ink a) _) ↔
      x ∈ cloud w b ∧ 0 < depth (loc w b) (m.ink a) x
    rw [s.cloud_iff,and_congr_right_iff]
    intro hx
    rw [s.depth_eq hx]

private lemma weight_eq {x} (hx : x ∈ cloud w b) (a : Set m.Tiles) :
    weight w (loc w d) (m.ink a) (shift c x) = weight w (loc w b) (m.ink a) x := by
  have := s.depth_eq hx a
  cases x <;> simp [shift] at this ⊢ <;> rw [this]

private lemma peak_eq (a : Set m.Tiles) (x) :
    peak w d (m.ink a) (shift c x) = ratio c * peak w b (m.ink a) x := by
  unfold peak
  rw [← (shift c).iSup_comp]
  simp only [s.active,M_shift, ENNReal.mul_iSup]

private lemma charge_eq (a a' : Set m.Tiles) :
    finCharge w d (m.ink a) (m.ink a') = ratio c * finCharge w b (m.ink a) (m.ink a') := by
  let e : cloud w b ≃ cloud w d := Equiv.subtypeEquiv (shift c) (fun x => (s.cloud_iff x).symm)
  rw [finCharge, ← e.tsum_eq,finCharge, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun z => ?_
  change weight w (loc w d) _ (shift c z) * peak w d _ (shift c z) = _
  rw [s.weight_eq z.property,s.peak_eq,mul_left_comm]

private lemma bill_eq (a : Set m.Tiles) (x y) :
    bill w d (m.ink a) (shift c x) (shift c y) = ratio c * bill w b (m.ink a) x y := by
  let e : cloud w b ≃ cloud w d := Equiv.subtypeEquiv (shift c) (fun x => (s.cloud_iff x).symm)
  unfold bill finiteSum
  rw [← e.tsum_eq, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun z => ?_
  change weight w (loc w d) _ (shift c z) * min _ (M w _ (shift c z)) = _
  rw [s.weight_eq z.property,M_shift,M_shift, ← mul_min,mul_left_comm]

end Slide
end Slide

section Balls

variable {w : FPlace F} {b : F.Time} {t fee : ℝ≥0∞}

private def Anchor (G : Fence) (b : F.Time) : Prop :=
  ∃ a d, G.Gap a d ∧ b.t = (a+d)/2

private lemma anchor_rep {i : Pane F G} (e : i.rep = some b) : Anchor G b := by
  cases i
  · contradiction
  rename_i I slit
  obtain rfl : b = I.mid := (Option.some.inj e).symm
  exact ⟨_,_,slit,rfl⟩

private lemma rep_loc {i : Pane F G} (e : i.rep = some b) :
    i.loc (.finite w) = loc w b := by
  cases i
  · contradiction
  cases e
  rfl

private lemma rep_eq (r : G.Repeats (period w)) (hb : Anchor G b) {i : Pane F G} {x}
    (hi : i.Occupies (loc w b) x) (hx : x ∈ cloud w b) : i.rep = x := by
  cases i <;> cases x <;> simp only [Pane.Occupies] at hi
  · rfl
  rename_i I sl x
  obtain ⟨k,e,-⟩ := (sameOrbit_iff w).mp ((mem_orbit w).mp (some_mem_points.mp hx))
  obtain ⟨a,d,hg,em⟩ := hb
  obtain ⟨ha,hd⟩ := sl.eq (r.gap hg k) hi.1 (by constructor <;> linarith [hg.lt])
  have : I.mid = x := TimeType.ext (by change (I.a+I.b)/2 = _; linarith) hi.2.symm
  exact congrArg some this

variable (m : Stencil F G)

/-- Select this strict-similarity class throughout its orbit family.
Never select pins. -/
private def ball (w : FPlace F) (b : F.Time) (t : ℝ≥0∞) : Set m.Tiles :=
  {i | ∃ x, i.val.rep = some x ∧ SameOrbit w b x ∧ t < M w (some b) (some x)}

private lemma ball_nested {d s} {i} (hs : s ≤ t)
    (hb : i ∈ m.ball w b t) (hd : i ∈ m.ball w d s) : m.ball w b t ⊆ m.ball w d s := by
  obtain ⟨x,e,bx,hx⟩ := hb
  obtain ⟨y,f,dy,hy⟩ := hd
  cases Option.some.inj (e.symm.trans f)
  rintro j ⟨z,e',bz,hz⟩
  rw [M_comm] at hx
  exact ⟨z,e',dy.trans (bx.symm.trans bz),
    lt_M_trans w hy (hs.trans_lt (lt_M_trans w hx hz))⟩

private lemma ball_laminar (w : FPlace F) :
    Laminar {p | ∃ b t, m.ball w b t = p} := by
  rintro _ ⟨b,t,rfl⟩ _ ⟨d,s,rfl⟩ ⟨i,hb,hd⟩
  exact (le_total s t).imp (fun h => m.ball_nested h hb hd) (fun h => m.ball_nested h hd hb)

private lemma ball_slide (r : G.Repeats (period w)) {d}
    (h : (finPts w d (m.ink (m.ball w b t))).Nonempty) : ∃ c, Slide G w b d c := by
  obtain ⟨y,hy,py⟩ := h
  obtain ⟨i,⟨x,e,hx,_⟩,hi⟩ := m.pos_iff.mp py
  generalize i.val = j at *
  cases j
  · contradiction
  rename_i I sl
  cases y
  · contradiction
  cases e
  exact slide_exists r hx ((mem_orbit _).mp (some_mem_points.mp hy)) hi.2.symm
    (sl.co (I.mid_core sl.lt).1 hi.1)

private lemma funded_ball (r : G.Repeats (period w)) (p : Set m.Tiles)
    (hp : p = m.ball w b t)
    (hb : ∀ {d c}, Slide G w b d c →
      ratio c * (finCharge w b (m.ink p) (m.ink pᶜ) + finCharge w b (m.ink pᶜ) (m.ink p)) ≤ fee) :
    p ∈ m.funds (.finite w) fee := by
  let L d := finCharge w d (m.ink p) (m.ink pᶜ)
  let R d := finCharge w d (m.ink pᶜ) (m.ink p)
  have factor d : ∃ s, L d ≤ s * L b ∧ R d ≤ s * R b ∧ s * (L b + R b) ≤ fee := by
    by_cases h : (finPts w d (m.ink p)).Nonempty
    · rw [hp] at h
      obtain ⟨c,hc⟩ := m.ball_slide r h
      exact ⟨ratio c,(hc.charge_eq _ _).le,(hc.charge_eq _ _).le,hb hc⟩
    · refine ⟨0,?_,?_,by simp⟩ <;> rw [zero_mul]
      · exact not_lt.mp (fun x => h (((finCharge_pos _ _).mp x).1))
      · exact not_lt.mp (fun x => h (((finCharge_pos _ _).mp x).2))
  refine ⟨⨆ d, L d, ⨆ d, R d, fun d => ⟨le_iSup L d,le_iSup R d⟩, ?_⟩
  rw [ENNReal.iSup_add]
  refine iSup_le fun d => ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun e => ?_
  obtain ⟨s,left,-,h⟩ := factor d
  obtain ⟨t,-,right,k⟩ := factor e
  rw [mul_add] at h k
  rcases le_total s t with st|ts
  · exact le_trans (add_le_add (left.trans (mul_le_mul' st le_rfl)) right) k
  · exact le_trans (add_le_add left (right.trans (mul_le_mul' ts le_rfl))) h

private lemma charges_cap {P Q} (hp : 0 ≤ P) (hq : 0 ≤ Q) {x y}
    (hl : ∀ i ∈ finPts w b P, M w x y < M w x i)
    (hr : ∀ j ∈ finPts w b Q, M w x j ≤ M w x y) :
    finCharge w b P Q + finCharge w b Q P ≤ bill w b (P+Q) x y := by
  have h i (hi : i ∈ finPts w b P) j (hj : j ∈ finPts w b Q) :
      M w i j ≤ M w x j :=
    not_lt.mp (fun h => lt_irrefl _ (lt_M_trans w ((hr _ hj).trans_lt (hl _ hi)) h))
  unfold bill
  rw [finiteSum_add _ _ _ hp hq]
  refine add_le_add (ENNReal.tsum_le_tsum fun i => ?_) (ENNReal.tsum_le_tsum fun j => ?_)
  · rcases (zero_le : 0 ≤ (weight w (loc w b) P i)).eq_or_lt with hz|pi
    · dsimp only [loc] at *
      rw [← hz,zero_mul,zero_mul]
    · have hi : i.val ∈ finPts w b P := ⟨i.property,(weight_pos _ _ _).mp pi⟩
      refine mul_le_mul' le_rfl (iSup₂_le fun _ hj => ?_)
      exact (h _ hi _ hj).trans ((hr _ hj).trans (le_min le_rfl (hl _ hi).le))
  · rcases (zero_le : 0 ≤ (weight w (loc w b) Q j)).eq_or_lt with hz|pj
    · dsimp only [loc] at *
      rw [← hz,zero_mul,zero_mul]
    · have hj : j.val ∈ finPts w b Q := ⟨j.property,(weight_pos _ _ _).mp pj⟩
      refine mul_le_mul' le_rfl (iSup₂_le fun _ hi => ?_)
      rw [M_comm]
      exact (h _ hi _ hj).trans (le_min (hr _ hj) le_rfl)

private def Clear (a : Set m.Tiles) (v : Place F) := ∀ i ∈ a, i.val ≠ Pane.pin v

private lemma clear_or (a : Set m.Tiles) (v) : m.Clear a v ∨ m.Clear aᶜ v := by
  unfold Clear
  by_cases h : ∃ i ∈ a, i.val = Pane.pin v
  · obtain ⟨i,hi,e⟩ := h
    exact .inr (fun j hj f => hj ((show i = j from Subtype.ext (e.trans f.symm)) ▸ hi))
  · exact .inl (fun _ hi e => h ⟨_,hi,e⟩)

private lemma rep_ne {i : Pane F G} {v} (h : i.loc (.finite w) = v)
    (hi : i ≠ Pane.pin v) : ∃ b, i.rep = some b := by
  cases i
  · exact (hi (congrArg Pane.pin h)).elim
  · exact ⟨_,rfl⟩

private lemma isolate (r : G.Repeats (period w)) (a : Set m.Tiles)
    (hc : cost F (.finite w) (m.ink a) (m.ink aᶜ) ≤ fee)
    {v : Place F} (clr : m.Clear a v)
    {i} (hi : i ∈ a) (hv : i.val.loc (.finite w) = v) :
    ∃ p ∈ m.funds (.finite w) fee, i ∈ p ∧ p ⊆ a ∧
      p ⊆ {j | j.val.loc (.finite w) = v} ∧ ∃ b t, m.ball w b t = p := by
  obtain ⟨b,e⟩ := rep_ne hv (clr i hi)
  have hb := anchor_rep e
  rw [rep_loc e] at hv
  subst v
  have rep {j : m.Tiles} {p : Set m.Tiles} (hj : j ∈ p) {x}
      (e : j.val.rep = some x) (hx : SameOrbit w b x) :
      some x ∈ finPts w b (m.ink p) := by
    refine ⟨some_mem_points.mpr hx,m.pos_iff.mpr ⟨j,hj,?_⟩⟩
    rw [← e, hx.place', ← loc, ← rep_loc e]
    exact j.val.occupies_rep _
  have pb := rep hi e (.refl ..)
  let opp := finPts w b (m.ink aᶜ)
  have f : opp.Finite := by
    refine (finite_range (fun j : m.Tiles => j.val.rep)).subset (fun y hy => ?_)
    obtain ⟨j,_,hj⟩ := m.pos_iff.mp hy.2
    exact ⟨j,rep_eq r hb hj hy.1⟩
  obtain ⟨t,ht,max,att⟩ : ∃ t, t < ⊤ ∧ (∀ y ∈ opp, M w (some b) y ≤ t) ∧
      (t = 0 ∨ ∃ y ∈ opp, M w (some b) y = t) := by
    rcases opp.eq_empty_or_nonempty with h|h
    · exact ⟨0,by simp,by simp [h],.inl rfl⟩
    obtain ⟨y,hy,max⟩ := Set.exists_max_image _ (M w (some b)) f h
    exact ⟨_, M_lt_top w (ne_of_depth_pos _ (m.disjoint (.finite w) disjoint_compl_right)
      pb.2 hy.2),max,.inr ⟨y,hy,rfl⟩⟩
  let p := m.ball w b t
  refine ⟨p,?fund, ⟨b,e,.refl ..,by rwa [M_self]⟩, ?_, ?_, b,t,rfl⟩
  rotate_left
  · rintro j ⟨x,e,hx,h⟩
    exact of_not_not fun hj => (max _ (rep (show j ∈ aᶜ from hj) e hx)).not_gt h
  · rintro j ⟨x,e,hx,-⟩
    exact (rep_loc e).trans hx.place'.symm
  case fund =>
    have left : ∀ x ∈ finPts w b (m.ink p), t < M w (some b) x := by
      intro x hx
      obtain ⟨j,⟨y,e,_,h⟩,hj⟩ := m.pos_iff.mp hx.2
      rwa [← rep_eq r hb hj hx.1,e]
    have right : ∀ x ∈ finPts w b (m.ink pᶜ), M w (some b) x ≤ t := by
      intro x hx
      obtain ⟨j,hj,ox⟩ := m.pos_iff.mp hx.2
      by_cases hj' : j ∈ a
      · obtain ⟨y,e⟩ := rep_ne (ox.fin hx.1) (clr j hj')
        have : x = some y := (rep_eq r hb ox hx.1).symm.trans e
        subst x
        exact not_lt.mp (fun h => hj ⟨y,e,(mem_orbit _).mp (some_mem_points.mp hx.1),h⟩)
      · exact max _ ⟨hx.1,m.pos_iff.mpr ⟨j,hj',ox⟩⟩
    refine m.funded_ball r p rfl ?_
    intro d c slide
    rcases att with e|⟨y,hy,ey⟩
    · have emp : ¬ (finPts w b (m.ink pᶜ)).Nonempty := by
        rw [e] at right
        exact fun ⟨x,hx⟩ => (right _ hx).not_gt (M_pos ..)
      have h₁ : finCharge w b (m.ink p) (m.ink pᶜ) = 0 :=
        le_antisymm (not_lt.mp (fun h => emp ((finCharge_pos _ _).mp h).2)) zero_le
      have h₂ : finCharge w b (m.ink pᶜ) (m.ink p) = 0 :=
        le_antisymm (not_lt.mp (fun h => emp ((finCharge_pos _ _).mp h).1)) zero_le
      simp [h₁,h₂]
    rw [← ey] at left right
    refine (mul_le_mul' le_rfl (charges_cap (m.steps _).nonneg (m.steps _).nonneg left right)).trans ?_
    rw [m.ink_total,← slide.bill_eq,← m.ink_total a]
    have x' := (slide.active _ _).mpr pb
    have y' := (slide.active _ _).mpr hy
    exact (finiteSum_le_cost _ _ x'.1 y'.1 x'.2 y'.2).trans hc

lemma spans_fin (r : G.Repeats (period w)) (a : Set m.Tiles)
    (hc : cost F (.finite w) (m.ink a) (m.ink aᶜ) ≤ fee) :
    Spans (m.funds (.finite w) fee) a := by
  refine m.spans_loc _ _ (fun v => ⟨_,m.ball_laminar w,?_⟩)
  intro i hi hiv j hj hjv
  rcases m.clear_or a v with h|h
  · obtain ⟨p,hp,ip,sub,same,gen⟩ := m.isolate r a hc h hi hiv
    exact ⟨p,gen,same,iff_of_true ip (fun jp => hj (sub jp)),hp⟩
  · obtain ⟨p,hp,jp,sub,same,gen⟩ := m.isolate (fee:=fee) r aᶜ
      (by rwa [compl_compl,cost_comm]) h hj hjv
    exact ⟨p,gen,same,iff_of_false (fun ip => sub ip hi) (by simpa),hp⟩

end Balls

end Stencil

end Guard
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
