module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Repeat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Down
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.CoreDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeGap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Lsc


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology

namespace BSD.P2.Tape.K10.Far
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat BSD.H.Bundles
open scoped NNReal

variable {A : Arith}

variable [Shifts A] {X : A.C} [Neutral X]

namespace Target

variable (f : Target X) (T : Tape A) (w : ℝ)

abbrev cap := Arena.cap (f.f 1)

variable [H.Good A]

def value (ts : List (Test X)) :=
  (offer 1 (bill ts 1)).value f.cap w

@[simp] lemma value_nil : f.value w [] = Hcut (f.f 1) w := plain_cap ..

variable {T} [T.Good] {w} {U Y : Cut (T.obj w ⊗ X)}

-- After fixing an arbitrary list 'us', any sufficiently heavy weight
-- in tests at f enforces the upper constraint.
private lemma enforce (T : Tape A) [T.Good] (w : ℝ) (us : List (Test X)) {δ} (hd : 0 < δ) :
    ∀ᶠ b : ℝ≥0 in atTop, ∀ ts, Targets ts f → weight ts = b →
      ∃ I, Solution T w (ts ++ us) I ∧
        size I ≤ f.value w us + error ts + error us + δ := by
  filter_upwards [(force_cap 1 (bill us 1) w (f.f 1)).1.eventually
    (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hd)))] with b hb ts ht wt
  change _ < f.value w us + δ / 2 at hb
  obtain ⟨I,s,hI⟩ := rank_upper T w 1 (ts ++ us) (half_pos hd)
  rw [value_congr 1 (c := (f.f 1, b) :: bill us 1) (by ext; simp [ht.toll_eq, wt])] at hI
  exact ⟨I,s,by linarith [error_append ts us]⟩

def Near (ε : ℝ) (U : Cut (T.obj w ⊗ X)) : Prop :=
  size U ≤ Hcut (f.f 1) w + ε ∧
    ∃ ts, Targets ts f ∧ loss ts ≤ ε ∧ Solution T w ts U

private lemma produce (T : Tape A) [T.Good] (w : ℝ) (us : List (Test X)) {δ} (hd : 0 < δ) :
    ∃ b : ℝ≥0, ∀ ts, Targets ts f → weight ts = b → error ts ≤ δ →
      ∃ U Y, f.Near (3*δ) U ∧ Solution T w ts U ∧ Solution T w us Y ∧
        size (U ⊓ Y) ≤ f.value w us + error us + 3*δ := by
  obtain ⟨b,h,g⟩ := ((f.enforce T w [] hd).and (f.enforce T w us hd)).exists
  refine ⟨b, fun ts ht wt err => ?_⟩
  obtain ⟨V,s,k⟩ := h ts ht wt
  rw [List.append_nil] at s
  rw [value_nil, show error ([] : List (Test X)) = 0 by simp [error]] at k
  obtain ⟨I,t₀,l⟩ := g ts ht wt
  obtain ⟨W,Y,t,y,rfl⟩ := solution_append.mp t₀
  obtain ⟨U,r,v,z⟩ := simultaneous s t (rational_top _).visible y.visible hd
  rw [inf_top_eq, inf_top_eq] at v
  exact ⟨U,Y,⟨by linarith, ts, ht, by linarith [error_lower ts], r⟩,r,y,by linarith⟩

private lemma joint (T : Tape A) [T.Good] (w : ℝ) (us : List (Test X)) {δ} (hd : 0 < δ) :
    ∃ U Y, f.Near δ U ∧ Solution T w us Y ∧ size (U ⊓ Y) ≤ f.value w us + error us + δ := by
  have p : 0 < δ / 3 := by positivity
  obtain ⟨b,h⟩ := f.produce T w us p
  rw [show 3 * (δ / 3) = δ by ring] at h
  obtain ⟨ts,t,k,e,-⟩ := repeat_one f b p
  obtain ⟨U,Y,n,-,s,l⟩ := h ts t k e
  exact ⟨U,Y,n,s,l⟩

private lemma append_value {ts} (t : Targets ts f) (us) (w) :
    f.value w us = f.value w (ts ++ us) := by
  have h x (hx : f.cap.Allows x) :
      (offer 1 (bill (ts ++ us) 1)).score w x = (offer 1 (bill us 1)).score w x := by
    have : dirDist x (f.f 1) = 0 := dirDist_eq_zero.mpr hx.right
    simp [offer_score, t.toll_eq, this]
  apply le_antisymm
  · exact Game.value_le _ fun x hx => by rw [← h x hx]; exact Game.score_le _ hx w
  · exact Game.value_le _ fun x hx => by rw [h x hx]; exact Game.score_le _ hx w

variable {f} {ε δ : ℝ}

private lemma Near.lower (h : f.Near ε U) {us} (s : Solution T w us Y) :
    f.value w us ≤ size (U ⊓ Y) + ε + loss us := by
  obtain ⟨ts,t,e,r⟩ := h.2
  rw [append_value f t]
  refine le_trans ?_ ((r.append s).lower 1 |>.trans ?_)
  · exact Game.value_le _ fun _ hx => Game.score_le _ (Arena.allows_top hx.rat) _
  rw [loss_append]
  linarith

lemma Near.close (h : f.Near ε U) (g : f.Near δ Y) : dist U Y ≤ 3 * (ε + δ) := by
  obtain ⟨ts,t,e,r⟩ := g.2
  have k := h.lower r
  have l := f.append_value t [] w
  rw [value_nil, List.append_nil] at l
  rw [dist_eq_dirDist_add, dirDist, dirDist, inf_comm Y]
  linarith [h.1,g.1]

variable (f T w)

private lemma limit :
    ∃ G : Cut (T.obj w ⊗ X), ∀ ε U, f.Near ε U → dist G U ≤ 3 * ε := by
  let d (n : ℕ) := 1 / (n + 1 : ℝ)
  have lim : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose s _ h using fun n => f.joint T w [] (show 0 < d n by unfold d; positivity)
  obtain ⟨G,hG⟩ := cauchySeq_tendsto_of_complete (u := s) (by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨n,hn⟩ := eventually_atTop.mp ((tendsto_order.1 lim).2 (ε/6) (by positivity))
    exact ⟨n, fun i hi j hj => ((h i).1.close (h j).1).trans_lt (by linarith [hn i hi, hn j hj])⟩)
  refine ⟨G, fun ε U k => ?_⟩
  simpa using le_of_tendsto_of_tendsto' (hG.dist tendsto_const_nhds)
    ((lim.add_const ε).const_mul 3) (fun n => (h n).1.close k)

@[no_expose] def sectionCut := (limit f T w).choose

variable {f T w} in
lemma Near.distance (h : f.Near ε U) : dist (f.sectionCut T w) U ≤ 3 * ε :=
  (limit f T w).choose_spec _ _ h

variable {T w} in
lemma lower {ts} (s : Solution T w ts Y) :
    f.value w ts ≤ size (f.sectionCut T w ⊓ Y) + loss ts := by
  refine le_of_forall_pos_le_add fun δ hd => ?_
  obtain ⟨U,_,h,-⟩ := f.joint T w [] (show 0 < δ / 4 by positivity)
  have l := h.distance
  rw [dist_comm] at l
  have := (size_sub_le_dist ..).trans ((dist_inf_right_le _ _ Y).trans l)
  linarith [h.lower s]

lemma upper (ts) (he : 0 < ε) :
    ∃ Y, Solution T w ts Y ∧ size (f.sectionCut T w ⊓ Y) ≤ f.value w ts + error ts + ε := by
  obtain ⟨U,Y,h,s,l⟩ := f.joint T w ts (show 0 < ε / 4 by positivity)
  have := (size_sub_le_dist ..).trans ((dist_inf_right_le _ _ Y).trans h.distance)
  exact ⟨Y,s,by linarith⟩

lemma rank : size (f.sectionCut T w) = Hcut (f.f 1) w := by
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε he => ?_
    obtain ⟨Y,s,k⟩ := f.upper T w [] he
    cases s
    simpa [error] using k
  · simpa using f.lower (Solution.nil (T := T) (w := w))

end Target

omit [Shifts A] in
lemma Cheap.clear {U : Cut X} (h : Cheap (fun _ => U)) : Clear U := by
  obtain ⟨v,g,l⟩ := h.approx
  have : Tendsto v atTop (𝓝 U) := tendsto_iff_dist_tendsto_zero.mpr (by simpa [dist_comm U] using l)
  obtain ⟨r,d⟩ := le_cutDeg_of_tendsto this g.cheap (.of_forall fun n => ⟨g.rat n,le_rfl⟩)
  exact ⟨r,(cutDeg_nonpos _).antisymm d⟩

namespace Target

variable [H.Good A] (f : Target X) (T : Tape A) [T.Good] (w : ℝ)

lemma clear : Clear (f.sectionCut T w) := by
  suffices h : Act (fun _ => f.sectionCut T w) from Cheap.clear (h.cheap 1)
  refine Act.close fun ε he => ?_
  obtain ⟨U,_,⟨k,ts,t,e,s⟩,-⟩ := f.joint T w [] (show 0 < ε / 3 by positivity)
  obtain ⟨g,a,o,r⟩ := s.orbit
  refine ⟨g,a, fun z => ?_⟩
  have h : f.Near (ε/3) (g z) := ⟨by rw [a.rank z,o]; exact k, ts,t,e,r z⟩
  linarith [h.distance]

lemma singleton (t : Test X) (z) :
    f.value w [t] - t.loss ≤ size (f.sectionCut T w ⊓ t.rect T w z) ∧
    size (f.sectionCut T w ⊓ t.rect T w z) ≤ f.value w [t] + error [t] := by
  constructor
  · rw [sub_le_iff_le_add]
    simpa using f.lower (.cons t z (.nil (T := T) (w := w)))
  · refine le_of_forall_pos_le_add fun ε he => ?_
    obtain ⟨Y,s,k⟩ := f.upper T w [t] he
    cases s with
    | cons _ y r =>
      cases r
      rw [inf_top_eq] at k
      have e := ((Act.clear (f.clear T w)).inf (t.rect_act T w)).rank
      rwa [e z, ← e y]

private lemma prior_value {m : Profile} (hm : m.Basic) :
    f.value w [prior hm] = Hcut (f.f 1) (w - m.mu) := by
  have h (x : Cut X) : (offer 1 (bill [prior hm] 1)).score w x =
      (offer 1 []).score (w-m.mu) x := by
    rw [offer_score, offer_score, toll_bill]
    simp [prior, Test.b]
    ring
  rw [← plain_cap]
  apply le_antisymm
  · exact Game.value_le _ fun x hx => by rw [h]; exact Game.score_le _ hx _
  · exact Game.value_le _ fun x hx => by rw [← h]; exact Game.score_le _ hx _

lemma prior_size {m : Profile} (hm : m.Basic) :
    size (f.sectionCut T w ⊓ cylL (T.kernel w m) X) = Hcut (f.f 1) (w - m.mu) := by
  have l := f.singleton T w (prior hm) 1
  rw [prior_value] at l
  simp [Test.loss, prior, error, Test.radius, Test.rect] at l
  exact l.2.antisymm l.1

lemma leak {p : Profile} (hp : p.Basic) {e : ℝ} (he : 0 ≤ e)
    (h : Margin f.f p e) (z) :
    dirDist (f.sectionCut T w) (box (T.kernel w (p.right z)) (f.f z)) ≤ p.mu * e := by
  let t : Test X := ⟨f,p,hp,e,he,h⟩
  have l := (f.singleton T w t z).1
  have k := f.append_value (show Targets [t] f by simp [Targets,t]) [] w
  rw [value_nil, List.append_nil] at k
  rw [← k, ← f.rank T] at l
  change dirDist _ (t.rect T w z) ≤ t.loss
  linarith [size_inf_add_dirDist (f.sectionCut T w) (t.rect T w z)]

variable {F : Level}

lemma thin (lev : Function.FactorsThrough f.f F.resTime) {ε} (he : 0 < ε) :
    ∃ δ > 0, ∀ w z {p : Profile}, p.Basic → p.Within F z δ →
    dirDist (f.sectionCut T w) (box (T.kernel w p) (f.f z)) ≤ p.mu * ε := by
  obtain ⟨d,hd,h⟩ := f.act.thin_level lev he
  refine ⟨d,hd, fun w z p hp wi => ?_⟩
  simpa [Profile.right_right] using f.leak T w (hp.right z⁻¹) he.le (h _ (by simpa using wi.right z⁻¹)) z

variable {T w} {Y U : Cut (T.obj w ⊗ X)}

omit [H.Good A] [T.Good] in
private lemma sum {ts : List (Test X)} (s : Solution T w ts U) {e : ℝ}
    (h : ∀ t ∈ ts, ∀ z, dirDist Y (t.rect T w z) ≤ t.b * e) :
    dirDist Y U ≤ weight ts * e := by
  induction s with
  | nil => simp [weight]
  | @cons t z ts U _ ih =>
    specialize ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    rw [dirDist_inf, show weight (t::ts) = t.b + weight ts by simp [weight], add_mul]
    exact add_le_add (h t (by simp) z) ((dirDist_mono inf_le_left le_rfl).trans ih)

lemma passes (lev : Function.FactorsThrough f.f F.resTime) :
    T.Passes F f.f Y ↔ Y ≤ f.sectionCut T w := by
  refine ⟨fun h => dirDist_eq_zero.mp (le_antisymm ?_ (dirDist_nonneg ..)), ?_⟩
  · refine le_of_forall_pos_le_add fun ε he => ?_
    have hd : 0 < ε / 12 := by positivity
    obtain ⟨b,k⟩ := f.produce T w [] hd
    obtain ⟨e,he',eb⟩ := shrink (b:ℝ) hd
    obtain ⟨d,hd',p⟩ := h e he'
    obtain ⟨ts,t,wt,l,m⟩ := repeat_level f lev b hd hd'
    obtain ⟨U,_,n,s,-⟩ := k ts t wt l
    have g : dirDist Y U ≤ weight ts * e := by
      refine sum s fun u hu z => ?_
      obtain ⟨-,a,i⟩ := m u hu
      rw [Test.rect,t u hu]
      simpa [Test.b, box, cylL, cylR] using p z (u.basic.right z) (a.right z) (by simpa using i.right z)
    rw [wt,mul_comm] at g
    refine (dirDist_triangle Y U _).trans ?_
    have l := n.distance
    rw [dist_comm] at l
    linarith only [he,g.trans eb,(dirDist_le_dist ..).trans l]
  · intro h ε he
    obtain ⟨δ,d,k⟩ := f.thin T lev he
    exact ⟨δ,d, fun z _ p _ i => (dirDist_mono h le_rfl).trans (k w z p i)⟩

end Target
end BSD.P2.Tape.K10.Far

end OAI.NumberTheory.BirchSwinnertonDyer
