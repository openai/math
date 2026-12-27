module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Polish
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Game.Peak
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Lens.Projection
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeGap


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology _root_.CategoryTheory CategoryTheory MonoidalCategory
open scoped NNReal

namespace BSD.P2.Tape.K10.Far
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat BSD.H.Bundles

variable {A : Arith} {X : A.C} [Shifts A] [H.Good A]

open Lens

variable {T : Tape A} [T.Good] {w : ℝ} {z : TimeAxis}
  {q : Lens T w z} [Neutral X]

namespace Test

/-! ## Comparing a lifted penalty before and after a replacement -/

variable (t : Test X) {d : Depth A} {x y : Cut (q.glass ⊗ X)}

private def delta (q : Lens T w z) (d : Depth A) (x : Cut (q.glass ⊗ X)) :=
  t.b * dirDist x (cylR _ (t.target.f z)) -
    d.fee x (cylR _ (t.target.f z)) / z.R

omit [H.Good A] [T.Good] in
private lemma vis (q : Lens T w z) :
    Visible (cylR q.glass (t.target.f z)) :=
  (rational_top _).visible.tensor (t.target.act.visible _)

omit [T.Good] in
private lemma lower (cost : d.cost / z.R ≤ t.b) (hx : Rational x) :
    0 ≤ t.delta q d x := by
  rw [delta, sub_nonneg]
  refine (div_le_div_of_nonneg_right (d.fee_le hx.visible (t.vis _)) z.R_pos.le).trans ?_
  rw [mul_div_assoc, mul_comm]
  exact mul_le_mul_of_nonneg_right cost (dirDist_nonneg ..)

omit [T.Good] in
private lemma excess (cost : d.cost / z.R ≤ t.b) (hx : Rational x) (hy : Rational y) :
    let u := cylR q.glass (t.target.f z)
    d.excess x u / z.R ≤ d.excess y u / z.R + t.radius * dist x y := by
  intro u
  unfold radius
  split
  · rename_i h
    have : u = ⊥ := by simp [u,h,cylR]
    simp [this, Depth.excess, Depth.fee, d.sp_eq (rational_bot _), Depth.spec_bot,
      d.size_sp hx.visible, d.size_sp hy.visible]
  · rw [← sub_le_iff_le_add', ← sub_div]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right cost dist_nonneg)
    rw [div_mul_eq_mul_div, dist_eq_dirDist_add]
    refine div_le_div_of_nonneg_right ?_ z.R_pos.le
    unfold Depth.excess
    have h : d.fee y u ≤ d.fee y x + d.fee x u := dirDist_triangle ..
    linarith only [h,
      d.fee_le hy.visible hx.visible, mul_le_mul_of_nonneg_right (dirDist_triangle x y u) d.cost_nonneg]

private lemma upper {δ : ℝ} (cost : d.cost / z.R ∈ Set.Icc (t.b - δ) t.b)
    (hx : Rational x) (hy : Rational y) :
    t.delta q d x ≤
      q.m * (δ * mass X) + d.excess y (cylR _ (t.target.f z)) / z.R +
        t.radius * dist x y := by
  rw [add_assoc]
  refine le_trans ?_ (add_le_add le_rfl (t.excess cost.2 hx hy))
  let u := cylR q.glass (t.target.f z)
  have c : dirDist x u ≤ q.m * mass X := by
    simpa [mass_tensor, q.glass_mass] using (dirDist_le_size x u).trans (size_cut_le _)
  have b := mul_le_mul (show t.b - d.cost / z.R ≤ δ by linarith only [cost.1]) c
    (dirDist_nonneg ..) (by linarith only [cost.1,cost.2])
  change t.b * dirDist x u - d.fee x u / z.R ≤ _ + d.excess x u / _
  unfold Depth.excess
  linear_combination b

end Test

private def now (p : q.Pair X) (b : Tilt (Cut X)) : Game (q.glass ⊗ X) :=
  ⟨z, b.via (cylR q.glass), p.dest⟩

private structure StepOK (g f : Game (q.glass ⊗ X)) (p : q.Pair X)
    (ts : List (Test X)) (η : ℝ) (C : Cut (q.glass ⊗ X)) : Prop where
  bounded : Bounded p.dest.depth
  area : Game.Area ⊤ g f (q.m * η) (variance ts)
  lower s x : Rational x → g.score s x ≤ f.score s x
  point s : f.score s C ≤ g.score s C + q.m * η
  chosen : ∃ U, Solution T w ts U ∧ ∃ Y, Rational Y ∧ dist U Y ≤ q.m * η ∧
    -cutDeg Y / z.R ≤ q.m * η ∧
    p.source.due Y / z.R ≤ q.m * (loss ts + η)

private lemma StepOK.append {g f k : Game (q.glass ⊗ X)} {p r : q.Pair X}
    {ts us : List (Test X)} {C} {ε η : ℝ}
    (h : StepOK g f p ts ε C) (h' : StepOK f k r us η C)
    (c : p.dest.depth.Coprm r.dest.depth) :
    StepOK g k (p.plus r c) (us ++ ts) (ε+η) C where
  bounded := h.bounded.add h'.bounded
  area := by
    rw [mul_add, var_append, add_comm (variance us)]
    exact h.area.trans h'.area
  lower s x hx := (h.lower s x hx).trans (h'.lower s x hx)
  point s := by linarith only [h.point s,h'.point s]
  chosen := by
    obtain ⟨U,u,Y,hy,dy,cy,py⟩ := h.chosen
    obtain ⟨V,v,Z,hz,dz,cz,pz⟩ := h'.chosen
    rw [loss_append,add_comm ε,mul_add]
    refine ⟨_,v.append u,_,hz.inf hy,(dist_inf_le_add ..).trans (add_le_add dz dy),?_,?_⟩
    · have c : -cutDeg (Z ⊓ Y) ≤ -cutDeg Z + -cutDeg Y := by
        linarith only [hz.supermodular hy, cutDeg_nonpos (Z ⊔ Y)]
      exact (div_le_div_of_nonneg_right c z.R_pos.le).trans
        (by rw [add_div]; exact add_le_add cz cy)
    · simp only [Lens.Pair.plus,Fees.plus]
      rw [add_div,add_add_add_comm,mul_add,add_comm (q.m * _)]
      have m := hz.inf hy
      exact add_le_add
        ((div_le_div_of_nonneg_right (p.source.mono m hy inf_le_right) z.R_pos.le).trans py)
        ((div_le_div_of_nonneg_right (r.source.mono m hz inf_le_left) z.R_pos.le).trans pz)

namespace Test

variable (t : Test X) (p : q.Pair X) (b : Tilt (Cut X))

private lemma change_eq (d : Depth A) (h : p.dest.depth.Coprm d)
    (s : ℝ) (x : Cut (q.glass ⊗ X)) :
    (now (p.plus (q.single d (t.target.act.visible z)) h) b).score s x -
      (now p (b ++ [t.charge z])).score s x = t.delta q d x := by
  simp [Game.score, now, Lens.Pair.plus, Fees.plus, Lens.single, Fees.single, charge,
    delta, Depth.fee]
  ring!

variable {δ : ℝ}

private lemma fixed (slot : Slots q t.target.f t.p t.e δ) {y} (hy : Rational y) :
    Tendsto (fun n => (slot.d n).excess y (cylR q.glass (t.target.f z))) atTop (𝓝 0) := by
  let u := cylR q.glass (t.target.f z)
  refine (slot.fixed (hy.visible.pull (q.arrow X)) ((t.vis q).pull (q.arrow X))).congr fun n => ?_
  rw [Depth.excess, Depth.excess, Depth.fee_pull _ _ hy.visible (t.vis q)]
  suffices dirDist (q.pull y) (q.pull u) = dirDist y u by rw [← this]
  refine le_antisymm (dirDist_pullCut_le ..) ?_
  simpa [pushCut_pullCut, pushCut_top_of_epi] using
    dirDist_pushCut_le (q.arrow X) (q.pull y) (q.pull u)

private lemma approx (slot : Slots q t.target.f t.p t.e δ) {ε} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ Y, Rational Y ∧ dist (t.rect T w (low n)) Y ≤ ε ∧
      -cutDeg Y / z.R ≤ ε ∧
      (slot.d n).fee Y (box q.k (t.target.f z)) / z.R ≤ q.m * t.loss + ε := by
  obtain ⟨y,hy,d⟩ := ((t.rect_act T w).cheap 1).approx
  simp only [lo, one_mul] at d
  have s := d.mul_const (z.R * t.b)
  rw [zero_mul] at s
  have a := mul_pos he z.R_pos
  filter_upwards [d.eventually (ge_mem_nhds he), s.eventually (ge_mem_nhds (half_pos a)),
    hy.cheap.eventually (le_mem_nhds (neg_lt_zero.mpr a)), slot.cost,
    slot.mark _ (half_pos a)] with n dy s c cost mark
  refine ⟨_,hy.rat n,dy,(div_le_iff₀ z.R_pos).mpr (neg_le.mp c), (div_le_iff₀ z.R_pos).mpr ?_⟩
  have cost' : (slot.d n).cost ≤ z.R * t.b := by
    rw [mul_comm]
    exact (div_le_iff₀ z.R_pos).mp cost.2
  have i : (slot.d n).fee (y n) (t.rect T w (low n)) ≤ ε * z.R / 2 := by
    refine (Depth.fee_le _ (hy.rat n).visible ((t.rect_act T w).visible _)).trans
      ((mul_le_mul ((dirDist_le_dist ..).trans_eq (dist_comm ..)) cost'
        (Depth.cost_nonneg _) dist_nonneg).trans s)
  refine le_trans (show _ ≤ _ + _ from dirDist_triangle ..)
    ((add_le_add i mark).trans_eq ?_)
  unfold loss b
  ring

private lemma replace (bp : Bounded p.dest.depth) {η δ : ℝ} (he : 0 < η)
    (slot : Slots q t.target.f t.p t.e δ) (de : δ * mass X ≤ η / 3)
    {C : Cut (q.glass ⊗ X)} (hc : Rational C) :
    ∃ r : q.Pair X, ∃ c : p.dest.depth.Coprm r.dest.depth,
      StepOK (now p (b ++ [t.charge z])) (now (p.plus r c) b) r [t] η C := by
  have tiny : 0 < q.m * (η/3) := mul_pos q.pos (by positivity)
  have raw := mul_pos tiny z.R_pos
  obtain ⟨τ,hτ,τe⟩ := shrink t.radius tiny
  obtain ⟨N,fin,rat,k⟩ := (now p (b ++ [t.charge z])).net ⊤ hτ
  obtain ⟨n,cop,cost,pt,net,Y,rY,dy,cheap,fee⟩ :=
    ((slot.disjoint bp).and (slot.cost.and
      (((t.fixed slot hc).eventually (ge_mem_nhds raw)).and
        (((eventually_all_finite fin).mpr fun y hy =>
          (t.fixed slot (rat y hy)).eventually (ge_mem_nhds raw)).and
          (t.approx slot (mul_pos q.pos he)))))).exists
  let d := slot.d n
  refine ⟨q.single d (t.target.act.visible z), cop, slot.bounded n, ?_, ?_, ?_, ?_⟩
  · rw [var_cons, var_nil, add_zero]
    refine k _ _ (q.m * (δ * mass X) + q.m * (η/3)) _ t.rad.1
      (by linarith only [τe, mul_le_mul_of_nonneg_left de q.pos.le]) fun s x hx y hy => ?_
    rw [change_eq]
    exact (t.upper cost hx (rat y hy)).trans
      (add_le_add (add_le_add le_rfl ((div_le_iff₀ z.R_pos).mpr (net y hy))) le_rfl)
  · intro s x hx
    linarith only [t.lower cost.2 hx, t.change_eq p b d cop s x]
  · intro s
    rw [← sub_le_iff_le_add', change_eq]
    refine (t.upper cost hc hc).trans ?_
    rw [dist_self, mul_zero]
    linarith only [tiny,mul_le_mul_of_nonneg_left de q.pos.le,(div_le_iff₀ z.R_pos).mpr pt]
  · refine ⟨_,.cons _ (low n) .nil,Y,rY,by simpa using dy,cheap,?_⟩
    rw [loss_cons,loss_nil,add_zero,mul_add]
    exact fee

variable (T w z) in
private lemma reserve (lsc : t.p.Lsc) (hd : 0 < δ) :
    ∀ᶠ q in deep T w z, Nonempty (Slots q t.target.f t.p t.e δ) := by
  obtain ⟨F,hF⟩ := t.p.level
  refine (slots T w z lsc hF t.target.act t.price ?_ hd).filter_mono (deeper _)
  intro G b hb le
  obtain ⟨F,h,safe⟩ := t.margin
  let x := z * G.θ⁻¹
  obtain ⟨_,_,lt,r⟩ := safe.height
  have pos : 0 < t.p x := pos_of_mul_pos_left (hb.trans_le le) z.R_pos.le
  have test := safe.test G z 1 x pos (by simp [x]; constructor <;> simp [safe.pos.le]) b hb
    (le.trans (mul_le_mul_of_nonneg_right ((r x).trans
      (by linarith only [lt,safe.pos])) z.R_pos.le))
  refine (dirDist_le_dist ..).trans ?_
  rw [dist_comm]
  simpa only [lo_def, one_mul] using test

end Test

variable (T w z)

private lemma all_steps (ts : List (Test X)) (lsc : ∀ t ∈ ts, t.p.Lsc) {η} (he : 0 < η) :
    ∀ᶠ q in deep T w z, ∀ C, Rational C → ∀ b, ∃ p : q.Pair X,
      StepOK (now 0 (b ++ bill ts z)) (now p b) p ts η C := by
  induction ts generalizing η with
  | nil =>
    filter_upwards with q C _ b
    simp only [bill_nil,Tilt,List.append_nil]
    have m := (mul_pos q.pos he).le
    refine ⟨0, Bounded.zero, Game.area_refl _ _ m, by simp, by simpa using m,
      _, .nil, _, rational_top _, by simpa using m, by simpa [deg_eq_zero] using m, ?_⟩
    change 0 / _ ≤ _
    simpa using m
  | cons t ts ih =>
    simp only [List.forall_mem_cons] at lsc
    have h := half_pos he
    obtain ⟨δ,hd,de⟩ := shrink (mass X) (div_pos h (by norm_num : (0:ℝ) < 3))
    filter_upwards [ih lsc.2 h,t.reserve T w z lsc.1 hd] with q g ⟨slot⟩ C hc b
    obtain ⟨p,hp⟩ := g C hc (b ++ [t.charge z])
    obtain ⟨r,c,k⟩ := t.replace p b hp.bounded h slot de hc
    exact ⟨_, by simpa using hp.append k c⟩

variable (ts : List (Test X))

def error := loss ts + mass X * √(variance ts)

theorem upper (lsc : ∀ t ∈ ts, t.p.Lsc) {x : Cut X} (hx : Rational x)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ q in deep T w z,
      let g := offer z (bill ts z)
      ∃ (f : Game (q.glass ⊗ X)), ∃ U Y, Solution T w ts U ∧ Rational Y ∧
        dist U Y ≤ q.m * ε ∧
        q.m * (size U - loss ts - ε) ≤ f.score 0 (q.proj Y) ∧
        (∀ s, |f.value ⊤ s - q.m * g.value ⊤ (w+s)| ≤
          q.m * (mass X * √(variance ts) + ε)) ∧
        |f.score 0 (cylR _ x) - q.m * g.score w x| ≤ q.m * ε := by
  let η := ε / 4
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [Lens.sharp T w z X hη, all_steps T w z ts lsc hη]
    with q hs steps g
  let C := cylR q.glass x
  have rc : Rational C := (rational_top _).tensor hx
  obtain ⟨p,hp⟩ := steps C rc []
  let f := now p []
  let b := bill ts z
  let g₀ := offer z (b.via (cylR q.glass))
  change StepOK g₀ f p ts η C at hp
  obtain ⟨U,r,Y,hy,d,cost,fee⟩ := hp.chosen
  have m := mul_pos q.pos hη
  have eq : ε = η*4 := by unfold η; ring
  rw [eq]
  refine ⟨f,U,Y,r,hy,d.trans (by linarith only [m]), ?_, fun s => ?_, ?_⟩
  · have a : size U - size Y ≤ η :=
      (size_sub_le_dist ..).trans (d.trans (mul_le_of_le_one_left hη.le hs.small))
    simp [Game.score,f,now]
    refine le_trans ?_ (hs.chi p hy)
    linear_combination cost + fee + mul_le_mul_of_nonneg_left a q.pos.le
  · have peak := hp.area.peak (var_nn ts) s
    have low : g₀.value ⊤ s ≤ f.value ⊤ s :=
      g₀.value_le fun y ok => (hp.lower s y ok.rat).trans (f.score_le ok s)
    have v := (value_lift_bound z b q.glass w s).trans hs.err
    rw [mass_tensor,q.glass_mass] at peak
    rw [q.glass_mass, abs_le] at v
    have nn := mul_nonneg q.pos.le
      (mul_nonneg (mass_nonneg X) (Real.sqrt_nonneg (variance ts)))
    rw [abs_le]
    constructor <;> linarith only [peak,low,v,nn,m]
  · have u := (score_lift z b q.glass hx w 0).trans hs.err
    rw [add_zero,q.glass_mass,abs_le] at u
    rw [abs_le]
    constructor <;> linarith only [u,m,hp.lower 0 C rc,hp.point 0]

omit [H.Good A] in
lemma error_nn : 0 ≤ error ts :=
  add_nonneg (loss_nn _) (mul_nonneg (mass_nonneg _) (Real.sqrt_nonneg _))

lemma rank_upper {ε : ℝ} (he : 0 < ε) :
    ∃ U, Solution T w ts U ∧
      size U ≤ (offer z (bill ts z)).value ⊤ w + error ts + ε := by
  rcases le_or_gt w 0 with hw|hw
  · have h : ∃ U, Solution T w ts U := by
      induction ts with
      | nil => exact ⟨_,.nil⟩
      | cons t ts ih =>
        obtain ⟨_,u⟩ := ih
        exact ⟨_,.cons _ 1 u⟩
    obtain ⟨U,u⟩ := h
    refine ⟨_,u,(size_cut_le _).trans ?_⟩
    rw [mass_tensor,T.mass_obj,posPart_eq_zero.mpr hw,zero_mul]
    refine add_nonneg (add_nonneg ?_ (error_nn _)) he.le
    simpa [offer_score] using
      (offer z (bill ts z)).score_le (Arena.allows_top (rational_bot _)) w
  · have := deep_ne T z hw
    have hp : 0 < ε / 3 := by positivity
    obtain ⟨us,lsc,loss',var',bill',approx⟩ := polish_tests T w ts hp
    obtain ⟨q,f,U,Y,u,y,-,val,v,-⟩ := (upper T w z us lsc (rational_bot _) hp).exists
    obtain ⟨Z,s,d⟩ := approx _ u
    specialize v 0
    rw [bill',var',add_zero,abs_le] at v
    rw [loss'] at val
    have h := val.trans (f.score_le (Arena.allows_top (y.push _)) 0)
    refine ⟨_,s,le_of_mul_le_mul_left ?_ q.pos⟩
    unfold error
    linarith only [v.2,h,mul_le_mul_of_nonneg_left ((size_sub_le_dist ..).trans d) q.pos.le]

end BSD.P2.Tape.K10.Far

end OAI.NumberTheory.BirchSwinnertonDyer
