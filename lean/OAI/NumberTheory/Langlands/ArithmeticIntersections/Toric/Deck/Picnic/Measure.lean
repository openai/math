module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Separate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Volume and cost of first-page crops

Slice at age u. At fixed depth the triangle conditions hold for an
initial age interval, so we obtain the crop rank density by upper
and lower derivative bounds via neighboring tiles.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
open Axis First _root_.NumberField
open scoped Ac


namespace Picnic

open ArithmeticGeometry.Langlands

variable {g : ℕ} {τ : PlaceTower} {F : GField} {W : Width g}
variable {M : Press g τ} (p : Picnic W F)

def span (u : ℝ) : Vec g := fun i =>
  if i.val ∈ p.s then min (p.a i) (p.d i - u/p.k) else p.a i

def vol (u : ℝ) := ∏ i ∈ p.s, p.A.frac i (p.d i - u/p.k)

variable {u v : ℝ}

lemma span_le : p.span u ≤ p.a := by
  intro i; unfold span; split
  · exact min_le_left ..
  · exact le_rfl

lemma span_at (i : p.s) : p.span u (p.index i) =
    min (p.a (p.index i)) (p.d i - u/p.k) := ite_eq_left i.prop

lemma area_span (u) : area (p.span u) = p.A.mult * p.vol u := by
  let f (i : Fin g) :=
    if i.val ∈ p.s then p.A.frac i (p.d i - u/p.k) else 1
  have eq : p.vol u = ∏ i, f i := by
    rw [vol, ← Finset.prod_attach p.s,Finset.attach_eq_univ]
    apply Fintype.prod_of_injective p.index
    · exact fun _ _ h => Subtype.ext (congrArg Fin.val h)
    · exact fun i n => ite_eq_right fun m => n ⟨⟨_,m⟩, rfl⟩
    · exact fun i => (ite_eq_left i.prop).symm
  rw [eq, ← p.fin.area_eq,area,area,mul_comm, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [max_eq_left (p.A.vpos i).le]
  unfold f span
  split
  · rw [max_comm]
    exact (frac_eq ..).symm
  · rw [one_mul,max_eq_left (p.A.vpos i).le]

lemma continuous_vol : Continuous p.vol := by
  unfold vol Shape.frac
  fun_prop

variable [Issued M] {c : F.G}

private lemma surface (uc : u ≤ p.cap) :
    ∃ f, Drop p.a u f ∧
      (∀ y (i : p.s), f y ≤ p.k * (p.d i - y (p.index i))) ∧
      p.patch M c u = low M W p.a c p.I p.mark f := by
  classical
  rw [patch, ← Finset.inf_univ_eq_iInf]
  suffices ∀ s : Finset p.s, ∃ f, Drop p.a u f ∧
      (∀ y, ∀ i ∈ s, f y ≤ p.k * (p.d i - y (p.index i))) ∧
      rect M W p.a c p.I u ⊓ s.inf (p.roof M c) =
        low M W p.a c p.I p.mark f from by simpa using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty =>
    exact ⟨coneFn 0 u,drop_cone le_rfl,by simp, by
      rw [Finset.inf_empty,inf_top_eq]
      exact (pit_rect p.over p.A.vpos (p.fit.mono uc)).symm⟩
  | insert i s _ ih =>
    obtain ⟨f,d,l,e⟩ := ih
    let b := coneFn (p.pitch i) (p.k * p.d i)
    have db : Drop p.a p.cap b := (drop_cone (p.pitch_nn i)).mono (p.cap_i i)
    refine ⟨b ⊓ f, ⟨(db.inf (d.mono uc)).anti, fun dy => inf_le_of_right_le (d.cap dy)⟩,
      fun y j m => ?_, ?_⟩
    · rcases Finset.mem_insert.mp m with rfl|m
      · simp [b,coneFn,pitch,single_dotProduct,mul_sub]
      · exact inf_le_of_right_le (l _ _ m)
    · rw [Finset.inf_insert, inf_left_comm,e, low_inf p.A.vpos p.over p.fit db (d.mono uc)]
      rfl

private lemma coarse (vc : v ≤ p.cap) :
    p.patch M c v ≤ tile M W p.a c p.I p.mark v (p.span u) ⊔ rect M W p.a c p.I u := by
  obtain ⟨f,d,l,eq⟩ := p.surface (M:=M) (c:=c) vc
  rw [eq]
  apply low_le.mpr
  intro y dy t _ lt
  rcases le_or_gt t u with tu|ut
  · exact le_sup_of_le_right (tile_le_rect.trans (rect_mono le_rfl tu))
  apply le_sup_of_le_left
  refine (tile_base le_rfl (lt.le.trans (d.cap dy))).trans
    (tile_mono p.over (p.fit.mono vc) ?_ p.span_le)
  intro i
  rw [span]
  split
  next m =>
    have h : u ≤ p.k * (p.d i - y i) := ut.le.trans (lt.le.trans (l _ ⟨i,m⟩))
    exact le_min (dy.le i) (le_sub_comm.mpr ((div_le_iff₀ p.pos).mpr (by rwa [mul_comm])))
  · exact dy.le i

private lemma fine (vc : v ≤ p.cap) :
    tile M W p.a c p.I p.mark v (p.span v) ≤ p.patch M c v := by
  by_cases hv : Pos (p.span v)
  swap
  · rw [tile_empty hv]; exact bot_le
  refine le_inf tile_le_rect (le_iInf fun i => ?_)
  rw [roof,pit]
  refine tile_closed p.over (p.fit.mono vc) ⟨hv,p.span_le⟩ ?_
  rw [pitch,single_dotProduct,p.span_at, ← mul_sub, mul_comm]
  apply (div_le_iff₀ p.pos).mp
  exact le_sub_comm.mpr (min_le_right ..)

private def rate (z) := (p.A.mult * p.I.len) * p.vol z

private lemma tile_gap (u0 : 0 ≤ u) (uv : u ≤ v) (vc : v ≤ p.cap) (z) :
    gap (tile M W p.a c p.I p.mark v (p.span z)) (rect M W p.a c p.I u) =
      p.rate z * (v-u) := by
  classical
  have vf := p.fit.mono vc
  have uf := vf.mono uv
  have inter : tile M W p.a c p.I p.mark v (p.span z) ⊓ rect M W p.a c p.I u =
      tile M W p.a c p.I p.mark u (p.span z) := by
    rw [← low_box p.over vf p.span_le, ← low_box p.over uf p.span_le,
      ← pit_rect p.over p.A.vpos uf, pit,
      show (fun y => u - (0 : Vec g) ⬝ᵥ y) = coneFn 0 u from rfl,
      ← low_inf p.A.vpos p.over vf drop_box ((drop_cone le_rfl).mono uv)]
    congr 1
    funext y
    rw [Pi.inf_apply,boxFn,boxFn,coneFn,zero_dotProduct,sub_zero]
    split
    · exact inf_eq_right.mpr uv
    · simp [u0,u0.trans uv]
  rw [gap, inter,tile_rank p.over p.span_le vf,tile_rank p.over p.span_le uf]
  rw [max_eq_left u0,max_eq_left (u0.trans uv),p.area_span,rate]
  ring

private lemma diff (u0 : 0 ≤ u) (uv : u ≤ v) (vc : v ≤ p.cap) :
    rk (p.patch M c v) - rk (p.patch M c u) ∈
      Set.Icc (p.rate v * (v-u)) (p.rate u * (v-u)) := by
  have inter : p.patch M c v ⊓ rect M W p.a c p.I u = p.patch M c u := by
    rw [inf_comm,patch, ← inf_assoc, inf_eq_left.mpr (rect_mono le_rfl uv)]
    rfl
  rw [← inter,← gap,← p.tile_gap (M:=M) (c:=c) u0 uv vc v,
    ← p.tile_gap (M:=M) (c:=c) u0 uv vc u]
  refine ⟨gap_mono_left (p.fine vc) _, (gap_mono_left (p.coarse (u:=u) vc) _).trans ?_⟩
  rw [gap_eq,sup_assoc,sup_idem, ← gap_eq]

abbrev density := Tri.density p.A p.J.age p.s p.k p.d

open Filter _root_.Topology

lemma rank :
    rk (p.patch M c p.J.age) = p.A.mult * p.J.mass * p.density := by
  let f x := rk (p.patch M c x)
  let s := Set.Icc 0 p.J.age
  have cr : Continuous p.rate := continuous_const.mul p.continuous_vol
  have sl {x y} (hx : x ∈ s) (hy : y ∈ s) (lt : x < y) :
      _root_.slope f x y ∈ Set.Icc (p.rate y) (p.rate x) := by
    obtain ⟨lo,hi⟩ := p.diff (M:=M) (c:=c) hx.1 lt.le (hy.2.trans p.cap_age)
    rw [slope_def_field]
    exact ⟨(le_div_iff₀ (sub_pos.mpr lt)).mpr lo,(div_le_iff₀ (sub_pos.mpr lt)).mpr hi⟩
  have deriv x (hx : x ∈ s) : HasDerivWithinAt f (p.rate x) s x := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    let F := 𝓝[s \ {x}] x
    have lim : Tendsto p.rate F (𝓝 (p.rate x)) := cr.continuousWithinAt
    have bd : ∀ᶠ y in F,
        _root_.slope f x y ∈ Set.Icc (min (p.rate x) (p.rate y)) (max (p.rate x) (p.rate y)) := by
      filter_upwards [self_mem_nhdsWithin] with y my
      rcases lt_or_gt_of_ne (show y ≠ x from my.2) with l|l
      · rw [slope_comm]
        exact Set.Icc_subset_Icc (min_le_left ..) (le_max_right ..) (sl my.1 hx l)
      · exact Set.Icc_subset_Icc (min_le_right ..) (le_max_left ..) (sl hx my.1 l)
    have const : Tendsto (fun _ => p.rate x) F (𝓝 (p.rate x)) := tendsto_const_nhds
    have lo := const.min lim
    have hi := const.max lim
    rw [min_self] at lo
    rw [max_self] at hi
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi (bd.mono fun _ => And.left)
      (bd.mono fun _ => And.right)
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le p.J.pos.le
    (fun x h => (deriv x h).continuousWithinAt) (fun x h =>
      (deriv x (Set.Ioo_subset_Icc_self h)).hasDerivAt (Icc_mem_nhds h.1 h.2))
    (cr.intervalIntegrable ..)
  have f0 : f 0 = 0 := by simp [f,patch,rect_bot le_rfl,rk_bot]
  unfold rate at ftc
  rw [intervalIntegral.integral_const_mul, f0,sub_zero] at ftc
  change f _ = _ * ((∫ u in (0:ℝ)..p.J.age, p.vol u) / p.J.age)
  rw [← ftc,Box.mass]
  have := p.J.pos
  unfold I
  field_simp

private abbrev topTile (M : Press g τ) (c : F.G) :=
  tile M W p.a c p.I p.mark p.J.age (p.span 0)

private lemma top_rank :
    rk (p.topTile M c) = p.A.mult * p.J.mass * p.vol 0 := by
  rw [topTile,tile_rank p.over p.span_le (p.fit.mono p.cap_age),
    p.area_span,max_eq_left p.J.pos.le,Box.mass]
  unfold I
  ring

private abbrev clip := Tri.clip p.A p.d

private def padding :=
  ∑ i ∈ p.s, (((p.A i : ℝ) - p.clip i) * (p.point i).height +
    p.clip i * (3 + Real.log (p.A i / p.clip i)))

private lemma toll_le (pos : Pos (p.span 0)) :
    total toll p.mark p.a (p.span 0) ≤ p.padding := by
  rw [total, p.sum_active, padding, ← Finset.sum_attach p.s, Finset.attach_eq_univ]
  · apply Finset.sum_le_sum
    intro i _
    let j := p.index i
    have eq : p.span 0 j = p.clip i := by simp [j,p.span_at]; rfl
    rw [p.mark_at,toll,Apple.height_site,← eq]
    have le : 0 ≤ (p.a j - p.span 0 j) * (p.point i).height :=
      mul_nonneg (sub_nonneg.mpr (p.span_le j)) (p.point i).height_nonneg
    apply le_trans (b:= (p.a j - p.span 0 j) * (p.point i).height +
      entropy (p.a j) (p.span 0 j))
    · rw [omitOrigin]
      split
      · exact add_nonneg le (entropy_nonneg (pos j).le (p.span_le j))
      · exact le_rfl
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add (by norm_num) le_rfl) (pos j).le)
  · intro i n; simp [mark,n]

private lemma moment_mul :
    p.J.mass * ν p.I = p.J.moment := by
  rw [Box.mass, mul_assoc,mul_comm _ (ν _), ν_mul]
  rfl

private lemma vol_zero :
    p.vol 0 = ∏ i ∈ p.s, p.A.frac i (p.d i) := by simp [vol]

variable [BoxBranchAPI]

private lemma upper :
    fee M (p.topTile M c) ≤ Jets.rectQuote F p.A p.J W.w p.s p.point p.clip := by
  have eq : p.vol 0 = ∏ i ∈ p.s, p.A.frac i (p.clip i) := by
    rw [p.vol_zero]
    apply Finset.prod_congr rfl
    intro i _
    apply mul_right_cancel₀ (p.A.cast_pos i).ne'
    rw [frac_eq,frac_eq,clip,Tri.clip, ← min_assoc,min_self]
  rw [Jets.rectQuote,← eq]
  let B := p.J.age * Price.rate F p.I.len
  change _ ≤ _ * (W.w + B + p.padding)
  rw [← p.moment_mul]
  have id : p.A.mult * (p.J.mass * ν p.I) * p.vol 0 =
      rk (p.topTile M c) * ν p.I := by rw [p.top_rank]; ring
  rw [id,mul_assoc]
  by_cases h : Pos (p.span 0)
  · exact (tile_quote p.over ⟨h,p.span_le⟩ (p.fit.mono p.cap_age) p.J.pos.le).2.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((add_le_add (add_le_add le_rfl (p.toll_le h)) le_rfl).trans
          (add_right_comm _ _ B).le) (ν_pos p.I).le) (rk_nonneg _))
  · rw [topTile,tile_empty h,rk_bot,zero_mul,fee_bot]
omit [BoxBranchAPI] in
lemma patch_basin :
    p.patch M c p.J.age ∈ basin M W p.a c p.I p.mark p.cap := by
  obtain ⟨f,d,_,eq⟩ := p.surface (M:=M) (c:=c) p.cap_age
  exact ⟨_,d.mono p.cap_age,eq.symm⟩

abbrev bid := Tri.bid F p.A p.J W.w p.s p.point p.k p.d

lemma price : fee M (p.patch M c p.J.age) ≤ p.bid := by
  have le : p.patch M c p.J.age ≤ p.topTile M c := by
    simpa [rect_bot le_rfl] using p.coarse (M:=M) (c:=c) (u:=0) p.cap_age
  rw [bid,Tri.bid,← p.vol_zero,← p.moment_mul]
  change _ ≤ _ - _ * (p.vol 0 - p.density) * (W.w - p.overage - 2*p.J.mass)
  have id : p.A.mult * (p.J.mass * ν p.I) * (p.vol 0 - p.density) =
      (rk (p.topTile M c) - rk (p.patch M c p.J.age)) * ν p.I := by
    rw [p.top_rank,p.rank]; ring
  rw [id,mul_assoc,Box.mass, ← mul_assoc 2]
  apply le_sub_comm.mpr
  apply le_trans _ (sub_le_sub (p.upper (M:=M) (c:=c)) le_rfl)
  obtain ⟨f,d,_,eq⟩ := p.surface (M:=M) (c:=c) p.cap_age
  have bound := low_lower (M:=M) (c:=c) p.A.vpos p.over p.J.pos.le
    (p.room.mono p.cap_age) d (d.sup (drop_box (b:=p.span 0))) (fun _ _ => le_sup_left)
  rw [low_sup, low_box p.over (p.fit.mono p.cap_age) p.span_le, ← eq,
    sup_eq_right.mpr le] at bound
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sub_le_sub (sub_le_sub le_rfl p.overhead_le) le_rfl) (ν_pos p.I).le)
    (sub_nonneg.mpr (rk_mono le))).trans bound

end Picnic
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
