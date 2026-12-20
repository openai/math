module
public import OAI.NumberTheory.BSD.C02.Charge.Run
public import OAI.NumberTheory.BSD.C02.Tent.Ghost
public import OAI.NumberTheory.RankCircuits.W.Depth
import OAI.NumberTheory.BSD.C02.Chime.Tolls

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Tent.Ghost
open RankCircuits Spectrum Bell Timbre Real Set
open scoped Pointwise RealInnerProductSpace

variable {p : Nat.Primes} {S : Type} [CommRing S] [Algebra (Cp p) S]

abbrev Has (b : Bell p S) (x : Plane) (h : ℝ) (y : S) : Prop :=
  b.Absorbs (tap p y (loc x) h)

variable {b : Bell p S} {x : Plane} {d : ℝ}

theorem has_scalar {c : Cp p} (hc : Depth d c) :
    Has b x d (algebraMap (Cp p) S c) := by
  rw [Has, tap, taps_algebraMap]
  · simp [Bell.Absorbs]
  · exact Filter.Eventually.of_forall fun _ => hc

theorem has_closed : Closed (Has b x) where
  zero _ := by rw [Has, tap_zero, Bell.Absorbs, mul_one]
  one := by simpa using has_scalar (b:=b) (x:=x) depth_closed.one
  neg h := by rwa [Has, tap_neg]
  add h i := (h.mul i).mono (tap_add _ _ _ _)
  mul h i := (h.mul i).mono (tap_mul _ _ _ _ _)

private theorem live_scalar (c : Cp p) : b.Live x (algebraMap (Cp p) S c) :=
  ⟨-‖c‖, has_scalar (by rw [Depth, neg_neg]
                        exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))⟩

private theorem live_add {y z} (hy : b.Live x y) (hz : b.Live x z) :
    b.Live x (y + z) := by
  obtain ⟨_,hy⟩ := hy
  obtain ⟨_,hz⟩ := hz
  exact ⟨_, has_closed.add (hy.mono (tap_mono _ _ (min_le_left ..)))
    (hz.mono (tap_mono _ _ (min_le_right ..)))⟩

private theorem live_mul {y z} (hy : b.Live x y) (hz : b.Live x z) :
    b.Live x (y * z) := by
  obtain ⟨_,hy⟩ := hy
  obtain ⟨_,hz⟩ := hz
  exact ⟨_, has_closed.mul hy hz⟩

local notation "q" => p.val

/-- All coordinates available. -/
def Basket (b : Bell p S) (x : Plane) (d : ℝ) (y : ℕ → S) : Prop :=
  ∀ i, Has b x (q^i * d) (coord p y i)

variable {y z : ℕ → S}

theorem basket_zero : Basket b x d 0 := fun i => by
  rw [coord_zero]; exact has_closed.zero _

theorem basket_base : Basket b x 0 y ↔ ∀ i, Has b x 0 (coord p y i) := by
  simp [Basket]

theorem Basket.sub (hy : Basket b x d y) (hz : Basket b x d z) : Basket b x d (y-z) :=
  fun _ => (has_closed.cap p _).sub (fun i _ => hy i) (fun i _ => hz i) _ (Nat.lt_succ_self _)

theorem Basket.mul_right (hy : Basket b x d y) (b' : Bell p S) :
    Basket (b * b') x d y := fun i => (hy i).mul_right _

variable [Timbre]

abbrev hear (b : Bell p S) (x : Plane) (y : ℕ → S) := val b x ∘ y

@[simp] theorem hear_zero : hear b x 0 = 0 := funext fun _ => val_zero ..

private theorem heard_rel : Rel p (fun a z => b.Live x a ∧ val b x a = z) :=
  ⟨fun c => ⟨live_scalar c, val_scalar ..⟩,
    by rintro _ _ _ _ ⟨h,rfl⟩ ⟨i,rfl⟩; exact ⟨live_add h i,val_add h i⟩,
    by rintro _ _ _ _ ⟨h,rfl⟩ ⟨i,rfl⟩; exact ⟨live_mul h i,val_mul h i⟩⟩

theorem Basket.live (h : Basket b x d y) (i) : b.Live x (y i) := by
  let z := lift p (hear b x (coord p y))
  exact ((heard_rel.coord_iff (y:=z)).mp (fun j _ => by
    rw [show coord p z = _ from coord_lift ..]; exact ⟨⟨_,h j⟩,rfl⟩)
      i (Nat.lt_succ_self _)).1

theorem Basket.coord_hear (h : Basket b x d y) (i) :
    coord p (hear b x y) i = val b x (coord p y i) :=
  ((heard_rel.coord_iff (y:=hear b x y)).mpr (fun j _ => ⟨h.live j,rfl⟩)
    i (Nat.lt_succ_self _)).2.symm

theorem Basket.hear_sub (hy : Basket b x d y) (hz : Basket b x d z) :
    hear b x (y-z) = hear b x y - hear b x z :=
  funext fun i => (heard_rel.sub ⟨hy.live i,rfl⟩ ⟨hz.live i,rfl⟩).2

theorem Basket.bounded (h : Basket b x d y) (k) : Bounded p k d (hear b x y) :=
  fun i _ => by rw [h.coord_hear]; exact norm_val_le (h i)

/-! ### Transport -/

variable {x' : Plane}

private def Across (b : Bell p S) (x x' : Plane)
    (u : (model b x).A) (v : (model b x').A) : Prop :=
  ∃ t : Term scene S, t.All (b.Live x) ∧ t.All (b.Live x') ∧
    play b x t = u ∧ play b x' t = v

private theorem across_rel : Rel p (Across b x x') where
  scalar c := ⟨.leaf (algebraMap (Cp p) S c),live_scalar c,live_scalar c,
    val_scalar ..,val_scalar ..⟩
  add := by
    rintro _ _ _ _ ⟨s,h,h',rfl,rfl⟩ ⟨t,i,i',rfl,rfl⟩
    exact ⟨.add s t,⟨h,i⟩,⟨h',i'⟩,rfl,rfl⟩
  mul := by
    rintro _ _ _ _ ⟨s,h,h',rfl,rfl⟩ ⟨t,i,i',rfl,rfl⟩
    exact ⟨.mul s t,⟨h,i⟩,⟨h',i'⟩,rfl,rfl⟩

abbrev fragment (b : Bell p S) (x : Plane) (U : Set Plane) (y : ℕ → S) :=
  piece (F := baseFrame) U (hear b x y)

variable {U : Set Plane} {k : ℕ}

private theorem across_fragment {d'} (h : Basket b x d y) (h' : Basket b x' d' y)
    (hU : IsCell U) (i) :
    Across b x x' (coord p (fragment b x U y) i) (coord p (fragment b x' U y) i) :=
  across_rel.coord_iff.mpr (fun j _ =>
    ⟨.cut baseFrame _ (hU.smul (pow_pos (W.q_pos p) j)) (.leaf (y j)),
      h.live j,h'.live j,rfl,rfl⟩)
    i (Nat.lt_succ_self _)

/-- Piece estimate at center via the reading at a wing. -/
theorem basket_piece {v : Plane} (h : Basket b x 0 y) (h' : Basket b (v + x) d y)
    (hU : IsCell U) {r : ℝ} (hr : ∀ t ∈ U, r ≤ ⟪v,t⟫ + d) :
    Bounded p k r (fragment b x U y) := by
  intro i hi
  have pos := pow_pos (W.q_pos p) i
  have loss : ∀ t ∈ ((q:ℝ)^i) • U, ⟪-v,t⟫ ≤ q^i * (d-r) := by
    rintro _ ⟨t,ht,rfl⟩
    rw [real_inner_smul_right, inner_neg_left]
    exact mul_le_mul_of_nonneg_left (by linarith only [hr t ht]) pos.le
  obtain ⟨t, ht, ht', et, et'⟩ := across_fragment h h' hU i
  have T := transport ht' ht baseFrame (hU.smul pos) (-v)
    (by rw [show x - (v+x) = -v by abel]; rfl) loss
  unfold play fragment at et et'
  rw [et, et', coord_supported hU (piece_piece hU _),
    coord_supported hU (piece_piece hU _)] at T
  refine T.trans ?_
  refine (mul_le_mul_of_nonneg_left (bounded_piece hU (h'.bounded k) i hi)
    (exp_pos _).le).trans ?_
  rw [← exp_add, mul_sub]
  exact le_of_eq (congrArg _ (by ring))

/-! ### Target digits -/

variable {α : Type} {f : α → Ainf p} {j : ℤ} {u : Plane → ℝ}
variable {φ : (α → Cp p) →ₐ[Cp p] S}

abbrev tape (f : α → Ainf p) (j : ℤ) (i : ℕ) (a : α) := seq j (f a) i

omit [Timbre] in
theorem tape_norm (i : ℕ) (a : α) : ‖coord p (tape f j) i a‖ ≤ 1 := by
  have : coord p (seq j (f a)) i = coord p (tape f j) i a :=
    coord_map p (Pi.evalAlgHom _ (fun _ => Cp p) a) (tape f j) _
  rw [← this, coord_seq]
  exact W.norm_ghost_le ..

omit [Timbre] in
theorem tape_basket [Finite α] (h : b.Retains x φ) :
    Basket b x 0 (φ ∘ tape f j) :=
  basket_base.mpr fun i => by
    rw [coord_map]
    exact h.read _ fun a => by rw [neg_zero, exp_zero]; exact tape_norm ..

structure Scope (u : Plane → ℝ) (U : Set Plane) (d : ℝ) : Prop where
  cell : IsCell U
  ne : U.Nonempty
  away : 0 ∉ U
  bd : Bornology.IsBounded U
  pos : 0 < d
  le : ∀ t ∈ U, d ≤ u t

def Pass (b : Bell p S) (x : Plane) (k : ℕ) (w : ℝ) (u : Plane → ℝ) (y : ℕ → S) : Prop :=
  ∀ ⦃U d⦄, Scope u U d → Bounded p k (w*d) (fragment b x (w • U) y)

theorem digit_test [SenseFacts] [Finite α] (h : b.Retains x φ)
    (hu : Costed u) (hc : Continuous u) (hj : ∀ t, Early p j k (u t)) :
    b.Absorbs (send φ (digit x f k u).run) ↔
      Pass b x k ((q:ℝ)^j) u (φ ∘ tape f j) := by
  let m := b.world x φ h
  have tape_eq : seq j (m.x.wval f) = hear b x (φ ∘ tape f j) :=
    funext fun _ => m.x.ghost_wval ..
  have at_scope {U d} (s : Scope u U d) :
      W.Deep k d (m.proj baseFrame U f) ↔
        Bounded p k ((q:ℝ)^j*d)
          (fragment b x (((q:ℝ)^j) • U) (φ ∘ tape f j)) := by
    obtain ⟨t,ht⟩ := s.ne
    change W.Deep k d (m.M.wact.e baseFrame U (m.x.wval f)) ↔ _
    rw [deep_iff_bounded ((hj t).mono (s.le t ht)), seq_wact s.cell, tape_eq]
    rfl
  rw [SenseFacts.digit_continuous h f k hu (fun _ _ => hc.continuousAt)]
  constructor
  · exact fun h' U d s => (at_scope s).mp (h' U s.cell s.away s.bd d s.pos.le s.le)
  · intro h' U c a bd d pos le
    rcases pos.eq_or_lt with rfl|pos
    · exact W.deep_nonpos le_rfl
    rcases U.eq_empty_or_nonempty with rfl|ne
    · change W.Deep k d (m.M.wact.e baseFrame ∅ (m.x.wval f))
      rw [m.M.wact.empty]; exact W.deep_zero
    have s : Scope u U d := ⟨c,ne,a,bd,pos,le⟩
    exact (at_scope s).mpr (h' s)

variable {w : ℝ}

theorem sub_pass (hy : Basket b x 0 y) (hz : Basket b x 0 z) (rz : Pass b x k w u z) :
    Pass b x k w u (y-z) ↔ Pass b x k w u y := by
  unfold Pass fragment
  simp only [hy.hear_sub hz, map_sub]
  constructor
  · intro h U d s
    simpa [fragment] using (bounded_closed p k).add (h s) (rz s)
  · exact fun h _ _ s => (bounded_closed p k).sub (h s) (rz s)

theorem pass_of_zero (hy : ∀ i < k, y i = 0) : Pass b x k w u y := by
  intro U d _ i hi
  rw [(coord_zero_iff p (k:=k)).mpr _ i hi]
  · exact depth_closed.zero _
  · intro r hr
    rw [fragment, piece_apply, hear, Function.comp_apply, hy r hr, val_zero, map_zero]

/-- A correction on one wing passes the test by transport. -/
theorem pass_wing (pw : 0 < w) (hy : Basket b x 0 y) {v : Plane} {a : ℝ}
    (hy' : Basket b (v+x) (w*a) y) (cover : ∀ t, 0 < u t → u t ≤ ⟪v,t⟫ + a) :
    Pass b x k w u y := by
  intro U d s
  apply basket_piece hy hy' (s.cell.smul pw)
  rintro _ ⟨t,ht,rfl⟩
  rw [real_inner_smul_right, ← mul_add]
  have le := s.le t ht
  exact mul_le_mul_of_nonneg_left (le.trans (cover t (s.pos.trans_le le))) pw.le

open Metric Topology

omit [Timbre] in
theorem exists_small_cell {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {x : E} {s} (hs : s ∈ 𝓝 x) :
    ∃ U, IsCell U ∧ x ∈ U ∧ Bornology.IsBounded U ∧ U ⊆ s := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hs
  have cut : ∃ U, IsCell U ∧ x ∈ U ∧ sphere x r ⊆ Uᶜ := by
    apply (isCompact_sphere x r).induction_on
      (p:=fun K => ∃ U, IsCell U ∧ x ∈ U ∧ K ⊆ Uᶜ)
    · exact ⟨_,.univ,trivial,empty_subset _⟩
    · rintro _ _ h ⟨_,c,hx,h'⟩
      exact ⟨_,c,hx,h.trans h'⟩
    · rintro _ _ ⟨_,c,hx,h⟩ ⟨_,c',hx',h'⟩
      exact ⟨_,c.inter c',⟨hx,hx'⟩,union_subset (fun _ hz h0 => h hz h0.1)
        (fun _ hz h0 => h' hz h0.2)⟩
    · intro y hy
      let z := y-x
      have l : ⟪z,x⟫ < ⟪z,y⟫ := by
        rw [← sub_pos, ← inner_sub_right, real_inner_self_eq_norm_sq, ← dist_eq_norm,
          mem_sphere.mp hy]
        positivity
      obtain ⟨d,hd,hx,hy⟩ : ∃ d, d ≠ 0 ∧ ⟪z,x⟫ < d ∧ d < ⟪z,y⟫ := by
        obtain ⟨d,hx,hy⟩ := exists_between l
        by_cases h : d = 0
        · subst d
          obtain ⟨d,h0,h⟩ := exists_between hy
          exact ⟨d,h0.ne',hx.trans h0,h⟩
        · exact ⟨d,h,hx,hy⟩
      refine ⟨{w | d < ⟪z,w⟫}, mem_nhdsWithin_of_mem_nhds ?_, _, isCell_half z hd,hx,
        fun _ hw h => (mem_half.mp h).not_gt hw⟩
      exact (isOpen_lt continuous_const (by fun_prop)).mem_nhds hy
  obtain ⟨U,c,hx,h⟩ := cut
  have sub : U ⊆ ball x r := by
    intro y hy
    rw [mem_ball]
    by_contra! he
    obtain ⟨_,hz,ez⟩ := c.convex.isPreconnected.intermediate_value hx hy
      (f:=fun y => dist y x) (by fun_prop) ⟨by simpa using hr.le,he⟩
    exact h ez hz
  exact ⟨_,c,hx,isBounded_ball.subset sub,sub.trans hb⟩

/-! ### Single crest -/

structure Crest where
  v : Plane
  a : ℝ
  d : ℝ
  neg : d < 0
  sum : 0 ≤ a+d

namespace Crest
variable (g : Crest)
omit [Timbre]

theorem gap : g.d < g.a := by linarith only [g.neg,g.sum]

/-- Roof at weight w. -/
def roof (w : ℝ) (t : Plane) :=
  min (⟪g.v,t⟫ + w*g.a) (⟪-g.v,t⟫ + w*g.d)

def song (t : Plane) : ℝ :=
  max (min (⟪g.v,t⟫ + g.a) (⟪-g.v,t⟫ + g.d)) 0

theorem continuous : Continuous g.song := by unfold song; fun_prop

theorem at_zero : g.song 0 = 0 := by
  simp [song,min_eq_right g.gap.le,max_eq_right g.neg.le]

theorem below {t} (ht : 0 < g.song t) :
    g.song t ≤ ⟪g.v,t⟫ + g.a ∧ g.song t ≤ ⟪-g.v,t⟫ + g.d := by
  rw [← le_min_iff]
  exact le_of_eq (max_eq_left ((lt_max_iff.mp ht).resolve_right (lt_irrefl _)).le)

private theorem bd : BddAbove (Set.range (g.roof w)) := by
  refine ⟨(w*g.a + w*g.d) / 2, ?_⟩
  rintro _ ⟨t,rfl⟩
  rw [roof,inner_neg_left]
  by_contra! h
  obtain ⟨h1,h2⟩ := lt_min_iff.mp h
  linarith

private theorem cover (pw : 0 < w) (t) :
    0 ≤ max (⟪g.v,t⟫ + w*g.a) (⟪-g.v,t⟫ + w*g.d) := by
  rw [inner_neg_left]
  by_contra! h
  obtain ⟨h1,h2⟩ := max_lt_iff.mp h
  linarith only [h1,h2,mul_nonneg pw.le g.sum]

private theorem roof_le (pw : 0 < w) (t) :
    g.roof w (w • t) ≤ w * g.song t := by
  rw [roof, real_inner_smul_right, real_inner_smul_right, ← mul_add, ← mul_add,
    ← mul_min_of_nonneg _ _ pw.le]
  exact mul_le_mul_of_nonneg_left (le_max_left ..) pw.le

theorem scope (pw : 0 < w) {t r} (hr : 0 < r) (ht : r < g.roof w t) :
    ∃ U, Scope g.song U (r/w) ∧ t ∈ w • U := by
  obtain ⟨t,rfl⟩ : ∃ s, w • s = t := ⟨_,smul_inv_smul₀ pw.ne' _⟩
  have pos := div_pos hr pw
  have h : r/w < g.song t := (div_lt_iff₀' pw).mpr (ht.trans_le (g.roof_le pw t))
  obtain ⟨U,c,m,bd,hU⟩ := exists_small_cell
    (g.continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h))
  refine ⟨U, ⟨c,⟨t,m⟩,fun h0 => ?_,bd,pos,fun _ hu => le_of_lt (hU hu)⟩,⟨_,m,rfl⟩⟩
  have : 0 < g.song 0 := pos.trans (hU h0)
  rw [g.at_zero] at this
  exact lt_irrefl _ this

end Crest


namespace Crest
variable (g : Crest)

omit [Timbre] in
private theorem site (v : Plane) :
    shift x (baseFrame.site v) = loc (v+x) := shift_loc x v

theorem center (pw : 0 < w) {l r : S} (h : Has b x 0 (l+r))
    (hl : Has b (g.v+x) (w*g.a) l)
    (hr : Has b (-g.v+x) (w*g.d) r) :
    Has b x 0 l ∧ Has b x 0 r := by
  have h0 : Has b x 0 l := tap_of_split h baseFrame
    (by rw [site]; exact hl) (by rw [site]; exact hr) (g.cover pw)
  exact ⟨h0,by simpa using has_closed.sub h h0⟩

abbrev hi (x : Plane) (w : ℝ) : Shot := ⟨loc (g.v+x),w*g.a⟩

abbrev lo (x : Plane) (w : ℝ) : Shot := ⟨loc (-g.v+x),w*g.d⟩

omit [Timbre] in
theorem lt (pw : 0 < w) : (g.lo x w).depth < (g.hi x w).depth :=
  mul_lt_mul_of_pos_left g.gap pw

open MeasureTheory in
/-- Inserting a mask is free if we already pass the semantic condition. -/
theorem free (pw : 0 < w) (hy : Basket b x 0 y) (ry : Pass b x k w g.song y)
    {i} (hi' : i < k) (hz : ∀ j < i, y j = 0) :
    b.Absorbs (mask p (coord p y i) (g.hi x (q^i*w)) (g.lo x (q^i*w))) := by
  have pos := mul_pos (pow_pos (W.q_pos p) i) pw
  have gap := mul_lt_mul_of_pos_left g.gap pos
  have neg := mul_neg_of_pos_of_neg pos g.neg
  have h := mask_cost baseFrame g.v (-g.v) gap (basket_base.mp hy i) neg g.bd
      (H:=fun _ => 0) (integrable_zero _ _ _)
  simp only [site, integral_zero, cash_zero, mul_one] at h
  apply h
  refine Filter.Eventually.of_forall fun t => ⟨le_rfl, fun r hr => ?_⟩
  rw [sub_zero] at hr
  rcases le_or_gt r 0 with z | z
  · exact Or.inl z
  obtain ⟨U,s,m⟩ := g.scope pos z hr
  refine Or.inr ⟨_,s.cell.smul pos, m, ?_⟩
  have con := ry s i hi'
  rw [← mul_assoc, mul_div_cancel₀ _ pos.ne', fragment, coord_piece_of_zero,
    hy.coord_hear, smul_smul] at con
  · exact con
  · intro j hj; simp [hear,hz j hj,val_zero]

end Crest
end OAI.NumberTheory.BSD.C02.Tent.Ghost
