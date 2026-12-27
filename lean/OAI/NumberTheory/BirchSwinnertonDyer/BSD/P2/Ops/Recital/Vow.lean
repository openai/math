module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Laurent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression.Dime


namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
namespace BSD.P2.Ops
namespace Recital

open _root_.CategoryTheory CategoryTheory SharedCat Medium.Patch
variable {C : Type} [SmallCategory C] [Abelian C] [LengthInf C]
  {m : Medium C}
variable {I K : Type} [Fintype I] [Fintype K]
  {P : K → Pencil} {z : Ribbon}

variable (s : Recital P z I m)

/-- Isomorphism twisting the indicated blocks. -/
structure Lifts (x : s.A) (t : I → Twist P) : Prop where
  pure : s.Pure x
  sends a d : s.board.push x (s.layer a d) = s.layer a (d+t)

lemma lifts_of {x t} (p : s.Pure x)
    (h : ∀ a d, s.board.push x (s.layer a d) ≤ s.layer a (d+t)) :
    s.Lifts x t := by
  refine ⟨p,fun a d => s.board.eq_of_size (h a d) (s.board_fin _) ?_⟩
  simp [s.board_size,p.size_push,s.volume]

lemma lifts_one : s.Lifts 1 0 := ⟨s.pure_one, by simp⟩

lemma pad (t) {δ} (hδ : 0 < δ) :
    ∃ x ∈ s.layer (.box (.ball δ)) t, x ≠ (0 : m.M) := by
  by_contra! hn
  have hz : s.layer (.box (.ball δ)) t = ⊥ :=
    le_bot_iff.mp (le_iff_mem.mpr fun _ hx => (mem_bot _).mpr (hn _ hx))
  have : 0 < (s.layer (.box (.ball δ)) t).size := by
    rw [s.volume, Ctx.vol, Ctx.volOn_pos]
    intro j _
    simp [Box.ball]
    positivity
  rw [hz,Medium.Patch.size_bot] at this
  exact lt_irrefl _ this

lemma lift (t) : ∃ x, s.Lifts x t := by
  obtain ⟨f,_,p,h⟩ := s.carries.witness (fun _ => 0) (fun _ => t) (fun _ _ => False) ()
    (possible_of_all fun δ hδ => by
      obtain ⟨x,hx,h0⟩ := s.pad t hδ
      exact ⟨fun _ => x,by simpa, fun _ _ => False.elim,h0⟩)
  exact ⟨_,s.lifts_of p (by simpa using h ())⟩

variable {s}
namespace Lifts

lemma mul {x y t u} (h : s.Lifts x t) (k : s.Lifts y u) :
    s.Lifts (x*y) (t+u) :=
  ⟨h.pure.mul k.pure,by intro a d; rw [s.board.push_mul,k.sends,h.sends,add_assoc,add_comm u]⟩

lemma base {x t} (h : s.Lifts x t) (a) :
    s.board.push x (s.space a) = s.layer a t := by
  rw [← s.carries.ground,h.sends,zero_add]

lemma bounds {x t} (h : s.Lifts x t) :
    s.board.Bounds x (combined t) := by
  intro B
  rw [s.board_W,h.base,s.board_W,← s.carries.ground,Ctx.box_add]
  simpa using s.price (.box B) 0 t

lemma clears {x i t u} (h : s.Lifts x (solo i t)) (e : t.Clears u) :
    s.Lifts x (solo i u) := by
  refine s.lifts_of h.pure fun a d => ?_
  rw [h.sends]
  simpa using s.cue (.clears e) i a d

lemma divide {x t} (h : s.Lifts x t) {H y}
    (k : ∀ a, s.board.push y (s.space a) ≤ s.layer (a + .box H) t) :
    ∃ u, s.board.Bounds u H ∧ x*u = y :=
  h.pure.divide fun B => by
    rw [s.board_W,s.board_W,h.base,Ctx.box_add]
    exact k _

lemma unit {x y t} (h : s.Lifts x t) (k : s.Lifts y t) :
    ∃ u v, s.board.Bounds u 0 ∧ s.board.Bounds v 0 ∧ u * v = 1 ∧ x = y * u := by
  obtain ⟨u,bu,eu⟩ := k.divide (H:=0) (y:=x) (by simp [h.base])
  obtain ⟨v,bv,ev⟩ := h.divide (H:=0) (y:=y) (by simp [k.base])
  exact ⟨_,_,bu,bv,k.pure.cancel (by rw [← mul_assoc,eu,ev,mul_one]),eu.symm⟩

end Lifts

lemma shift_layer {x w} (p : s.Pure x) (h : s.Fits x w) (hw : w.Flat)
    (a d) : s.board.push x (s.layer a d) = s.layer (a+w) d := by
  obtain ⟨y,k⟩ := s.lift d
  rw [← k.base, ← s.board.push_mul,mul_comm,s.board.push_mul,p.shift_space h hw,k.base]

lemma removal {x w} (p : s.Pure x) (h : s.Fits x w) (hw : w.Flat)
    {t} (k : ∀ a d, s.layer a (d+t) ≤ s.layer (a+w) d) :
    s.Lifts x t := by
  refine ⟨p,fun a d => ?_⟩
  symm
  refine s.board.eq_of_size (by rw [shift_layer p h hw]; exact k ..) (s.board_fin _) ?_
  simp [s.board_size,p.size_push,s.volume]

variable (s) (i : I)

/-- Tick at arithmetic growth. -/
def metal (b : Qbar) (r : ℚ≥0) :=
  s.tick (i,none) (.ordinary ((r:ℝ) • Pole.growth b))

lemma metal_lifts {b : Qbar} (hb : IsIntegral ℤ b) (h0 : b ≠ 0) (r) :
    s.Lifts (s.metal i b r) (solo i (twist (.scalar P hb h0) r)) := by
  apply removal (s.pure_unit (s.tick_unit ..)) (s.tick_fits _ _)
    (Ctx.flat_only (Extent.width_center _))
  intro a d
  rw [Extent.center_of]
  swap; · simp
  have : Ctx.only (i,none) (.ordinary ((r:ℝ) • Pole.growth b)) =
      Ctx.bars (z:=z) (solo i (Bar.scalar (K:=K) b r)) := by
    funext ⟨j,k⟩
    rcases eq_or_ne j i with rfl|ne
    · cases k <;> simp [Bar.scalar,Bar.rent,Bar.left]
    · cases k <;> simp [ne]
  rw [this]
  simpa using s.cue (.scalar hb h0 r) i a d


/-- Product of pencil translations. -/
def wheel (w : K → ℝ) :=
  ∏ k, s.tick (i,some k) (.bar (w k) (w k))

def track (w : K → ℝ) : Box (Coord I K) :=
  onAxis i (fun | none => 0 | some k => NonemptyInterval.pure (w k))

omit [Fintype I] [Fintype K] in
lemma track_flat (w : K → ℝ) : (Ctx.box (z:=z) (track i w)).Flat := by
  rintro ⟨j,k⟩
  rcases eq_or_ne j i with rfl|ne
  · cases k <;> simp [track]
  · simp [track,ne]

lemma wheel_unit (w) : IsUnit (s.wheel i w) :=
  Finset.prod_induction _ _ (fun _ _ => IsUnit.mul) isUnit_one (fun _ _ => s.tick_unit ..)

lemma wheel_fits (w) : s.Fits (s.wheel i w) (.box (track i w)) := by
  have h (d : Finset K) : s.Fits (∏ k ∈ d, s.tick (i,some k) (.bar (w k) (w k)))
      (∑ k ∈ d, Ctx.only (i,some k) (.bar (w k) (w k))) := by
    classical
    induction d using Finset.induction_on with
    | empty => simpa using s.fits_one
    | insert k d hk ih =>
      simpa [hk,Extent.center_bar] using
        (s.tick_fits (i,some k) (.bar (w k) (w k))).mul ih

  unfold wheel
  convert h Finset.univ using 1
  funext ⟨j,k⟩
  rcases eq_or_ne j i with rfl|ne
  · cases k
    · simp [track]
    rename_i k
    rw [Finset.sum_apply,Finset.sum_eq_single k]
    · simp [track]; rfl
    · intro l _ hl
      simp [Ne.symm hl]
    · simp
  · simp [track,ne]

lemma wheel_bounds (w) : s.board.Bounds (s.wheel i w) (track i w) :=
  (s.wheel_fits i w).bounds le_rfl

def shift (P : K → Pencil) (x : K → ℕ) (r : ℚ≥0) (k : K) : ℝ :=
  (r:ℝ) * (P k).deg * x k

lemma wheel_lifts (x y r) : s.Lifts (s.wheel i (shift P x r))
    (solo i (twist (.monomial P x y) r)) := by
  apply removal (s.pure_unit (s.wheel_unit ..)) (s.wheel_fits _ _) (track_flat _ _)
  intro a d
  have : Ctx.box (z:=z) (track i (shift P x r)) =
      Ctx.bars (solo i (Bar.monomial P x r)) := by
    funext ⟨j,k⟩
    rcases eq_or_ne j i with rfl|ne
    · cases k <;> simp [track,Bar.monomial,Bar.left,travel,shift]; rfl
    · cases k <;> simp [track,ne]
  rw [this]
  simpa using s.cue (.monomial x y r) i a d


theorem vow (σ : TSec P) (r : ℚ≥0) :
    ∃ g, s.Lifts g (solo i (twist σ r)) ∧
      (r = 0 → g = 1) ∧
      (∀ x y, σ = .monomial P x y → g = s.wheel i (shift P x r)) ∧
      ∀ (b : Qbar) (hb : IsIntegral ℤ b) (h0 : b ≠ 0), σ = .scalar P hb h0 → g = s.metal i b r := by
  rcases eq_or_ne r 0 with rfl|nr
  · have ht : s.Lifts 1 (solo i 0) := by simpa using s.lifts_one
    exact ⟨_,ht.clears (.symm (.twist_zero σ)),by simp,
      by simp [wheel,shift,s.home], by simp [metal,s.home]⟩
  by_cases mon : ∃ x y, σ = .monomial P x y
  · obtain ⟨x,y,rfl⟩ := mon
    refine ⟨_,s.wheel_lifts i x y r,by simp [nr],
      fun x' _ e => by rw [(TSec.monomial_injective P e).1], fun b hb h0 e => ?_⟩
    have ⟨hx,hy⟩ : x = 0 ∧ y = 0 := by simpa using congrArg TSec.weight e
    subst x y
    have h := congrArg TSec.s e
    simp at h
    have : b = 1 := (algebraMap Qbar (Sec P)).injective (by simpa using h.symm)
    simp [wheel,shift,metal,this,s.home]
  by_cases scalar : ∃ (b : Qbar) (hb : IsIntegral ℤ b) (h0 : b ≠ 0), σ = .scalar P hb h0
  · obtain ⟨b,hb,h0,rfl⟩ := scalar
    refine ⟨_,s.metal_lifts i hb h0 r,by simp [nr],
      fun x y e => (mon ⟨_,_,e⟩).elim, fun b' _ _ e => ?_⟩
    rw [(algebraMap Qbar (Sec P)).injective (congrArg TSec.s e)]
  obtain ⟨g,h⟩ := s.lift (solo i (twist σ r))
  exact ⟨_,h,by simp [nr],fun _ _ e => (mon ⟨_,_,e⟩).elim,
    fun _ _ _ e => (scalar ⟨_,_,_,e⟩).elim⟩


def T (σ : TSec P) (r : ℚ≥0) := (s.vow i σ r).choose

lemma T_lifts (σ r) : s.Lifts (s.T i σ r) (solo i (twist σ r)) :=
  (s.vow i σ r).choose_spec.1

lemma T_zero (σ) : s.T i σ 0 = 1 :=
  (s.vow i σ 0).choose_spec.2.1 rfl

lemma T_monomial (x y r) :
    s.T i (.monomial P x y) r = s.wheel i (shift P x r) :=
  (s.vow i _ r).choose_spec.2.2.1 _ _ rfl

lemma T_scalar {a : Qbar} (ha : IsIntegral ℤ a) (h0 : a ≠ 0) (r) :
    s.T i (.scalar P ha h0) r = s.metal i a r :=
  (s.vow i _ r).choose_spec.2.2.2 _ _ _ rfl

lemma T_bounds (σ r) : s.board.Bounds (s.T i σ r) (onAxis i (σ.box r)) := by
  convert (s.T_lifts i σ r).bounds using 1
  funext ⟨j,k⟩
  rcases eq_or_ne j i with rfl|ne
  · simp [combined,TSec.twist_box]
  · simp [combined,ne]

lemma product (t : Twist P) : s.Lifts (t.mult (s.T i)) (solo i t) := by
  induction t using Twist.induction with
  | zero => simpa using s.lifts_one
  | step t x r ih => simpa [solo_add] using ih.mul (s.T_lifts i x r)

lemma correct {t u : Twist P} (e : t.Clears u) :
    ∃ x y, s.board.Bounds x 0 ∧ s.board.Bounds y 0 ∧ x*y = 1 ∧
      t.mult (s.T i) = u.mult (s.T i) * x :=
  ((s.product i t).clears e).unit (s.product i u)


lemma relation {n : ℕ} {t : Twist P} {y : Fin n → Bar K × Twist P}
    (h : Cue t y) :
    ∃ (x : s.A) (v : Fin n → s.A), s.Lifts x (solo i t) ∧ x = ∑ j, v j ∧
      ∀ j a d, s.board.push (v j) (s.layer a d) ≤
        s.layer (a + .bars (solo i (y j).1)) (d + solo i (y j).2) := by
  let f : Fin n ↪ Option (Fin n) := ⟨some,Option.some_injective _⟩
  let a (k : Option (Fin n)) : Ctx z I K :=
    k.elim 0 fun j => .bars (solo i (y j).1)
  let u (k : Option (Fin n)) :=
    k.elim (solo i t) fun j => solo i (y j).2
  let e : Eqs (Option (Fin n)) := fun l r => l = {none} ∧ r = Finset.univ.map f
  obtain ⟨g,r,p,b⟩ := s.carries.witness a u e none
    (possible_of_all fun δ hδ => by
      obtain ⟨x,hx,h0⟩ := s.pad (solo i t) hδ
      have hn := s.cue h i (.box (.ball δ)) 0
      simp only [zero_add] at hn
      obtain ⟨v,hv,he⟩ := (mem_finset_sup ..).mp (le_iff_mem.mp hn hx)
      refine ⟨fun k => k.elim x v,?_,?_,h0⟩
      · rintro (_|j)
        · simpa [a,u]
        · rw [add_comm]; exact hv _ (Finset.mem_univ j)
      · rintro _ _ ⟨rfl,rfl⟩
        rw [Finset.sum_singleton,Finset.sum_map]
        exact he.symm)
  exact ⟨_,fun j => g (f j), s.lifts_of p (by simpa [a,u] using b none),
    by simpa using r _ _ ⟨rfl,rfl⟩, fun j => b (f j)⟩

lemma expansion {n : ℕ} {t : Twist P} {y : Fin n → Bar K × Twist P}
    (h : Cue t y) {B : Fin n → Box (Coord I K)}
    (hy : ∀ j, Ctx.bars (z:=z) (solo i (y j).1) = .box (B j)) :
    ∃ w : Fin n → s.A, t.mult (s.T i) = ∑ j, (y j).2.mult (s.T i) * w j ∧
      ∀ j, s.board.Bounds (w j) (B j) := by
  obtain ⟨x,v,p,e,hv⟩ := s.relation i h
  obtain ⟨u,_,hu,_,_,eq⟩ := (s.product i t).unit p
  choose w hw he using fun j => (s.product i (y j).2).divide (y:=v j) (H:=B j)
    (fun a => by simpa [hy,s.carries.ground] using hv j a 0)
  exact ⟨fun j => w j * u, by simp [eq,e,Finset.sum_mul,← mul_assoc,he],
    fun j => by simpa using (hw j).mul hu⟩

/-- Split with the relaxed bounds. We even have this for closed covers.
The sharp bounds will be achieved for the (open-cover) equations by
changing just residuals. -/
lemma split {σ a b : TSec P} (eq : σ.s = a.s + b.s)
    {r : ℚ≥0} (hr : 0 < r)
    {n : ℕ} {S : Fin n → Bend} (hc : ClosedCover S) :
    ∃ w : Fin n → s.A, s.T i σ r = ∑ j, s.T i a (r*(S j).l) * s.T i b (r*(S j).r) * w j ∧
      ∀ j, s.board.Bounds (w j) (onAxis i ((S j).flat a b r)) := by
  simpa [Bend.side] using
    s.expansion i (.split eq hr hc) (fun j => (S j).bars_debit ..)

end Recital
end BSD.P2.Ops

end


@[expose] public noncomputable section
namespace BSD.P2.Ops

open _root_.CategoryTheory CategoryTheory SharedCat Compression

variable {C : Type} [SmallCategory C] [Abelian C] [LengthInf C] [Linear ℚ C]
  {m : Medium C}
variable {I K : Type} [Fintype I] [Fintype K]
  {P : K → Pencil} {z : Ribbon} {N : ℕ}

namespace Recital

variable (s : Recital P z I m) (i : I)

omit [Fintype I] [Fintype K] in
lemma track_tile (w) (hN : 0 < N) :
    ∃ a, track (K:=K) i w ≤ tile N a := by
  use idx N (track i w).lo
  convert le_tile_idx hN (track i w).lo using 1
  funext ⟨j,k⟩
  rcases eq_or_ne j i with rfl|ne
  · cases k <;> simp [Box.lo,track]
  · simp [Box.lo,track,ne]

lemma narrow {x a} (hN : 0 < N) (h : s.board.Bounds x (tile N a)) :
    Narrow (s.g hN) N 1 x := by
  refine ⟨_,s.g_tile hN h,fun j => ?_⟩
  simp [NonemptyInterval.length,add_div]

lemma coin_count (p : NonemptyInterval ℝ) {q} (hq : 0 ≤ q) (h : p ≤ seg 0 q) :
    ((rangeCuts N p).card:ℝ) ≤ 1 + N * q := by
  have e : rangeCuts N p ⊆ Finset.Icc 0 (index N q) := by
    obtain ⟨h₁,h₂⟩ := (le_seg hq).mp h
    intro i hi
    obtain ⟨l,r⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
    exact Finset.mem_Icc.mpr ⟨by simpa using (index_mono h₁).trans l,
      r.trans (index_mono h₂)⟩
  have : 0 ≤ index N q := by simpa using index_mono (N:=N) hq
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card e)) ?_
  rw [← Int.cast_natCast,Int.card_Icc_of_le _ _ (by omega),sub_zero,Int.cast_add,Int.cast_one]
  rw [mul_comm,add_comm 1]
  gcongr
  exact Int.floor_le _

/-- Price of a scalar translation. -/
lemma bargain (P : K → Pencil) {a : Qbar}
    (ha : IsIntegral ℤ a) (h0 : a ≠ 0) (r : ℚ≥0) :
    (Extent.ordinary ((r:ℝ) • Pole.growth a) (z:=z)).price ≤
      seg 0 (r * (TSec.scalar P ha h0).height) := by
  rw [Extent.price_le,Extent.center_of]
  swap; · simp
  rw [Extent.interval_seg _ _ (mul_nonneg (by positivity) (TSec.height_nonneg _)),
    ← Extent.ordinary_H,mul_smul]
  change (r:ℝ) • Pole.growth a ≤ (r:ℝ) • _
  exact smul_le_smul_of_nonneg_left (TSec.growth_le P ha h0) (by positivity)

lemma band (hN : 0 < N) (j : Coord I K) (p : Extent z (slotKind j)) (B)
    (h : Box.only j p.price ≤ B) :
    ∃ (b : ℕ) (y : Fin b → s.A), b = (rangeCuts N p.price).card ∧
      s.tick j p = ∑ k, y k ∧ ∀ k, Coupon (s.g hN) N 1 (y k) B := by
  classical
  obtain ⟨v,hv,e⟩ := s.tick_split j p N hN
  let f := (Fintype.equivFin ↥(rangeCuts N p.price)).symm
  refine ⟨_,fun k => v (f k),by simp, e.trans (f.sum_comp v).symm, fun k => ⟨?_,?_⟩⟩
  · apply s.g_add_window
    apply (hv (f k)).mono
    refine le_trans ?_ h
    intro l
    rcases eq_or_ne l j with rfl|ne
    · simpa using clipInto_cell_le hN (Finset.mem_filter.mp (f k).property).1
    · simp [ne]
  · apply s.narrow (a:=Pi.single j ((f k).val)) hN
    apply (hv (f k)).mono
    intro l
    rcases eq_or_ne l j with rfl|ne
    · simpa using clipInto_le
    · simp [ne, NonemptyInterval.le_def]

omit [Linear ℚ C] in
lemma chord (a : Chord P) :
    ∃ w, a.Eqn (s.T i) w ∧ ∀ j, s.board.Bounds (w j) (onAxis i (a.flat j)) :=
  s.split i a.add a.pos (fun t ht =>
    let ⟨j,l,r⟩ := a.cover t ht
    ⟨j,l.elim (fun h => by simpa [h] using ht.1) le_of_lt,
      r.elim (fun h => by simpa [h] using sub_nonneg.mpr ht.2) le_of_lt⟩)

def dime (hN : 0 < N) : Dime (s.g hN) P i N 1 where
  T := s.T i
  has _ _ := s.g_add_window hN (s.T_bounds _ _ _)
  correct e := by
    obtain ⟨_,_,h,_,_,eq⟩ := s.correct i e
    exact ⟨_, by simpa using s.g_add_window hN h, eq⟩
  split a := by
    obtain ⟨w,h,b⟩ := s.chord i a
    exact ⟨_,h,fun j => s.g_add_window hN (b j)⟩
  mono x y r := by
    rw [s.T_monomial]
    obtain ⟨_,e⟩ := track_tile i (shift P x r) hN
    exact s.narrow hN ((s.wheel_bounds _ _).mono e)
  scalar {a} ha h0 r := by
    dsimp only
    rw [s.T_scalar,metal]
    have b := bargain (z:=z) P ha h0 r
    let σ := TSec.scalar P ha h0
    obtain ⟨n,y,rfl,h⟩ := s.band hN (i,none) (.ordinary ((r:ℝ) • Pole.growth a))
      (onAxis i (σ.box r)) (by
        rintro ⟨j,k⟩
        rcases eq_or_ne j i with rfl|ne
        · cases k
          · simpa [TSec.box] using b
          · simp [TSec.box,σ,TSec.widths]
        · simp [ne])
    refine ⟨_,y,?_,h⟩
    simpa [mul_assoc] using coin_count (N:=N) _
      (mul_nonneg (by positivity) (TSec.height_nonneg _)) b

end Recital
end BSD.P2.Ops

end
end OAI.NumberTheory.BirchSwinnertonDyer
