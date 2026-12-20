module

public import OAI.NumberTheory.BSD.C02.Chime.Glass
public import OAI.NumberTheory.RankCircuits.Bose.Formula
public import OAI.NumberTheory.RankCircuits.Cash

/-!
# Fixed-temperature tone

We view a finite family of pairs in a Euclidean space as a convex polyhedral
roof on momentum space. First repackage the Bose unary increment: once we
hold taps of a signal along such a roof, we can upgrade to a higher roof,
paying just the integral difference.
Then similarly the binary mask inequality. We package it as extending
the stage (algebra, inventory): we can split the signal into two signals
and upgrade each to one of two higher roofs, paying just for the *meet*
above our roof.
Throughout we use families in general position (distinct intercepts), and
work above positive idempotent inventories.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Bose OAI.NumberTheory.RankCircuits.Aero OAI.NumberTheory.ExtendedRiemannHypothesis Filter Chip Momentum MeasureTheory
open scoped Classical RealInnerProductSpace

namespace OAI.NumberTheory.BSD.C02.Chime.Tone

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Tile (E : Type) := Finset (Pair E)

def Clear {E : Type} (F : Tile E) : Prop := Set.InjOn Pair.score (F : Set (Pair E))

def line (a : Pair E) (q : E) : ℝ := ⟪a.site,q⟫ + a.score

def roof (F : Tile E) (q : E) : ℝ :=
  if h : F.Nonempty then F.sup' h (fun a => line a q) else 0

/-- Positive deficit. -/
abbrev shortfall {E : Type} (f g : E → ℝ) : E → ℝ :=
  fun q => max (f q - g q) 0


variable {F G H : Tile E} {a : Pair E}

@[simp] lemma line_zero (a : Pair E) : line a 0 = a.score := by simp [line]

@[fun_prop] lemma line_continuous (a : Pair E) : Continuous (line a) := by
  unfold line; fun_prop

@[fun_prop] lemma roof_continuous (F : Tile E) : Continuous (roof F) := by
  unfold roof
  split
  · exact Continuous.finset_sup'_apply _ fun _ _ => line_continuous _
  · exact continuous_const

@[simp] lemma roof_singleton (a : Pair E) : roof {a} = line a := by
  ext; simp [roof]

lemma roof_le {q : E} {x : ℝ} (hf : F.Nonempty) :
    roof F q ≤ x ↔ ∀ b ∈ F, line b q ≤ x := by
  simp [roof,hf]

lemma line_le (ha : a ∈ F) : line a ≤ roof F :=
  fun _ => (roof_le ⟨_,ha⟩).mp le_rfl _ ha

lemma roof_union (hf : F.Nonempty) (hg : G.Nonempty) :
    roof (F ∪ G) = roof F ⊔ roof G := by
  ext q
  simp only [roof,dite_eq_left hf,dite_eq_left hg,dite_eq_left (hf.inl),Pi.sup_apply]
  exact Finset.sup'_union hf hg _

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma Clear.sub (hc : Clear G) (h : F ⊆ G) : Clear F :=
  hc.mono h


lemma summit (hf : F.Nonempty) : ∃ a ∈ F, roof F 0 = a.score := by
  simpa [roof,hf] using Finset.exists_mem_eq_sup' hf Pair.score

lemma Clear.good (hc : Clear F) (ha : a ∈ F) (h : roof F 0 ≤ a.score) :
    Good a F := fun _ hb =>
  ((line_zero _).ge.trans ((line_le hb 0).trans h)).lt_or_eq.imp_right (hc hb ha)

lemma gain_eq (ha : a ∈ F) : gain a F = roof F - line a := by
  ext q
  apply eq_of_forall_ge_iff
  intro c
  rw [gain_le_iff, Pi.sub_apply, sub_le_iff_le_add, roof_le ⟨_,ha⟩]
  simp only [inner_sub_left,line]
  exact ⟨fun h b hb => by have := h.2 b hb; cash,
    fun h => ⟨by have := h a ha; cash, fun b hb => by have := h b hb; cash⟩⟩

structure Frame (E K : Type) [NormedAddCommGroup E] [Field K] where
  R : Counter K
  site : E → Site
  iso : ∀ x y, rho (site x) (site y) = dist x y
  t : ℝ
  pos : 0 < t


section
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

lemma mass {t : ℝ} (ht : 0 < t) : ν E t Set.univ = ⊤ := by
  have h : Λ E Set.univ = ⊤ := by
    apply ENNReal.eq_top_of_forall_nnreal_le
    intro r
    obtain ⟨x,hx⟩ := exists_ne (0 : E)
    have hp := add_pos_of_nonneg_of_pos r.coe_nonneg zero_lt_one
    have hl := Λ_halfspace x (div_pos (norm_pos_iff.mpr hx) hp)
    rw [div_div_cancel₀ (norm_ne_zero_iff.mpr hx), ENNReal.ofReal_add r.coe_nonneg zero_le_one,
      ENNReal.ofReal_coe_nnreal] at hl
    exact le_trans le_self_add (hl.ge.trans (measure_mono (Set.subset_univ _)))
  rwa [Λ_eq E ht, Measure.add_apply, ENNReal.add_eq_top,
    or_iff_left (measure_ne_top _ _)] at h

lemma integrable_zero_here {t : ℝ} (ht : 0 < t) {f : E → ℝ}
    (hc : Continuous f) (hi : Integrable f (ν E t)) :
    f 0 ≤ 0 := by
  by_contra! he
  obtain ⟨a,ha,h0⟩ := exists_between he
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_lt continuous_const hc).mem_nhds h0)
  have hl := measure_union_le (μ:=ν E t) {q | r < ‖q‖} {q | a ≤ f q}
  refine (mass (E:=E) ht).not_lt ?_

  refine lt_of_le_of_lt ((measure_mono ?_).trans hl)
    (ENNReal.add_lt_top.mpr ⟨ν_tail_lt_top E t hr,hi.measure_ge_lt_top ha⟩)
  intro q _
  exact (lt_or_ge r ‖q‖).imp_right fun e => (show a < f q from h (by simpa)).le

end

variable {K : Type} [Field K]

structure Stage (D : Frame E K) where
  A : Type
  [ring : CommRing A]
  [alg : Algebra K A]
  x : D.R.Item A
  stock : Stock x

attribute [instance] Stage.ring Stage.alg

namespace Frame

variable (D : Frame E K) {A B : Type} [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B]

section
omit [InnerProductSpace ℝ E]

def play := billPair D.site D.t
abbrev sheet (F : Tile E) := F.image D.play

/-- Acquire taps on `y` on a tile. -/
def ask (F : Tile E) (y : A) := bank D.R.P (D.sheet F) y

lemma ask_singleton (a) (y : A) :
    D.ask {a} y = port D.R.P (D.play a) y := by simp [ask,sheet]

lemma stock_ask (F) (y : A) : Stock (D.ask F y) := stock_bank ..

lemma ask_union (F G) (y : A) : D.ask (F ∪ G) y = D.ask F y + D.ask G y := by
  simp only [ask,sheet,Finset.image_union,bank,← mint_prod]
  exact same (Device.bundle_union ..)

lemma ask_add (F) (y z : A) : D.ask F (y+z) ≤ D.ask F y + D.ask F z := by
  simp only [ask,bank,← mint_prod]
  exact via (Device.bundle_add ..)


lemma ask_neg (F) (y : A) : D.ask F (-y) = D.ask F y :=
  same (Device.bundle_neg ..)

lemma ask_subset (h : F ⊆ G) (y : A) : D.ask F y ≤ D.ask G y :=
  via (Device.bundle_mono (Finset.image_subset_image h))

lemma issue_ask (f : A →ₐ[K] B) (F) (y) : issue f (D.ask F y) = D.ask F (f y) := by
  simp only [ask,bank,issue_mint]
  exact same (Device.bundle_map ..)

end

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

abbrev μ := ν E D.t

lemma price (ha : a ∈ F) (hg : Good a F) :
    Integrable (roof F - line a) D.μ ∧
    model D.R.P (D.play a) (D.sheet F) =
      (↑(∫ q, (roof F - line a) q ∂D.μ) : EReal) := by
  have h := thermal_formula D.R.P D.site
    (fun _ _ => (D.R.metric ..).trans (D.iso ..)) hg D.pos
  rw [gain_eq ha] at h
  exact ⟨h.1,(coe_thermal _ hg _ D.pos).symm.trans (congrArg _ h.2)⟩


abbrev bill (f g : E → ℝ) := ∫ q, shortfall f g q ∂D.μ

lemma upgrade (hc : Clear (F ∪ G)) (hf : F.Nonempty) (hg : G.Nonempty)
    (hl : roof G 0 ≤ roof F 0) :
    Integrable (shortfall (roof G) (roof F)) D.μ ∧
    ∀ y : A, D.ask G y ≤ D.ask F y + coin (D.bill (roof G) (roof F)) := by
  obtain ⟨a,ha,e⟩ := summit hf
  have hu : a ∈ F ∪ G := Finset.mem_union_left _ ha
  obtain ⟨i,h⟩ := D.price ha ((hc.sub Finset.subset_union_left).good ha e.le)
  obtain ⟨j,k⟩ := D.price hu (hc.good hu (by
    rw [roof_union hf hg, Pi.sup_apply, max_eq_left hl,e]))
  have eq : shortfall (roof G) (roof F) =
      (roof (F ∪ G) - line a) - (roof F - line a) := by
    rw [roof_union hf hg]
    ext
    simp only [shortfall,Pi.sub_apply,Pi.sup_apply]; cash
  rw [bill,eq]
  refine ⟨j.sub i,fun y => ?_⟩
  rw [show D.sheet (F ∪ G) = D.sheet F ∪ D.sheet G from Finset.image_union ..] at k
  have m := bank_increment h k y
  rw [Finset.insert_eq_of_mem (Finset.mem_image_of_mem _ ha)] at m
  rw [integral_sub' j i]
  exact m


lemma ask_le (hc : Clear (F ∪ G)) (hf : F.Nonempty) (hg : G.Nonempty)
    (hl : roof G ≤ roof F) (y : A) :
    D.ask G y ≤ D.ask F y := by
  have eq : shortfall (roof G) (roof F) = 0 :=
    funext fun _ => max_eq_right (sub_nonpos.mpr (hl _))
  simpa [bill,eq] using (D.upgrade hc hf hg (hl 0)).2 y

end Frame

variable {D : Frame E K}

def Stage.Hear (r : Stage D) (F : Tile E) (y : r.A) : Prop := D.ask F y ≤ r.x

omit [InnerProductSpace ℝ E] in
structure Step (r s : Stage D) (fee : ℝ) where
  send : r.A →ₐ[K] s.A
  up {F y} : r.Hear F y → s.Hear F (send y)
  down {F y c} : D.ask F (send y) ≤ s.x + coin c →
    D.ask F y ≤ r.x + coin (fee + c)

section
omit [InnerProductSpace ℝ E]
variable {r s t : Stage D}

lemma Stage.Hear.add {y z} (h : r.Hear F y) (k : r.Hear F z) :
    r.Hear F (y+z) :=
  (D.ask_add ..).trans (r.stock.combine h k)

lemma Stage.Hear.sub {y z} (h : r.Hear F y) (k : r.Hear F z) :
    r.Hear F (y-z) :=
  sub_eq_add_neg y z ▸ h.add (show r.Hear _ (-z) by rwa [Hear,D.ask_neg])


lemma Stage.Hear.union {y} (h : r.Hear F y) (k : r.Hear G y) :
    r.Hear (F ∪ G) y := by
  rw [Hear,D.ask_union]
  exact r.stock.combine h k

lemma Stage.Hear.subset {y} (h : r.Hear G y) (k : F ⊆ G) : r.Hear F y :=
  (D.ask_subset k y).trans h

def Step.trans {c e} (f : Step r s c) (g : Step s t e) : Step r t (c+e) where
  send := g.send.comp f.send
  up h := g.up (f.up h)
  down h := by
    rw [add_assoc]
    exact f.down (g.down h)

end

open Polynomial

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma Stage.split {r : Stage D} {y} (hy : r.Hear F y)
    (hc : Clear ((F ∪ G) ∪ H)) (hf : F.Nonempty) (hg : G.Nonempty) (hh : H.Nonempty)
    (hl : roof H 0 ≤ roof F 0)
    {fee} (he : D.bill (roof G ⊓ roof H) (roof F) ≤ fee) :
    ∃ s, ∃ f : Step r s fee, ∃ u v, f.send y = u+v ∧ s.Hear (F ∪ G) u ∧ s.Hear (F ∪ H) v := by
  -- Upstairs assets
  let i : r.A →ₐ[K] r.A[X] := CAlgHom
  let v := i y + X
  let T := F ∪ G
  let w := issue i r.x + D.ask T X
  have hw : Stock w := (r.stock.issue i).add (D.stock_ask ..)
  let s : Stage D := ⟨_,w + D.ask H v, hw.add (D.stock_ask ..)⟩

  have ws : w ≤ s.x := le_add_of_nonneg_right (D.stock_ask ..).pos
  have tx : D.ask T X ≤ w := le_add_of_nonneg_left (r.stock.issue i).pos
  have vh : s.Hear H v := le_add_of_nonneg_left hw.pos
  have wi {L z} (h : r.Hear L z) : D.ask L (i z) ≤ w := by
    rw [← D.issue_ask]
    exact ((issue i).monotone' h).trans (le_add_of_nonneg_right (D.stock_ask ..).pos)
  have vf : D.ask F v ≤ w := (D.ask_add ..).trans (hw.combine (wi hy)
    ((D.ask_subset Finset.subset_union_left X).trans tx))
  have hu : s.Hear T (-X : r.A[X]) := by rw [Hear,D.ask_neg]; exact tx.trans ws
  have hv : s.Hear F v := vf.trans ws

  refine ⟨s, ⟨i,fun h => (wi h).trans ws, ?_⟩,_,_,?_,hu,hv.union vh⟩
  case refine_2 =>
    change i y = -X + (i y + X)
    abel
  -- To descend, apply a row rooted at a highest tap on T
  obtain ⟨a,ha,e⟩ := summit (hf.inl (t:=G))
  let row := D.R.row (A := r.A) (D.play a)
  let rent (U : Tile E) := ∫ q, (roof U - line a) q ∂D.μ
  obtain ⟨it,mt⟩ := D.price ha ((hc.sub Finset.subset_union_left).good ha e.le)
  have atH : a ∈ T ∪ H := Finset.mem_union_left _ ha
  have ht : T.Nonempty := hf.inl

  obtain ⟨ij,mj⟩ := D.price atH (hc.good atH (by
    rw [roof_union ht hh, Pi.sup_apply]
    exact max_le e.le (hl.trans (by rw [← e,roof_union hf hg]; exact le_sup_left))))

  have rw' : row w = r.x + coin (rent T) := by
    unfold row w i
    rw [Counter.row_issue,Frame.ask,bank,Counter.row_mint,← model_coin _ _ mt]
  let mask := D.ask T X + D.ask H v
  have hs : mask ≤ s.x := add_le_add tx le_rfl
  have rs : coin (rent (T ∪ H)) ≤ row mask := by
    unfold row mask rent
    rw [Frame.ask,Frame.ask,bank,bank,← mint_prod,Counter.row_mint,
      ← model_coin _ _ mj,
      show D.sheet (T ∪ H) = D.sheet T ∪ D.sheet H from Finset.image_union ..]
    exact via (Device.mask_high ..)
  let lift := D.bill (roof H) (roof F)
  obtain ⟨il,up⟩ := D.upgrade (A:=r.A[X])
    (hc.sub (Finset.union_subset_union_left Finset.subset_union_left)) hf hh hl
  have sw : s.x ≤ w + coin lift := by
    refine (add_le_add le_rfl (up v)).trans ?_
    rw [← add_assoc]
    exact add_le_add (hw.combine le_rfl vf) le_rfl

  have eq : D.bill (roof G ⊓ roof H) (roof F) = lift + rent T - rent (T ∪ H) := by
    unfold lift Frame.bill rent
    rw [← integral_add' il it, ← integral_sub' (il.add it) ij]
    refine integral_congr_ae (Eventually.of_forall fun _ => ?_)
    rw [roof_union ht hh, roof_union hf hg]
    simp only [shortfall,Pi.sub_apply,Pi.add_apply,Pi.sup_apply,Pi.inf_apply]
    cash
  rw [eq] at he

  intro L z c hz
  let d := D.ask L z
  have hd : issue i d + mask ≤ w + coin (lift + c) := by
    rw [map_add, ← add_assoc w,show issue i d = _ from D.issue_ask ..]
    refine (add_le_add hz hs).trans ?_
    rw [add_right_comm]
    exact add_le_add (s.stock.clone.trans sw) le_rfl
  apply (coin_cancel (rent (T ∪ H))).mp
  have h := row.monotone hd
  rw [D.R.row_issue, D.R.row_coin, rw'] at h
  refine ((add_le_add le_rfl rs).trans h).trans ?_
  rw [add_assoc, add_assoc r.x, ← map_add, ← map_add]
  exact add_le_add le_rfl (coin_mono (by cash))

end OAI.NumberTheory.BSD.C02.Chime.Tone
