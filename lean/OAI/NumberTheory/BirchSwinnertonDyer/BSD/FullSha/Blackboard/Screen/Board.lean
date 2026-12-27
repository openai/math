module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Screen.Mix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Screen.Spec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Count

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Screen

/-!
# Static and moving matrices

Implements the local unit, arc, skip, and estimate calculations for
the screen plates. The packet is assembled in the next file.
-/

open Geo Common P2 Filter PowerSeries

variable {K : Level} {O : Type} [CommRing O]
variable {g n s : ℕ} {A : Sketch O n} {P : A.Pins g} {i : O →+* K}
variable {I menu : Type} [Fintype I] [DecidableEq I] [Nonempty I]
variable {H : Grid A i s I menu} {T : Set (FPlace K)} {h : H.Sound P T}
variable {J M : ℝ}

theorem idx_live (J : ℝ) (g N : ℕ) : Nonempty (Idx g (layers J N)) :=
  ⟨⟨0, by simpa using layers_pos J N⟩⟩

theorem poly (J : ℝ) (g sites : ℕ) :
    ∃ C, ∀ N, sites * (g + layers J N - 1).choose g ≤ C * (N+1)^g := by
  obtain ⟨C,hC⟩ := layer_poly g sites (le_max_right J 0)
  refine ⟨C, fun N => le_trans ?_ (hC N)⟩
  unfold layers
  gcongr
  exact le_max_left _ _

/-- The board shape, including the jet layers. -/
abbrev axis (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (g : ℕ) (J : ℝ) : Axis where
  idx N := Row I g (layers J N)
  live := Eventually.of_forall fun N => by
    have := idx_live J g N
    exact inferInstanceAs (Nonempty (I × _))
  poly := by
    obtain ⟨c,hc⟩ := poly J g (Fintype.card I)
    refine ⟨c,g,Eventually.of_forall fun N => ?_⟩
    rw [Fintype.card_prod, card_idx (layers_pos J N)]
    exact hc N

theorem axis_card (N : ℕ) :
    Fintype.card ((axis I g J).idx N) =
      Fintype.card I * (g + layers J N - 1).choose g := by
  rw [Fintype.card_prod, card_idx (layers_pos J N)]

section Visit

omit [Fintype I] [DecidableEq I] [Nonempty I]

variable {R : Type} [CommRing R] [IsLocalRing R]
variable {i : O →+* R} {k j : ℕ}

/-- Run the plate evaluation along the given visit, before scanning. -/
def travel (P : A.Pins g) (x : I → A.G.pt i) (b : Fin n → R)
    (μ : Matrix (Word n s k j) (Row I g j) R) (w : Visit A i) :
    Matrix (Row I g j) (Row I g j) (PowerSeries R) :=
  plate P (C ∘ b) (μ.map C) (fun t => w.loc (x t))

variable (P) {x : I → A.G.pt i} {b : Fin n → R} {w w' : Visit A i}
variable (μ : Matrix (Word n s k j) (Row I g j) R)

theorem travel_still (z : A.G.pt i)
    (hb : ∀ t, A.Frame b (stride s • (x t + z))) :
    travel P x b μ (Visit.still z) =
      (plate P b μ (fun t => x t + z)).map C := by
  rw [map_plate P hb C rfl]
  simp only [travel, Visit.still_loc]

theorem travel_center (hb : ∀ t, A.Frame b (stride s • (x t + w.center))) :
    (travel P x b μ w).map constantCoeff =
      plate P b μ (fun t => x t + w.center) := by
  rw [travel, map_plate P (fun t => Visit.frame_nsmul_loc (hb t)) constantCoeff
    (i' := i) (by ext; simp)]
  simp only [Visit.center_loc]
  rfl

variable {S : Type} [CommRing S] [IsLocalRing S]

theorem travel_map (hb : ∀ t, A.Frame b (stride s • (x t + w.center)))
    (f : R →+* S) {i' : O →+* S} (hf : f.comp i = i') (a : S) :
    (travel P x b μ w).map (Visit.meter f a) =
      travel P (fun t => A.G.map f hf (x t)) (f ∘ b) (μ.map f) (w.map f hf a) := by
  rw [travel, map_plate P (fun t => Visit.frame_nsmul_loc (hb t)) _ (Visit.meter_comp f hf a)]
  unfold travel
  congr 1
  · ext; simp
  · ext; simp
  · exact funext (fun t => Visit.map_loc _ _ _ _ _)

open IsLocalRing in
theorem travel_drift
    (hb : ∀ t, A.Frame b (stride s • (x t + w.center)))
    (hb' : ∀ t, A.Frame b (stride s • (x t + w'.center)))
    {π : R} (hd : w.Drifts w' π)
    (f g : PowerSeries R →+* S) (hc : f.comp C = g.comp C)
    (hx : f X = g X + g (C π)) (hf : f X ∈ maximalIdeal S)
    (hg : g X ∈ maximalIdeal S) :
    (travel P x b μ w).map f = (travel P x b μ w').map g := by
  have hi : f.comp (C.comp i) = g.comp (C.comp i) := by
    rw [← RingHom.comp_assoc, hc]
    rfl
  have hr : ∀ r, f (C r) = g (C r) := DFunLike.congr_fun hc
  rw [travel,travel, map_plate P (fun t => Visit.frame_nsmul_loc (hb t)) f hi,
    map_plate P (fun t => Visit.frame_nsmul_loc (hb' t)) g rfl]
  congr 1
  · exact funext fun _ => hr _
  · ext; exact hr _
  · exact funext fun _ => hd.loc _ f g hi rfl hr hf hg hx

end Visit

namespace Mix

variable (m : Mix h) {u u' : menu}

/-- The static packet matrix at an option. -/
def board (J : ℝ) (u : menu) : BoardMat (axis I g J) K :=
  fun N => m.static u (layers J N)

/-- Moving packet matrix for a visit (intended at options). -/
def movie (J : ℝ) (w : Visit A i) : BoardMat (axis I g J).lab K :=
  fun N => scan (8*(N+1)) (travel P H.site H.b (m.μ (layers J N)) w)

theorem board_unitAt (J : ℝ) (u : menu) {v : FPlace K} (hv : v ∈ T) :
    (m.board J u).UnitAt v :=
  unitAt (fun _ => m.static_localUnit hv u _)

theorem movie_still (J : ℝ) (u : menu) :
    m.movie J (Visit.still (H.z u)) = (m.board J u).onProbe := by
  funext N
  rw [movie, travel_still P _ _ (fun t => H.frame t u), scan_C]
  rfl

theorem movie_lower (J : ℝ) (w : Visit A i) : (m.movie J w).Lower := by
  refine Eventually.of_forall fun N r t hrt => ?_
  rw [movie, scan_coeff, _root_.ite_eq_right hrt.not_ge]

theorem movie_unit {w : Visit A i} (hw : w.center = H.z u) (N : ℕ) :
    IsUnit (m.movie J w N) := by
  refine isUnit_scan _ (of_map_unit constantCoeff ?_)
  rw [travel_center P _ (by rw [hw]; exact fun t => H.frame t u), hw]
  exact m.static_unit u _

section Walk
variable {v : FPlace K} (hv : v ∈ T)

/-- Power series matrix used at test places; argument is the scaled visit. -/
def tour (w : Visit A (h.fits hv).base) (j : ℕ) :
    Matrix (Row I g j) (Row I g j) (PowerSeries (ringAt v)) :=
  travel P (fun t => A.lift (h.fits hv) (H.site t)) (H.liftB v) (m.localMix hv j) w

variable {w w' : Visit A (h.fits hv).base}
variable (hw : w.center = A.lift (h.fits hv) (H.z u))
include hw

omit [Fintype I] [DecidableEq I] [Nonempty I] in
private theorem frame_lift (t : I) :
    A.Frame (H.liftB v) (stride s • (A.lift (h.fits hv) (H.site t) + w.center)) := by
  rw [hw]; exact h.frame hv t u

omit [Nonempty I] in
private theorem tour_unit (j : ℕ) : IsUnit (m.tour hv w j) := by
  apply of_map_unit constantCoeff
  rw [tour, travel_center P _ (frame_lift (h := h) hv hw),hw]
  exact m.good hv j u

private theorem movie_lift (a : K) (N : ℕ) :
    m.movie J (w.map (inc v) (h.fits hv).compat a) N =
    scan (8*(N+1)) ((m.tour hv w (layers J N)).map (Visit.meter (inc v) a)) := by
  rw [tour,travel_map P _ (frame_lift (h := h) hv hw) _ (h.fits hv).compat, H.inc_liftB, m.compat]
  simp only [Sketch.map_inc_lift, movie]

theorem movie_localUnit (π : ringAt v) :
    (m.movie J (w.map (inc v) (h.fits hv).compat (inc v π))).UnitAt v := by
  refine unitAt fun N => ⟨_,isUnit_scan _ (map_unit (rescale π) (m.tour_unit hv hw _)),?_⟩
  rw [m.movie_lift hv hw, ← scan_map]
  apply congrArg (scan _)
  ext i j d
  simp only [Matrix.map_apply, coeff_map, coeff_rescale, map_mul, map_pow, Visit.coeff_meter]

variable {π : ringAt v} (hne : inc v π ≠ 0)
include hne

private theorem rescale_lift (N : ℕ) :
    (m.movie J (w.map (inc v) (h.fits hv).compat (inc v π))).rescale (inc v π) N =
      (scan (8*(N+1)) (m.tour hv w (layers J N))).map (inc v) := by
  rw [BoardMat.rescale, Pi.mul_apply, Pi.mul_apply, m.movie_lift hv hw, ← scan_map]
  unfold zoom
  simp only [inv_inv]
  exact scale_cancel (inv_mul_cancel₀ hne) _ ((m.tour hv w (layers J N)).map (map (inc v)))

theorem rescale_localUnit :
    ((m.movie J (w.map (inc v) (h.fits hv).compat (inc v π))).rescale (inc v π)).UnitAt v :=
  unitAt fun N => ⟨_, isUnit_scan _ (m.tour_unit hv hw _), (m.rescale_lift hv hw hne N).symm⟩

omit hw hne in
private theorem lowHalf_side (K : Level) (Ax : Axis) (N : ℕ) :
    (lowHalf K).sideL Ax N = Matrix.diagonal (fun x => if x.1.val < 4*(N+1) then 1 else 0) := by
  convert! diag_probe _

open scoped Kronecker in
theorem movie_deep
    (hw' : w'.center = A.lift (h.fits hv) (H.z u')) (hd : w.Drifts w' π)
    {κ : ℝ} (hκ : v.abs (inc v π) ≤ Real.exp (-κ)) :
    let U := m.movie J (w.map (inc v) (h.fits hv).compat (inc v π))
    let V := m.movie J (w'.map (inc v) (h.fits hv).compat (inc v π))
    let D := (drift (inc v π)).sideL (axis I g J)
    BoardMat.Deep ((lowHalf K).sideL _ *
      (D * U.rescale (inc v π) - V.rescale (inc v π) * D)) v (2*κ) := by
  dsimp only
  refine Eventually.of_forall fun N r t => ?_
  rw [Pi.mul_apply, lowHalf_side, Matrix.diagonal_mul]
  split
  swap
  · rw [zero_mul,map_zero]
    exact Real.exp_nonneg _
  rename_i hr
  let D := slide (8*(N+1)) π ⊗ₖ
    (1 : Matrix ((axis I g J).idx N) ((axis I g J).idx N) (ringAt v))
  have hD : D.map (inc v) = (drift (inc v π)).sideL (axis I g J) N := map_slide π (inc v)
  rw [one_mul, Pi.sub_apply, Pi.mul_apply, Pi.mul_apply, m.rescale_lift hv hw hne,
    m.rescale_lift hv hw' hne, ← hD, ← Matrix.map_mul, ← Matrix.map_mul,
    Matrix.sub_apply, Matrix.map_apply, Matrix.map_apply, ← map_sub]
  have hk : v.abs (inc v (π ^ (2*(N+1)))) ≤ Real.exp (-((N+1:ℕ) * (2*κ))) := by
    rw [map_pow,map_pow]
    refine (pow_le_pow_left₀ (v.abs.nonneg _) hκ _).trans ?_
    rw [← Real.exp_nat_mul]
    exact le_of_eq (congrArg Real.exp (by push_cast; ring))
  apply le_trans _ hk
  apply (dvd_ringAt ..).mp
  exact reexpand π _ _
    (travel_drift P _ (frame_lift (h := h) hv hw) (frame_lift (h := h) hv hw') hd)
    r t (by omega)

end Walk

theorem board_skip {v : FPlace K} (hv : v ∈ T)
    {ε κ : ℝ} (hJ : 1 ≤ J) (hε : g/J ≤ ε)
    {π : ringAt v} (hπ : v.abs (inc v π) ≤ Real.exp (-κ))
    (hc : A.Congr (h.fits hv) π (H.z u) (H.z u'))
    (N : ℕ) :
    ∃ S : Finset ((axis I g J).idx N),
      (S.card : ℝ) ≤ ε * Fintype.card ((axis I g J).idx N) ∧
      ∀ r t, r ∉ S → r.1 ≠ t.1 →
        v.abs ((m.board J u N * (m.board J u' N)⁻¹) r t) ≤ Real.exp (-((N+1:ℕ) * κ)) := by
  let e : Row I g (layers J N - (N+1)) ↪ (axis I g J).idx N :=
    ⟨fun r => (r.1,⟨r.2.val, r.2.prop.trans_le (Nat.sub_le ..)⟩),
     fun _ _ h => by
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      exact Prod.ext h₁ (Subtype.ext (Subtype.mk.inj h₂))⟩
  refine ⟨(Finset.univ.map e)ᶜ,
    skip_loss g _ hJ hε N _ _ (axis_card N) ?_, fun r t hr hne => ?_⟩
  · rw [← card_idx (Nat.sub_pos_of_lt (layers_gt hJ N)), ← Fintype.card_prod]
    exact le_of_eq (by simpa using Finset.card_compl_add_card (Finset.univ.map e))
  · simp only [Finset.mem_compl, not_not, Finset.mem_map] at hr
    obtain ⟨r,-,rfl⟩ := hr
    refine (m.skip hv hc (N := N+1) hne r.2.prop).trans ?_
    rw [← mul_neg, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (v.abs.nonneg _) hπ _

end Mix

open BoardMat (slant)

/-- Constant-part tariff from a slope tariff. -/
def width (J : ℝ) (p : Tariff K) : Tariff K := (2*J) • p

variable {p p' : Tariff K} {δ : ℝ}

private theorem slant_bound {N r t : ℕ} (v : Place K) (hrt : t ≤ r)
    (hp : 0 ≤ p) (hpp : p ≤ p') {a : ℕ} (ha : (a:ℝ) ≤ 2*(N+1:ℝ)*J)
    {m c : ℝ} (hc : (N+1:ℝ)*c ≤ m) :
    Real.exp (((a:ℝ) + (r-t:ℕ)) * p v - m) ≤
      slant N r t (width J p' v - c) (p' v) := by
  have hpv : 0 ≤ p v := hp _
  have hw : width J p' v = 2*J * p' v := rfl
  rw [slant, hw, Real.exp_le_exp]
  calc
    _ ≤ (2*(N+1:ℝ)*J + (r-t:ℕ)) * p' v - (N+1:ℝ)*c :=
      sub_le_sub (mul_le_mul_of_nonneg_left (hpp v) (by positivity) |>.trans
        (mul_le_mul_of_nonneg_right (by gcongr) (hpv.trans (hpp v)))) hc
    _ = _ := by rw [Nat.cast_sub hrt]; push_cast; ring

variable {w w' : Visit A i}

theorem Mix.movie_slanted (m : Mix h) (hJ : 0 < J) (hp : 0 ≤ p)
    (prices : P.Prices H w δ m.k m.ink p) (hpp : p ≤ p') :
    (m.movie J w).Slanted (width J p') p' := by
  filter_upwards [(tendsto_layers hJ).eventually prices.ink, eventually_layers_upper hJ]
    with N hb hu v r t
  rw [Mix.movie, scan_coeff]
  split
  swap
  · rw [map_zero]
    exact Real.exp_nonneg _
  rename_i hrt
  rw [travel, plate_apply]
  simp only [Matrix.map_apply,map_sum, MvPowerSeries.coeff_C_mul, coeff_C_mul]
  refine (hb _ (fun _ => m.mem ..) r.2.1 r.2.2 _ v).trans ?_
  simpa using slant_bound v hrt hp hpp hu (m := 0) (c := 0) (by simp)

theorem bound_of_onProbe {A : Axis} {B : BoardMat A K}
    (hb : B.onProbe.Slanted p p') : B.Bound p := by
  filter_upwards [hb] with N h v r t
  specialize h v (0,r) (0,t)
  simpa [BoardMat.onProbe,BoardMat.sideR,BoardMat.kron,slant] using h

/-- Site-wise projector. -/
def mask (q : I → Prop) : BoardMat (axis I g J).lab K :=
  BoardMat.project _ fun _ r => q r.2.1

section
variable (P H)

/-- Multiplier matrix on the laboratory axis. -/
def action (J M : ℝ) (w : Visit A i) (L D : Fin n → K) :
    BoardMat (axis I g J).lab K :=
  fun N => scan (8*(N+1)) (through P (layers J N) (layers M N)
    (C ∘ L) (C ∘ D) (fun t => w.loc (H.site t)))

/-- Multiplier supported on the given sites. -/
def cut (J M : ℝ) (w : Visit A i) (L D : Fin n → K) (q : I → Prop) :
    BoardMat (axis I g J).lab K :=
  mask q * action P H J M w L D

end

variable {L D : Fin n → K} {q : I → Prop}

private theorem mask_corner (N : ℕ) :
    let B := action P H J M w L D N
    mask q N * (mask q N * B) = B * mask q N ∧
      mask q N * B * mask q N = mask q N * B := by
  classical
  refine cut_corner _ _ ?_
  intro r t hrt
  have : r.2.1 ≠ t.2.1 := fun h => hrt (iff_of_eq (congrArg q h))
  simp [action, scan_coeff, through,this]

private theorem cut_entry {N : ℕ} {r t}
    (hne : cut P H J M w L D q N r t ≠ 0) :
    q r.2.1 ∧ t.1.val ≤ r.1.val ∧ ∃ a : Fin g →₀ ℕ, a.degree ≤ layers J N ∧
      cut P H J M w L D q N r t =
      coeff (r.1.val-t.1.val) (MvPowerSeries.coeff a
        ((P.lens (C ∘ L) (C ∘ D) (w.loc (H.site r.2.1))) ^ layers M N)) := by
  simp only [cut, Pi.mul_apply, mask, BoardMat.project, Matrix.diagonal_mul, ite_mul,
    one_mul, zero_mul, action, scan_coeff, through, Matrix.of_apply] at *
  split_ifs at * with hq hrt he
  · refine ⟨hq,hrt,_,(le_trans ?_ r.2.2.prop.le),rfl⟩
    exact Finsupp.degree_mono tsub_le_self
  all_goals simp at hne

theorem cut_lower : (cut P H J M w L D q).Lower :=
  Eventually.of_forall fun _ _ _ hrt => by
    by_contra h
    exact hrt.not_ge (cut_entry h).2.1

variable {k₀ : ℕ} {F : Set K}

theorem cut_moderate (hJ : 0 < J) (hM : 0 < M)
    (prices : P.Prices H w δ k₀ F p)
    (hd : ∀ t, SafeForm D (A.ps (H.site t + w.center))) :
    (cut P H J M w L D q).Moderate := by
  obtain ⟨t,ht,hb⟩ := prices.moderate L D hd
  refine ⟨(2*J+8+2*M) • t,?_⟩
  filter_upwards [eventually_layers_upper hJ, eventually_layers_upper hM]
    with N hj hm v r l
  by_cases hz : cut P H J M w L D q N r l = 0
  · rw [hz,map_zero]; exact Real.exp_nonneg _
  obtain ⟨_,_,a,ha,he⟩ := cut_entry hz
  rw [he]
  apply (hb _ _ _ _ _).trans
  rw [Real.exp_le_exp, Finsupp.smul_apply, smul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (ht v)
  have hi : ((r.1.val-l.1.val : ℕ) : ℝ) ≤ 8*(N+1:ℝ) := by
    exact_mod_cast le_trans (Nat.sub_le ..) r.1.isLt.le
  refine (add_le_add (add_le_add ((Nat.cast_le.mpr ha).trans hj) hi) hm).trans ?_
  apply le_of_eq; push_cast; ring

theorem cut_sharp (hJ : 0 < J) {c : ℝ} (hc : c ≤ M)
    (hp : 0 ≤ p) (prices : P.Prices H w δ k₀ F p) (hpp : p ≤ p')
    {v : IPlace K} (hL : ∀ i, v.abs (L i) ≤ 3) (hD : ∀ i, v.abs (D i) ≤ 3)
    (hq : ∀ t, q t → Sharp v δ (A.ps (H.site t + w.center)) L D) :
    ∀ᶠ N in atTop, ∀ r t, v.abs (cut P H J M w L D q N r t) ≤
      slant N r.1.val t.1.val (width J p' (.infinite v)-c) (p' (.infinite v)) := by
  filter_upwards [eventually_layers_upper hJ] with N hj r t
  by_cases hz : cut P H J M w L D q N r t = 0
  · rw [hz,map_zero]; exact Real.exp_nonneg _
  obtain ⟨hr,hrt,a,ha,he⟩ := cut_entry hz
  rw [he]
  exact (prices.sharp _ _ _ _ hL hD (hq _ hr) _ _ _).trans
    (slant_bound (.infinite v) hrt hp hpp ((Nat.cast_le.mpr ha).trans hj)
      (le_trans (by gcongr) (layers_lower M N).le))

private theorem frame_safe {x : A.G.pt i} (hd : SafeForm D (A.ps x)) :
    A.Frame D x :=
  ⟨_, A.coords_coords x, isUnit_iff_ne_zero.mpr (hd _ (A.coords_coords x))⟩

theorem Mix.movie_rank (m : Mix h) {u : menu} (hw : w.center = H.z u)
    {c : ℕ} (bound : A.Bounds i g P.r c)
    (hJ : 0 < J) (hM : 0 < M)
    (hr : 4*M / ((stride s : ℝ)^2 * J) ≤ 1)
    {ε : ℝ} (hε : 2^g * (4*M / ((stride s : ℝ)^2 * J)) ≤ ε)
    {D' : Fin n → K}
    (hd : ∀ t, SafeForm D (A.ps (H.site t + w.center)))
    (hd' : ∀ t, SafeForm D' (A.ps (H.site t + w'.center))) (q q' : I → Prop) :
    let Z := mask q' * (m.movie J w' * (m.movie J w)⁻¹) * mask q
    BoardMat.Low (Z - cut P H J M w' D D' q' * Z * cut P H J M w D' D q) ε := by
  dsimp only
  filter_upwards [eventually_far_loss g (stride s) P.r m.k c
    (by unfold stride; positivity) hJ hM hr hε] with N hl
  let l := 8*(N+1)
  have hcard : Fintype.card ((axis I g J).lab.idx N) =
      l * Fintype.card ((axis I g J).idx N) := by
    rw [Fintype.card_prod,Fintype.card_fin]
  rw [hcard,Nat.cast_mul, ← mul_assoc ε]
  refine hl _ l _ ?_ ?_
  · rw [axis_card, ← Nat.card_eq_fintype_card,h.card]
  rw [← hcard,add_comm,Nat.mul_assoc]
  have hp : PairFactor (Fin l × Fin _)
      (m.movie J w N) (m.movie J w' N)
      (action P H J M w D' D N) (action P H J M w' D D' N) :=
    (plate_pair P bound C _ _ _ _ D D'
      (fun t => Visit.frame_loc (frame_safe (hd t)))
      (fun t => Visit.frame_loc (frame_safe (hd' t))) _).scanned _
  have hh := hp.rank_cut (m.movie_unit hw N) (mask q N) (mask q' N)
    (mask_corner N).1 (mask_corner N).2
  exact le_trans hh (by simp)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Screen
