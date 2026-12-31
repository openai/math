module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Bus
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Laws
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.MeasureTheory.Langlands.FiniteHaarProbability

/-!
# Spans by row matrices

This file proves the independence from sufficiently wide source, row
operation rules, and the `Plenty` criterion.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
open Axis First _root_.NumberField
open scoped Ac

open Filter

variable {g : ℕ} {τ : PlaceTower} {F : GField}
variable {M : Press g τ} {W V Z : Width g} {a b d : Vec g}
  {A A' : Coeff F a b} {B : Coeff F b d}
  {f f' : Profile F.G}

class Powered (M : Press g τ) : Prop where
  full : M.Full

theorem power (M : Press g τ) [Powered M] : M.Full := Powered.full

structure Loaded (W : Width g) (f : Profile F.G) : Prop where
  step : f.Step
  fits : f.mass ≤ W.w

lemma Loaded.wider (hf : Loaded W f) (e : W.w ≤ V.w) : Loaded V f :=
  ⟨hf.step, hf.fits.trans e⟩

namespace Port

variable (r : Port τ F)

abbrev above : AbovePrime (τ.K r.n) r.v.p := ⟨r.v, by simp⟩

abbrev cast := through τ r.inc r.above

instance : Nonempty (Port τ F) :=
  let ⟨n, h⟩ := τ.cofinal F
  ⟨n,h,Classical.ofNonempty⟩

end Port


def Split (A : Coeff F a b) : Prop :=
  ∀ᶠ n in U.f, ∃ D : Matrix _ ((axes a).ι n) _, A n * D = (1 : Matrix _ _ _)

lemma split_one : Split (1 : Coeff F a a) :=
  .of_forall fun _ => ⟨1, by simp⟩

lemma Split.plenty (e : Split A) (r : Glass τ F) :
    Plenty r.cast A f r.dur := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · unfold OrdFrame.Trend
    simpa only [Nat.cast_zero, zero_mul, zero_div] using tendsto_const_nhds
  refine e.mono fun n ⟨D,h⟩ _ _ x => ?_
  exact ⟨(D.map (algebraMap _ _)).mulVec x, fun j => by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, h, Matrix.map_one, Matrix.one_mulVec]
    all_goals simp⟩

lemma send_span (h : Tall V W A) :
    (M.gen.map (row V W A)).push (slot M V a f) ≤ span M W f A :=
  le_iSup₂_of_le V h le_rfl

variable [Powered M]

lemma slot_mono (hf : f.Step) (hf' : f'.Step) (h : f ≤ f') :
    slot M W a f ≤ slot M W a f' := by
  unfold slot
  rw [← sup_eq_right, ← (power M).slot_sup hf hf', sup_eq_right.mpr h]

lemma slot_sup (hf : f.Step) (hf' : f'.Step) :
    slot M W a (f ⊔ f') = slot M W a f ⊔ slot M W a f' :=
  (power M).slot_sup hf hf'

lemma slot_rank (hf : Loaded W f) :
    rk (slot M W a f) = area a * F.d * f.mass := by
  rw [slot, (power M).slot_rank hf.step, min_eq_right hf.fits]
  rfl

lemma push_slot (hf : f.Step) (h : Tall V W A) :
    (M.gen.map (row V W A)).push (slot M V a f) ≤ slot M W b f :=
  (power M).row_slot h.2 hf

lemma span_le (hf : f.Step) : span M W f A ≤ slot M W b f :=
  iSup₂_le fun _ h => push_slot hf h

lemma span_mono (hf : f.Step) (hf' : f'.Step) (h : f ≤ f') :
    span M W f A ≤ span M W f' A :=
  iSup_mono fun _ => iSup_mono fun _ => Mor.push_mono _ (slot_mono hf hf' h)

lemma span_sup (hf : f.Step) (hf' : f'.Step) :
    span M W (f ⊔ f') A = span M W f A ⊔ span M W f' A := by
  refine le_antisymm (iSup₂_le fun _ e => ?_)
    (sup_le (span_mono hf (hf.sup hf') le_sup_left) (span_mono hf' (hf.sup hf') le_sup_right))
  rw [slot_sup hf hf', Mor.push_sup]
  exact sup_le_sup (send_span e) (send_span e)

lemma local_sharp (r : Glass τ F) (hf : Loaded W f) (h : Tall V W A)
    (e : Plenty r.cast A f r.dur) :
    Sharp (r.seg M (row V W A)) (r.sp (slot M V a f)) :=
  ((power M).rowTests _ _).mono h.2 hf.step (hf.wider h.1).fits hf.fits r.le e

lemma Split.sharp (e : Split A) (hf : Loaded W f) (h : Tall V W A) :
    Sharp (M.gen.map (row V W A)) (slot M V a f) :=
  let r := (Classical.ofNonempty : Port τ F).look (zero_le_one)
  r.sharp (local_sharp r hf h (e.plenty r)) (sub_pos.mpr zero_lt_one)

lemma pad_slot (hf : Loaded W f) (e : W.w ≤ V.w) :
    (M.gen.map (row V W (1 : Coeff F a a))).push (slot M V a f) = slot M W a f := by
  refine eq_rank (push_slot hf.step (tall_one e)) ?_
  rw [(split_one.sharp hf (tall_one e)).rk_push, slot_rank hf, slot_rank (hf.wider e)]

lemma base_change (hf : Loaded W f) (h : Tall V W A) (e : V.w ≤ Z.w) :
    (M.gen.map (row V W A)).push (slot M V a f) =
      (M.gen.map (row Z W A)).push (slot M Z a f) := by
  rw [← pad_slot (hf.wider h.1) e, ← send_seq, row_cmul _ _ h, one_cmul]

lemma span_eq (hf : Loaded W f) (h : Tall V W A) :
    span M W f A = (M.gen.map (row V W A)).push (slot M V a f) := by
  refine le_antisymm (iSup₂_le fun Z e => ?_) (send_span h)
  rcases le_total V.w Z.w with l|l
  · exact (base_change hf h l).ge
  · exact (base_change hf e l).le

lemma span_one (hf : Loaded W f) :
    span M W f (1 : Coeff F a a) = slot M W a f :=
  (span_eq hf (tall_one le_rfl)).trans (pad_slot hf le_rfl)

omit [Powered M] in
lemma span_congr (h : ∀ᶠ n in U.f, A n = A' n) :
    span M W f A = span M W f A' := by
  refine le_antisymm (iSup₂_le fun _ e => ?_) (iSup₂_le fun _ e => ?_)
  · rw [row_congr _ _ h]
    exact send_span (Tall.congr e h)
  · rw [← row_congr _ _ h]
    exact send_span (Tall.congr e (h.mono fun _ => Eq.symm))

lemma push_span (hf : Loaded W f) (ha : Safe A) (hb : Tall V W B) :
    (M.gen.map (row V W B)).push (span M V f A) = span M W f (A *ₜ B) := by
  obtain ⟨Z,h⟩ := (ha.tall V).exists
  rw [span_eq (hf.wider hb.1) h, span_eq hf (h.mul hb), ← send_seq, row_cmul _ _ hb]

lemma span_mul_le (hf : Loaded W f) (ha : Safe A) (hb : Safe B) :
    span M W f (A *ₜ B) ≤ span M W f B := by
  obtain ⟨V,h⟩ := (hb.tall W).exists
  rw [← push_span hf ha h, span_eq hf h]
  exact Mor.push_mono _ (span_le hf.step)

omit [Powered M] in
lemma span_zero : span M W f (0 : Coeff F a b) = ⊥ :=
  bot_unique <| iSup₂_le fun _ _ => by rw [map_zero, AF.map_zero, Mor.zero_push]

lemma span_add (hf : Loaded W f) (ha : Safe A) (ha' : Safe A') :
    span M W f (A+A') ≤ span M W f A ⊔ span M W f A' := by
  obtain ⟨V,h,h'⟩ := ((ha.tall W).and (ha'.tall W)).exists
  rw [span_eq hf (h.add h'), span_eq hf h, span_eq hf h', map_add, AF.map_add]
  exact add_push ..

lemma span_sum {α : Type*} (hf : Loaded W f) {s : Finset α} {R : α → Coeff F a b}
    {X : Cut M W b F} (h : ∀ i ∈ s, Safe (R i) ∧ span M W f (R i) ≤ X) :
    Safe (∑ i ∈ s, R i) ∧ span M W f (∑ i ∈ s, R i) ≤ X := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, span_zero] using And.intro safe_zero bot_le
  | @insert i s hi ih =>
    obtain ⟨h₁,e₁⟩ := h i (Finset.mem_insert_self ..)
    obtain ⟨h₂,e₂⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi]
    exact ⟨h₁.add h₂, (span_add hf h₁ h₂).trans (sup_le e₁ e₂)⟩

lemma sp_span (r : Glass τ F) (hf : Loaded W f) (h : Tall V W A)
    (e : Plenty r.cast A f r.dur) :
    r.sp (span M W f A) = (r.seg M (row V W A)).push (r.sp (slot M V a f)) := by
  rw [span_eq hf h]
  exact r.sp_send (local_sharp r hf h e)

lemma rank_span (hf : Loaded W f) (h : Tall V W A)
    (e : Sharp (M.gen.map (row V W A)) (slot M V a f)) :
    rk (span M W f A) = area a * F.d * f.mass := by
  rw [span_eq hf h, e.rk_push, slot_rank (hf.wider h.1)]

lemma Split.rank (e : Split A) (hf : Loaded W f) (ha : Safe A) :
    rk (span M W f A) = area a * F.d * f.mass :=
  let ⟨_,h⟩ := (ha.tall W).exists
  rank_span hf h (e.sharp hf h)

open Mixed

lemma rad_slot {j : Ix} (hf : f.Step) (h : Hop V.w W.w j) :
    (M.gen.map (rad F (axes a) V W j)).push (slot M V a f) = slot M W a f :=
  (power M).rad_slot h hf

lemma rad_span {j : Ix} (hf : Loaded W f) (ha : Safe A) (h : Hop V.w W.w j) :
    (M.gen.map (rad F (axes b) V W j)).push (span M V f A) =
      span M W f A := by
  obtain ⟨Z,e⟩ := (ha.tall W).exists
  obtain ⟨Y,ey⟩ := widen Z (Ix.degree_nonneg h.nn)
  have h' : Hop Y.w Z.w j := ⟨h.nn,Z.nonneg, by rw [ey]; ring⟩
  have e' : Tall Y V A :=
    ⟨by linarith [e.1, h.sub_degree], e.2.mono (by linarith [h.sub_degree])⟩
  rw [span_eq (hf.wider (hop_le h)) e', span_eq hf e,
      ← send_seq, ← rad_row h e, send_seq, rad_slot hf.step h']

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck

/-!
## Tiles: cuts, ranks, inclusions
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck

open MeasureTheory.Langlands
open Axis First _root_.NumberField
open scoped Ac

variable {g : ℕ} {τ : PlaceTower} {F : GField}
variable {M : Press g τ} {W : Width g} {a : Vec g} {c : F.G} {I : Band} {h : ℝ} {P : Mark g}

lemma twist_over {p : Apple} (hp : p.Over F) (c : F.G) : (twist c p).Over F := by
  exact hp.gal _

@[simp] lemma height_twist {p : Apple} : (twist c p).height = p.height :=
  Apple.height_galois ..

@[simp] lemma twist_origin : twist c .origin = .origin := by
  rw [twist,Apple.origin,Apple.galois_site]; rfl

lemma twist_injective (c : F.G) : Function.Injective (twist c) := by
  unfold twist
  generalize (F.surjective_proj c).choose = σ
  intro p q h
  simpa [← Apple.galois_mul] using congrArg (Apple.galois σ⁻¹) h

lemma actual_classic (h : Classic P) (c : F.G) : Classic (actual c P) := by
  intro i
  obtain ⟨p,e⟩ := h i
  rw [actual, Function.comp_apply, ← e, twist,Apple.galois_site]
  exact ⟨_,rfl⟩

@[simp] lemma twist_infinity : twist c .infinity = .infinity := rfl

lemma actual_over (hp : Over F P) (c : F.G) : Over F (actual c P) :=
  fun i => twist_over (hp i) c

@[simp] lemma actual_zero : actual c (zeroMark : Mark g) = zeroMark :=
  funext fun _ => twist_origin

lemma profile_step : (profile c I h).Step :=
  Profile.step_bar _ _ .of_discrete _

lemma profile_mono {J : Band} {t} (e : I ≤ J) (e' : h ≤ t) :
    profile c I h ≤ profile c J t := by
  intro z
  rw [profile, profile, Profile.colored, Profile.colored]
  by_cases hz : z ∈ TimeGroup.rect I.lo I.hi {c}
  · obtain ⟨⟨x,y⟩,r⟩ := TimeGroup.mem_rect.mp hz
    rw [Profile.bar_mem _ _ hz, Profile.bar_mem]
    · gcongr
    · exact TimeGroup.mem_rect.mpr ⟨⟨e.1.trans_lt x,y.trans e.2⟩,r⟩
  · rw [Profile.bar_notMem _ _ hz]
    exact Profile.nonneg ..

lemma d_pos (F : GField) : (0 : ℝ) < F.d := by exact_mod_cast F.d_pos

lemma profile_mass : (profile c I h).mass = max h 0 * I.len / F.d := by
  rw [profile, Profile.colored, Profile.mass_bar, haarProb_real_singleton, F.card_G,
    max_eq_left (sub_nonneg.mpr I.lt.le)]
  unfold FBand.len
  ring

lemma Fits.loaded (e : Fits W F I h) : Loaded W (profile c I h) :=
  ⟨profile_step, by rw [profile_mass, div_le_iff₀ (d_pos F)]; exact e.max fits_zero⟩

variable {y z : Vec g}

lemma tile_eq (hy : Pos y) :
    tile M W a c I P h y =
      span M W (profile c I h) (Rmat F (actual c P) a y) := by
  rw [tile, ite_eq_left hy]


lemma tile_empty (hy : ¬Pos y) : tile M W a c I P h y = ⊥ := by
  rw [tile, ite_eq_right hy]

lemma Depth.pos_target (hy : Depth a y) : Pos a :=
  fun i => (hy.pos i).trans_le (hy.le i)

lemma split_pad (hy : Depth a y) : Split (padIn F a y 0) := by
  filter_upwards [fit (l := 0) le_rfl hy.pos (by simpa using hy.le)] with n hn
  exact ⟨_, ins_rows hn⟩

lemma split_T (hp : Over F P) : Split (Tmat F P a) :=
  .of_forall fun _ => ⟨_, TD hp⟩

lemma split_D (hp : Over F P) : Split (Dmat F P a) :=
  .of_forall fun _ => ⟨_, DT hp⟩

lemma Split.mul {A : Coeff F a y} {B : Coeff F y z}
    (h : Split A) (h' : Split B) : Split (A *ₜ B) := by
  filter_upwards [h,h'] with n ⟨D,hD⟩ ⟨E,hE⟩
  exact ⟨E*D, by rw [cmul_apply, Matrix.mul_assoc, ← Matrix.mul_assoc (B n), hE,
    Matrix.one_mul, hD]⟩

lemma split_R (hp : Over F P) (hy : Depth a y) : Split (Rmat F P a y) :=
  (split_pad hy).mul (split_T hp)

lemma area_zero (h : ¬Pos y) : area y = 0 := by
  obtain ⟨i,e⟩ := not_forall.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_right (not_lt.mp e))

variable [Powered M]

lemma rect_rank (e : Fits W F I h) :
    rk (rect M W a c I h) = area a * (max h 0 * I.len) := by
  rw [rect, slot_rank e.loaded, profile_mass]
  have := d_pos F
  field_simp

lemma rect_mono {J : Band} {t} (e : I ≤ J) (e' : h ≤ t) :
    rect M W a c I h ≤ rect M W a c J t :=
  slot_mono profile_step profile_step (profile_mono e e')

lemma rect_bot (hh : h ≤ 0) : rect M W a c I h = ⊥ := by
  refine (eq_rank bot_le ?_).symm
  rw [rect_rank (fits_zero.mono hh), max_eq_right hh, zero_mul, mul_zero, Sb.rk_bot]

lemma tile_le_rect : tile M W a c I P h y ≤ rect M W a c I h := by
  unfold tile
  split
  · exact span_le profile_step
  · exact bot_le

lemma tile_bot (hh : h ≤ 0) : tile M W a c I P h y = ⊥ :=
  bot_unique (tile_le_rect.trans (rect_bot hh).le)

lemma tile_base {J : Band} {t} (e : I ≤ J) (e' : h ≤ t) :
    tile M W a c I P h y ≤ tile M W a c J P t y := by
  unfold tile
  split
  · exact span_mono profile_step profile_step (profile_mono e e')
  · exact le_rfl

lemma tile_rank (hp : Over F P) (hy : y ≤ a) (e : Fits W F I h) :
    rk (tile M W a c I P h y) = area y * (max h 0 * I.len) := by
  by_cases d : Pos y
  · have d' : Depth a y := ⟨d,hy⟩
    have p := actual_over hp c
    rw [tile_eq d, (split_R p d').rank e.loaded (safe_R p d'), profile_mass]
    have := d_pos F
    field_simp
  · rw [tile_empty d, Sb.rk_bot, area_zero d, zero_mul]

lemma tile_full (hp : Over F P) (e : Fits W F I h) :
    tile M W a c I P h a = rect M W a c I h :=
  eq_rank tile_le_rect (by rw [tile_rank hp le_rfl e, rect_rank e])

/-- Support in a rectangle (in Taylor coordinates) suffices. -/
lemma span_le_tile {B : Coeff F z a}
    (hp : Over F P) (hy : Depth a y) (e : Fits W F I h)
    (hB : Safe B) (s : ∀ᶠ n in U.f, On (actual c P) y (B n)) :
    span M W (profile c I h) B ≤ tile M W a c I P h y := by
  have p := actual_over hp c
  have ok : Safe ((B *ₜ Dmat F (actual c P) a) *ₜ tr (padIn F a y 0)) :=
    (hB.mul (safe_D p hy.pos_target)).mul (safe_pad _).tr
  rw [tile_eq hy.pos]
  refine le_trans (span_congr ?_).le (span_mul_le e.loaded ok (safe_R p hy))
  exact s.mono fun _ hn => (hn.eq p).symm

lemma tile_compare {Q : Mark g} (hp : Over F P) (hq : Over F Q) (he : Fits W F I h)
    (hy : y ≤ z) (hz : z ≤ a) (eq : ∀ i, P i ≠ Q i → z i = a i) :
    tile M W a c I P h y ≤ tile M W a c I Q h z := by
  by_cases d : Pos y
  · have d' : Depth a y := ⟨d,hy.trans hz⟩
    rw [tile_eq d]
    apply span_le_tile hq ⟨fun i => (d i).trans_le (hy i), hz⟩ he (safe_R (actual_over hp c) d')
    filter_upwards [sub d.le hy] with n hn
    intro x j hj i
    by_cases hi : P i = Q i
    · rw [Rmat, rows, Matrix.mul_assoc, Matrix.mul_apply] at hj
      obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
      obtain ⟨e,f⟩ := mul_ne_zero_iff.mp hk
      rw [← change_same (actual_over hq c) f (congrArg (twist c) hi)]
      exact (in_zero_iff.mp (ins_in e) i).trans (hn i)
    · rw [eq i hi]
      exact Nat.le_of_lt_succ (j i).isLt
  · rw [tile_empty d]
    exact bot_le

lemma tile_mono (hp : Over F P) (e : Fits W F I h) (hy : y ≤ z) (hz : z ≤ a) :
    tile M W a c I P h y ≤ tile M W a c I P h z :=
  tile_compare hp hp e hy hz fun _ ne => (ne rfl).elim

open Filter _root_.Topology

/-- The tiles with strictly smaller age and strictly smaller depths already span. -/
lemma tile_dense {X : Cut M W a F} (hp : Over F P) (e : Fits W F I h) (hy : y ≤ a)
    (hx : ∀ t z, 0 < t → t < h → Pos z → (∀ i, z i < y i) → tile M W a c I P t z ≤ X) :
    tile M W a c I P h y ≤ X := by
  by_cases d : Pos y
  · rcases le_or_gt h 0 with hh|hh
    · rw [tile_bot hh]
      exact bot_le
    rw [← inf_eq_left]
    refine eq_rank inf_le_left ?_
    rw [tile_rank hp hy e, area_eq d.le]
    have tt : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    have ht :=
      (tendsto_finsetProd Finset.univ (fun i _ => tt.mul_const (y i))).mul
        (((tt.mul_const h).max (tendsto_const_nhds (x := 0))).mul_const I.len)
    simp only [one_mul] at ht
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t ht
    have th : t*h < h := mul_lt_of_lt_one_left hh ht.2
    let z : Vec g := fun i => t * y i
    have p : Pos z := fun i => mul_pos ht.1 (d i)
    have le (i) : z i < y i := mul_lt_of_lt_one_left (d i) ht.2
    have les : z ≤ y := fun i => (le i).le
    change (∏ i, z i) * _ ≤ _
    rw [← area_eq p.le]
    calc _ = rk (tile M W a c I P (t*h) z) :=
            (tile_rank hp (les.trans hy) (e.mono th.le)).symm
         _ ≤ _ := rk_mono <| le_inf
            ((tile_base le_rfl th.le).trans (tile_mono hp e les hy))
            (hx _ _ (mul_pos ht.1 hh) th p le)
  · rw [tile_empty d]
    exact bot_le

lemma tile_closed {f : Vec g → ℝ} (hp : Over F P) (e : Fits W F I h)
    (d : Depth a y) (le : h ≤ f y) :
    tile M W a c I P h y ≤ low M W a c I P f :=
  tile_dense hp e d.le fun _ _ ht ht' _ g =>
    (tile_mono hp (e.mono ht'.le) (fun i => (g i).le) d.le).trans
      (tile_le_low d ht (ht'.trans_le le))

lemma pit_rect (hp : Over F P) (ha : Pos a) (e : Fits W F I h) :
    pit M W a c I P 0 h = rect M W a c I h := by
  refine le_antisymm (pit_le.mpr fun _ _ _ _ hx =>
    tile_le_rect.trans (rect_mono le_rfl (by simpa using hx.le))) ?_
  rw [← tile_full hp e]
  exact tile_closed hp e (depth_self ha) (by simp)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
