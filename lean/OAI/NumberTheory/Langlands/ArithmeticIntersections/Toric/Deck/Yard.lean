module
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.RankHomScore

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Tie
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Spread
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Score
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Rect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Pavement.Cell

/-!
# Pavement per color, with markers in an extension field
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck

open ArithmeticGeometry.Langlands Langlands
open Axis First _root_.NumberField
open scoped Langlands.Ac

open Pave Mixed
variable {g : ℕ} {τ : PlaceTower} {F : GField}
variable {M : Press g τ} {W : Width g} {a : Vec g} {c : F.G} {I : Band} {h : ℝ} {P : Mark g}

def blk (I : Band) (h : ℝ) : Block := ⟨I.lo, I.len, h⟩

@[simp] lemma blk_weak :
    (blk I h).Weak (W.w * F.d) ↔ 0 ≤ h ∧ Fits W F I h := by
  constructor
  · exact fun hb => ⟨hb.h_nonneg,(mul_comm ..).trans_le hb.fits⟩
  · exact fun ⟨hu,f⟩ => ⟨I.len_pos.le,hu,I.len_le,(mul_comm ..).trans_le f⟩

@[simp] lemma blk_good :
    (blk I h).Good (W.w * F.d) ↔ 0 < h ∧ Fits W F I h := by
  constructor
  · exact fun hb => ⟨hb.h_pos,(mul_comm ..).trans_le hb.fits⟩
  · exact fun ⟨hu,f⟩ => ⟨I.len_pos,hu,I.len_le,(mul_comm ..).trans_le f⟩

lemma to_blk {b : Block} (l : 0 < b.ℓ) (s : b.ℓ ≤ 0.54) : ∃ I h, b = blk I h := by
  refine ⟨⟨b.x,b.x+b.ℓ,by linarith,by linarith⟩, b.h,?_⟩
  simp [blk,FBand.len]

lemma blk_profile : (blk I h).profile c = profile c I h := by
  simp [Block.profile,blk,FBand.len,profile]

abbrev Point (F : GField) := {p : Apple // p.Over F}
abbrev markOf (p : Fin g → Point F) : Mark g := fun i => p i

lemma markOver (p : Fin g → Point F) : Over F (markOf p) :=
  fun i => (p i).2

instance : Nontrivial (Point F) :=
  ⟨⟨⟨.origin,Apple.over_origin⟩, ⟨.infinity,Apple.over_infinity⟩,by intro h; cases h⟩⟩

variable {K : GField} {e : F ≤ K}

def yard (M : Press g τ) (W : Width g) (a : Vec g) (e : F ≤ K) (c : F.G) :
    Pavement (Fin g) (Point K) (Cut M W a K) where
  rect b := slot M W a (refineSlot e (b.profile c))
  jet b i p y :=
    if h : 0 < b.ℓ ∧ b.ℓ ≤ 0.54 then
      let I : Band := ⟨b.x,b.x+b.ℓ,by linarith [h.1],by linarith [h.2]⟩
      (fiber e c).sup (strip M W a · I b.h i p (a i*y))
    else ⊥

variable {i : Fin g} {p : Point K} {b : Block} {x : ℝ}
lemma yard_jet :
    (yard M W a e c).jet (blk I h) i p x =
      (fiber e c).sup (strip M W a · I h i p (a i*x)) := by
  simp [yard,blk,I.len_pos,I.len_le]
  simp [FBand.len]

lemma yard_jet_bot (hb : b.ℓ = 0) :
    (yard M W a e c).jet b i p x = ⊥ := by simp [yard,hb]

variable [Powered M]
lemma yard_rect :
    (yard M W a e c).rect (blk I h) = (fiber e c).sup (rect M W a · I h) := by
  rw [rect_group, braid_fiber, ← blk_profile]
  rfl

lemma morph (ha : Pos a) (hw : 0 < W.w) : MorphP (slot (F := K) M W a) W.w where
  w_pos := hw
  rk_pos := by
    rw [M.mass]
    exact mul_pos (mul_pos (area_pos ha) (d_pos K)) hw
  sup := slot_sup
  rank hf := by
    rw [slot,(power M).slot_rank hf,M.mass]
    field_simp

lemma yard_ok (ha : Pos a) (hw : 0 < W.w) :
    RectOK (W.w * F.d) (yard M W a e c).rect :=
  ((morph (K := K) (M := M) ha hw).pull (GField.surjective_res e)).rect c

lemma yard_rect_bot (ha : Pos a) (hw : 0 < W.w)
    (hb : b.Weak (W.w * F.d)) (z : b.ℓ = 0) :
    (yard M W a e c).rect b = ⊥ := by
  refine (eq_rank bot_le ?_).symm
  rw [(yard_ok ha hw).rank hb,z]
  simp

lemma Fits.ascend (f : Fits W F I h) (e : F ≤ K) :
    Fits W K I h :=
  ((Bundle_fiber (e := e) (c := 1)).mpr f).fits fiber_nonempty


lemma rank_rowsum {L α β : Type*} [CompleteLattice L] [Ranked L] [CutOK L] [Fintype β]
    {s : Finset α} {r : α → L} (ind : s.SupIndep r)
    {v : β → α → L} (hv : ∀ i j, v j i ≤ r i)
    (hi : ∀ i ∈ s, iSupIndep fun j => v j i) :
    rk (⨆ j, s.sup (v j)) = ∑ j, rk (s.sup (v j)) := by
  have eq : (⨆ j, s.sup (v j)) = s.sup fun i => ⨆ j, v j i := by
    simp_rw [Finset.sup_eq_iSup]
    rw [iSup_comm]
    exact iSup_congr fun i => iSup_comm
  rw [eq, (ind.mono fun i _ => iSup_le (hv i)).rk_sup CutOK.rk_bot]
  simp_rw [(ind.mono fun i _ => hv i _).rk_sup CutOK.rk_bot]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i h => (hi i h).rk_iSup

lemma mul_clip (ha : Pos a) {y : Vec g} (hy : y ≤ 1) : a*y ≤ a :=
  fun i => mul_le_of_le_one_right (ha i).le (hy i)


lemma yard_rank (ha : Pos a) (f : Fits W F I h) (s : Fin g → Point K) {y : Vec g}
    (hy : y ∈ Set.Icc 0 1) :
    let t := (fiber e c).sup (tile M W a · I (markOf s) h (a*y))
    t ≤ (yard M W a e c).tile (blk I h) s y ∧
    rk t = rk ((yard M W a e c).rect (blk I h)) * ∏ i, y i := by
  simp only [Pavement.tile,yard_rect,yard_jet]
  have le := mul_clip ha hy.2
  constructor
  · refine le_inf (Finset.sup_mono_fun fun _ _ => tile_le_rect)
      (le_iInf fun i => Finset.sup_mono_fun fun _ _ => ?_)
    apply tile_compare (markOver s) (flag_over (s i).2) (f.ascend e) _
      (notch_le (le i))
    · intro j
      by_cases eq : j = i <;> simp [eq,notch,markOf,flag]
    · intro j
      by_cases eq : j = i
      · subst j; simp [notch]
      · simpa [notch,eq] using le j
  · have hI := (Bundle_fiber (e := e) (c := c)).mpr f
    rw [((hI.indep (M := M)).mono (fun _ _ => tile_le_rect)).rk_sup (Sb.rk_bot _),
      hI.indep.rk_sup (Sb.rk_bot _), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tile_rank (markOver s) le (f.ascend e),rect_rank (f.ascend e),mul_right_comm]
    congr 1
    rw [area,area,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by
      simp [max_eq_left (mul_nonneg (ha j).le (hy.1 j)), (ha j).le]

variable [BoxBranchAPI]
lemma yard_valid (ha : Pos a) (hw : 0 < W.w) : (yard M W a e c).Valid (W.w * F.d) where
  toRectOK := yard_ok ha hw
  sites := inferInstance
  jet_one {b} hb i p := by
    rcases hb.ℓ_nonneg.eq_or_lt with z|l
    · rw [yard_rect_bot ha hw hb z.symm,yard_jet_bot z.symm]
    obtain ⟨I,h,rfl⟩ := to_blk l hb.short
    simp_rw [yard_jet,mul_one,strip,notch_self,
      tile_full (flag_over p.2) ((blk_weak.mp hb).2.ascend e),yard_rect]
  jet_mono {b d} hb hd le i p u v _ hu hv := by
    rcases hb.ℓ_nonneg.eq_or_lt with z|l
    · rw [yard_jet_bot z.symm]; exact bot_le
    have p₁ := (Set.Ioc_subset_Ioc_iff (show b.x < b.x + b.ℓ by linarith)).mp le.1
    obtain ⟨I,h,rfl⟩ := to_blk l hb.short
    obtain ⟨J,t,rfl⟩ := to_blk (by linarith [p₁.1,p₁.2]) hd.short
    simp [blk,FBand.len] at p₁
    rw [yard_jet,yard_jet]
    exact Finset.sup_mono_fun fun _ _ => (tile_base p₁.symm le.2).trans
      (strip_mono p.2 ((blk_weak.mp hd).2.ascend e)
        (mul_le_mul_of_nonneg_left hu (ha i).le) (mul_le_of_le_one_right (ha i).le hv))
  jet_direct {b} hb i α _ s hs t ht le := by
    rcases hb.ℓ_nonneg.eq_or_lt with z|l
    · simp [yard_jet_bot z.symm]
    obtain ⟨I,h,rfl⟩ := to_blk l hb.short
    have f := (blk_weak.mp hb).2
    simp_rw [yard_jet]
    refine rank_rowsum (Bundle_fiber.mpr f).indep (fun _ _ => strip_le) (fun _ _ => ?_)
    refine strip_indep ha (fun j => (s j).2)
      (Subtype.val_injective.comp hs) (fun j => mul_nonneg (ha i).le (ht j)) ?_ (f.ascend e)
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (ha i).le le
  rank_le_tile {b} hb s y hy := by
    rcases hb.ℓ_nonneg.eq_or_lt with z|l
    · simp [Pavement.tile,yard_rect_bot ha hw hb z.symm]
    obtain ⟨I,h,rfl⟩ := to_blk l hb.short
    rw [← (yard_rank ha (blk_weak.mp hb).2 s hy).2]
    exact rk_mono (yard_rank ha (blk_weak.mp hb).2 s hy).1

lemma yard_tile (ha : Pos a) (hw : 0 < W.w) (hh : 0 ≤ h) (f : Fits W F I h)
    (s : Fin g → Point K) {y} (hy : y ∈ Set.Icc 0 1) :
    (yard M W a e c).tile (blk I h) s y =
      (fiber e c).sup (tile M W a · I (markOf s) h (a*y)) := by
  refine (eq_rank (yard_rank ha f s hy).1 ?_).symm
  rw [(yard_rank ha f s hy).2, (yard_valid ha hw).rk_tile (blk_weak.mpr ⟨hh,f⟩) s hy]

def slope (h : ℝ) (a r : Vec g) : Vec g := fun i => h * r i / a i
def ratio (h : ℝ) (a k : Vec g) : Vec g := fun i => k i * a i / h

variable {r k : Vec g}

section
omit [BoxBranchAPI]
lemma slope_nonneg (hh : 0 < h) (ha : Pos a) (hr : 0 ≤ r) : 0 ≤ slope h a r :=
  fun i => div_nonneg (mul_nonneg hh.le (hr i)) (ha i).le

lemma ratio_nonneg (hh : 0 < h) (ha : Pos a) (hk : 0 ≤ k) : 0 ≤ ratio h a k :=
  fun i => div_nonneg (mul_nonneg (hk i) (ha i).le) hh.le

lemma slope_ratio (hh : 0 < h) (ha : Pos a) (k) : slope h a (ratio h a k) = k := by
  ext i
  have := ha i
  unfold slope ratio
  field_simp

lemma slope_lt (hh : 0 < h) (ha : Pos a) {t u y} :
    t < affine h r u y ↔ u < h*(1-t) - slope h a r ⬝ᵥ (a*y) := by
  have eq : slope h a r ⬝ᵥ (a*y) = h * ∑ i, r i * y i := by
    rw [dotProduct,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := ha i
    rw [slope, Pi.mul_apply]
    field_simp
  rw [eq,affine,lt_sub_comm,sub_right_comm,lt_sub_comm,div_lt_iff₀ hh]
  ring_nf
end

lemma yard_gt (ha : Pos a) (hw : 0 < W.w) (hh : 0 < h) (f : Fits W F I h)
    (s : Fin g → Point K) (hr : 0 ≤ r) {t} (ht : 0 ≤ t) :
    ((yard M W a e c).simplex (blk I h) s r).gt t =
      (fiber e c).sup (pit M W a · I (markOf s) (slope h a r) (h*(1-t))) := by
  apply le_antisymm
  · refine Pavement.simplex_gt_le _ ht (fun u hu y hy l => ?_)
    change (yard ..).tile (blk I u) s y ≤ _
    rw [yard_tile ha hw hu.1 (f.mono hu.2) s hy]
    refine Finset.sup_mono_fun fun d _ => ?_
    rcases hu.1.eq_or_lt with z|z
    · rw [tile_bot z.ge]; exact bot_le
    by_cases p : Pos (a*y)
    · exact tile_le_pit ⟨p,mul_clip ha hy.2⟩ z ((slope_lt hh ha).mp l)
    rw [tile_empty p]; exact bot_le
  refine Finset.sup_le fun d hd => pit_le.mpr fun y dy u hu l => ?_
  have m := dy.dot (slope_nonneg hh ha hr)
  have le : u ≤ h := by nlinarith
  have hy : y/a ∈ Set.Icc 0 1 :=
    ⟨fun i => div_nonneg (dy.pos i).le (ha i).le,
      fun i => (div_le_one (ha i)).mpr (dy.le i)⟩
  have eq : a*(y/a) = y := by
    ext i
    simp only [Pi.mul_apply,Pi.div_apply,mul_div_cancel₀ _ (ha i).ne']
  have l' : t < affine h r u (y/a) := by rwa [slope_lt hh ha,eq]
  apply le_trans (b := (yard M W a e c).tile (blk I u) s (y/a))
  · rw [yard_tile ha hw hu.le (f.mono le) s hy, eq]
    exact Finset.le_sup (f := (tile M W a · I (markOf s) u y)) hd
  · exact ((yard M W a e c).tile_le_simplex (b := blk I h) hr s
      ⟨hu.le,le⟩ hy).trans (Score.ge_le_gt _ l')

abbrev homeYard (M : Press g τ) (W : Width g) (a : Vec g) (c : F.G) := yard M W a le_rfl c

omit [BoxBranchAPI] in
lemma fiber_self : fiber le_rfl c = {c} := by ext; simp

lemma home_gt (ha : Pos a) (hw : 0 < W.w) (hh : 0 < h) (f : Fits W F I h)
    (s : Fin g → Point F) (hr : 0 ≤ r) {t} (ht : 0 ≤ t) :
    ((homeYard M W a c).simplex (blk I h) s r).gt t =
      pit M W a c I (markOf s) (slope h a r) (h*(1-t)) := by
  rw [homeYard,yard_gt ha hw hh f s hr ht,fiber_self,Finset.sup_singleton]

omit [BoxBranchAPI] in
lemma gt_neg {L : Type*} [CompleteLattice L] {X : Score L} (hx : 0 ≤ X) {t} (h : t < 0) :
    X.gt t = ⊤ :=
  top_unique (le_trans ((show ⊤ ≤ (Score.constant 0 : Score L).ge 0 by simp [Score.constant]).trans
    (hx 0)) (X.ge_le_gt h))

lemma cone_home (ha : Pos a) (hw : 0 < W.w) (hh : 0 < h) (f : Fits W F I h)
    (s : Fin g → Point F) (hk : 0 ≤ k) :
    cone M W a c I (markOf s) k h =
      ((homeYard M W a c).simplex (blk I h) s (ratio h a k)).scale h := by
  refine Score.ext_gt fun t => ?_
  rw [Score.gt_scale _ hh]
  rcases lt_or_ge t 0 with ht|ht
  · rw [gt_neg cone_nonneg ht,
      gt_neg (Pavement.simplex_inRange ..).1 (div_neg_of_neg_of_pos ht hh)]
  rw [cone_gt hk ht,
    home_gt ha hw hh f s (ratio_nonneg hh ha hk) (div_nonneg ht hh.le),
    slope_ratio hh ha,mul_sub,mul_one,mul_div_cancel₀ _ hh.ne']

def extendPoint (e : F ≤ K) (p : Point F) : Point K := ⟨p.1,p.2.mono e⟩

lemma up_home (D : M.Album e)
    (ha : Pos a) (hw : 0 < W.w) (hb : b.Good (W.w * F.d))
    (s : Fin g → Point F) (hr : 0 ≤ r) :
    (up D).mapScore ((homeYard M W a c).simplex b s r) =
      (yard M W a e c).simplex b (extendPoint e ∘ s) r := by
  obtain ⟨I,h,rfl⟩ := to_blk hb.ℓ_pos hb.short
  obtain ⟨hh,f⟩ := blk_good.mp hb
  refine Score.ext_gt fun t => ?_
  rw [RankHom.gt_mapScore]
  rcases lt_or_ge t 0 with ht|ht
  · rw [gt_neg (Pavement.simplex_inRange ..).1 ht,gt_neg (Pavement.simplex_inRange ..).1 ht]
    simp
  rw [home_gt ha hw hh f s hr ht,yard_gt ha hw hh f _ hr ht,up_pit D (markOver s),
    Finset.sup_eq_iSup, ← coe_fiber]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
