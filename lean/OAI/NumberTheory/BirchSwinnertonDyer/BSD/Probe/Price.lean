module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Integral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Tau
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.RAb.StarExact

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.Probe.Stone.Privacy

open P3.Zoom RAb Real
variable {P : Probe.{0}} {B : P.Stone} {q S T : B.Privacy} {r s v d : ℝ}

/-! ## Base -/

lemma splitPrice (hs : S.Width q d) (ht : q ≤ T) (n k : ℕ) :
    h (q.together S T ℤ ⊓ (⊤ : B.Privacy).ibox q n)
      (S.ibox q k + T.ibox q (n+k)) ≤
        ENNReal.ofReal (d * log (1 + n / (k+1:ℝ))) := by
  refine le_trans ?_ (splitCost hs ht (splitsMod_together S T q) n k)
  conv_rhs => rw [← h_inf_of_le inf_le_right]
  apply h_anti_right
  rintro U x ⟨hx,hsum⟩
  rw [Part.add_apply] at hsum ⊢
  apply hsum.mono
  rintro V a ⟨y,z,hy,hz,e⟩
  refine ⟨y,z,hy,?_,e⟩
  rw [ibox,← top_inf_eq T,← box_inf_group ht]
  refine ⟨?_,hz⟩
  change (⊤ : B.Privacy).ibox q _ z
  rw [eq_sub_iff_add_eq'.mpr e,← ibox_sub_ibox]
  exact Part.mem_sub (Part.res _ a hx) (Part.mono_mem (box_mono le_top le_rfl) hy)

local notation "Ω" => (⊤ : B.Privacy)
abbrev loupe (S q : B.Privacy) := S.lens q τ

def binStar (q S T : B.Privacy) :=
  P3.Zoom.transfer fun _ => q.together S T ℤ

lemma starPrice (hs : S.Width q d) (ht : q ≤ T) (hr : 0 ≤ r) (hv : 0 < v) :
    h (binStar q S T ⊓ ((Ω).loupe q).cut r)
      ((S.loupe q).cut v + (T.loupe q).cut (r+v)) ≤ ENNReal.ofReal (d * log (1+r/v)) := by
  rw [Net.cut_zoom,Net.cut_zoom,Net.cut_zoom]
  unfold binStar P3.Zoom.transfer
  rw [← Part.star_add,← Part.star_inf,h_star,Up.scale_one]
  have lim (f : ℕ → ℝ≥0∞) : Tendsto f F (𝓝 (Filter.limUnder F f)) := (F.map f).le_nhds_lim
  apply le_of_tendsto' (lim _)
  intro i
  rw [cut_cub,cut_cub,cut_cub]
  have a := τ.cast_pos i
  have rn := Nat.floor_le (mul_nonneg hr a.le)
  have k : ⌊r*τ i⌋₊ + ⌊v*τ i⌋₊ ≤ ⌊(r+v)*τ i⌋₊ := by
    apply Nat.le_floor; rw [Nat.cast_add,add_mul]
    exact add_le_add rn (Nat.floor_le (by positivity))
  refine (h_anti_right _ (add_le_add le_rfl (ibox_mono _ _ k))).trans ((splitPrice hs ht ..).trans ?_)
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (log_le_log (by positivity) (add_le_add le_rfl ?_)) hs.nonneg)
  rw [← mul_div_mul_right r v a.ne']
  gcongr
  exact (Nat.lt_floor_add_one _).le

/-! ## Passage to real -/

abbrev lab (S q : B.Privacy) := S.up.RGroup q.up

def tip (q : B.Privacy) : ((Ω).loupe q).D ⟶ q.up.WR :=
  ((Ω).loupe q).π ≫ asReal le_top large

variable {X Y : (P3.Zoom.Star (q.W ℤ)).Part}

def passTo (X : (P3.Zoom.Star (q.W ℤ)).Part) :=
  (X.preimage ((Ω).loupe q).inc).image (tip q)

lemma h_passTo : h (passTo X) (passTo Y) ≤ h X Y :=
  le_trans (h_image_le ..) (h_preimage_le ..)

lemma passTo_mono (k : X ≤ Y) : passTo X ≤ passTo Y :=
  Part.image_mono _ (Part.preimage_mono _ k)

lemma passTo_add (hx : X ≤ ((Ω).loupe q).hull.part) (hy : Y ≤ ((Ω).loupe q).hull.part) :
    passTo (X + Y) = passTo X + passTo Y := by
  have ex := inf_eq_right.mpr hx
  have ey := inf_eq_right.mpr hy
  rw [← ex,← ey]
  rw [Subobject.part,← Part.image_preimage,← Part.image_preimage,← Part.image_add]
  simp only [passTo,Net.inc,Part.preimage_image_of_mono]
  rw [Part.image_add]

lemma passTo_filter (hr : 0 ≤ r) (k : r < s) :
    passTo X ⊓ q.up.Rball r ≤ passTo (X ⊓ ((Ω).loupe q).cut s) := by
  rw [passTo,passTo,← Part.image_inf_preimage,Part.preimage_inf]
  refine Part.image_mono _ (inf_le_inf le_rfl ?_)
  rw [tip,Part.preimage_comp,asReal_pre _ _ hr]
  exact Net.pre_le _ hr k

lemma loupe_top (S q : B.Privacy) (r) :
    (S.loupe q).cut r ≤ ((Ω).loupe q).cut r :=
  Part.star_mono fun _ => box_mono le_top le_rfl

lemma passTo_cut (hr : 0 ≤ r) :
    passTo ((S.loupe q).cut r) ≤ q.up.Rball r := by
  refine (passTo_mono (loupe_top ..)).trans ?_
  rw [passTo,Part.image_le_iff_le_preimage,tip,Part.preimage_comp,asReal_pre _ _ hr]
  exact Net.le_pre ..

lemma hull_top (S q : B.Privacy) :
    (S.loupe q).hull.part ≤ ((Ω).loupe q).hull.part := by
  rw [Net.hull_part,Net.hull_part]
  exact iSup_mono (loupe_top _ _)

lemma passTo_hull (e : q ≤ S) :
    passTo (S.loupe q).hull.part = (S.lab q).part := by
  have t := (sends_incl q (le_top (a := S))).zoom τ
  have h : t.dMap ≫ ((Ω).loupe q).inc = (S.loupe q).hull.arrow := by
    simpa [transferMap] using t.left
  rw [passTo,Subobject.part,← h,Part.image_comp,Part.preimage_image_of_mono,
    ← Part.image_comp,tip,← t.right_assoc,naturality e large le_top,Part.image_comp,
    asReal,Part.image_comp,Part.image_top,Part.image_top]
  rfl

lemma passTo_lab (e : q ≤ S) :
    passTo ((S.loupe q).cut r) ≤ (S.lab q).part :=
  (passTo_mono (Net.cut_le ..)).trans_eq (passTo_hull e)

lemma hull_bin (S q : B.Privacy) :
    (S.loupe q).hull.part ≤ P3.Zoom.transfer (fun _ => (S.group q ℤ).part) := by
  rw [Net.hull_part]
  exact iSup_le fun _ => Part.star_mono fun _ => box_le_group _

lemma passTo_bin (e : q ≤ S) (w : q ≤ T) :
    (S.lab q).part + (T.lab q).part ≤ passTo (binStar q S T) := by
  rw [← passTo_hull e,← passTo_hull w,← passTo_add (hull_top ..) (hull_top ..)]
  unfold binStar P3.Zoom.transfer together
  rw [Part.star_add]
  exact passTo_mono (add_le_add (hull_bin ..) (hull_bin ..))

lemma realPrice (e : q ≤ S) (w : q ≤ T) (hs : S.Width q d) (hr : 0 ≤ r) (hv : 0 < v) :
    h (((S.lab q).part + (T.lab q).part) ⊓ q.up.Rball r)
      (((S.lab q).part ⊓ q.up.Rball v) + (T.lab q).part) ≤ ENNReal.ofReal (d * log (1+r/v)) := by
  have cont : ContinuousAt (fun s => d * log (1+s/v)) r := by fun_prop (disch := positivity)
  apply ge_of_tendsto (ENNReal.tendsto_ofReal (cont.tendsto.mono_left nhdsWithin_le_nhds)
    : Tendsto _ (𝓝[>] r) _)
  filter_upwards [self_mem_nhdsWithin] with s (k : r < s)
  refine le_trans (h_mono ?_ ?_) (h_passTo.trans (starPrice hs w (hr.trans k.le) hv))
  · exact (inf_le_inf (passTo_bin e w) le_rfl).trans (passTo_filter hr k)
  · rw [passTo_add ((Net.cut_le ..).trans (hull_top ..)) ((Net.cut_le ..).trans (hull_top ..))]
    exact add_le_add (le_inf (passTo_lab e) (passTo_cut hv.le)) (passTo_lab w)

end BSD.Probe.Stone.Privacy

namespace BSD.Probe
open RAb

variable {P : Probe.{0}} {X Y : P.RAb} {S T : Subobject Y}

/-- Read the first component via uniqueness. -/
lemma pre_split (apart : S ⊓ T = ⊥) (g f : X ⟶ Y)
    (h₁ : imageSubobject f ≤ S) (h₂ : imageSubobject (g-f) ≤ T) (U : Y.Part) :
    ((S.part ⊓ U) + T.part).preimage g = U.preimage f := by
  rw [← Subobject.part_le_iff,Subobject.part_image,Part.image_le_iff] at h₁ h₂
  apply le_antisymm
  · intro A x hx
    rw [Part.preimage_apply,Part.add_apply] at hx
    apply Part.of_loc
    apply hx.mono
    rintro B a ⟨y,z,⟨hy,k⟩,hz,e⟩
    rw [g.natural] at e
    rw [Part.preimage_apply]
    suffices f (X.res a x) = y by rwa [this]
    rw [← sub_eq_zero, ← Part.bot_apply, ← Subobject.part_bot, ← apart,Subobject.part_inf]
    constructor
    · exact S.isGroup_part.sub (h₁ (Part.top_apply _)) hy
    · have h := h₂ (Part.top_apply (X.res a x))
      simp [← e] at h
      convert T.isGroup_part.sub hz h using 1
      abel
  intro A x hx
  have fy : (S.part ⊓ U) (f x) := ⟨h₁ (Part.top_apply _),hx⟩
  rw [Part.preimage_apply]
  simpa using Part.mem_add fy (h₂ (Part.top_apply x))

lemma h_pre_split (apart : S ⊓ T = ⊥) (g f : X ⟶ Y)
    (h₁ : imageSubobject f ≤ S) (h₂ : imageSubobject (g-f) ≤ T) (A U : Y.Part) :
    h (A.preimage g) (U.preimage f) ≤
      h ((S.part + T.part) ⊓ A) ((S.part ⊓ U) + T.part) := by
  have sum := pre_split apart g f h₁ h₂ ⊤
  rw [← pre_split apart g f h₁ h₂,
    show A.preimage g = ((S.part + T.part) ⊓ A).preimage g by
      rw [inf_top_eq,Part.preimage_top] at sum
      rw [Part.preimage_inf,sum,top_inf_eq]]
  exact h_preimage_le ..

end BSD.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
