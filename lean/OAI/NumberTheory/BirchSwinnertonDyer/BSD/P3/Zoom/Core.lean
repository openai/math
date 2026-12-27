module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.GaugeQuotient
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.RAb.Part.StarPart
public import OAI.NumberTheory.BirchSwinnertonDyer.ProbeSubobject
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.MapsTo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Up.UpSat

@[expose] public section

noncomputable section

/-! Abstract operations on a filtration by balls. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Zoom

open Probe Probe.RAb Vol

variable {P : Probe.{0}} {L : P.RAb}

abbrev F : Ultrafilter ℕ := hyperfilter ℕ

lemma cofinal : (F : Filter ℕ) ≤ atTop := Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite

/-- Transfer on this saturation. -/
abbrev Star (L : P.RAb) : P.up.RAb := RAb.star F _ fun _ => L

abbrev transfer (A : ℕ → L.Part) : (Star L).Part := Part.star F _ A

abbrev transferMap {K : P.RAb} (f : ℕ → (L ⟶ K)) : Star L ⟶ Star K := starMap F _ f

@[ext] structure Scale where
  val : ℕ → ℕ
  pos (i) : 0 < val i

instance : CoeFun Scale (fun _ => ℕ → ℕ) := ⟨Scale.val⟩

instance : CommMonoid Scale where
  one := ⟨1,fun _ => Nat.one_pos⟩
  mul a b := ⟨a.val * b.val,fun i => mul_pos (a.pos i) (b.pos i)⟩
  mul_assoc a b c := Scale.ext (mul_assoc a.val b.val c.val)
  one_mul a := Scale.ext (one_mul a.val)
  mul_one a := Scale.ext (mul_one a.val)
  mul_comm a b := Scale.ext (mul_comm a.val b.val)

@[simp] lemma one_apply (i : ℕ) : (1 : Scale) i = 1 := rfl
@[simp] lemma mul_apply (a b : Scale) (i : ℕ) : (a*b) i = a i * b i := rfl

def Scale.Large (s : Scale) : Prop := Tendsto (fun i => (s i : ℝ)) F atTop

def τ : Scale := ⟨fun i => i+1, Nat.succ_pos⟩

lemma large : τ.Large :=
  tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).mono_left cofinal)

/-- A filtration by symmetric balls with triangle inequality, possibly
on a subgroup. By convention radius zero gives just the zero point
(not necessarily right continuous). -/
structure Net (L : P.RAb) where
  cut : ℝ → L.Part
  mono : Monotone cut
  zero : cut 0 = ⊥
  neg (r : ℝ) : -cut r = cut r
  add {r s : ℝ} : 0 ≤ r → 0 ≤ s → cut r + cut s ≤ cut (r+s)

namespace Net

variable (N : Net L) {r s : ℝ}

def Homog : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ {r : ℝ}, 0 < r →
    (N.cut (r*n)).preimage (n • 𝟙 L) = N.cut r

lemma nonpos (h : r ≤ 0) : N.cut r = ⊥ :=
  bot_unique ((N.mono h).trans_eq N.zero)

lemma can_add (r s : ℝ) :
    N.cut r + N.cut s ≤ N.cut (max r 0 + max s 0) :=
  (add_le_add (N.mono (le_max_left ..)) (N.mono (le_max_left ..))).trans
    (N.add (le_max_right ..) (le_max_right ..))

lemma hull_group : (⨆ r, N.cut r).IsGroup := by
  refine .of_eq (le_antisymm ?_ (Part.le_add_l ..)) ?_
  · simp_rw [Part.iSup_add,Part.add_iSup]
    exact iSup_le fun _ => iSup_le fun _ => (N.can_add ..).trans (le_iSup ..)
  · simp [Part.neg_iSup,N.neg]

def hull : Subobject L := N.hull_group.subobject

lemma hull_part : N.hull.part = ⨆ r, N.cut r := N.hull_group.part_subobject

abbrev D := (N.hull : P.RAb)

abbrev inc : N.D ⟶ L := N.hull.arrow

lemma cut_le (r) : N.cut r ≤ N.hull.part := by rw [N.hull_part]; exact le_iSup ..

def slice (r : ℝ) : N.D.Part := (N.cut r).preimage N.inc

lemma image_slice (r) : (N.slice r).image N.inc = N.cut r :=
  Part.image_preimage .. |>.trans (inf_of_le_right (N.cut_le r))

lemma exhaust : ⨆ r, N.slice r = ⊤ := by
  unfold slice
  rw [← Part.preimage_iSup,← N.hull_part,Subobject.part,Part.preimage_image_of_mono]

lemma slice_mono : Monotone N.slice :=
  fun _ _ h => Part.preimage_mono _ (N.mono h)

lemma slice_nonpos (h : r ≤ 0) : N.slice r = ⊥ := by
  unfold slice
  rw [N.nonpos h,← Part.image_bot N.inc,Part.preimage_image_of_mono]

lemma neg_slice (r) : -N.slice r = N.slice r := by
  rw [slice,← Part.preimage_neg,N.neg]

lemma add_slice (h : 0 ≤ r) (k : 0 ≤ s) :
    N.slice r + N.slice s ≤ N.slice (r+s) :=
  (Part.add_preimage_le ..).trans (Part.preimage_mono _ (N.add h k))

lemma tiny_group : (⨅ r, ⨅ _ : 0 < r, N.slice r).IsGroup := by
  refine .of_eq (le_antisymm (le_iInf₂ fun r hr => ?_) (Part.le_add_l ..)) ?_
  · have hs := half_pos hr
    exact (add_le_add (iInf₂_le _ hs) (iInf₂_le _ hs)).trans
      ((N.add_slice hs.le hs.le).trans_eq (by rw [add_halves]))
  · simp [Part.neg_iInf,N.neg_slice]

def tiny : Subobject N.D := N.tiny_group.subobject

abbrev X := N.tiny.quot

abbrev π : N.D ⟶ N.X := N.tiny.proj

lemma tiny_part : N.tiny.part = ⨅ r, ⨅ _ : 0 < r, N.slice r :=
  N.tiny_group.part_subobject

lemma ker : Part.preimage ⊥ N.π = N.tiny.part := by
  rw [π,← Subobject.part_bot,← Subobject.part_pull,Subobject.pull_proj_bot]

lemma pre_image_slice_le (h : 0 ≤ r) (k : r < s) :
    ((N.slice r).image N.π).preimage N.π ≤ N.slice s := by
  rw [Part.preimage_image,← Part.bot_eq_zero,N.ker,N.tiny_part]
  have t := sub_pos.mpr k
  exact (add_le_add le_rfl (iInf₂_le _ t)).trans
    ((N.add_slice h t.le).trans_eq (by rw [add_sub_cancel]))

@[instance_reducible]
def raw : Balls N.X where
  ball r := (N.slice r).image N.π
  ball_nonpos h := by rw [N.slice_nonpos h, Part.image_bot]
  neg_ball r := by rw [← Part.image_neg, N.neg_slice]
  add_ball h k := by
    rw [← Part.image_add]
    exact Part.image_mono _ (N.add_slice h k)
  exhaust := by rw [← Part.image_iSup,N.exhaust,Part.image_top]
  sep := by
    apply bot_unique
    rw [← Part.preimage_le_preimage_iff N.π,N.ker,N.tiny_part]
    exact le_iInf₂ fun r hr => (Part.preimage_mono _ (iInf₂_le _ (half_pos hr))).trans
      (N.pre_image_slice_le (half_pos hr).le (half_lt_self hr))

@[instance_reducible]
def balls : Balls N.X := N.raw.regularize

lemma right : N.balls.RightCont := N.raw.regularize_rightCont

lemma image_le_ball (r) : (N.slice r).image N.π ≤ N.balls.ball r :=
  N.raw.le_regularize r

lemma le_pre (r) : N.slice r ≤ (N.balls.ball r).preimage N.π :=
  Part.image_le_iff_le_preimage.mp (N.image_le_ball r)

lemma ball_le_image (h : r < s) : N.balls.ball r ≤ (N.slice s).image N.π :=
  N.raw.regularize_le h

lemma pre_le (h : 0 ≤ r) (k : r < s) :
    (N.balls.ball r).preimage N.π ≤ N.slice s := by
  obtain ⟨t,ht,ht'⟩ := exists_between k
  exact (Part.preimage_mono _ (N.ball_le_image ht)).trans
    (N.pre_image_slice_le (h.trans ht.le) ht')

lemma pre (h : 0 ≤ r) :
    (N.balls.ball r).preimage N.π = ⨅ s, ⨅ _ : r < s, N.slice s := by
  refine le_antisymm (le_iInf₂ fun _ => N.pre_le h) ?_
  conv_rhs => rw [← N.right]
  simp_rw [Part.preimage_iInf]
  exact le_iInf₂ fun _ k => (iInf₂_le _ k).trans (N.le_pre _)

variable {N} {K : P.RAb} {M : Net K}

lemma Homog.mult {n : ℕ} (h : Homog N) (hn : 0 < n) (hr : 0 ≤ r) :
    (N.balls.ball (r*n)).preimage (n • 𝟙 N.X) = N.balls.ball r := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  suffices ((N.balls.ball (r*n)).preimage (n • 𝟙 N.X)).preimage N.π =
      (N.balls.ball r).preimage N.π by
    simpa using congrArg (Part.image · N.π) this
  rw [← Part.preimage_comp,show N.π ≫ (n • 𝟙 N.X) = (n • 𝟙 N.D) ≫ N.π by simp,
    Part.preimage_comp,N.pre (mul_nonneg hr np.le), N.pre hr]
  simp_rw [Part.preimage_iInf]
  have H {s} (hs : 0 < s) :
      (N.slice (s*n)).preimage (n • 𝟙 N.D) = N.slice s := by
    rw [slice,slice,← Part.preimage_comp,
      show (n • 𝟙 N.D) ≫ N.inc = N.inc ≫ (n • 𝟙 L) by simp,
      Part.preimage_comp,h _ hn hs]
  refine le_antisymm (le_iInf₂ fun s hs =>
    (iInf₂_le (s*n) (mul_lt_mul_of_pos_right hs np)).trans_eq (H (hr.trans_lt hs)))
    (le_iInf₂ fun t ht => ?_)
  have hs : r < t/n := (lt_div_iff₀ np).mpr ht
  exact (iInf₂_le _ hs).trans_eq (by rw [← H (hr.trans_lt hs),div_mul_cancel₀ _ np.ne'])

def Sends (N : Net L) (M : Net K) (f : L ⟶ K) : Prop :=
  ∀ r > 0, N.cut r ≤ (M.cut r).preimage f

namespace Sends

variable {f : L ⟶ K} (h : Sends N M f)

include h

lemma onHull : Subobject.MapsTo f N.hull M.hull := by
  rw [Subobject.MapsTo,← Subobject.part_le_iff,Subobject.part_push,
    Part.image_le_iff_le_preimage,N.hull_part]
  refine iSup_le fun r => ?_
  rcases lt_or_ge 0 r with hr|hr
  · exact (h _ hr).trans (Part.preimage_mono _ (M.cut_le _))
  rw [N.nonpos hr]
  exact bot_le

def dMap : N.D ⟶ M.D := h.onHull.restrict

@[reassoc] lemma left : h.dMap ≫ M.inc = N.inc ≫ f := h.onHull.restrict_arrow

lemma onSlice (hr : 0 < r) : N.slice r ≤ (M.slice r).preimage h.dMap := by
  rw [slice,slice,← Part.preimage_comp,h.left,Part.preimage_comp]
  exact Part.preimage_mono _ (h _ hr)

lemma onTiny : Subobject.MapsTo h.dMap N.tiny M.tiny := by
  rw [Subobject.MapsTo,← Subobject.part_le_iff,Subobject.part_push,M.tiny_part]
  exact le_iInf₂ fun _ hr => Part.image_le_iff_le_preimage.mpr (by
    rw [N.tiny_part]
    exact (iInf₂_le _ hr).trans (h.onSlice hr))

def xMap : N.X ⟶ M.X := h.onTiny.quot

@[reassoc] lemma right : N.π ≫ h.xMap = h.dMap ≫ M.π :=
  h.onTiny.proj_quot

lemma onBall (hr : 0 ≤ r) : N.balls.ball r ≤ (M.balls.ball r).preimage h.xMap := by
  rw [← Part.preimage_le_preimage_iff N.π, ← Part.preimage_comp, h.right,
    Part.preimage_comp,N.pre hr,M.pre hr]
  simp_rw [Part.preimage_iInf]
  exact le_iInf₂ fun _ k => (iInf₂_le _ k).trans (h.onSlice (hr.trans_lt k))

end Sends
end Net
end BSD.P3.Zoom

end OAI.NumberTheory.BirchSwinnertonDyer
