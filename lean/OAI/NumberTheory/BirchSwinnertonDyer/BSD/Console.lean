module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CountRun
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Comparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.LatBall
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Window
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.LocalComparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MarkerJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.LineFit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Gauss
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Run.RunAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.GaussAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker.Hermite.HermiteAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Frame

/-!
# Literal marker slots

For an independent family of markers, we describe all jets at integral
centers (orientation chosen per coordinate) simultaneously, one per axis,
as diagonal face flags. A shifted monomial column with exponent `j`
vanishes through jet order `j` and also vanishes to complementary order
at the *opposite* endpoint. This and jet sizes suffice; no separate
count of box slices is needed.

-/

@[expose] public section
noncomputable section

/-!
## Diagonal flags on Laurent slots

A convolution calculation in integral coordinates; here nothing is
specific to polynomial markers.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Count

open _root_.CategoryTheory CategoryTheory Limits Filter Topology SharedCat P3.Jets

variable {σ : Scale} {c : Coords σ} {F : Level} {v : FPlace F} {h d : ℝ}

local notation "run₀" => c.run F (Place.finite v)

def coat (h : ℝ) (U : Lats c F v) : Subobject ((run₀).L h) :=
  (run₀).stack (fun d => slotLat c F v h d U)

variable {U V : Lats c F v}

theorem image_coat (h d) (U : Lats c F v) :
    (run₀).image d (coat h U) = slotLat c F v h d U :=
  (run₀).image_stack (fun hd => slotLat_shorten hd) d

theorem coat_le (he : ∀ᶠ n in σ.f, latClip c F v U n ≤ V n) :
    coat h U ≤ coat h V :=
  (run₀).stack_mono (fun _ => slotLat_le_of_clip he)

theorem coat_mono (he : ∀ᶠ n in σ.f, U n ≤ V n) : coat h U ≤ coat h V :=
  coat_le (he.mono fun _ h _ hx => h hx.2)

@[simp] theorem coat_top : coat h (⊤ : Lats c F v) = ⊤ := by
  apply (run₀).ext_image; simp [image_coat]

@[simp] theorem coat_unit : coat h (latDepth c F v 0) = ⊤ := by
  apply (run₀).ext_image; simp [image_coat]

@[simp] theorem coat_clip : coat h (latClip c F v U) = coat h U := by
  apply (run₀).ext_image; simp [image_coat]

theorem coat_depth (h t) : coat h (latDepth c F v t) = (run₀).tail h t := by
  apply (run₀).eq_of_size
  · rw [← Run.cyl_bot, ← Run.image_le, image_coat]
    exact (slotLat_eq_bot (.of_forall (fun _ _ hx => hx.2))).le
  · intro d
    rw [image_coat, size_latDepth, Run.size_image_tail]
    exact mul_comm ..

theorem coat_sup (he : ∀ᶠ n in σ.f, U n ≤ latDepth c F v 0 n) :
    coat h (U ⊔ V) = coat h U ⊔ coat h V := by
  apply (run₀).ext_image; simp [image_coat, Run.image_sup, slotLat_sup he]

def Fat (U : Lats c F v) : Prop := ∃ d, ∀ᶠ n in σ.f, latDepth c F v d n ≤ U n

theorem coat_inf (hu : Fat U) : coat h (U ⊓ V) = coat h U ⊓ coat h V := by
  obtain ⟨d, hu⟩ := hu
  refine le_antisymm (le_inf (coat_mono (.of_forall fun _ _ hx => hx.1))
    (coat_mono (.of_forall fun _ _ hx => hx.2))) ((run₀).le_of_long fun e => ?_)
  refine ⟨max d e, le_max_right .., ?_⟩
  have : ∀ᶠ n in σ.f, latDepth c F v (max d e) n ≤ U n :=
    hu.mono fun n h => (latDepth_anti (le_max_left d e) n).trans h
  rw [image_coat, slotLat_inf this, ← image_coat, ← image_coat]
  exact le_inf ((run₀).image_mono _ inf_le_left) ((run₀).image_mono _ inf_le_right)

theorem coat_iInf {ι : Type*} [Finite ι] {W : ι → Lats c F v} (hu : ∀ i, Fat (W i)) :
    coat h (⨅ i, W i) = ⨅ i, coat h (W i) := by
  classical
  suffices ∀ s : Finset ι, coat h (⨅ i ∈ s, W i) = ⨅ i ∈ s, coat h (W i) by
    let _ := Fintype.ofFinite ι
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    simp only [← Finset.inf_eq_iInf, Finset.inf_insert] at ih ⊢
    rw [coat_inf (hu a), ih]

/-- Change of coordinates through an integral basis. -/
structure Frame (c : Coords σ) (F : Level) (v : FPlace F) where
  read : Mat c c v.Completion
  write : Mat c c v.Completion
  read_int : ∀ n i j, ‖read n i j‖ ≤ 1
  write_int : ∀ n i j, ‖write n i j‖ ≤ 1
  read_write : ∀ n x, (read n).mulVec ((write n).mulVec x) = x
  write_read : ∀ n x, (write n).mulVec ((read n).mulVec x) = x

namespace Frame

def ofMat [∀ n, DecidableEq (c n)] (A B : Mat c c v.Completion)
    (hA : ∀ n i j, ‖A n i j‖ ≤ 1) (hB : ∀ n i j, ‖B n i j‖ ≤ 1)
    (h : ∀ n, A n * B n = 1) : Frame c F v where
  read := A
  write := B
  read_int := hA
  write_int := hB
  read_write n _ := by rw [Matrix.mulVec_mulVec, h n, Matrix.one_mulVec]
  write_read n _ := by rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp (h n), Matrix.one_mulVec]

attribute [local simp] read_write write_read
attribute [-simp] Matrix.mulVec_mulVec

variable (B : Frame c F v)

def lat (U : Lats c F v) : Lats c F v :=
  fun n => (U n).comap (B.read n).mulVecLin.toAddMonoidHom

theorem mem_lat {n x} : x ∈ B.lat U n ↔ (B.read n).mulVec x ∈ U n := Iff.rfl

theorem read_depth {n x t} :
    (B.read n).mulVec x ∈ latDepth c F v t n ↔ x ∈ latDepth c F v t n :=
  ⟨fun h => by simpa using mulVec_mem_latDepth (B.write_int n) h,
    mulVec_mem_latDepth (B.read_int n)⟩

@[simp] theorem lat_depth (t) : B.lat (latDepth c F v t) = latDepth c F v t := by
  ext; exact B.mem_lat.trans B.read_depth

theorem size_lat (h d) (U) :
    size (slotLat c F v h d (B.lat U)) = size (slotLat c F v h d U) := by
  apply le_antisymm
  · refine (size_mono (slotLat_le_push (safe_integral (.of_forall B.write_int)) ?_)).trans
      (size_push_le _ (slotLat c F v h d U))
    refine .of_forall fun n y hy => ⟨_, ⟨B.read_depth.mpr hy.1, B.mem_lat.mp hy.2⟩, ?_⟩
    simp
  · refine (size_mono (slotLat_le_push (safe_integral (.of_forall B.read_int)) ?_)).trans
      (size_push_le _ (slotLat c F v h d (B.lat U)))
    refine .of_forall fun n y hy => ⟨(B.write n).mulVec y,
      ⟨mulVec_mem_latDepth (B.write_int n) hy.1, B.mem_lat.mpr ?_⟩, by simp⟩
    rw [B.read_write]; exact hy.2

def support (s : ∀ n, Set (c n)) : Lats c F v :=
  B.lat fun n => {
    carrier := {x | ∀ i ∉ s n, x i = 0}
    zero_mem' := fun _ _ => rfl
    add_mem' := fun hx hy i hi => by simp [hx i hi, hy i hi]
    neg_mem' := fun hx i hi => by simp [hx i hi]
  }

def face (h : ℝ) (s : ∀ n, Set (c n)) : Subobject ((run₀).L h) :=
  coat h (B.support s)

theorem face_split (s : ∀ n, Set (c n))
    (hs : ∀ᶠ n in σ.f, ∀ x ∈ U n, (s n)ᶜ.indicator x ∈ V n) :
    coat h (B.lat U) ≤ B.face h s ⊔ coat h (B.lat V) := by
  rw [face, ← coat_clip (U := B.support s),
    ← coat_sup (U := latClip _ _ _ _) (.of_forall (fun _ _ hx => hx.1))]
  apply coat_le
  filter_upwards [hs] with n hs x hx
  let y := (B.read n).mulVec x
  refine AddSubgroup.mem_sup.mpr ⟨(B.write n).mulVec ((s n).indicator y), ?_,
    (B.write n).mulVec ((s n)ᶜ.indicator y), ?_, ?_⟩
  · rw [mem_latClip, ← B.read_depth, support, B.mem_lat, B.read_write]
    exact ⟨fun i => (norm_indicator_le_norm_self _ _).trans
      ((B.read_depth.mpr hx.1) i), fun i hi => Set.indicator_of_notMem hi _⟩
  · rw [B.mem_lat, B.read_write]
    exact hs y (B.mem_lat.mp hx.2)
  · rw [← Matrix.mulVec_add, Set.indicator_self_add_compl _ _]; exact B.write_read ..

theorem face_compl (h) (s : ∀ n, Set (c n)) :
    B.face h s ⊔ B.face h (fun n => (s n)ᶜ) = ⊤ := by
  refine top_unique ?_
  rw [← coat_unit, ← B.lat_depth]
  unfold face support
  exact B.face_split s (.of_forall fun n x _ i hi => Set.indicator_of_notMem hi _)

abbrev Wts (c : Coords σ) := ∀ n, c n → ℝ

def box (w : Wts c) := B.lat (latBall c F v w)

theorem mem_box {w n x} :
    x ∈ B.box w n ↔ ∀ i, ‖(B.read n).mulVec x i‖ ≤ σ.rad n (-(w n i)) :=
  Iff.rfl

theorem box_fat {w : Wts c} {r : ℝ} (hw : ∀ᶠ n in σ.f, ∀ i, w n i ≤ r) :
    Fat (B.box w) :=
  ⟨r, hw.mono fun _ hn _ hx => B.mem_box.mpr fun i =>
    (B.read_depth.mpr hx i).trans (σ.rad_mono _ (neg_le_neg (hn i)))⟩

theorem tendsto_box (h d) (w : Wts c) :
    Tendsto (fun n => v.localDegree * σ.k n * (∑ i, (d - (w n i)⁺)⁺) / σ.s n)
      σ.f (𝓝 (size ((run₀).image d (coat h (B.box w))))) := by
  rw [image_coat, box, size_lat]
  exact tendsto_size_latBall ..

def flag (h) (w : Wts c) (t : ℝ) :=
  coat h (B.box fun n i => t - w n i)

theorem flag_zero (h) : B.flag h 0 = (run₀).tail h := by
  funext t
  simp only [flag, box, Pi.zero_apply, sub_zero]
  exact (congrArg (coat h) (B.lat_depth t)).trans (coat_depth ..)

private lemma abs_pos (s t : ℝ) : |s⁺ - t⁺| ≤ |s-t| := by
  simpa [posPart_def] using abs_max_sub_max_le_max s 0 t 0

theorem left_flag (h) (w : Wts c) : Left (B.flag h w) := by
  apply (run₀).left_of_size
  · intro s t hst
    exact coat_mono (.of_forall fun n x hx => B.mem_box.mpr fun i =>
      (B.mem_box.mp hx i).trans (σ.rad_mono _ (by linarith)))
  · intro d
    refine (LipschitzWith.continuous (K := NNReal.mk _
      (mul_nonneg (Nat.cast_nonneg v.localDegree) c.volume_nonneg)) ?_)
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro s t
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_mk, flag, flag]
    refine le_of_tendsto_of_tendsto' ((B.tendsto_box ..).sub (B.tendsto_box ..)).abs
      ((c.tendsto.const_mul _).mul_const _) fun n => ?_
    rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos (σ.s_pos _),
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), ← Finset.sum_sub_distrib]
    calc
      _ ≤ v.localDegree * σ.k n * ((Finset.univ (α := c n)).card • |s-t|) / σ.s n := by
        have := σ.s_pos n
        gcongr
        refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_)
        refine (abs_pos ..).trans ?_
        rw [sub_sub_sub_cancel_left, abs_sub_comm]
        exact (abs_pos ..).trans (by simp)
      _ = _ := by rw [Finset.card_univ, nsmul_eq_mul, Index.card]; ring

/-- Add a coordinate flag to a weighted flag. -/
theorem conv {x y : Wts c} {M : ℝ}
    (hx : ∀ᶠ n in σ.f, ∀ i, 0 ≤ x n i)
    (hy : ∀ᶠ n in σ.f, ∀ i, y n i ∈ Set.Icc 0 M)
    {r : ℝ} (hr : 0 < r) (h t) :
    B.flag h (fun n i => r * y n i + x n i) t =
      ⨅ s, B.face h (fun n => {i | s ≤ y n i}) ⊔ B.flag h x (t - r*s) := by
  apply le_antisymm
  · refine le_iInf fun s => B.face_split _ (.of_forall fun n z hz i => ?_)
    by_cases hi : s ≤ y n i
    · simpa [hi] using (σ.rad_pos n (-(t-r*s-x n i))).le
    · refine (norm_indicator_le_norm_self ..).trans ((hz i).trans (σ.rad_mono _ ?_))
      linarith [mul_lt_mul_of_pos_left (not_le.mp hi) hr]
  rw [B.left_flag _ _ t]
  refine le_iInf₂ fun u hu => ?_
  let δ := (t-u)/r
  have hp : 0 < δ := div_pos (sub_pos.mpr hu) hr
  have cover : Set.Icc 0 M ⊆ ⋃ s, Set.Ioo (s-δ) s :=
    fun a _ => Set.mem_iUnion.mpr ⟨a+δ/2, by constructor <;> linarith⟩
  obtain ⟨S,hS⟩ := isCompact_Icc.elim_finite_subcover _ (fun _ => isOpen_Ioo) cover
  let P s := B.support fun n => {i | s ≤ y n i}
  let Q s := B.box fun n i => t-r*s-x n i
  let W s := P s ⊔ Q s
  have hfat (s) : Fat (W s) := by
    have : Fat (Q s) := B.box_fat (hx.mono fun _ hn i => sub_le_self _ (hn i))
    obtain ⟨d,hd⟩ := this
    exact ⟨d,hd.mono fun n hn => hn.trans ((show Q s ≤ W s from le_sup_right) n)⟩
  apply le_trans (b := coat h (⨅ s : S, W s))
  · rw [coat_iInf (fun s : S => hfat s)]
    exact le_iInf fun s => iInf_le_of_le s.val (sup_le
      (coat_mono (.of_forall (show P s ≤ W s from le_sup_left)))
      (coat_mono (.of_forall (show Q s ≤ W s from le_sup_right))))
  refine coat_mono (hy.mono fun n hn z hz => B.mem_box.mpr fun i => ?_)
  obtain ⟨s,hs,h₁,h₂⟩ := Set.mem_iUnion₂.mp (hS (hn i))
  have hz' : z ∈ P s n ⊔ Q s n := (iInf_le (fun s : S => W s) ⟨s,hs⟩ n) hz
  obtain ⟨z,hmem,w,hw,rfl⟩ := AddSubgroup.mem_sup.mp hz'
  rw [Matrix.mulVec_add, Pi.add_apply,
    show (B.read n).mulVec z i = 0 from hmem i (not_le.mpr h₂), zero_add]
  refine (B.mem_box.mp hw i).trans (σ.rad_mono _ ?_)
  linarith [mul_lt_mul_of_pos_left h₁ hr,
    show r * δ = t-u from mul_div_cancel₀ _ hr.ne']

theorem face_le_span {s : ∀ n, Set (c n)} {U : Spaces c v.Completion}
    (hu : ∀ᶠ n in σ.f, ∀ i ∈ s n, (fun j => B.write n j i) ∈ U n) :
    B.face h s ≤ c.span F (.finite v) h U := by
  apply (run₀).le_iff_image.mpr; intro d
  rw [face, image_coat, Coords.image_span, ← slotLat_span]
  refine slotLat_mono (hu.mono fun n hn x hx => ?_)
  let y := (B.read n).mulVec x
  have he : x = ∑ i, y i • (fun j => B.write n j i) := by
    refine (B.write_read n x).symm.trans ?_
    ext; simp [y, Matrix.mulVec, dotProduct, mul_comm]
  rw [he]
  apply (U n).sum_mem; intro i _
  by_cases hi : i ∈ s n
  · exact (U n).smul_mem _ (hn _ hi)
  · simp [show y i = 0 from hx _ hi]

private theorem pair_prob {a : ℝ} (ha : 0 < a) (t : ℝ) :
    max 0 (1-max t 0/a) + max 0 (1-max (a-t) 0/a) = 1 := by
  have : 0 ≤ a⁻¹ := by positivity
  have hm : Monotone (· * a⁻¹) := fun _ _ h => mul_le_mul_of_nonneg_right h this
  simp_rw [div_eq_mul_inv, hm.map_max, sub_mul, zero_mul,
    mul_inv_cancel₀ ha.ne']
  grind

theorem face_van {J K : (run₀).Jet} (hw : K.width = J.width) {t s}
    (hp : B.face h s ≤ J.van h t)
    (hq : B.face h (fun n => (s n)ᶜ) ≤ K.van h (J.width-t)) :
    B.face h s = J.van h t := by
  refine (run₀).eq_of_size hp fun d => le_antisymm (size_mono ((run₀).image_mono d hp)) ?_
  apply le_of_add_le_add_right (a := size ((run₀).image d (K.van h (J.width-t))))
  have := size_sup_le ((run₀).image d (B.face h s))
    ((run₀).image d (B.face h (fun n => (s n)ᶜ)))
  rw [← Run.image_sup, B.face_compl, Run.image_top, size_top] at this
  exact le_trans (by rw [J.size_van, K.size_van, hw, ← add_mul, pair_prob J.width_pos, one_mul])
    (this.trans (add_le_add le_rfl (size_mono ((run₀).image_mono d hq))))

end Frame
end BSD.P2.Count

/-! ## Literal marker slots -/

namespace BSD.P3.Jets

open P2 Count Marker Jump

/-- Use flipped on request. -/
def facing (m : Ori) (b : Bool) : Ori := ⟨m.marker, if b then !m.rev else m.rev⟩

@[simp] theorem facing_true (m) : facing m true = m.flip := rfl
@[simp] theorem facing_false (m) : facing m false = m := rfl

/-- Setup at a level finite place. -/
structure Console (ι : Type) where
  a : ι → Ori
  ind : Independent a
  u : Factorial
  F : Level
  v : FPlace F

namespace Console

variable {ι : Type} (S : Console ι)

abbrev prog : Program ι where
  s i := (S.a i).marker.slot
  inj := slot_injective.comp S.ind
  fit _ := Pencil.line_fit

variable [Fintype ι] [DecidableEq ι]

abbrev c := S.prog.coords S.u S.F

abbrev σ := (S.prog.canvas S.u S.F).scale ι
abbrev z : Place S.F := .finite S.v
abbrev run := S.c.run S.F S.z

open Filter

def num (n : ℕ) : Numbering ι (S.c n) where
  n := Canvas.degrees S.prog.P S.prog.a n
  idx := Equiv.piCongrRight fun i => (S.a i).powIndex _

theorem oriented (n) (rev) (j : S.c n) (i) :
    (S.num n).oriented rev j i =
    ((facing (S.a i) (rev i)).powIndex ((S.num n).n i) (j i)).val := by
  unfold Numbering.oriented
  cases rev i
  · rfl
  · exact (Ori.powIndex_flip (S.a i) _).symm

theorem exact_num : ∀ᶠ n in S.σ.f, (S.num n).Exact S.a n.factorial := by
  apply S.u.toFilter_le
  filter_upwards [Canvas.eventually_degrees S.prog.P (fun i => (S.prog.pos i).le)]
    with n hn i
  specialize hn i
  rw [show (S.prog.P i).deg = 1 from Pencil.line_deg, Nat.cast_one, div_one] at hn
  exact hn

theorem card_num {n} (hn : (S.num n).Exact S.a n.factorial) :
    S.c.card n = boxCount S.a n.factorial := by
  rw [Index.card, Fintype.card_congr (S.num n).idx, Fintype.card_pi, boxCount]
  exact Finset.prod_congr rfl fun i _ => by rw [← hn i, Nat.floor_natCast, Fintype.card_fin]

def freq (i : ι) : Frame.Wts S.c :=
  fun n j => (S.num n).pow j i / (n.factorial : ℝ)

theorem pow_le (n) (j : S.c n) (i) : (S.num n).pow j i ≤ (S.num n).n i :=
  Nat.lt_succ_iff.mp ((S.num n).idx j i).isLt

theorem freq_nonneg (i n j) : 0 ≤ S.freq i n j := by unfold freq; positivity

theorem k_pos (n : ℕ) : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos

theorem freq_mem (i) :
    ∀ᶠ n in S.σ.f, ∀ j, S.freq i n j ∈ Set.Icc 0 (S.a i).aperture := by
  filter_upwards [S.exact_num] with n hn j
  refine ⟨S.freq_nonneg .., (div_le_iff₀ (k_pos _)).mpr ?_⟩
  rw [mul_comm, ← hn i]
  exact_mod_cast S.pow_le n j i

section

variable (n : ℕ) (rev : ι → Bool) (c : ι → Qbar) (i : ι)

local notation "m" => facing (S.a i) (rev i)
local notation "d" => Canvas.degrees S.prog.P S.prog.a n
local notation "N" => S.num n

lemma vanish_expand (j : S.c n) (k) (b)
    (hb : (Pencil.line.taylor b (d i) k).mulVec (fun w =>
      Numbering.coeff ((m).powIndex (d i) w).val ((N).pow j i) (-c i)) = 0) :
    Canvas.Vanish S.prog.P d i b k (fun x => (N).expand rev c x j) := by
  rw [Canvas.vanish_iff]; intro x
  let g t := fun w => Numbering.coeff
    ((facing (S.a t) (rev t)).powIndex (d t) w).val ((N).pow j t) (-c t)
  have he : (fun w => (N).expand rev c (Function.update x i w) j) =
      (∏ t ∈ Finset.univ.erase i, g t (x t)) • g i := by
    ext w
    simp only [Numbering.expand, Matrix.of_apply, S.oriented, Pi.smul_apply, smul_eq_mul]
    change (∏ t, g t (Function.update x i w t)) = _
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
    refine congrArg (· * _) (Finset.prod_congr rfl fun t ht => ?_)
    rw [Function.update_of_ne (Finset.mem_erase.mp ht).1]
  rw [he, Matrix.mulVec_smul]
  exact (congrArg (_ • ·) hb).trans (smul_zero _)

lemma vanish_pos (j : S.c n) :
    Canvas.Vanish S.prog.P d i ((m).point (c i)) ((N).pow j i)
      (fun x => (N).expand rev c x j) :=
  S.vanish_expand n rev c i j _ _
    (Hermite.facts.power (m) (d i) (c i) ((N).pow j i) (S.pow_le ..))

lemma vanish_neg (j : S.c n) :
    Canvas.Vanish S.prog.P d i ((m).flip.point 0) ((N).n i - (N).pow j i)
      (fun x => (N).expand rev c x j) := by
  apply S.vanish_expand
  refine (Hermite.facts.zero (m).flip _).mpr fun x hx => ?_
  rw [Ori.powIndex_flip] at hx
  have : (N).pow j i < ((m).powIndex (d i) x).val :=
    lt_of_not_ge fun h => hx.not_ge (tsub_le_tsub_left h _)
  simp [Numbering.coeff, Nat.choose_eq_zero_of_lt this]

end

def loc (c : ι → Qbar) (i : ι) : S.v.Completion :=
  localize S.F S.z (c i)

structure Valid (rev : ι → Bool) (c : ι → Qbar) : Prop where
  mem (i) : c i ∈ S.F.toIntermediateField
  good (i) : Pencil.line.GoodPoint ((facing (S.a i) (rev i)).point (c i)) S.F
  opp (i) : Pencil.line.GoodPoint ((facing (S.a i) (rev i)).flip.point 0) S.F
  integral (i) : ‖S.loc c i‖ ≤ 1

lemma norm_coeff {K : Type} [NormedField K] [IsUltrametricDist K]
    (j k) (x : K) (hx : ‖x‖ ≤ 1) :
    ‖Numbering.coeff j k x‖ ≤ 1 := by
  rw [Numbering.coeff, norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (by positivity)
    (IsUltrametricDist.norm_natCast_le_one ..)).trans (pow_le_one₀ (norm_nonneg _) hx)

open Classical

theorem inv (n) (rev) (c) :
    (S.num n).read rev (S.loc c) * (S.num n).expand rev (S.loc c) = 1 :=
  Numbering.read_expand ..

namespace Valid
variable {S} {rev : ι → Bool} {c : ι → Qbar}

def basis (v : S.Valid rev c) : Frame S.c S.F S.v := Frame.ofMat
  (fun n => (S.num n).read rev (S.loc c))
  (fun n => (S.num n).expand rev (S.loc c))
  (by
    intro n j k
    rw [Numbering.read, Matrix.of_apply, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      fun i _ => norm_coeff _ _ _ (v.integral i))
  (by
    intro n j k
    rw [Numbering.expand, Matrix.of_apply, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      fun i _ => norm_coeff _ _ _ (by simpa using v.integral i))
  (fun n => S.inv ..)

variable (v : S.Valid rev c)

theorem write (n x j) :
    v.basis.write n x j = localize S.F S.z ((S.num n).expand rev c x j) := by
  let cf : ι → S.F := fun i => ⟨c i, v.mem i⟩
  let f := (S.num n).expand rev cf x j
  have hf : (f : Qbar) = (S.num n).expand rev c x j := by
    simp [f, cf, Numbering.expand, Numbering.coeff]
  rw [← hf, localize_coe]
  change (S.num n).expand rev (S.loc c) x j = _
  have hl : S.loc c = fun i => algebraMap S.F S.v.Completion (cf i) :=
    funext fun i => localize_coe S.F S.z (cf i)
  rw [hl]
  simp [f, Numbering.expand, Numbering.coeff]

theorem face_le_jet (i) {b} (hb : Pencil.line.GoodPoint b S.F) (h t)
    {s : ∀ n, Set (S.c n)}
    (hs : ∀ᶠ n in S.σ.f, ∀ j ∈ s n,
      Canvas.Vanish S.prog.P (Canvas.degrees S.prog.P S.prog.a n)
        i b (Canvas.rows t n) (fun x => (S.num n).expand rev c x j)) :
    v.basis.face h s ≤ (S.prog.localJet S.u S.F S.z i b hb).van h t := by
  apply v.basis.face_le_span
  filter_upwards [hs] with n hn j hj
  simp_rw [v.write]
  exact Canvas.localize_mem_localKer _ _ _ _ _ _ hb (hn j hj)

/-- Marker jet spelled through interpolation. -/
abbrev jet (v : S.Valid rev c) (i : ι) : S.run.Jet :=
  S.prog.localJet S.u S.F S.z i _ (v.good i)

lemma rows_le {n : ℕ} {t : ℝ} {k : ℕ} (h : (n.factorial : ℝ) * t ≤ k) :
    Canvas.rows t n ≤ k := by
  simpa [Canvas.rows] using Nat.floor_mono h

theorem face_freq (i h t) :
    v.basis.face h (fun n => {j | t ≤ S.freq i n j}) = (v.jet i).van h t := by
  refine v.basis.face_van (J := v.jet i) (K := S.prog.localJet S.u S.F S.z i _ (v.opp i)) rfl ?_ ?_
  · refine v.face_le_jet i (v.good i) h t (.of_forall fun n j (hj : t ≤ S.freq i n j) =>
      (S.vanish_pos n rev c i j).mono (rows_le ?_))
    rw [freq, le_div_iff₀ (k_pos _), mul_comm] at hj
    exact hj
  · refine v.face_le_jet i (v.opp i) h ((S.a i).aperture - t) ?_
    filter_upwards [S.exact_num] with n hn j hj
    have : S.freq i n j < t := not_le.mp hj
    rw [freq, div_lt_iff₀ (k_pos _)] at this
    refine (S.vanish_neg n rev c i j).mono (rows_le ?_)
    rw [Nat.cast_sub (S.pow_le ..), hn i]
    linarith

end Valid
end Console
end BSD.P3.Jets

end OAI.NumberTheory.BirchSwinnertonDyer
