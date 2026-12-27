module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Kernels
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthSplit

/-!
# Frequency and Taylor projections

We obtain the elementary system. This includes the Stereo Laws and
the continuity argument for the criterion, and the commutation via
a crop count for foreign cuts (special case of `on_crop`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Timepiece.Reed

open Filter Topology _root_.CategoryTheory CategoryTheory Limits BSD SharedCat FM
open BSD.Common.Hodge
open scoped Classical

/-! ## Projection rules -/

namespace Projects

open _root_.CategoryTheory.Subobject CategoryTheory.Subobject
variable {C : Type 1} [SmallCategory C] [Abelian C] {X : C} {e d : End X}
  {A B P Q : Subobject X}

lemma split (h : IsCompl A B) : Projects (splitProj h) A B :=
  ⟨splitProj_idem h, image_splitProj h, kernel_splitProj h⟩

lemma absorb_image (he : Projects e A B) (hd : Projects d P Q) (h : A ≤ P) : d * e = e :=
  (image_le_image_idem_iff _ hd.1).mp (by rwa [he.2.1, hd.2.1])

lemma absorb_kernel (he : Projects e A B) (hd : Projects d P Q) (h : Q ≤ B) : e * d = e := by
  rw [← hd.2.2, ← image_id_sub_of_idem hd.1, ← he.2.2, image_le_kernel_iff,
    Preadditive.sub_comp, Category.id_comp, sub_eq_zero] at h
  exact h.symm

lemma unique (he : Projects e A B) (hd : Projects d A B) : e = d :=
  (he.absorb_image hd le_rfl).symm.trans (hd.absorb_kernel he le_rfl)

lemma fixed (he : Projects e A B) (x : El X) : x ∈ A ↔ ap e x = x := by
  rw [← he.2.1, ← kernel_id_sub_of_idem he.1, mem_kernelSubobject, ap_sub,
    ap_id, sub_eq_zero, eq_comm]

lemma sub (he : Projects e A B) (hd : Projects d P Q)
    (ha : P ≤ A) (hb : B ≤ Q) : Projects (e - d) (A ⊓ Q) (P ⊔ B) := by
  have ed := hd.absorb_image he ha
  have de := hd.absorb_kernel he hb
  refine ⟨?_, le_antisymm (le_inf ?_ ?_) ?_, le_antisymm ?_ (sup_le ?_ ?_)⟩
  · rw [mul_sub, sub_mul, sub_mul, ed, de, he.1, hd.1, sub_self, sub_zero]
  · erw [← he.2.1, image_le_image_idem_iff _ he.1, Preadditive.sub_comp]
    change e * e - e * d = _
    rw [he.1, ed]
  · erw [← hd.2.2, image_le_kernel_iff, Preadditive.sub_comp]
    change d * e - d * d = 0
    rw [de, hd.1, sub_self]
  · refine FM.le_iff.mpr fun {x} h => (mem_imageSubobject ..).mpr ⟨x, ?_⟩
    rw [mem_inf, he.fixed, ← hd.2.2, mem_kernelSubobject] at h
    erw [ap_sub, h.1, h.2, sub_zero]
  · refine FM.le_iff.mpr fun {x} h => ?_
    erw [mem_kernelSubobject, ap_sub, sub_eq_zero] at h
    rw [← he.2.2, ← image_id_sub_of_idem he.1, ← hd.2.1, FM.mem_sup]
    exact ⟨_, (mem_imageSubobject ..).mpr ⟨x, rfl⟩, _, (mem_imageSubobject ..).mpr ⟨x, rfl⟩,
      by rw [ap_sub, ap_id, h, add_sub_cancel]⟩

  · refine FM.le_iff.mpr fun {x} hx => ?_
    erw [mem_kernelSubobject, ap_sub, (hd.fixed _).mp hx,
      (he.fixed _).mp (FM.le_iff.mp ha hx), sub_self]
  · refine FM.le_iff.mpr fun {x} hx => ?_
    have hx' := FM.le_iff.mp hb hx
    rw [← hd.2.2, mem_kernelSubobject] at hx'
    rw [← he.2.2, mem_kernelSubobject] at hx
    erw [mem_kernelSubobject, ap_sub, hx', hx, sub_self]

lemma eq_one (he : Projects e ⊤ B) : e = 1 := by
  have h : 𝟙 X ≫ e = 𝟙 X :=
    (image_le_image_idem_iff _ he.1).mp (by rw [he.2.1]; exact le_top)
  rwa [Category.id_comp] at h

end Projects

/-! ## Reading operators -/

variable {C : Type 1} [SmallCategory C] [Abelian C] [Length C] [Length.Complete C]
  {p : Nat.Primes} {M : Type} {L : Levels} {W : Windows p (len : C → ℝ) L}
  {S : Stack (Cp p) M W} {τ : Tuning} {i j : L.Index}
variable {μ : M} {b : Bool} {J : Band} {c : Cp p}

open Stack

namespace Stack

lemma freq_eq (S : Stack (Cp p) M W) (i μ b J) :
    S.keys.op i μ b (.freq J) = S.initial i μ b J.snd - S.initial i μ b J.fst := by
  have h (x) : left (S.width μ) (clip (S.width μ) x) = left (S.width μ) x :=
    NonemptyInterval.ext (Prod.ext rfl
      (clip_fix (clip_lb ..) (clip_ub (S.width_pos μ).le x)))
  change S.taylorAt i μ b (left _ (clip _ _)) 0 - S.taylorAt i μ b (left _ (clip _ _)) 0 = _
  rw [h, h]; rfl

lemma taylor_eq (i b) (h : Taylor (S.width μ) J c) :
    S.keys.op i μ b (.taylor J c) = S.taylorAt i μ b J c := by
  simp only [keys, Move.normalize, h.1.clip, h.sanitize_eq]

lemma initial_eq (S : Stack (Cp p) M W) (i μ b s) :
    S.keys.op i μ b (.taylor (left (S.width μ) s) 0) = S.initial i μ b s :=
  taylor_eq i b ⟨left_in (S.width_pos μ).le _, by simp, Or.inl rfl⟩

lemma normalize_op (S : Stack (Cp p) M W) (i μ b t) :
    S.keys.op i μ b t = S.keys.op i μ b (t.normalize (S.width μ)) := by
  cases t with
  | freq J => exact (S.freq_eq i μ b _).symm
  | taylor J c =>
    exact (taylor_eq i b ((clipBand_in (S.width_pos μ).le J).taylor c)).symm

lemma band_flip (S : Stack (Cp p) M W) (i μ b J) :
    S.band i μ (!b) (flipBand (S.width μ) J) = S.band i μ b J := by
  simp [band, flipBand, inf_comm]

end Stack

lemma flip_length' (w J) : (flipBand w J).length = J.length := by
  simp [NonemptyInterval.length, flipBand]

namespace Tuned
variable (hk : Tuned τ S)
include hk

lemma projects_taylor (i b) (h : Taylor (S.width μ) J c) :
    Projects (S.keys.op i μ b (.taylor J c)) (S.band i μ b J)
      (S.vanish i μ ⟨b, c, h.2.1⟩ J.length) := by
  rw [taylor_eq i b h, taylorAt, _root_.dite_eq_left h.2.1]
  apply Classical.epsilon_spec (p := fun f => Projects f (S.band i μ b J)
    (S.vanish i μ ⟨b, c, h.2.1⟩ J.length))
  exact ⟨_, Projects.split (hk.band_compl i b h)⟩

lemma band_left (i μ b s) :
    S.band i μ b (left (S.width μ) s) = S.vanish i μ (.zero (!b)) (S.width μ - s) := by
  have e : S.width μ - clip (S.width μ) s = clip (S.width μ) (S.width μ - s) := by
    have := S.width_pos μ
    unfold clip
    grind
  rw [hk.band_prefix i μ b rfl]
  change S.vanish _ _ _ (_ - clip _ _) = _
  rw [e, hk.vanish_clip]

lemma band_right (i μ b s) :
    S.band i μ b (right (S.width μ) s) = S.vanish i μ (.zero b) s := by
  rw [right, ← Bool.not_not b, S.band_flip, hk.band_left, sub_sub_cancel]

lemma projects_head (i μ b s) (hc : ‖c‖ ≤ 1) :
    Projects (S.keys.op i μ b (.taylor (left (S.width μ) s) c))
      (S.vanish i μ (.zero (!b)) (S.width μ - s)) (S.vanish i μ ⟨b, c, hc⟩ s) := by
  have h := hk.projects_taylor i b ⟨left_in (S.width_pos μ).le s, hc, Or.inl rfl⟩
  rwa [hk.band_left, show (left (S.width μ) s).length = clip (S.width μ) s from sub_zero _,
    hk.vanish_clip] at h

lemma jet_eq (i μ b c s) (hc : ‖c‖ ≤ 1) :
    S.keys.jet i μ b c s = S.vanish i μ ⟨b, c, hc⟩ s :=
  (hk.projects_head i μ b s hc).2.2

lemma H_eq (i μ b J) : S.keys.H i μ b J = S.band i μ b J := by
  rw [Keys.H, hk.jet_eq _ _ _ _ _ (by simp), hk.jet_eq _ _ _ _ _ (by simp)]
  rfl

lemma projects_initial (i μ b s) :
    Projects (S.initial i μ b s)
      (S.vanish i μ (.zero (!b)) (S.width μ - s)) (S.vanish i μ (.zero b) s) := by
  rw [← S.initial_eq]
  exact hk.projects_head _ _ _ _ (by simp)

lemma projects_freq (i μ b J) :
    Projects (S.keys.op i μ b (.freq J))
      (S.band i μ b J)
      (S.vanish i μ (.zero (!b)) (S.width μ - J.fst) ⊔ S.vanish i μ (.zero b) J.snd) := by
  rw [S.freq_eq, band, inf_comm]
  exact (hk.projects_initial ..).sub (hk.projects_initial ..)
    (hk.vanish_anti i μ _ (sub_le_sub_left J.fst_le_snd _)) (hk.vanish_anti i μ _ J.fst_le_snd)

lemma proper : ProperKeys S.keys where
  pos := S.width_pos
  norm := S.normalize_op
  freq i μ b J _ := by
    rw [hk.H_eq, hk.H_eq, hk.H_eq, show S.keys.width = S.width from rfl,
      hk.band_left, hk.band_right]
    exact hk.projects_freq ..
  tay i μ b J a h := by
    rw [hk.H_eq, hk.jet_eq i μ b a _ h.2.1]
    exact hk.projects_taylor i b h

lemma lower (h : j ≤ i) (μ b t) :
    wire (W.lower h) (S.keys.op i μ b t) (S.keys.op j μ b t) := by
  apply hk.proper.wire_of_jet hk.proper _ rfl _ b t
  intro b c s hc _ _
  rw [hk.jet_eq _ _ _ _ _ hc, hk.jet_eq _ _ _ _ _ hc]
  exact hk.vanish_lower h ..

lemma inverse (i μ b) (hc : ‖c‖ = 1) (s) :
    S.keys.jet i μ (!b) c⁻¹ s = S.keys.jet i μ b c s := by
  rw [hk.jet_eq _ _ _ _ _ (by simp [hc]), hk.jet_eq _ _ _ _ _ hc.le]
  exact hk.vanish_inverse i μ ⟨b, c, hc.le⟩ hc _

lemma freq_flip (i μ b J) :
    S.keys.op i μ (!b) (.freq (flipBand (S.width μ) J)) = S.keys.op i μ b (.freq J) := by
  refine (hk.projects_freq ..).unique ?_
  rw [S.band_flip]
  simpa [flipBand, sup_comm] using hk.projects_freq i μ b J

lemma tay_flip (i b) (h : In (S.width μ) J) (hc : ‖c‖ = 1) :
    S.keys.op i μ (!b) (.taylor (flipBand (S.width μ) J) c⁻¹) =
    S.keys.op i μ b (.taylor J c) := by
  have hc' : ‖c⁻¹‖ = 1 := by simp [hc]
  apply (hk.projects_taylor _ _ ⟨h.flip, hc'.le, Or.inr hc'⟩).unique
  rw [S.band_flip, flip_length', hk.vanish_inverse i μ ⟨b, c, hc.le⟩ hc]
  exact hk.projects_taylor i b ⟨h, hc.le, Or.inr hc⟩

omit hk in
private def safe (c : Cp p) := if ‖c‖ ≤ 1 then c else 0

omit hk in
private lemma safe_le (c : Cp p) : ‖safe c‖ ≤ 1 := by unfold safe; split <;> simp_all

private lemma projects_head_any (i μ b c s) :
    Projects (S.keys.op i μ b (.taylor (left (S.width μ) s) c))
      (S.vanish i μ (.zero (!b)) (S.width μ - s))
      (S.vanish i μ ⟨b, safe c, safe_le c⟩ s) := by
  rw [S.normalize_op, Move.normalize, (left_in (S.width_pos μ).le s).clip, sanitize,
    _root_.ite_eq_left (show (left (S.width μ) s).fst = 0 from rfl)]
  exact hk.projects_head _ _ _ _ (safe_le c)

private lemma projects_taylor_any (i b) (h : In (S.width μ) J) (hc : J.fst = 0 ∨ ‖c‖ = 1) :
    Projects (S.keys.op i μ b (.taylor J c)) (S.band i μ b J)
      (S.vanish i μ ⟨b, safe c, safe_le c⟩ J.length) := by
  have e : sanitize J c = safe c := by
    rcases hc with h | h <;> simp [sanitize, safe, h]
  rw [S.normalize_op, Move.normalize, h.clip, e]
  exact hk.projects_taylor i b (e ▸ h.taylor c)

/-! ## Stereo laws -/

lemma zero_head (i μ b s) :
    S.keys.op i μ b (.taylor (left (S.width μ) s) 0) =
      S.keys.op i μ b (.freq (left (S.width μ) s)) := by
  symm
  apply (hk.projects_freq ..).unique
  rw [hk.band_left]
  change Projects _ _
    (S.vanish _ _ _ (_ - 0) ⊔ S.vanish _ _ _ (clip _ _))
  rw [sub_zero, hk.vanish_width, bot_sup_eq, hk.vanish_clip]
  exact hk.projects_head _ _ _ _ (by simp)

lemma stereo_laws (i μ) : (S.stereo i μ).Laws (S.pitch μ) (fun z => ‖z‖ = 1) where
  proj_eq b I := (S.freq_eq i μ b I).trans (congrArg₂ _
    (S.initial_eq ..).symm (S.initial_eq ..).symm)
  proj_span b := by
    have h := hk.projects_freq i μ b (S.pitch μ).span
    rw [hk.band_prefix i μ b rfl,
      show (S.pitch μ).span.snd = S.width μ from rfl, sub_self, hk.vanish_zero] at h
    exact h.eq_one
  proj_flip := hk.freq_flip i μ
  tay_zero := hk.zero_head i μ
  tay_absorb b c {_ _} h := (hk.projects_head_any i μ b c _).absorb_kernel
    (hk.projects_head_any ..) (hk.vanish_anti i μ _ h)
  tay_absorb' b c {_ _} h := (hk.projects_head_any i μ b c _).absorb_image
    (hk.projects_head_any ..) (hk.vanish_anti i μ _ (sub_le_sub_left h _))
  proj_repl {b _ _} h h' :=
    (hk.projects_taylor_any i b h h').absorb_image (hk.projects_freq ..) le_rfl
  repl_proj {b _ _} h h' :=
    (hk.projects_freq ..).absorb_image (hk.projects_taylor_any i b h h') le_rfl
  repl_tay {b _ _} h h' :=
    (hk.projects_taylor_any i b h h').absorb_kernel (hk.projects_head_any ..) le_rfl
  tay_repl {b _ _} h h' :=
    (hk.projects_head_any ..).absorb_kernel (hk.projects_taylor_any i b h h') le_rfl
  repl_flip {b _ _} h h' := hk.tay_flip i b h h'

omit hk in
lemma freq_add (S : Stack (Cp p) M W) (i μ b) (I J : Band) (h : I.snd = J.fst) :
    S.keys.op i μ b (.freq I) + S.keys.op i μ b (.freq J) =
      S.keys.op i μ b (.freq (I ⊔ J)) := by
  rw [S.freq_eq, S.freq_eq, S.freq_eq, NonemptyInterval.fst_sup,
    NonemptyInterval.snd_sup, inf_eq_left.mpr (I.fst_le_snd.trans_eq h),
    sup_eq_right.mpr (h.trans_le J.fst_le_snd), h]
  abel

/-! ## Continuity -/

omit hk in
private lemma continuous_safe : Continuous (safe (p := p)) := by
  have h : IsClopen {x : Cp p | ‖x‖ ≤ 1} := by
    simpa [Metric.closedBall] using
      IsUltrametricDist.isClopen_closedBall (0 : Cp p) one_ne_zero
  exact Continuous.if (by simp [h.frontier_eq]) continuous_id continuous_const

omit hk in
lemma continuous_sanitize (J : Band) : Continuous (sanitize J (K := Cp p)) := by
  unfold sanitize
  by_cases hj : J.fst = 0
  · simp only [hj, ↓reduceIte]
    exact continuous_safe
  · have h : IsClopen {x : Cp p | ‖x‖ = 1} := by
      simpa [Metric.sphere] using IsUltrametricDist.isClopen_sphere (0 : Cp p) one_ne_zero
    simp only [hj, ↓reduceIte]
    exact Continuous.if (by simp [h.frontier_eq]) continuous_id continuous_const

private lemma jet_any (i μ b c t) :
    S.keys.jet i μ b c t = S.vanish i μ ⟨b, safe c, safe_le c⟩ t :=
  (hk.projects_head_any i μ b c t).2.2

lemma jet_continuous (i μ b c) : Continuous (S.keys.jet i μ b c) := by
  rw [show S.keys.jet i μ b c = _ from funext (hk.jet_any i μ b c)]
  exact hk.continuous_vanish ..

lemma continuous_jet_center (i μ b t) :
    Continuous (fun c => S.keys.jet i μ b c t) := by
  simp_rw [hk.jet_any]
  let g : Cp p → Center (Cp p) := fun x => ⟨b, safe x, safe_le x⟩
  exact continuous_iff_continuousAt.mpr fun c =>
    hk.tendsto_vanish i μ (a := g c) (b := g)
      (Eventually.of_forall fun _ => rfl) (continuous_safe.tendsto c) t

lemma repl_cont (i μ b c I) : Tendsto
    (fun a => rk (S.keys.op i μ b (.taylor I a) - S.keys.op i μ b (.taylor I c) :
      End (W.V i))) (𝓝 c) (𝓝 0) := by
  let J := clipBand (S.width μ) I
  have hj := clipBand_in (S.width_pos μ).le I
  apply squeeze_zero (fun _ => rk_nonneg _)
    (g := fun a => dist (S.keys.jet i μ b (sanitize J a) J.length)
      (S.keys.jet i μ b (sanitize J c) J.length))
  · intro a
    have ha := hk.proper.tay i μ b _ _ (hj.taylor a)
    have hc := hk.proper.tay i μ b _ _ (hj.taylor c)
    rw [S.normalize_op, S.normalize_op _ _ _ (.taylor I c), Move.normalize, Move.normalize]
    refine (rk_sub_idem ha.1 hc.1).trans_le ?_
    rw [ha.2.1, hc.2.1, dirDist_self, zero_add, ha.2.2, hc.2.2]
    exact dirDist_le_dist ..
  · exact tendsto_iff_dist_tendsto_zero.mp
      (((hk.continuous_jet_center i μ b J.length).comp (continuous_sanitize J)).tendsto c)

lemma criterion (i μ) (f : End (W.V i))
    (h : ∀ (b : Bool) (a : Cp p), IsIntegral ℤ a →
      Set.Icc 0 (S.keys.width μ) ⊆
        closure {s | push (S.keys.jet i μ b a s) f ≤ S.keys.jet i μ b a s})
    (b t) : Commute (S.keys.op i μ b t) f := by
  refine Eq.symm (hk.proper.wire_of_jet hk.proper f rfl ?_ b t)
  intro b c s hc hs hs'
  have k (a : Cp p) (ha : IsIntegral ℤ a) :
      (S.keys.jet i μ b a s).push f ≤ S.keys.jet i μ b a s := by
    have co := hk.jet_continuous i μ b a
    exact (isClosed_le ((continuous_push f).comp co) co).closure_subset
      (h b a ha ⟨hs, hs'⟩)
  have co := hk.continuous_jet_center i μ b s
  exact closure_minimal (fun {a} => k a) (isClosed_le ((continuous_push f).comp co) co)
    (algebraic_dense c hc)

lemma jet_center (i μ) (a : Center (Cp p)) (s) :
    S.keys.jet i μ a.rev a.z s = S.vanish i μ a s :=
  hk.jet_eq i μ _ _ s a.integral

lemma van_limit (i μ) (a : Center (Cp p)) (s) :
    Tendsto (fun r : ℝ => S.cut i (steep μ a r s)) atTop
      (𝓝 (S.keys.jet i μ a.rev a.z s)) :=
  hk.jet_center i μ a s ▸ hk.tendsto_steep i μ a s

lemma limit (i μ) (a : Center (Cp p)) (s) :
    Tendsto (fun r : ℚ≥0 => gap len
        (S.cut i (oneTest μ ⟨a, (r : ℝ), by positivity⟩ ((r : ℝ) * s)))
        (S.keys.jet i μ a.rev a.z s))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun r : ℚ≥0 => (r : ℝ)) atTop atTop := by
    refine Monotone.tendsto_atTop_atTop (fun _ _ h => by exact_mod_cast h) (fun x => ?_)
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact ⟨n, by simpa using hn.le⟩
  refine (tendsto_iff_dist_tendsto_zero.mp ((hk.van_limit i μ a s).comp ht)).congr (fun r => ?_)
  rw [LengthLattice.dist_eq, Function.comp_apply, steep_nonneg _ _ (by positivity)]
  rfl

end Tuned
end BSDSpec.Timepiece.Reed

/-! ## Foreign cuts -/

namespace BSDSpec.Timepiece.Reed

open Filter Topology _root_.CategoryTheory CategoryTheory Limits BSD SharedCat FM
open BSD.Common.Hodge
open scoped Classical

variable {C : Type 1} [SmallCategory C] [Abelian C] [Length C] [Length.Complete C]
  {p : Nat.Primes} {M : Type} {L : Levels} {W : Windows p (len : C → ℝ) L}
  {S : Stack (Cp p) M W} {τ : Tuning} {i j : L.Index}

open Stack Stratum

namespace Tuned

variable {μ : M} {s : ℝ} {F : Finset (Test (Cp p) M)}
variable (hk : Tuned τ S)
include hk

/-- Colength on the crop, i.e. restricted to the vanishing kernel,
after compensating by surcharge. -/
lemma on_crop (a : Center (Cp p)) (hs : 0 ≤ s) (lt : s < S.width μ)
    (high : High i (F.image (surcharge μ a s))) :
    size (S.vanish i μ a s) -
      size (S.vanish i μ a s ⊓ S.strict i (F.image (surcharge μ a s))) =
    W.weight * i.m * (((S.width μ - s) / S.width μ) * bill τ (reduced S.width μ s) F) :=
  hk.squeeze a hs lt (hk.tendsto_steep ..) (hk.vanish_size i a hs lt.le) high

section Counts

variable (high : High i F) (away : ∀ T ∈ F, T.balls μ = .unit)

include high away

lemma vanish_meet (a : Center (Cp p)) (hs : 0 ≤ s) (le : s ≤ S.width μ) :
    size (S.vanish i μ a s ⊓ S.strict i F) =
      size (S.strict i F) * ((S.width μ - s) / S.width μ) := by
  rcases le.eq_or_lt with rfl | lt
  · simp [hk.vanish_width]
  have hid : F.image (surcharge μ a s) = F :=
    (Finset.image_congr (g := id) (fun T h => surcharge_foreign (away T h))).trans
      Finset.image_id
  have hb : bill τ (reduced S.width μ s) F = bill τ S.width F := by
    apply bill_congr_width
    intro T h ν ne
    exact reduced_ne (by rintro rfl; exact ne (away T h))
  have h := hk.on_crop a hs lt (i := i) (F := F) (by rwa [hid])
  rw [hid, hb, hk.vanish_size i a hs le] at h
  rw [hk.strict_size high]
  linear_combination -h

variable {J : Band}

lemma band_meet (b) (h : In (S.width μ) J) :
    size (S.strict i F) * (J.length / S.width μ) ≤ size (S.band i μ b J ⊓ S.strict i F) := by
  let A := S.vanish i μ (.zero b) J.fst
  let B := S.vanish i μ (.zero (!b)) (S.width μ - J.snd)
  let X := S.strict i F
  rw [show S.band i μ b J ⊓ S.strict i F = (A ⊓ X) ⊓ (B ⊓ X) by
      rw [inf_inf_inf_comm A X B X, inf_idem]; rfl]
  rw [eq_sub_of_add_eq (size_inf_add_size_sup ..)]
  apply le_trans _ (sub_le_sub_left
    (size_mono (show A ⊓ X ⊔ B ⊓ X ≤ X from sup_le inf_le_right inf_le_right)) _)
  unfold A B X
  rw [hk.vanish_meet high away _ h.1 h.fst_le, hk.vanish_meet high away _
    (sub_nonneg.mpr h.2) (sub_le_self _ h.snd_nonneg)]
  have hn := (S.width_pos μ).ne'
  apply le_of_eq
  unfold NonemptyInterval.length
  field_simp
  ring

private lemma splits (b) {c : Cp p} (h : Taylor (S.width μ) J c) :
    S.band i μ b J ⊓ S.strict i F ⊔
      S.vanish i μ ⟨b, c, h.2.1⟩ J.length ⊓ S.strict i F =
    S.strict i F := by
  have hd := (hk.band_compl i b h).disjoint
  apply eq_of_le_of_size_le (sup_le inf_le_right inf_le_right)
  rw [eq_sub_of_add_eq' (size_inf_add_size_sup ..),
    (Disjoint.mono inf_le_left inf_le_left hd).eq_bot, size_bot, sub_zero,
    hk.vanish_meet high away _ J.length_nonneg h.1.length_le]
  refine le_trans ?_ (add_le_add (hk.band_meet high away b h.1) le_rfl)
  rw [← mul_add, ← add_div, add_sub_cancel, div_self (S.width_pos μ).ne', mul_one]

private lemma strict_taylor (b) {c : Cp p} (h : Taylor (S.width μ) J c) :
    (S.strict i F).push (S.keys.op i μ b (.taylor J c)) ≤ S.strict i F := by
  have p := hk.projects_taylor i b h
  rw [Subobject.push_le_iff_le_pull]
  apply FM.le_iff.mpr
  intro x hx
  rw [← hk.splits high away b h, FM.mem_sup] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  rw [mem_inf, p.fixed] at hy
  rw [mem_inf, ← p.2.2, mem_kernelSubobject] at hz
  rw [FM.mem_pull, map_add, hz.1, add_zero, hy.1]
  exact hy.2

lemma strict_stable (b t) : (S.strict i F).push (S.keys.op i μ b t) ≤ S.strict i F := by
  have pos := (S.width_pos μ).le
  cases t with
  | taylor J c =>
    rw [S.normalize_op]
    exact hk.strict_taylor high away b ((clipBand_in pos J).taylor c)
  | freq J =>
    have g s : (S.strict i F).push (S.initial i μ b s) ≤ S.strict i F := by
      rw [← S.initial_eq]
      exact hk.strict_taylor high away b ⟨left_in pos _, by simp, Or.inl rfl⟩
    rw [S.freq_eq, sub_eq_add_neg]
    exact Subobject.push_add_le_same (g _) (by erw [Subobject.push_neg]; exact g _)

end Counts

lemma raw_stable (i μ b t) (F) (away : ∀ T ∈ F, T.balls μ = .unit) :
    (S.raw i F).push (S.keys.op i μ b t) ≤ S.raw i F := by
  obtain ⟨j, e, same, hi⟩ := high_exists i F
  have h := hk.lower e μ b t
  rw [hk.raw_eq F e same hi, ← Subobject.push_comp, ← h, Subobject.push_comp]
  exact Subobject.push_mono _ (hk.strict_stable hi away b t)

lemma cut_stable (i μ b t) (T) (away : T.balls μ = .unit) :
    (S.cut i T).push (S.keys.op i μ b t) ≤ S.cut i T := by
  rw [← hk.raw_single]
  exact hk.raw_stable i μ b t _ (by simpa)

lemma tail_stable (i μ b t d) :
    (W.tail i d).push (S.keys.op i μ b t) ≤ W.tail i d := by
  rw [← hk.tail]
  exact hk.cut_stable i μ b t _ rfl

lemma commute (i μ ν b b' t t') (h : μ ≠ ν) :
    Commute (S.keys.op i μ b t) (S.keys.op i ν b' t') := by
  refine hk.proper.wire_of_jet hk.proper (S.keys.op i μ b t) rfl ?_ b' t'
  intro d c s hc _ _
  rw [hk.jet_eq _ _ _ _ _ hc]
  refine le_iInf fun n => (Subobject.push_mono _ (hk.vanish_le i ν ⟨d, c, hc⟩ n s)).trans
    (hk.cut_stable i μ b t _ ?_)
  exact _root_.ite_eq_right h

/-! ## Elementary system -/

theorem elementary : Elementary S S.keys where
  width := rfl
  normalize := hk.proper.norm
  limit i μ a s _ _ := hk.limit i μ a s
  frequency := hk.proper.freq
  taylor := hk.proper.tay
  size i μ b J h := by rw [hk.H_eq]; exact hk.band_size i b h
  add i μ b I J _ _ := freq_add S i μ b I J
  flip i μ b J _ := by rw [hk.H_eq, hk.H_eq]; exact S.band_flip i μ b J
  inverse i μ b _ s hc := hk.inverse i μ b hc s
  lower := hk.lower
  commute := hk.commute
  criterion := hk.criterion

end Tuned
end BSDSpec.Timepiece.Reed

end OAI.NumberTheory.BirchSwinnertonDyer
