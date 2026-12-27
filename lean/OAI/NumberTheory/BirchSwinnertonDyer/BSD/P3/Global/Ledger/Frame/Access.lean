module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Ledger.Frame.Completion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Kernel

/-!
# Differential bound via two lifts; assembling the height bank
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

universe u
open Vol Probe Probe.RAb SharedCat QForm
open scoped ENNReal
namespace Ledger

variable {P : Probe.{u}} [P.Saturated]
variable {X Y Z W : QForm P}
attribute [local irreducible] Frac.functor

open Filter Topology RAb.Part
namespace Frame
variable (b : Frame X)

omit [P.Saturated] in
theorem almost_killed (D : P.RAb) (fin : D.entropy ≠ ⊤) (z : IsZero (Frac.obj none D))
    {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ i, h (⊤ : D.Part) (Part.preimage ⊥ (Frac.block none 0 i • 𝟙 D)) ≤ ε := by
  let K (i : ℕ) := kernelSubobject (Frac.block none 0 i • 𝟙 D)
  have m : Monotone K := by
    refine monotone_nat_of_le_succ fun i => ?_
    dsimp [K]
    rw [Frac.block_succ, mul_comm, mul_smul]
    have eq (a : ℕ) (f : D ⟶ D) : a • f = f ≫ (a • 𝟙 D) := by
      rw [Preadditive.comp_nsmul, Category.comp_id]
    rw [eq _ (_ • _), Subobject.kernel_comp]
    exact Subobject.kernel_le_pull ..
  have e : ⨆ i, (K i).part = ⊤ := by
    rw [← Subobject.part_iSup K m.directed_le, ← Frac.kernelSubobject_ι]
    rw [Subobject.kernel_eq_top_iff.mpr (z.eq_of_tgt _ _), Subobject.part_top]
  have g : D.entropy < ε + ⨆ i, h (K i).part 0 := by
    rw [← h_iSup, e]
    simpa using! (ENNReal.add_lt_add_iff_right fin).mpr he
  rw [ENNReal.add_iSup] at g
  obtain ⟨i, hi⟩ := lt_iSup_iff.mp g
  refine ⟨i, ?_⟩
  rw [← Subobject.part_kernel]
  rw [← h_add_top (K i).part] at hi
  exact le_of_lt (lt_of_add_lt_add_right hi)

theorem denomination (c : Frame Y) (d : X ⟶ Y) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ i, h b.L.part (c.L.part.preimage (genericMap (Frac.block none 0 i • d))) ≤ ε := by
  obtain ⟨F, u, hu, _, l⟩ := b.integral
  obtain ⟨G, v, hv, _, l'⟩ := c.integral
  obtain ⟨H, s, g, is, roof⟩ := Form.exists_roof (u ≫ d ≫ inv v)
  have sq : Form.homQ s ≫ u ≫ d = Form.homQ g ≫ v := by
    rw [← roof, Category.assoc, Category.assoc, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]
  let C := cokernel s
  have ex : ExactPair (Form.homQ s) (Form.homQ (cokernel.π s)) :=
    (ExactPair.cokernel s).map (Form.rat P)
  have z : IsZero C.toQ := by
    rw [IsZero.iff_id_eq_zero, ← cancel_epi (Form.homQ (cokernel.π s)),
      Category.comp_id, comp_zero, ← cancel_epi (Form.homQ s), ex.zero, comp_zero]
  obtain ⟨i, hi⟩ := almost_killed C.src
    (C.toQ.finite_model_iff.mpr (QForm.rank.len_of_isZero z))
    (C.toQ.isZero_iff.mp z) he
  let p := Form.srcMap (cokernel.π s)
  let k := seed F ≫ genericMap u
  have good : Form.srcMap s ≫ k ≫ genericMap d =
      Form.srcMap g ≫ seed G ≫ genericMap v := by
    dsimp [k]
    rw [Category.assoc, src_seed_assoc, src_seed_assoc, ← genericMap_comp,
      ← genericMap_comp, sq, genericMap_comp]
  have exs : ExactPair (Form.srcMap s) p :=
    (ExactPair.cokernel s).map (Form.srcFunctor P)
  have le : kernelSubobject p ≤ c.L.pull (k ≫ genericMap d) := by
    rw [← pair_iff.mp exs, ← Subobject.push_le_iff_le_pull, ← Subobject.image_comp, good,
      Subobject.image_comp, ← l', ← Subobject.image_comp (seed G)]
    exact Subobject.push_le_image ..
  let n := Frac.block none 0 i
  refine ⟨i, ?_⟩
  rw [← l, ← Subobject.image_comp, Subobject.part_image, h_image, ← preimage_comp]
  calc
    _ ≤ h ⊤ ((Part.preimage ⊥ (n • 𝟙 C.src)).preimage p) := by
      apply h_anti_right
      have a : p ≫ (n • 𝟙 _) = (n • 𝟙 _) ≫ p := by
        rw [Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.id_comp, Category.comp_id]
      have a' : k ≫ genericMap (n • d) = (n • 𝟙 _) ≫ k ≫ genericMap d := by
        rw [genericMap_nsmul, Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.id_comp]
      change _ ≤ c.L.part.preimage (k ≫ genericMap (n • d))
      rw [← preimage_comp, a, a', preimage_comp, preimage_comp]
      apply Part.preimage_mono
      rw [← Subobject.part_kernel, ← Subobject.part_pull]
      exact Subobject.part_mono le
    _ ≤ ε := by rw [← h_image, image_top]; exact hi

structure Guard (c : Frame Y) (d : X ⟶ Y) (ε : ℝ≥0∞) (k : ℝ) : Prop where
  discrete : h b.L.part (c.L.part.preimage (genericMap d)) ≤ ε
  real (t : ℝ) : h (b.ball t) ((c.ball (t+k)).preimage (archMap d)) ≤ ε

theorem guard (c : Frame Y) (d : X ⟶ Y) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ i k, 0 ≤ k ∧ b.Guard c (Frac.block none 0 i • d) ε k := by
  obtain ⟨i, hi⟩ := b.denomination c d he
  let f : b.room ⟶ c.room := Ban.homOf (archMap (Frac.block none 0 i • d))
  obtain ⟨k, hk, ge⟩ := (((ocost_tendsto f).eventually (gt_mem_nhds he)).and
    (eventually_ge_atTop 0)).exists
  refine ⟨i, k, ge, hi, fun t => ?_⟩
  rw [ball, ball, add_comm, Real.exp_add]
  exact (Ban.ocost_scaled_preimage f k (Real.exp_pos t)).ge.trans (le_of_lt hk)

omit [P.Saturated] in
private theorem via_image {A B A' B' : P.RAb} {f : A ⟶ B} {g : A' ⟶ B'}
    {i : A ⟶ A'} {j : B ⟶ B'} (c : i ≫ g = f ≫ j)
    {D D' E E'} (l : D' ≤ Part.image D i) (r : Part.image E j ≤ E') :
    h D' (E'.preimage g) ≤ h D (E.preimage f) := by
  refine (h_mono_left l _).trans ?_
  rw [h_image, ← preimage_comp, c, preimage_comp]
  exact h_anti_right _ (preimage_mono _ (image_le_iff_le_preimage.mp r))

omit [P.Saturated] in
private theorem via_pre {A B A' B' : P.RAb} {f : A ⟶ B} {g : A' ⟶ B'}
    {i : A ⟶ A'} {j : B ⟶ B'} (c : i ≫ g = f ≫ j)
    {D D' E E'} (l : Part.preimage D' i = D) (r : Part.preimage E' j = E) :
    h D (E.preimage f) ≤ h D' (E'.preimage g) := by
  rw [← l, ← r, ← preimage_comp, ← c, preimage_comp]
  exact h_preimage_le ..

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {ε : ℝ≥0∞} {k : ℝ}

abbrev pow (ι : Type) [Fintype ι] := b.rows (std X ι)

theorem wide_amap (i : Y ⟶ X) :
    (wide (std Y ι)).Matches (wide (std X ι)) (genericMap (amap ι i)) (genericMap i) :=
  (matches_amap ι i).fmap _

theorem high_amap (i : Y ⟶ X) :
    (high (std Y ι)).Matches (high (std X ι)) (archMap (amap ι i)) (archMap i) :=
  (matches_amap ι i).fmap _

variable {b} in
theorem Guard.sub {d : arr X ι ⟶ arr X κ}
    (g : (b.pow ι).Guard (b.pow κ) d ε k)
    (f : arr Y ι ⟶ arr Y κ) (i : Y ⟶ X) [Mono i]
    (comm : f ≫ amap κ i = amap ι i ≫ d) :
    ((b.sub i).pow ι).Guard ((b.sub i).pow κ) f ε k := by
  constructor
  · have c := congrArg genericMap comm.symm
    rw [genericMap_comp, genericMap_comp] at c
    refine (via_pre c ?_ ?_).trans g.discrete <;>
      rw [← Subobject.part_pull, rows_L, (wide_amap i).pull, rows_L, sub_L]
  · intro t
    have c := congrArg archMap comm.symm
    rw [archMap_comp, archMap_comp] at c
    refine (via_pre c ?_ ?_).trans (g.real t) <;>
      rw [rows_ball, rect_preimage (high_amap i), rows_ball, sub_ball]

variable {b} in
theorem Guard.quotient {d : arr X ι ⟶ arr X κ}
    (g : (b.pow ι).Guard (b.pow κ) d ε k)
    (f : arr Y ι ⟶ arr Y κ) {q : X ⟶ Y} (hq : Liquid q)
    (comm : d ≫ amap κ q = amap ι q ≫ f) :
    ((b.quotient hq).pow ι).Guard ((b.quotient hq).pow κ) f ε (1+k) := by
  constructor
  · have c := congrArg genericMap comm.symm
    rw [genericMap_comp, genericMap_comp] at c
    refine (via_image c ?_ ?_).trans g.discrete <;>
      rw [← Subobject.part_push, rows_L, rows_L, (wide_amap q).push] <;> exact le_rfl
  · intro t
    have c := congrArg archMap comm.symm
    rw [archMap_comp, archMap_comp] at c
    rw [← add_assoc]
    refine (via_image c ?_ ?_).trans (g.real (t+1)) <;>
      rw [rows_ball, rows_ball, rect_image _ (high_amap q)]
    · exact rect_mono _ (b.back hq t)
    · exact rect_mono _ (b.onto hq _)

variable {b}

theorem Guard.box {d : X ⟶ Y} {c : Frame Y} (g : b.Guard c d ε k) (t : ℝ) :
    h ((b.box t).image (genericMap d)) (c.box (t+k)) ≤ ε + ε := by
  change h _ (c.L.part ⊓ _) ≤ _
  refine (h_inf_le ..).trans (add_le_add ?_ ?_)
  · rw [h_image]
    exact (h_mono_left (b.box_L t) _).trans g.discrete
  · rw [h_image, ← preimage_comp, toArch_naturality, preimage_comp]
    exact (h_mono_left (b.box_ball t) _).trans ((h_preimage_le ..).trans (g.real t))

theorem Guard.count {d : X ⟶ Y} {c : Frame Y} (g : b.Guard c d ε k)
    (t : ℝ) (he : ε ≠ ⊤) :
    b.count t ≤ ε.toReal + ε.toReal + c.N (imageSubobject d) (t+k) +
      b.N (kernelSubobject d) t := by
  have h0 := b.fill ⊤ (kernelSubobject d) t
  rw [N_top, top_inf_eq] at h0
  refine h0.trans (add_le_add ?_ le_rfl)
  rw [gap, region_top, shadow_kernel, ← h_image,
    ← ENNReal.toReal_add he he, N,
    ← ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨he, he⟩) (c.region_fin _ _)]
  refine ENNReal.toReal_mono (by simp [he, c.region_fin]) ?_
  refine (h_triangle_inf _ (c.box _) _).trans (add_le_add (g.box t) (h_mono_left ?_ _))
  rw [inf_comm, region, shadow_image]
  exact inf_le_inf_left _ (image_mono _ le_top)

theorem Guard.control {f : arr X ι ⟶ arr X κ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hk : 0 ≤ k)
    (g : (b.pow ι).Guard (b.pow κ) f (ENNReal.ofReal (δ/2)) k) :
    b.height.Control f δ (k * Fintype.card κ) := by
  let K := kernelSubobject f
  let I := imageSubobject f
  have r : m.r.size K + m.r.size I = m.r (arr X ι) := by
    unfold I
    rw [m.r_size, m.r_size, m.rank.size_imageSubobject, m.rank.size_kernel_add_rk, m.r_eq]
  have h : (b.pow ι).d ≤ δ + ((b.pow κ).dev I + m.r.size I * k) + (b.pow ι).dev K := by
    refine le_of_tendsto_of_tendsto' (limit _) (((N_shift ..).const_add δ).add (N_limit ..))
      (fun t => ?_)
    have h := g.count t ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    linarith [congrArg (· * t) r]
  have z := b.toll_top (std X ι)
  rw [toll, dev_top, Mass.size_top] at z
  have le := mul_le_mul_of_nonneg_right (m.size_le I) hk
  rw [m.r.rows (std X κ)] at le
  change b.toll _ K + b.toll _ I ≤ _
  rw [toll, toll]
  linarith [congrArg (b.c * ·) r]

theorem scale (n : ℕ) (f : X ⟶ Y) :
    kernelSubobject (Frac.block none 0 n • f) = kernelSubobject f ∧
      imageSubobject (Frac.block none 0 n • f) = imageSubobject f := by
  have h (Z : QForm P) : IsIso (Frac.block none 0 n • 𝟙 Z) := by
    rw [QForm.isIso_iff, genericMap_nsmul, genericMap_id]
    exact Z.local_generic.isIso_block ..
  let := h Y
  let := h X
  constructor
  · simpa only [Preadditive.comp_nsmul, Category.comp_id] using
      kernelSubobject_comp_mono f (Frac.block none 0 n • 𝟙 Y)
  · simpa only [Preadditive.nsmul_comp, Category.id_comp] using
      image_epi (Frac.block none 0 n • 𝟙 X) f

variable (b)

variable (a : Tray (QForm P))

private lemma rect_swap (F : QForm P ⥤ P.RAb) [F.Additive] (D : (F.obj X).Part) :
    rect ((std (a.obj X) ι).fmap F) (rect ((a.rows X).fmap F) D) =
      rect (((a.rows X).cols ι).fmap F) (rect ((std X ι).fmap F) D) :=
  (rect_refine D ((a.refines_left (.of ι) X).fmap F)).symm.trans
    (rect_refine D ((a.refines_right (.of ι) X).fmap F))

abbrev grow := b.rows (a.rows X)

private lemma grow_L : ((b.grow a).pow ι).L.part =
    rect (wide ((a.rows X).cols ι)) (b.pow ι).L.part := by
  rw [rows_L, rect_cut, rows_L, rect_cut, rows_L, rect_cut]
  exact rect_swap ..

private lemma grow_ball (t) : ((b.grow a).pow ι).ball t =
    rect (high ((a.rows X).cols ι)) ((b.pow ι).ball t) := by
  rw [rows_ball, rows_ball, rows_ball]
  exact rect_swap ..

variable {b} in
theorem Guard.grow {d : arr X ι ⟶ arr X κ}
    (g : (b.pow ι).Guard (b.pow κ) d ε k)
    {d₀}
    (w : ((a.rows X).cols ι).Matches ((a.rows X).cols κ) d₀ d) :
    ((b.grow a).pow ι).Guard ((b.grow a).pow κ) d₀ (a.n * ε) k := by
  constructor
  · have q : (wide _).Matches (wide _) (genericMap d₀) (genericMap d) := w.fmap _
    rw [grow_L, grow_L, rect_preimage q, h_rect]
    exact mul_le_mul_right g.discrete _
  · intro t
    have q : (high _).Matches (high _) (archMap d₀) (archMap d) := w.fmap _
    rw [grow_ball, grow_ball, rect_preimage q, h_rect]
    exact mul_le_mul_right (g.real t) _

def bank : Bank m X where
  h := b.height
  complete := b.complete
  intersect := b.intersect
  Liquid := Liquid
  epi l := l.1
  self a := ⟨inferInstance, (b.grow a).clean⟩
  sat := saturation
  small a _ _ l A := (((b.grow a).quotient l).sub A.arrow).height
  access {ι κ _ _} d δ hδ := by
    obtain ⟨n, k, hk, g⟩ := (b.pow ι).guard (b.pow κ) d
      (ENNReal.ofReal_pos.mpr (half_pos hδ))
    refine ⟨(1+k) * Fintype.card κ, by positivity, ?_⟩
    intro a d₀ w Y q l d' h A f h'
    let s := Frac.block none 0 n
    have g₀ := g.grow a (d₀ := s • d₀)
      ⟨fun _ => by rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, w.π]⟩
    have g' := g₀.quotient (s • d') l
      (by rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, h])
    have g'' := g'.sub (s • f) A.arrow (by rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, h'])
    have e : ENNReal.ofReal ((a.n : ℝ) * δ / 2) = a.n * ENNReal.ofReal (δ/2) := by
      rw [mul_div_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    rw [← e] at g''
    have w := g''.control (by positivity) (by positivity)
    rw [Height.Control, (scale n f).1, (scale n f).2] at w
    exact w

end Frame

end Ledger

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
