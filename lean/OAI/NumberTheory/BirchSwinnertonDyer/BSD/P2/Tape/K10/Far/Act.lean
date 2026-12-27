module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Bar


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology

namespace BSD.P2.Tape.K10.Far
open H SharedCat

variable {A : Arith}
variable [Shifts A] {X Y : A.C}

abbrev lo (f : TimeAxis → Cut X) (y : TimeAxis) : ℝ → Cut X :=
  fun n => f (y * low n)

omit [Shifts A] in
lemma lo_def (f : TimeAxis → Cut X) (y : TimeAxis) :
    lo f y = fun n => f (y * low n) := rfl

omit [Shifts A] in
lemma visible_of_cheap {f : TimeAxis → Cut X} (h : ∀ y, Cheap (lo f y)) (z) :
    Visible (f z) := by
  simpa [lo] using (h (z * (low 0)⁻¹)).visible 0

variable [Neutral X] [Neutral Y] {f g : TimeAxis → Cut X}

def Match (f : TimeAxis → Cut X) :=
  ∀ ε > 0, ∃ δ > 0, ∀ (G : Germ) (z : TimeAxis), ∀ b > 0, b / z.R ≤ δ →
    dist (G.bar b (fun _ => f z)) (G.bar b (lo f (z * G.θ⁻¹))) ≤ b * ε

structure Act (f : TimeAxis → Cut X) : Prop where
  continuous : Continuous f
  cheap : ∀ y, Cheap (lo f y)
  match' : Match f

namespace Act

lemma visible (hf : Act f) : ∀ z, Visible (f z) := visible_of_cheap hf.cheap

lemma move (hf : Act f) (u : TimeAxis) : Act (fun z => f (u * z)) where
  continuous := hf.continuous.comp (continuous_const.mul continuous_id)
  cheap y := by simpa only [lo_def, ← mul_assoc] using hf.cheap (u * y)
  match' ε he := by
    obtain ⟨δ,hδ,h⟩ := hf.match' ε he
    refine ⟨_, mul_pos hδ u.R_pos, fun G z b hb hle => ?_⟩
    simpa only [lo_def, ← mul_assoc] using h G (u * z) b hb (by
      rw [TimeType.mul_R, mul_comm, ← div_div]
      exact (div_le_iff₀ u.R_pos).mpr hle)

lemma clear {s : Cut X} (hs : Clear s) : Act (fun _ => s) where
  continuous := continuous_const
  cheap _ := .const hs
  match' ε he := ⟨1,one_pos,fun G z b hb _ => by simpa [lo] using (mul_pos hb he).le⟩

lemma top : Act (fun _ => (⊤ : Cut X)) := clear (clear_top _)
lemma bot : Act (fun _ => (⊥ : Cut X)) := clear (clear_bot _)

variable [H.Good A]

lemma inf (hf : Act f) (hg : Act g) : Act (fun z => f z ⊓ g z) where
  continuous := hf.continuous.inf hg.continuous
  cheap y := (hf.cheap y).inf (hg.cheap y)
  match' ε he := by
    obtain ⟨δ,hδ,h⟩ := hf.match' _ (half_pos he)
    obtain ⟨η,hη,h'⟩ := hg.match' _ (half_pos he)
    refine ⟨_,lt_min hδ hη,fun G z b hb hle => ?_⟩
    obtain ⟨h1,h2⟩ := le_min_iff.mp hle
    rw [G.bar_const_inf hb.le (hf.visible z) (hg.visible z),
      G.bar_cheap_inf hb.le (hf.cheap _) (hg.cheap _), ← add_halves ε, mul_add]
    exact (dist_inf_le_add ..).trans (add_le_add (h _ _ _ hb h1) (h' _ _ _ hb h2))

lemma sup (hf : Act f) (hg : Act g) : Act (fun z => f z ⊔ g z) where
  continuous := hf.continuous.sup hg.continuous
  cheap y := (hf.cheap y).sup (hg.cheap y)
  match' ε he := by
    obtain ⟨δ,hδ,h⟩ := hf.match' _ (half_pos he)
    obtain ⟨η,hη,h'⟩ := hg.match' _ (half_pos he)
    refine ⟨_,lt_min hδ hη,fun G z b hb hle => ?_⟩
    obtain ⟨h1,h2⟩ := le_min_iff.mp hle
    rw [G.bar_const_sup hb.le (hf.visible z) (hg.visible z),
      G.bar_cheap_sup hb.le (hf.cheap _) (hg.cheap _), ← add_halves ε, mul_add]
    exact (dist_sup_le_add ..).trans (add_le_add (h _ _ _ hb h1) (h' _ _ _ hb h2))

open Limits

omit [H.Good A] in
lemma morphism (φ : Cut X → Cut Y) (hf : ∀ z, Visible (f z))
    (h : ∀ (G : Germ) (b : ℝ) {u v : ℝ → Cut X}, (∀ n, Visible (u n)) →
      (∀ n, Visible (v n)) →
      dirDist (G.bar b (fun n => φ (u n))) (G.bar b (fun n => φ (v n))) =
        dirDist (G.bar b u) (G.bar b v)) :
    Match (fun z => φ (f z)) ↔ Match f := by
  have e (G : Germ) (b z y) :
      dist (G.bar b (fun _ => φ (f z))) (G.bar b (lo (fun u => φ (f u)) y)) =
        dist (G.bar b (fun _ => f z)) (G.bar b (lo f y)) := by
    rw [dist_eq_dirDist_add, dist_eq_dirDist_add]
    exact congrArg₂ _ (h _ _ (fun _ => hf _) (fun _ => hf _)) (h _ _ (fun _ => hf _) (fun _ => hf _))
  simp only [Match, e]

lemma matched_push (i : X ⟶ Y) [Mono i] (hf : ∀ z, Visible (f z)) :
    Match (fun z => pushCut i (f z)) ↔ Match f :=
  morphism (pushCut i) hf (fun G b => G.dir_bar_push b i (saturated_image i))

lemma matched_pull (p : Y ⟶ X) [Epi p] (hf : ∀ z, Visible (f z)) :
    Match (fun z => pullCut p (f z)) ↔ Match f :=
  morphism (pullCut p) hf (fun G b => G.dir_bar_pull b p)

lemma push (hf : Act f) (p : X ⟶ Y) : Act (fun z => pushCut p (f z)) where
  continuous := by have := hf.continuous; fun_prop
  cheap y := (hf.cheap y).push p
  match' := by
    let a := factorThruImage p
    have e : a ≫ image.ι p = p := image.fac p
    rw [← e]
    simp only [pushCut_comp]
    have ra (z) := (hf.visible z).push a
    rw [matched_push _ ra, ← matched_pull a ra]
    simp only [pullCut_pushCut]
    exact ((clear ((clear_bot _).pull a)).sup hf).match'

lemma pull (hf : Act f) (p : Y ⟶ X) : Act (fun z => pullCut p (f z)) where
  continuous := by have := hf.continuous; fun_prop
  cheap y := (hf.cheap y).pull p
  match' := by
    let a := image.ι p
    have e : factorThruImage p ≫ a = p := image.fac p
    rw [← e]
    simp only [pullCut_comp]
    have ra (z) := (hf.visible z).pull a
    rw [matched_pull _ ra, ← matched_push a ra]
    simp only [pushCut_pullCut]
    exact ((clear ((clear_top _).push a)).inf hf).match'

private lemma rank_match (hf : Act f) (G : Germ) (z : TimeAxis) :
    size (f z) = meanRank G.ω (lo f (z * G.θ⁻¹)) := by
  rw [← dist_le_zero]
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨δ,hδ,h⟩ := hf.match' ε he
  have hb := mul_pos hδ z.R_pos
  have g := (dist_size_le ..).trans (h G z _ hb (mul_div_cancel_right₀ _ z.R_pos.ne').le)
  rw [G.size_bar hb.le (fun _ => hf.visible z) tendsto_const_nhds,
    G.size_bar hb.le (hf.cheap _).visible (lim_rank ..),
    Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hb] at g
  rw [Real.dist_eq, zero_add]
  exact le_of_mul_le_mul_left g hb

lemma rank (hf : Act f) (z) : size (f z) = size (f 1) := by
  have h y : size (f y) = meanRank (Ultrafilter.of atTop) (lo f 1) := by
    obtain ⟨G,hG,hω⟩ := exists_germ y _ (Ultrafilter.of_le _)
    simpa [hG,hω] using hf.rank_match G y
  exact (h z).trans (h 1).symm

lemma dir (hf : Act f) (hg : Act g) (z) :
    dirDist (f z) (g z) = dirDist (f 1) (g 1) := by
  rw [dirDist, dirDist, hf.rank z, (hf.inf hg).rank z]

lemma isometry (hf : Act f) (hg : Act g) (z) : dist (f z) (g z) = dist (f 1) (g 1) := by
  rw [dist_eq_dirDist_add, dist_eq_dirDist_add, hf.dir hg z, hg.dir hf z]

end Act

lemma shrink (x : ℝ) {ε : ℝ} (he : 0 < ε) : ∃ d > 0, d * x ≤ ε := by
  rcases le_or_gt x 0 with hx | hx
  · exact ⟨1, one_pos, by simpa using hx.trans he.le⟩
  · exact ⟨_, div_pos he hx, (div_mul_cancel₀ _ hx.ne').le⟩

variable [H.Good A]

namespace Germ

variable (G : Germ) {u v : ℝ → Cut X} {s t : ℝ → Cut Y}

lemma dir_pair (b)
    (hu : ∀ n, Visible (u n)) (hv : ∀ n, Visible (v n))
    (hs : ∀ n, Visible (s n)) (ht : ∀ n, Visible (t n)) :
    dirDist (G.bar b (fun n => box (u n) (s n))) (G.bar b (fun n => box (v n) (t n))) ≤
      dirDist (G.bar b u) (G.bar b v) * mass Y + mass X * dirDist (G.bar b s) (G.bar b t) := by
  refine (dirDist_triangle ..).trans (add_le_add (G.dir_bar_box_left_le _ hu hv hs) ?_)
  rw [G.dir_bar_box_right _ hv hs ht]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (meanRank_nonneg ..)) (dirDist_nonneg ..)

lemma dist_pair (b)
    (hu : ∀ n, Visible (u n)) (hv : ∀ n, Visible (v n))
    (hs : ∀ n, Visible (s n)) (ht : ∀ n, Visible (t n)) :
    dist (G.bar b (fun n => box (u n) (s n))) (G.bar b (fun n => box (v n) (t n))) ≤
      dist (G.bar b u) (G.bar b v) * mass Y + mass X * dist (G.bar b s) (G.bar b t) := by
  rw [dist_eq_dirDist_add, dist_eq_dirDist_add, dist_eq_dirDist_add, add_mul, mul_add,
    add_add_add_comm]
  exact add_le_add (G.dir_pair _ hu hv hs ht) (G.dir_pair _ hv hu ht hs)

end Germ

namespace Act

lemma pair (hf : Act f) {g : TimeAxis → Cut Y} (hg : Act g) :
    Act (fun z => box (f z) (g z)) where
  continuous := continuous_iff_continuousAt.mpr (fun z =>
    box_tendsto (hf.continuous.tendsto z) (hg.continuous.tendsto z))
  cheap y := (hf.cheap y).box (hg.cheap y)
  match' ε he := by
    obtain ⟨d,hd,hle⟩ := shrink (mass Y + mass X) he
    obtain ⟨δ,hδ,h⟩ := hf.match' d hd
    obtain ⟨η,hη,h'⟩ := hg.match' d hd
    refine ⟨_,lt_min hδ hη,fun G z b hb hb' => ?_⟩
    obtain ⟨h1,h2⟩ := le_min_iff.mp hb'
    refine (G.dist_pair _ (fun _ => hf.visible z) (hf.cheap (z * G.θ⁻¹)).visible
      (fun _ => hg.visible z) (hg.cheap (z * G.θ⁻¹)).visible).trans ?_
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_right (h _ _ _ hb h1) (mass_nonneg _))
      (mul_le_mul_of_nonneg_left (h' _ _ _ hb h2) (mass_nonneg _))) ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left hle hb.le)
    exact le_of_eq (by ring)

lemma tensor {g : TimeAxis → Cut Y} (hf : Act f) (hg : Act g) :
    Act (fun z => f z ⊗ₖ g z) := by
  have h := (hf.pair (bot (X := Y))).inf (bot.pair hg)
  simpa only [box_bot, bot_box, ← tensorCut_eq_inf] using h

lemma unwrap (cheap : ∀ y, Cheap (lo f y))
    (approx : ∀ ε > 0, ∃ Y : A.C, ∃ _ : Neutral Y,
      ∃ (u : TimeAxis → Cut Y) (m : ℝ) (g : TimeAxis → Cut (Y ⊗ X)),
      Act u ∧ 0 < m ∧ (∀ z, mass Y - size (u z) = m) ∧ Act g ∧
      ∀ z, dist (box (u z) (f z)) (g z) ≤ m * ε) :
    Act f where
  cheap := cheap
  continuous := by
    refine continuous_iff_continuousAt.mpr fun z => Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨Y,_,u,m,g,hu,hm,sz,hg,h⟩ := approx (ε/3) (by positivity)
    have c : Continuous (fun y => dist (box (u y) (f z)) (g y)) := by
      have := hu.continuous
      have := hg.continuous
      unfold box
      fun_prop
    have hz : dist (box (u z) (f z)) (g z) < m * (ε - ε/3) :=
      (h _).trans_lt (mul_lt_mul_of_pos_left (by linarith) hm)
    filter_upwards [(c.tendsto z).eventually_lt_const hz] with y hy
    rw [dist_comm] at hy
    rw [← mul_lt_mul_iff_right₀ hm, ← sz y, ← dist_box_right, sz]
    exact (dist_triangle ..).trans_lt ((add_lt_add_of_le_of_lt (h _) hy).trans_le
      (le_of_eq (by ring)))
  match' ε he := by
    obtain ⟨Y,_,u,m,g,hu,hm,sz,hg,h⟩ := approx (ε/4) (by positivity)
    have vf := visible_of_cheap cheap
    have ep : 0 < m * (ε/4) := by positivity
    obtain ⟨d,hd,hd'⟩ := shrink (mass X) ep
    obtain ⟨δ,hδ,h₁⟩ := hg.match' _ ep
    obtain ⟨η,hη,h₂⟩ := hu.match' d hd
    refine ⟨_,lt_min hδ hη,fun G z b hb hle => ?_⟩
    obtain ⟨hb₁,hb₂⟩ := le_min_iff.mp hle
    apply le_of_mul_le_mul_left _ hm
    have e : meanRank G.ω (fun _ => u z) = size (u z) :=
      tendsto_nhds_unique (lim_rank ..) tendsto_const_nhds
    let y := z * G.θ⁻¹
    rw [dist_eq_dirDist_add, mul_add]
    have e₁ := G.dir_bar_box_right b (fun _ => hu.visible z)
      (fun _ => vf z) (cheap y).visible
    have e₂ := G.dir_bar_box_right b (fun _ => hu.visible z)
      (cheap y).visible (fun _ => vf z)
    rw [e, sz] at e₁ e₂
    rw [← e₁, ← e₂, ← dist_eq_dirDist_add]
    have a := G.dist_bar_le hb.le (fun _ => (hu.visible z).box (vf z))
      (fun _ => hg.visible z) (fun _ => h z)
    have c := G.dist_bar_le hb.le (fun n => ((hu.cheap y).visible n).box ((cheap y).visible n))
      (hg.cheap y).visible (fun _ => h _)
    have l := G.dist_pair b (fun _ => hu.visible z) (hu.cheap y).visible (cheap y).visible (cheap y).visible
    rw [dist_self, mul_zero, add_zero] at l
    have l := l.trans (mul_le_mul_of_nonneg_right (h₂ _ _ _ hb hb₂) (mass_nonneg _))
    rw [dist_comm] at c l
    rw [mul_assoc] at l
    have l := l.trans (mul_le_mul_of_nonneg_left hd' hb.le)
    have l := (dist_triangle ..).trans (add_le_add c l)
    have l := (dist_triangle ..).trans (add_le_add (h₁ _ _ _ hb hb₁) l)
    exact (dist_triangle ..).trans ((add_le_add a l).trans (le_of_eq (by ring)))

lemma close (h : ∀ ε > 0, ∃ g, Act g ∧ ∀ z, dist (f z) (g z) ≤ ε) : Act f := by
  apply unwrap
  · intro y
    refine Cheap.close fun ε he => ?_
    obtain ⟨_,hg,h⟩ := h ε he
    exact ⟨_,hg.cheap y,fun _ => h _⟩
  · intro ε he
    obtain ⟨_,hg,h⟩ := h ε he
    refine ⟨𝟙_ A.C,inferInstance,_,1,_,bot,one_pos,by simp,bot.pair hg,fun z => ?_⟩
    rw [dist_box_right]
    simpa using h z

lemma closed : IsClosed {f : TimeAxis → Cut X | Act f} := by
  rw [← closure_subset_iff_isClosed]
  intro f hf
  refine close fun ε he => ?_
  obtain ⟨g,hg,hd⟩ := mem_closure_iff.mp hf {g | dist (f 1) (g 1) < ε}
    (isOpen_lt (by fun_prop) continuous_const) (by simpa)
  refine ⟨g,hd,fun z => ?_⟩
  have e : dist (f z) (g z) = dist (f 1) (g 1) :=
    closure_minimal
      (show {u | Act u} ⊆ {u : TimeAxis → Cut X | dist (u z) (g z) = dist (u 1) (g 1)}
       from fun _ hu => Act.isometry hu hd z)
      (isClosed_eq (by fun_prop) (by fun_prop)) hf
  exact e.le.trans (le_of_lt hg)

end Act

end BSD.P2.Tape.K10.Far

end OAI.NumberTheory.BirchSwinnertonDyer
