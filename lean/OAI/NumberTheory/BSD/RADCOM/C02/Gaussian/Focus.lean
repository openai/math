module
public import OAI.NumberTheory.BSD.RADCOM.C02.Gaussian.Turns

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02.Gaussian.Focus

open OAI.NumberTheory.HeckeWeil AR Ent G

open Web Tra Filter
open scoped Topology

variable {P : Type} {ν : P → ℝ} {s : Scale} {A B : Reg s}

section
variable {F : Frame} {W : Web F} [CompleteCat W]
  {r : Recode (frame s) F}
  {c : ∀ A : Reg s, ℝ → W (r A)}
  (k : AnchorLaws r c (0 ≤ ·)) (H : Horizon W)
  (hD : ∀ A ⦃t⦄, 0 ≤ t → c A t = H.D (r A) t)

abbrev line (r : Recode (frame s) F) (A : Reg s) (t : ℝ) : H.web (r A) :=
  H.glide 0 t

include hD

lemma line_pos (A) {t} (ht : 0 ≤ t) : H.project (c A t) = line H r A t := by
  rw [Horizon.project, hD A ht, ← flow_zero, proj_flow _ _ ht, proj_zero]

lemma lim_line (A t) : Lim (fun u => c A (u + t)) (line H r A t) :=
  (lim_zero.slide t).congr ((eventually_ge_atTop (-t)).mono
    fun _ hu => (hD A (neg_le_iff_add_nonneg.mp hu)).symm)

lemma lim_defect {D : F} {x : H.web (D ▣ r A)} {p} (hx : Lim p x)
    (g : Gate (A ×ₑ B) (A ×ₑ B)) (t : ℝ) :
    Tendsto (fun u => defect r g (p u) (c B (u + t))) atTop
      (𝓝 (defect r g x (line H r B t))) :=
  let h := hx.gten H (lim_line H hD B t)
  h.dist (h.gact H _)

include k
lemma laws : AnchorLaws r (line H r) (fun _ => True) where
  zero A := slide_zero _
  speed A t u _ _ := by
    have h := k.speed A zero_le_one le_rfl
    rw [hD A zero_le_one, k.zero, sub_zero, one_pow, mul_one] at h
    rw [line, line, Horizon.glide, Horizon.glide, dist_slide_self, mul_pow, sq_abs,
      ← h, size, mul_comm]
  center A _ _ := H.center_glide_zero _
  act _ _ _ := by rw [line, ← H.glide_act, act_zero]
  ten _ _ _ _ := by rw [line, line, ← H.glide_ten, ← H.glide_act, ten_zero, act_zero]
  control {A B} f t u _ _ h := by
    have l := (lim_line H hD A t).gten H (lim_line H hD B u)
    refine (Lim.congr (l.gact H _) ?_).unique l
    filter_upwards [eventually_ge_atTop (-u)] with v hv
    have h₁ := add_le_add le_rfl (a := v) h
    have h₂ := neg_le_iff_add_nonneg.mp hv
    exact k.control f (h₂.trans h₁) h₂ h₁
  ea x f p t _ :=
    le_of_tendsto_of_tendsto (lim_defect H hD (lim_rep x) _ t)
      ((lim_defect H hD (lim_rep x) _ t).const_mul 16)
      ((eventually_ge_atTop (-t)).mono fun _ hv =>
        k.ea _ f p (neg_le_iff_add_nonneg.mp hv))

end

section
variable {X : Type 1} [Cat X] (D : Tits X)

lemma line_zero [TransverseAPI.{1}] (x : Tra D) (t : ℝ) :
    pair x (slide 0 t) + pair x (slide 0 (-t)) = 0 := by
  simp only [pair_comm x, pair_slide, pair_zero_left]
  ring

lemma proj_le (x : X) : size (proj D x) ≤ size x := by
  rw [size, ← proj_zero D]
  exact dist_proj_le D x _

/-- Launch along an undisturbed ray commutes with launch along D. -/
lemma launch (p : Tits X) (h : ∀ u, 0 < u →
      size (proj D (p u)) = u * size (p 1))
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    flow D (p t) s = flow p (D s) t := by
  have z u (hu : 0 ≤ u) : dist (proj D (p u)) 0 = u * size (p 1) := by
    rcases hu.eq_or_lt with rfl | hu
    · simp
    exact h _ hu
  have ray : IsRay (fun u => flow D (p u) s) := by
    refine isRay_of_dist (v := size (p 1)) fun u w hu hw => le_antisymm
      ((dist_flow_le ..).trans_eq (p.dist_apply hu hw)) ?_
    apply le_trans _ (dist_proj_le D _ _)
    rw [proj_flow _ _ hs, proj_flow _ _ hs, dist_slide]
    apply le_trans _ (abs_dist_sub_le _ _ 0)
    rw [z u hu, z w hw, ← sub_mul, abs_mul, abs_of_nonneg (size_nonneg _)]
  simpa using ray.eq_flow p (.of_forall fun _ => (dist_flow_self _ _ hs).le) ht

end

variable {T : Stage ν}

section
variable (f : Focus T) (a : Anchored s T)

/-- Anchors point along the focus directions. -/
def Match : Prop :=
  ∀ A ⦃t⦄, 0 ≤ t → a.gen A t = f.gx.D (a.r A) t

variable {f a} (h : Match f a)
include h

lemma Match.loc (v A) {t} (ht : 0 ≤ t) :
    a.loc v A t = (f.ly v).D (a.r A) t := by
  rw [← a.solar v A ht, h A ht, f.R_D]

lemma coflow {v} {x : ℝ → T.Y v (a.r A)}
    (hx : Coflow a v x) : Lim x ((f.ly v).project (x 0)) := by
  have r : IsRay x := by
    refine isRay_of_dist (v := √A.rate) fun t u ht hu =>
      (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
    rw [hx.speed ht hu, mul_pow, sq_abs, Real.sq_sqrt A.rate_nonneg, mul_comm]
  have e := eventually_ge_atTop (0 : ℝ)
  exact (lim_proj ..).congr (e.mono fun _ ht => (r.eq_flow _
    (e.mono fun _ hs => (h.loc v A hs ▸ (hx.offset hs)).le) ht).symm)

variable [TransverseAPI.{1}] [ResetAPI] (ht : T.Trimmed)

@[instance_reducible] def full (h : Match f a) : Full s (f.stage ht) where
  r := a.r
  gen := line f.gx _
  loc v := line (f.ly v) _
  gen_laws := laws a.gen_laws f.gx h
  loc_laws v := laws (a.loc_laws v) (f.ly v) (h.loc v)
  solar v _ t _ := (f.R_glide v ht _ _).trans
    (congrArg (fun z => (f.ly v).glide z t) ((f.stage ht).R_zero v))
  clean _ _ _ := f.h_line ht _ _

lemma fits_gen {x : T.X (a.r A)} (hx : Center x) :
    (lines (full ht h).gen_laws).Fits (f.gx.project x) :=
  ⟨f.gx.center_project hx, line_zero _ _⟩

lemma fits_loc {v} {x : T.Y v (a.r A)} (hx : Center x) :
    (lines ((full ht h).loc_laws v)).Fits ((f.ly v).project x) :=
  ⟨(f.ly v).center_project hx, line_zero _ _⟩

variable {h ht} {S : Sys s ν} (d : Read (full ht h) S)

def loc (v) (x : T.Y v (a.r A)) : S.L v A := (d.loc v).get ((f.ly v).project x)

lemma loc_size {v} {x : T.Y v (a.r A)} (hx : Center x) :
    size (loc d v x) = size ((f.ly v).project x) := by
  rw [loc, (d.loc v).size (fits_loc h ht hx), inv_one, one_mul]
  rfl

lemma solar (v) {x : T.X (a.r A)} (hx : Center x)
    (hd : ∀ t, 0 < t → size (loc d v (T.R v (dil t x))) = t * size x)
    {t} (hp : 0 < t) :
    S.R v (dil t (d.gen.get (f.gx.project x))) = loc d v (T.R v (dil t x)) := by
  have k u (hu : 0 < u) :
      size (proj ((f.ly v).D _) (T.dir v x u)) = u * size (T.dir v x 1) := by
    rw [T.dir_apply, T.dir_apply, dil_one, T.size_R, ← hd u hu]
    exact (loc_size d ((T.center_R ..).mpr (hx.dil _))).symm
  rw [← d.gen_dil (fits_gen h ht hx) hp.le,
    ← d.solar v (Extract.fits_dil (fits_gen h ht hx) t), loc, ← T.dir_apply]
  exact congrArg _ ((f.R_lim v ht x hp.le).unique
    ((lim_proj ..).congr ((eventually_ge_atTop 0).mono fun _ hs =>
      launch _ _ k hs hp.le)))

lemma act {v} (g : Gate A B) {x : T.Y v (a.r A)} (hx : Center x) :
    loc d v (a.r.map g.up ▷ᵍ x) = g.act (loc d v x) := by
  rw [loc, Horizon.project_act]
  exact (d.loc v).act g (fits_loc h ht hx)

lemma tensor {v} {x : T.Y v (a.r A)} {y : T.Y v (a.r B)} (hx : Center x) (hy : Center y) :
    loc d v (a.r.zip A B ▷ᵍ (x ⊗ᵍ y)) = loc d v x ⊗ₑ loc d v y := by
  rw [loc, Horizon.project_act, Horizon.project_ten]
  exact (d.loc v).ten (fits_loc h ht hx) (fits_loc h ht hy)

def pass : Continuation a S where
  gen x := d.gen.get (f.gx.project x)
  loc v := loc d v
  gen_size hx _ := (d.gen_size (fits_gen h ht hx)).trans (size_proj ..)
  height hx := (d.height (fits_gen h ht hx)).trans (f.h_project ht _)
  loc_size _ _ _ hx := (loc_size d hx).trans_le (proj_le ..)
  loc_anchor v A t hp := by
    rw [loc, line_pos _ (h.loc v) _ hp]
    exact (d.loc v).anchor A t
  loc_act g _ hx := act d g hx
  loc_tensor hx := tensor d hx
  loc_emits hx hy he := by
    rw [Emit, ← tensor d hx hy, ← act d _ ((hx.ten hy).act _)]
    rw [Emits, joint, act_seq, act_seq] at he
    exact congrArg _ ((act_inv _ _).symm.trans (congrArg _ he))
  solar v _ _ hx _ := solar d v hx
  coflow {v _ _ _} hx hy hx0 hy0 hd := by
    rw [loc, loc, (d.loc v).dist (fits_loc h ht hx0) (fits_loc h ht hy0), inv_one, one_mul]
    exact tendsto_nhds_unique ((coflow h hx).dist (coflow h hy))
      (tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun _ hp => (hd _ hp).symm))

end

variable (a : Anchored s T) {S : Sys s ν}

abbrev pins : T.Pins a.r where
  d A := a.gen A 1
  center A := a.gen_laws.center A zero_le_one
  cost A := a.clean A zero_le_one
  act g := a.gen_laws.act g.down zero_le_one
  ten A B := a.gen_laws.ten A B zero_le_one

@[instance_reducible] def pin : Anchored s T.pinned where
  r := (pins a).lift
  gen := a.gen
  loc := a.loc
  gen_laws := { a.gen_laws with ea := a.gen_laws.ea }
  loc_laws v := { a.loc_laws v with ea := (a.loc_laws v).ea }
  solar := a.solar
  clean := a.clean

lemma pin_match : Match T.universal (pin a) := by
  intro A t ht
  have n u (hu : 0 ≤ u) : size (a.gen A u) ^ 2 = A.rate * u ^ 2 := by
    rw [size, ← a.gen_laws.zero A, a.gen_laws.speed A hu le_rfl, sub_zero]
  change a.gen A t = dil t (a.gen A 1)
  apply eq_of_pair
  · rw [pair_dil_right ht, pair, a.gen_laws.speed A ht zero_le_one, n t ht,
      n 1 zero_le_one]
    exact le_of_eq (by ring)
  · rw [pair_dil_right ht, pair, a.gen_laws.speed A ht zero_le_one, n t ht,
      size_dil ht, mul_pow, n 1 zero_le_one]
    exact le_of_eq (by ring)

def unpin (c : Continuation (pin a) S) : Continuation a S :=
  { c with coflow := fun hx hy => c.coflow { hx with } { hy with } }

def cut (A) (t : ℝ) : T.trim.X (a.r A) :=
  if ht : 0 ≤ t then ⟨a.gen A t, T.clean_trim (a.clean A ht)⟩ else 0

lemma cut_val (A t) (ht : 0 ≤ t) : (cut a A t).val = a.gen A t := by
  rw [cut, dite_eq_left ht]

@[instance_reducible] def trim : Anchored s T.trim where
  r := a.r
  gen := cut a
  loc := a.loc
  loc_laws := a.loc_laws
  gen_laws := .in_subweb (a.gen_laws.mono_at le_rfl (cut_val a))
  solar v A t ht := (congrArg (T.R v) (cut_val a A t ht)).trans (a.solar v A ht)
  clean A t ht := (congrArg T.h (cut_val a A t ht)).trans (a.clean A ht)

open Classical in
def enter (c : Continuation (trim a) S) (x : T.X (a.r A)) : S.G A :=
  if hf : T.h x ≠ ⊤ then c.gen ⟨x, T.mem_trimSet hf⟩ else 0

def restore (c : Continuation (trim a) S) : Continuation a S :=
  { c with
    coflow := fun hx hy => c.coflow { hx with } { hy with }
    gen := enter a c
    gen_size hx hf := by
      rw [enter, dite_eq_left hf]
      exact c.gen_size hx hf
    height {A x} hx := by
      by_cases hf : T.h x = ⊤
      · rw [hf]; exact le_top
      · rw [enter, dite_eq_left hf]
        exact c.height hx
    solar v A x hx hf hd t ht := by
      rw [enter, dite_eq_left hf]
      exact c.solar (A := A) (x := ⟨x, T.mem_trimSet hf⟩) v hx hf hd ht }

variable [RescaleAPI.{1}] [ResetAPI] [TransverseAPI.{1}]
  [RecognitionAPI.{1}] [CutAPI.{1}] [ScoreAPI.{1}] [StrikeAPI] [DisplAPI.{1}]

lemma builder {ok final : Stage ν → Prop} (hk : Stable ok)
    (hf : Finishable ok final) : Builder s ok final := by
  intro T h a
  obtain ⟨S, U, hu, ea, g, hg, ⟨d⟩⟩ :=
    land hk hf (hk.focus (hk.trim h) T.trim_trimmed) (T.trim.universal.stage_trimmed _)
      (full _ (pin_match (trim a)))
  exact ⟨S, U, hu, ea, g, hg, ⟨restore _ (unpin _ (pass d))⟩⟩

lemma api : LiftAPI where
  builder _ := builder
  cycle _ := Round.cycle

end OAI.NumberTheory.BSD.RADCOM.C02.Gaussian.Focus
