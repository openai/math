module
public import OAI.NumberTheory.BSD.C02.Boreal.API
public import OAI.NumberTheory.HeckeWeil.AR.Scores
import OAI.NumberTheory.BSD.C02.Boreal.Passage

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Boreal

open HeckeWeil G AR Ent
open Tra Filter Topology

/-! ## Rectangle argument -/

section

variable {X : Type*} [Cat X] (D E : Tits X)

/-- Projecting a ray with full speed. Its translates towards D
also have full speed, hence are E-rays by asymptoticity. -/
lemma rectangle (h : ∀ s, 0 < s → size (proj D (E s)) = size (E s))
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    flow D (E s) t = flow E (D t) s := by
  let p := fun u => flow D (E u) t
  have p₀ : p 0 = D t := by rw [show p 0 = flow D (E 0) t from rfl, E.at_zero, flow_zero]
  have radial {u} (hu : 0 ≤ u) : dist (p u) (p 0) = u * size (E 1) := by
    rcases hu.eq_or_lt with hu | hu
    · rw [← hu, dist_self, zero_mul]
    rw [← E.size_apply hu.le]
    apply le_antisymm
    · rw [p₀]; exact dist_flow_apply ..
    · have d := dist_proj_le D (p u) (p 0)
      unfold p at d
      rw [proj_flow _ _ ht, proj_flow _ _ ht, dist_slide, E.at_zero, proj_zero] at d
      rw [← h u hu]
      simpa only [E.at_zero, p, size] using d
  have ray : IsRay p := by
    apply isRay_of_dist (v := size (E 1))
    intro u v hu hv
    apply le_antisymm
    · rw [← E.dist_apply hu hv]; exact dist_flow_le ..
    · have d := abs_dist_sub_le (p u) (p v) (p 0)
      rwa [radial hu, radial hv, ← sub_mul, abs_mul, abs_of_nonneg (size_nonneg _)] at d
  rw [← p₀]
  exact ray.eq_flow E (.of_forall fun _ => (dist_flow_self D _ ht).le) hs

end

/-! ## Transverse temperatures and readout, one web -/

variable {s : Ent.Scale}

section

variable {F : Frame} {W : Web F} [CompleteCat W]
variable {r : Recode (frame s) F} {L : Temps r W}

/-- Horizon rays are the nonnegative temperatures. -/
def Aligned (H : Horizon W) (L : Temps r W) : Prop :=
  ∀ (A : Reg s) {t}, 0 ≤ t → H.D (r A) t = L A t

/-- The new temperatures. -/
abbrev air (H : Horizon W) (r : Recode (frame s) F) : Temps r H.web :=
  fun _ t => H.glide 0 t

namespace Aligned

variable {H : Horizon W} (h : Aligned H L)
include h

lemma project (A) {t} (ht : 0 ≤ t) : H.project (L A t) = air H r A t := by
  rw [← h A ht, ← flow_zero, Horizon.project, proj_flow _ _ ht, proj_zero]

omit h in
lemma warm (t : ℝ) : ∀ᶠ v in atTop, v + t ∈ Set.Ici 0 :=
  (eventually_ge_atTop (-t)).mono fun _ hv => neg_le_iff_add_nonneg.mp hv

lemma lim (A t) : Lim (fun v => L A (v + t)) (air H r A t) :=
  (lim_zero.slide t).congr ((warm t).mono fun _ hv => h A hv)

lemma shot_lim {A B : Reg s} {Q : F} (g : Gate (A ×ₑ B) (A ×ₑ B)) (t)
    (x : H.web (Q ▣ r A)) :
    Tendsto (fun v => shot r g (x.rep v) (L B (v + t))) atTop
      (𝓝 (shot r g x (air H r B t))) := by
  have a := (x.lim_rep.gten H (h.lim B t)).gact H
    (F.assoc Q (r A) (r B) ≫ᵍ F.id Q ⊠ᵍ r.zip A B)
  exact a.dist (a.gact H _)

lemma full (temp : IsTemps L (Set.Ici 0)) : IsTemps (air H r) Set.univ where
  zero _ := slide_zero _
  center _ _ _ := H.center_glide_zero _
  speed A t u _ _ := by
    apply tendsto_nhds_unique ((h.lim A t).dist (h.lim A u))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [warm t, warm u] with v ht hu
    rw [temp.speed A ht hu, add_sub_add_left_eq_sub]
  act g t _ := by
    unfold air
    rw [← H.glide_act, Web.act_zero]
  ten A B t _ := by
    unfold air
    rw [← H.glide_ten, Web.ten_zero, ← H.glide_act, Web.act_zero]
  control {A B} f t u _ _ le := by
    have a := ((h.lim A t).gten H (h.lim B u)).gact H (r.zip A B)
    refine Lim.unique ((a.gact H _).congr ?_) a
    filter_upwards [warm t, warm u] with v ht hu
    exact temp.control f ht hu (by simpa using le)
  ea x f p t _ :=
    le_of_tendsto_of_tendsto (h.shot_lim _ t x)
      ((h.shot_lim _ t x).const_mul _)
      ((warm t).mono fun _ ht => temp.ea _ _ _ ht)

lemma lim_follow {A} {x : ℝ → W (r A)} (hx : Follows L x) :
    Lim x (H.project (x 0)) := by
  obtain ⟨b, hb⟩ := hx.bounded
  have e : ∀ᶠ t in atTop, dist (x t) (H.D (r A) t) ≤ b :=
    (eventually_ge_atTop 0).mono fun t ht => (h A ht).symm ▸ hb t ht
  have ray : IsRay x := isRay_of_dist (fun _ _ => hx.speed)
  exact (H.glim _).congr
    ((eventually_ge_atTop 0).mono fun _ ht => (ray.eq_flow _ e ht).symm)

lemma isometry {A} {x y : ℝ → W (r A)} (hx : Follows L x) (hy : Follows L y)
    (pace : ∀ t : ℝ, 0 ≤ t → dist (x t) (y t) = dist (x 0) (y 0)) :
    dist (H.project (x 0)) (H.project (y 0)) = dist (x 0) (y 0) :=
  tendsto_nhds_unique ((h.lim_follow hx).dist (h.lim_follow hy))
    (tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun _ ht => (pace _ ht).symm))

end Aligned

variable [TransverseAPI.{1}] {H : Horizon W}
variable {D : Anchors H.web r 1} (e : ∀ (A : Reg s) t, D.line A t = air H r A t)
variable {A : Reg s}
include e

lemma air_pair (x : H.web (r A)) (t : ℝ) : pair x (D.line A t) = t * longitude x := by
  rw [e, pair_comm]
  exact (pair_slide 0 x t).trans (by rw [pair_zero_left, zero_add])

lemma air_fit {x : H.web (r A)} (hx : Center x) : D.Fits x where
  center := hx
  defect t := by rw [air_pair e, air_pair e, neg_mul, add_neg_cancel]

lemma fit {x : W (r A)} (hx : Center x) : D.Fits (H.project x) :=
  air_fit e (H.center_project hx)

/-- Compose projection with full-line decoding. -/
abbrev read {G : Geo s} (d : Decode D G) (h : Aligned H L) : Readout L G where
  get x := d.get (H.project x)
  dist_le hx hy := (decode_dist d (fit e hx) (fit e hy)).trans_le (dist_proj_le ..)
  zero _ := by rw [H.project_zero, d.zero]
  anchor _ t ht := by rw [h.project _ ht, ← e, d.anchor]
  act g x hx := by rw [H.project_act, d.act g (fit e hx)]
  ten hx hy := by rw [H.project_act, H.project_ten, d.ten (fit e hx) (fit e hy)]

end

/-! ## At a focus -/

variable {P : Type} {ν : P → ℝ} {S : Stage ν}

section

variable [TransverseAPI.{1}] (f : Focus S) (ht : S.Trimmed)

include ht in
/-- If a specialized ray keeps its speed on projecting to
the transverse space, its projected points are the new specializations. -/
lemma specialize {A : S.F} (x : S.X A) (v : P)
    (h : ∀ t, 0 < t →
      size ((f.ly v).project (S.R v (dil t x))) = t * size x)
    {s} (hs : 0 < s) :
    (f.ly v).project (S.R v (dil s x)) = f.R v (dil s (f.gx.project x)) := by
  let D := (f.ly v).D A
  let E := S.dir v x
  have hi (t) (ht : 0 < t) : size (proj D (E t)) = size (E t) := by
    rw [show E t = _ from S.dir_apply v x t, S.size_R, size_dil ht.le]
    exact h _ ht
  rw [← S.dir_apply]
  exact (((f.ly v).glim _).congr
    ((eventually_ge_atTop 0).mono fun _ hu => rectangle D E hi hu hs.le)).unique
      (f.R_lim v ht x hs.le)

end

variable {c : Climate s S (Set.Ici 0)} {f : Focus S}

/-- Temperature 1 is the direction of rebasing. -/
def Target (c : Climate s S (Set.Ici 0)) (f : Focus S) : Prop :=
  ∀ (A : Reg s), f.d (c.r A) = c.line A 1

namespace Target

variable (h : Target c f)
include h

lemma aligned : Aligned f.gx c.line := by
  intro A t ht
  change dil t (f.d _) = _
  rw [h A]
  let r := Real.sqrt (Reg.rate A)
  have z (u : ℝ) (hu : 0 ≤ u) : size (c.line A u) = u * r := by
    rw [size, ← c.isTemps.zero A, c.isTemps.speed A hu (Set.self_mem_Ici), sub_zero,
      abs_of_nonneg hu]
  have e : pair (dil t (c.line A 1)) (c.line A t) = (t * r) ^ 2 := by
    rw [pair_dil_left ht, pair, z t ht, z 1 zero_le_one,
      c.isTemps.speed A (Set.mem_Ici.mpr zero_le_one) ht, mul_pow |1 - t|, sq_abs]
    unfold r
    ring
  apply eq_of_pair
  · rw [e, size_dil ht, z 1 zero_le_one, one_mul]
  · rw [e, z t ht]

lemma loc (v : P) : Aligned (f.ly v) (c.localLine v) := by
  intro A t ht
  rw [← f.R_D, h.aligned A ht]

variable [TransverseAPI.{1}] [ResetAPI] (ht : S.Trimmed)

omit h in
/-- Specialization of the new line. -/
lemma air_loc (v : P) (A : Reg s) (t) :
    (f.stage ht).R v (air f.gx c.r A t) = air (f.ly v) c.r A t := by
  have e : f.R v (0 : f.X (c.r A)) = 0 := (f.stage ht).R_zero v
  exact (f.R_glide v ht 0 t).trans (by rw [e])

/-- Full climate after changing origin. -/
abbrev moved : Climate s (f.stage ht) Set.univ where
  r := c.r
  line := air f.gx c.r
  isTemps := h.aligned.full c.isTemps
  loc_isTemps v := by
    rw [show (fun A t => (f.stage ht).R v (air f.gx c.r A t)) = air (f.ly v) c.r
      from funext fun A => funext (air_loc ht v A)]
    exact (h.loc v).full (c.loc_isTemps v)
  free A t _ := f.h_line ht (c.r A) t

lemma gen_line (A t) :
    (linesOf (h.moved ht).isTemps).line A t = air f.gx c.r A t := rfl

lemma loc_line v (A t) :
    (linesOf ((h.moved ht).loc_isTemps v)).line A t = air (f.ly v) c.r A t :=
  air_loc ht v A t

variable {M : Sys s ν} (i : Ingress (h.moved ht) M)

lemma dilates {A} {x : S.X (c.r A)} (hx : Center x) (t : ℝ) :
    i.gen.get (f.gx.project (dil t x)) = AR.dil t (i.gen.get (f.gx.project x)) := by
  rcases le_total 0 t with ht' | ht'
  · have e : AR.dil t (f.gx.project x) = f.gx.project (AR.dil t x) := dil_proj ht' _ _
    rw [← e]
    exact decode_dil i.gen t (fit (h.gen_line ht) hx)
      (e.symm ▸ fit (h.gen_line ht) (hx.dil t))
  · rw [dil_nonpos ht', dil_nonpos ht', f.gx.project_zero, i.gen.zero]

omit [ResetAPI] in
lemma longitude_eq (A) (x : S.X (c.r A)) :
    longitude (f.gx.project x) = pair x (c.line A 1) := by
  rw [← h A]
  change longitude (proj (rad (f.d _)) x) = _
  rw [longitude_proj, rayPair_rad, pair_comm]

/-- Continuing the decoded points back to the original stage. -/
def back : Decoder c M where
  gen := read (h.gen_line ht) i.gen h.aligned
  loc v := read (h.loc_line ht v) (i.loc v) (h.loc v)
  size_eq hx := (decode_size i.gen (fit (h.gen_line ht) hx)).trans (size_proj _ _)
  len_eq {A x} hx := (decode_len i.gen (fit (h.gen_line ht) hx)).trans (by
    rw [air_pair (h.gen_line ht), one_mul, h.longitude_eq])
  dil_eq hx t := h.dilates ht i hx t
  height hx := (i.height (fit (h.gen_line ht) hx)).trans (f.h_project ht _)
  solar v x hx hi t pt := by
    have p (u) (pu : 0 < u) : size ((f.ly v).project (S.R v (dil u x))) = u * size x :=
      (decode_size (i.loc v) (fit (h.loc_line ht v)
        ((S.center_R v _).mpr (hx.dil u)))).symm.trans (hi u pu)
    have e : dil t (f.gx.project x) = f.gx.project (dil t x) := dil_proj pt.le _ _
    change (i.loc v).get ((f.ly v).project _) = M.R v (dil t (i.gen.get (f.gx.project x)))
    rw [specialize f ht x v p pt, ← h.dilates ht i hx, e]
    exact i.solar v (fit (h.gen_line ht) (hx.dil t))
  loc_dist v _ _ _ hx hy hX hY pace :=
    (decode_dist (i.loc v) (fit (h.loc_line ht v) hx) (fit (h.loc_line ht v) hy)).trans
      ((h.loc v).isometry hX hY pace)

end Target

/-! ## Decoration -/

section

variable (c)

/-- Temperature 1 as a compatible family of directions for decoration. -/
abbrev pins : S.Pins c.r where
  d A := c.line A 1
  center A := c.isTemps.center A (Set.mem_Ici.mpr zero_le_one)
  cost A := c.free A (Set.mem_Ici.mpr zero_le_one)
  act g := c.isTemps.act g.down (Set.mem_Ici.mpr zero_le_one)
  ten A B := c.isTemps.ten A B (Set.mem_Ici.mpr zero_le_one)

/-- Decorated climate, unchanged except for recoding to decorated registers. -/
abbrev marked : Climate s S.pinned (Set.Ici 0) where
  r := (pins c).lift
  line := c.line
  isTemps := {
    zero := c.isTemps.zero
    center := c.isTemps.center
    speed := c.isTemps.speed
    act := c.isTemps.act
    ten := c.isTemps.ten
    control := c.isTemps.control
    ea {_ _ _ Q} := c.isTemps.ea (Q := Q.1)
  }
  loc_isTemps v := {
    zero := (c.loc_isTemps v).zero
    center := (c.loc_isTemps v).center
    speed := (c.loc_isTemps v).speed
    act := (c.loc_isTemps v).act
    ten := (c.loc_isTemps v).ten
    control := (c.loc_isTemps v).control
    ea {_ _ _ Q} := (c.loc_isTemps v).ea (Q := Q.1)
  }
  free := c.free

def unmark {M : Sys s ν} (d : Decoder (marked c) M) : Decoder c M where
  gen := ⟨d.gen.get, d.gen.dist_le, d.gen.zero, d.gen.anchor, d.gen.act, d.gen.ten⟩
  loc v := ⟨(d.loc v).get, (d.loc v).dist_le, (d.loc v).zero,
    (d.loc v).anchor, (d.loc v).act, (d.loc v).ten⟩
  size_eq := d.size_eq
  len_eq := d.len_eq
  dil_eq := d.dil_eq
  height := d.height
  solar := d.solar
  loc_dist v _ _ _ hx hy hX hY :=
    d.loc_dist v hx hy ⟨hX.speed, hX.bounded⟩ ⟨hY.speed, hY.bounded⟩

end

/-! ## Combined theorem -/

public theorem cross [RescaleAPI.{1}] [ResetAPI] [RecognitionAPI.{1}] [CutAPI.{1}]
    [ScoreAPI.{1}] [StrikeAPI] [DisplAPI.{1}] [TransverseAPI.{1}] : BorealAPI where
  decode stable _ hp ht _ c := by
    have h : Target (marked c) (Stage.universal _) := fun _ => rfl
    obtain ⟨M, T, ok, ht', wit, robust, ea, ⟨i⟩, lift⟩ :=
      passage stable (stable.rebase hp ht) (Focus.stage_trimmed _ ht.pinned) (h.moved ht.pinned)
    exact ⟨M, T, ok, ht', wit, robust, ea, ⟨unmark c (h.back ht.pinned i)⟩, lift⟩

end OAI.NumberTheory.BSD.C02.Boreal
