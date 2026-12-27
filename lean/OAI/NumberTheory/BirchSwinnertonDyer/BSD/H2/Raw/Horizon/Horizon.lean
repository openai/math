module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Raw.View
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CoreZoom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Raw.UL
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Mix
import Mathlib.Tactic.FieldSimp

section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2


open _root_.Filter Filter Topology Set CategoryTheory MonoidalCategory CAT

namespace Raw

variable {G : Rig} {A B C : G}

namespace Horizon

variable {X : Raw G} [X.Geo]

/-- Capture by sandwiching between one ray and later radial contractions. -/
theorem capture (p : ℝ → X.pt A) (D : Direction (X.pt A)) (K : ℝ)
    (h : ∀ s > 0, ∀ t ≥ s,
      (D.flow 0 s ≤ p s ∧ p s ≤ mix (s/t) 0 (p t)) ∨
      (mix (s/t) 0 (p t) ≤ p s ∧ p s ≤ D.flow 0 s))
    (hK : ∀ t > 0, dist (D.flow 0 t) (p t) ≤ t * K) :
    ApproxRay 0 p := by
  apply ApproxRay.of_cost (fun t => (dist (D.flow 0 t) (p t)/t)^2) (C := K^2)
  · exact fun t ht => pow_le_pow_left₀ (div_nonneg dist_nonneg ht.le)
      ((div_le_iff₀' ht).mpr (hK t ht)) 2
  intro s hs t ht
  let y := mix (s/t) 0 (p t)
  rw [le_sub_iff_add_le', div_pow, div_pow, ← add_div]
  calc
    _ ≤ dist (D.flow 0 s) y ^ 2 / s ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      rcases h s hs t ht with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact dist_sq_add_of_le h1 h2
      · rw [dist_comm, dist_comm (p s) (mix ..), add_comm, dist_comm _ y]
        exact dist_sq_add_of_le h1 h2
    _ ≤ (s/t * dist (D.flow 0 t) (p t))^2 / s^2 := by
      rw [(D.flow_radial_div _ hs.le ht).eq_mix (in_div hs.le ht)]
      gcongr
      exact dist_mix_right_le (in_div hs.le ht) ..
    _ = _ := by field_simp

theorem approx_sup (D E : Direction (X.pt A)) :
    ApproxRay 0 fun t => D.flow 0 t ⊔ E.flow 0 t := by
  apply capture _ D (dist D E)
  · intro s hs t ht
    refine Or.inl ⟨le_sup_left, ?_⟩
    rw [(D.flow_radial_div _ hs.le ht).eq_mix (in_div hs.le ht),
      (E.flow_radial_div _ hs.le ht).eq_mix (in_div hs.le ht)]
    exact sup_le (mix_mono _ le_rfl le_sup_left) (mix_mono _ le_rfl le_sup_right)
  exact fun _ ht => (dist_sup_self_le ..).trans (D.dist_flow_le E 0 ht.le)

theorem approx_inf (D E : Direction (X.pt A)) :
    ApproxRay 0 fun t => D.flow 0 t ⊓ E.flow 0 t := by
  apply capture _ D (dist D E)
  · intro s hs t ht
    refine Or.inr ⟨?_, inf_le_left⟩
    rw [(D.flow_radial_div _ hs.le ht).eq_mix (in_div hs.le ht),
      (E.flow_radial_div _ hs.le ht).eq_mix (in_div hs.le ht)]
    exact le_inf (mix_mono _ le_rfl inf_le_left) (mix_mono _ le_rfl inf_le_right)
  exact fun _ ht => (dist_inf_self_le ..).trans (D.dist_flow_le E 0 ht.le)

theorem capture_hull (D : Direction (X.pt C)) (p : X.pt C → X.pt C) {K : NNReal}
    (hl : LipschitzWith K p) (hz : p 0 = 0)
    (h : ∀ (r : ℝ) (x : X.pt C),
      ((mix r 0 x ≤ p (mix r 0 x)) ∧ p (mix r 0 x) ≤ mix r 0 (p x)) ∨
      (mix r 0 (p x) ≤ p (mix r 0 x) ∧ p (mix r 0 x) ≤ mix r 0 x)) :
    ApproxRay 0 (fun t => p (D.flow 0 t)) := by
  apply capture _ D (D.speed + ↑K * D.speed)
  · intro s hs t ht
    rw [(D.flow_radial_div _ hs.le ht).eq_mix (in_div hs.le ht)]
    exact h ..
  intro t ht
  apply (dist_triangle _ 0 _).trans
  have k := hl.dist_le_mul 0 (D.flow 0 t)
  rw [hz, D.dist_flow _ ht.le] at k
  rw [dist_comm, D.dist_flow _ ht.le, mul_add, mul_left_comm t (K:ℝ)]
  exact add_le_add le_rfl k

theorem approx_blk_left (s : SumFrame A B C) {p : ℝ → X.pt A} {q : ℝ → X.pt B}
    (h : ApproxRay 0 fun t => s⟬p t, q t⟭) : ApproxRay 0 p := by
  intro ε hε
  filter_upwards [eventually_ge_atTop 0, h _ (mul_pos (share_pos A B) hε)] with r hr h t ht
  rw [← mul_lt_mul_iff_right₀ (share_pos A B), ← mul_div_assoc]
  refine lt_of_le_of_lt ?_ (h t ht)
  apply div_le_div_of_nonneg_right _ hr
  rw [← X.blk_zero s, ← blk_mix]
  apply le_trans _ (dist_proj s ..)
  simp

theorem approx_proj (s : SumFrame A B C) (D : Direction (X.pt C)) :
    ApproxRay 0 fun t => prj s (D.flow 0 t) := by
  refine approx_blk_left s (q := fun t => prj s.swap (D.flow 0 t)) ?_
  apply capture_hull D (fun x => s⟬prj s x, prj s.swap x⟭)
    ((X.lipschitz_blk s).comp ((X.lipschitz_proj s).prodMk (X.lipschitz_proj s.swap))) (by simp)
  intro r x
  refine Or.inl ⟨X.le_upper s _, ?_⟩
  have h := mix_mono r (le_refl (0 : X.pt C)) (X.le_upper s x)
  rw [← X.blk_zero s, ← blk_mix, le_blk] at h
  rw [← X.blk_zero s, ← blk_mix, blk_le_iff]
  exact h

theorem approx_restr (s : SumFrame A B C) (D : Direction (X.pt C)) :
    ApproxRay 0 fun t => rst s (D.flow 0 t) := by
  refine approx_blk_left s.swap (q := fun t => rst s.swap (D.flow 0 t)) ?_
  simp only [blk_swap]
  apply capture_hull D (fun x => s⟬rst s.swap x, rst s x⟭)
    ((X.lipschitz_blk s).comp ((X.lipschitz_restr s.swap).prodMk (X.lipschitz_restr s))) (by simp)
  intro r x
  refine Or.inr ⟨?_, X.lower_le s _⟩
  have h := mix_mono r (le_refl (0 : X.pt C)) (X.lower_le s x)
  rw [← X.blk_zero s, ← blk_mix, blk_le] at h
  rw [← X.blk_zero s, ← blk_mix, blk_le_iff]
  exact h

/-! ### Realize the space of directions in a blowdown -/

def u : Ultrafilter ℝ := .of atTop

theorem pos : ∀ᶠ t in (u : Filter ℝ), 0 < t :=
  Ultrafilter.of_le atTop (eventually_gt_atTop _)

abbrev world (X : Raw G) : Raw G := ul u fun t => X.zoom t⁻¹

def pack (p : ℝ → X.pt A) (t : ℝ) : (X.zoom t⁻¹).pt A := ⟨p t⟩

omit [X.Geo] in
theorem dist_pack {t : ℝ} (ht : 0 < t) (p q : ℝ → X.pt A) :
    dist (pack p t) (pack q t) = dist (p t) (q t) / t := by
  rw [zoom.dist_def, Zoom.factor_of_pos (inv_pos.mpr ht), inv_mul_eq_div]
  rfl

/-- Image of direction. -/
def project (D : Direction (X.pt A)) : (world X).pt A :=
  mkUL _ _ (pack (D.flow 0))

theorem seated (D : Direction (X.pt A)) : Seat (project D) (pack (D.flow 0)) := by
  refine seat_mk (UL.bd_of_le ((D.dist_lim 0 0 0).mono_left (Ultrafilter.of_le atTop)) ?_)
  filter_upwards [pos] with t ht
  exact (dist_pack ht _ ((0 : Direction (X.pt A)).flow 0)).le

theorem dist_project (D E : Direction (X.pt A)) :
    dist (project D) (project E) = dist D E := by
  refine tendsto_nhds_unique_of_eventuallyEq ((seated D).dist_lim (seated E))
    ((D.dist_lim E 0 0).mono_left (Ultrafilter.of_le atTop)) ?_
  filter_upwards [pos] with t ht using dist_pack ht ..

theorem iso (X : Raw G) [X.Geo] (A : G) : Isometry (project (X := X) (A := A)) :=
  isometry_iff_dist_eq.mpr dist_project

theorem project_zero : project (0 : Direction (X.pt A)) = 0 :=
  (seated _).unique seat_zero

theorem captured {p : ℝ → X.pt A} {a : (world X).pt A} (hp : ApproxRay 0 p)
    (ha : Seat a (pack p)) :
    ∃ D, project D = a ∧ Tracks D p := by
  refine ⟨hp.dir, Eq.symm (ha.unique ?_), hp.tracks⟩
  refine (seated hp.dir).rep.of_le ((hp.tracks 0).mono_left (Ultrafilter.of_le atTop)) ?_
  filter_upwards [pos] with t ht using (dist_pack ht ..).le

theorem exact_path {p : ℝ → X.pt A} {a : (world X).pt A} (ha : Seat a (pack p))
    (h : ∀ (s t : ℝ), 0 < t → max s 0 ≤ t → p s = mix (max s 0 / t) 0 (p t)) :
    ∃ D, project D = a ∧ D.flow 0 = p := by
  obtain ⟨D,rfl⟩ := exists_direction_of_radial 0 p h
  exact ⟨D, (seated D).unique ha, rfl⟩

theorem path_act (e : A ≅ B) (D : Direction (X.pt A)) :
    ∃ F, project F = e ◃ project D ∧ F.flow 0 = fun t => e ◃ D.flow 0 t := by
  apply exact_path
  · exact (seated D).act e
  intro s t _ h
  rw [flow_max_mix D 0 h, act_mix, act_zero]

theorem path_ten (D : Direction (X.pt A)) (E : Direction (X.pt B)) :
    ∃ F, project F = project D ⊗ₛ project E ∧ F.flow 0 = fun t => D.flow 0 t ⊗ₛ E.flow 0 t := by
  apply exact_path
  · exact (seated D).ten (seated E)
  intro s t _ h
  rw [flow_max_mix D 0 h, flow_max_mix E 0 h, ten_mix, ten_zero_zero]

theorem path_blk (b : SumFrame A B C) (D : Direction (X.pt A)) (E : Direction (X.pt B)) :
    ∃ F, project F = b⟬project D,project E⟭ ∧
      F.flow 0 = fun t => b⟬D.flow 0 t,E.flow 0 t⟭ := by
  apply exact_path
  · exact (seated D).blk (seated E) b
  intro s t _ h
  rw [flow_max_mix D 0 h, flow_max_mix E 0 h, blk_mix, blk_zero]

theorem path_shift (r : ℝ) (D : Direction (X.pt A)) :
    ∃ F, project F = shift r (project D) ∧
      F.flow 0 = fun t => shift (max t 0 * r) (D.flow 0 t) := by
  apply exact_path
  · refine ((seated D).shift r).congr ?_
    filter_upwards [pos] with t ht
    apply Zoom.ext
    rw [zoom.val_shift, Zoom.factor_of_pos (inv_pos.mpr ht), div_inv_eq_mul, mul_comm r]
    simp [pack, max_eq_left ht.le]
  intro s t ht h
  rw [mix_shift_right (in_div (le_max_right ..) h), max_eq_left ht.le,
    flow_max_mix D 0 h, ← mul_assoc (_ / _) t r, div_mul_cancel₀ _ ht.ne']

theorem path_sup (D E : Direction (X.pt A)) :
    ∃ F, project F = project D ⊔ project E ∧ Tracks F (fun t => D.flow 0 t ⊔ E.flow 0 t) :=
  captured (approx_sup D E) ((seated D).sup (seated E))

theorem path_inf (D E : Direction (X.pt A)) :
    ∃ F, project F = project D ⊓ project E ∧ Tracks F (fun t => D.flow 0 t ⊓ E.flow 0 t) :=
  captured (approx_inf D E) ((seated D).inf (seated E))

theorem path_proj (b : SumFrame A B C) (D : Direction (X.pt C)) :
    ∃ F, project F = prj b (project D) ∧ Tracks F (fun t => prj b (D.flow 0 t)) :=
  captured (approx_proj b D) ((seated D).proj b)

theorem path_restr (b : SumFrame A B C) (D : Direction (X.pt C)) :
    ∃ F, project F = rst b (project D) ∧ Tracks F (fun t => rst b (D.flow 0 t)) :=
  captured (approx_restr b D) ((seated D).restr b)

/-! ### The ray region -/

omit [X.Geo] in
theorem mem {a : (world X).pt A} {P : Direction (X.pt A) → Prop} (h : ∃ D, project D = a ∧ P D) :
    a ∈ range project := by
  obtain ⟨D,e,_⟩ := h
  exact ⟨D,e⟩

def patch (X : Raw G) [X.Geo] : (world X).Region where
  set _ := range project
  zero_mem _ := ⟨_,project_zero⟩
  sup_mem := by rintro _ _ _ ⟨D,rfl⟩ ⟨E,rfl⟩; exact mem (path_sup D E)
  inf_mem := by rintro _ _ _ ⟨D,rfl⟩ ⟨E,rfl⟩; exact mem (path_inf D E)
  shift_mem := by rintro _ r _ ⟨D,rfl⟩; exact mem (path_shift r D)
  act_mem := by rintro _ _ e _ ⟨D,rfl⟩; exact mem (path_act e D)
  ten_mem := by rintro _ _ _ _ ⟨D,rfl⟩ ⟨E,rfl⟩; exact mem (path_ten D E)
  blk_mem := by rintro _ _ _ b _ _ ⟨D,rfl⟩ ⟨E,rfl⟩; exact mem (path_blk b D E)
  proj_mem := by rintro _ _ _ b _ ⟨D,rfl⟩; exact mem (path_proj b D)
  restr_mem := by rintro _ _ _ b _ ⟨D,rfl⟩; exact mem (path_restr b D)

abbrev full (X : Raw G) [X.Geo] := (patch X).raw

local instance : (full X).Geo := by
  refine (patch X).geo (fun A => (iso X A).isClosedEmbedding.isClosed_range) ?_
  intro A
  constructor
  rintro t _ _ _ ⟨D,rfl⟩ ⟨E,rfl⟩
  exact ⟨mix t D E, map_mix_of_dist _ 1 (fun _ _ => by rw [dist_project, one_mul]) ..⟩

def look (x : (full X).pt A) : Direction (X.pt A) :=
  Classical.choose (show ∃ D, project D = x.1 from x.2)

theorem project_look (x : (full X).pt A) : project (look x) = x.1 :=
  Classical.choose_spec (show ∃ D, project D = x.1 from x.2)

theorem dist_look (x y : (full X).pt A) : dist (look x) (look y) = dist x y := by
  rw [← dist_project, project_look, project_look]; rfl

theorem look_zero : look (0 : (full X).pt A) = 0 :=
  (iso X A).injective ((project_look _).trans project_zero.symm)

local instance : (full X).Conical where
  cone A := by
    constructor
    refine ⟨fun t x => ⟨project (scale t (look x)), ⟨_,rfl⟩⟩, ?_⟩
    constructor
    · intro x
      apply Subtype.ext
      exact (congrArg project (scale_zero _)).trans project_zero
    · intro x
      apply Subtype.ext
      exact (congrArg project (scale_one _)).trans (project_look _)
    · intro x s t hs ht
      refine (dist_project _ _).trans ((ray_scale (look x) hs ht).trans ?_)
      rw [← look_zero, dist_look]
    · intro t ht x y
      refine (dist_project _ _).trans ((dist_scale_scale ht (look x) (look y)).trans ?_)
      rw [dist_look]

theorem via {a : (world X).pt A} {P : Direction (X.pt A) → Prop}
    (h : ∃ D, project D = a ∧ P D)
    (x : (full X).pt A) (hx : x.1 = a) :
    P (look x) := by
  obtain ⟨D,e,p⟩ := h
  rwa [(iso X A).injective (((project_look _).trans hx).trans e.symm)]

def wide (X : Raw G) [X.Geo] : X.View where
  sky := full X
  obeys h := (patch X).emb.obeys <| obeys_ul (.of_forall fun _ => (X.valEmb rfl).obeys h)
  look := look
  dist_look := dist_look
  look_zero _ := look_zero
  look_shift t s x :=
    congrFun (via (path_shift s (look x)) (shift s x) (by rw [project_look]; rfl)) t
  look_act t e x :=
    congrFun (via (path_act e (look x)) (e ◃ x) (by rw [project_look]; rfl)) t
  look_ten t x y :=
    congrFun (via (path_ten (look x) (look y)) (x ⊗ₛ y) (by rw [project_look, project_look]; rfl)) t
  look_blk t b x y :=
    congrFun (via (path_blk b (look x) (look y)) b⟬x,y⟭ (by rw [project_look, project_look]; rfl)) t
  tracks_sup x y := via (path_sup (look x) (look y)) (x ⊔ y) (by rw [project_look, project_look]; rfl)
  tracks_inf x y := via (path_inf (look x) (look y)) (x ⊓ y) (by rw [project_look, project_look]; rfl)
  tracks_proj b z := via (path_proj b (look z)) (prj b z) (by rw [project_look]; rfl)
  tracks_restr b z := via (path_restr b (look z)) (rst b z) (by rw [project_look]; rfl)

theorem surj (D : Direction (X.pt A)) : ∃ x, (wide X).look x = D :=
  ⟨⟨project D, ⟨_,rfl⟩⟩, (iso X A).injective (project_look _)⟩

def cut (V : X.View) : X.View where
  sky := V.sky.tightPart
  obeys h := V.sky.tightRegion.emb.obeys (V.obeys h)
  look x := V.look x.1
  dist_look x y := V.dist_look x.1 y.1
  look_zero := V.look_zero
  look_shift t s x := V.look_shift t s x.1
  look_act t e x := V.look_act t e x.1
  look_ten t x y := V.look_ten t x.1 y.1
  look_blk t b x y := V.look_blk t b x.1 y.1
  tracks_sup x y := V.tracks_sup x.1 y.1
  tracks_inf x y := V.tracks_inf x.1 y.1
  tracks_proj b z := V.tracks_proj b z.1
  tracks_restr b z := V.tracks_restr b z.1

public theorem exists_perfect (X : Raw G) [X.Geo] : ∃ V : X.View, V.Perfect := by
  refine ⟨cut (wide X), inferInstanceAs (wide X).sky.tightPart.AllTight, ?_⟩
  intro A D hD
  obtain ⟨x,rfl⟩ := surj D
  exact ⟨⟨x, ((wide X).near_iff x).mp hD⟩, rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Raw.Horizon
