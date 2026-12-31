module

public import OAI.Geometry.PlaneColoring.Cover.BeamTransport

/-!
# Alternating walks
-/

public section

noncomputable section

open Filter Set _root_.Topology
open scoped InnerProductSpace

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {x y z : ℂ} {a b c d : Color} {p q : Palette} {s t : ℝ}

open Bornology Analysis.AffineReturn

private def Flexible (S T : Set ℝ) (a : ℝ) :=
  AdmitsSlope S T a ∨ HasInterior (AdmitsSlope S T)

private theorem flex_exists {S T : Set ℝ} {a} (h : Flexible S T a) :
    ∃ c, AdmitsSlope S T c :=
  h.elim (fun h => ⟨_,h⟩) HasInterior.exists

private theorem flex_trans {S T V : Set ℝ} {a b}
    (h : Flexible S T a) (g : Flexible T V b) : Flexible S V (a*b) := by
  rcases h with h|h
  · rcases g with g|g
    · exact .inl (h.trans g)
    · exact .inr (g.scale h.1 fun _ => h.trans)
  · obtain ⟨c,hc⟩ := flex_exists g
    refine .inr (h.scale hc.1 fun _ h => ?_)
    rw [mul_comm]
    exact h.trans hc

private def dot (d : ℂ) (t : ℝ) := ⟪d,ray t⟫_ℝ

private theorem continuous_dot (d) : Continuous (dot d) :=
  continuous_const.inner continuous_ray

private theorem avoid_dot (t : ℝ) {D : ℂ} (hd : ‖D‖ = 1) :
    ∀ᶠ s in 𝓝[≠] t, dot D s ≠ 0 := by
  filter_upwards [avoid_orth t hd]
  intro s hs
  rwa [dot,real_inner_comm]

private theorem dot_zero (D : ℂ) (h : ∀ᶠ s in 𝓝 t, dot D s = 0) : D = 0 := by
  by_contra hn
  obtain ⟨u,hu,hne⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (avoid_dot t (NormedSpace.norm_normalize_eq_one_iff.mpr hn))).exists
  unfold dot at *
  exact hne (by rw [NormedSpace.normalize,real_inner_smul_left,hu,mul_zero])

/-- A continuous function into a spectrum of empty interior is locally constant. -/
private theorem is_const {I : Set ℝ} (hc : IsPreconnected I)
    {f : ℝ → ℝ} (cf : ContinuousOn f I)
    {P : ℝ → Prop} (hn : ¬ HasInterior P) (hf : ∀ t ∈ I, P (f t))
    (hs : s ∈ I) (ht : t ∈ I) : f s = f t := by
  have aux {s t} (hs : s ∈ I) (ht : t ∈ I) : ¬ f s < f t := by
    intro hlt
    obtain ⟨u,hu,hu'⟩ := exists_between hlt
    refine hn ⟨u,?_⟩
    filter_upwards [Icc_mem_nhds hu hu'] with x hx
    obtain ⟨v,hv,rfl⟩ := hc.intermediate_value hs ht cf hx
    exact hf v hv
  exact le_antisymm (not_lt.mp (aux ht hs)) (not_lt.mp (aux hs ht))

private theorem flex_extend {S V : Set ℝ} {D E : ℂ} (hs : dot D s ≠ 0)
    (ht : dot E t ≠ 0)
    (h : HasInterior fun u => dot E u ≠ 0 ∧
      Flexible S V (dot D u / dot D s * (dot E t / dot E u))) :
    Flexible S V (dot D t / dot D s) := by
  by_cases hn : HasInterior (AdmitsSlope S V)
  · exact .inr hn
  obtain ⟨l,r,hlr,hi⟩ := h.interval
  let f := fun u => dot D u / dot D s * (dot E t / dot E u)
  have cf : ContinuousOn f (Ioo l r) :=
    (((continuous_dot D).div_const _).continuousOn).mul
      (continuousOn_const.div (continuous_dot E).continuousOn fun u hu => (hi u hu).1)
  have hf (u) (hu : u ∈ Ioo l r) : AdmitsSlope S V (f u) := (hi u hu).2.resolve_right hn
  obtain ⟨u,hu⟩ := nonempty_Ioo.mpr hlr
  have he : dot E t • D - (dot D s * f u) • E = 0 := by
    apply dot_zero (t := u)
    filter_upwards [isOpen_Ioo.eventually_mem hu] with v hv
    rw [is_const isPreconnected_Ioo cf hn hf hu hv]
    rw [dot,inner_sub_left,real_inner_smul_left,real_inner_smul_left]
    change dot E t * dot D v - dot D s * _ * dot E v = 0
    have hvn := (hi v hv).1
    dsimp only [f]
    field_simp
    ring
  have eq : dot D t / dot D s = f u := by
    apply (div_eq_iff hs).mpr
    have := congrArg (fun z => ⟪z,ray t⟫_ℝ) (sub_eq_zero.mp he)
    rw [real_inner_smul_left,real_inner_smul_left] at this
    change dot E t * dot D t = _ at this
    apply mul_left_cancel₀ ht
    rw [this]
    change _ * dot E t = _
    ring
  rw [eq]
  exact .inl (hf u hu)

private def End (H : Cover) (x : ℂ) (c : Color) (D : ℂ) (t : ℝ) : Prop :=
  dot D t ≠ 0 ∧ ∃ᶠ r in cobounded ℝ, r ∈ H.Trace x c t

private def Can (H : Cover) (x : ℂ) (a c : Color) (D : ℂ) (s t : ℝ) : Prop :=
  Flexible (H.Trace x a s) (H.Trace x c t) (dot D t / dot D s)

private def Path (H : Cover) (x : ℂ) (a c : Color) : Prop :=
  ∃ D : ℂ, ‖D‖ = 1 ∧ HasInterior (fun t => End H x c D t ∧
    ∀ s, dot D s ≠ 0 → ray s ≠ ray t → ray s ≠ -ray t → Can H x a c D s t)

private theorem add_condition {P Q : ℝ → Prop} (h : HasInterior P)
    (ho : IsOpen {x | Q x}) (hd : ∀ x, ∀ᶠ t in 𝓝[≠] x, Q t) :
    HasInterior (fun t => P t ∧ Q t) := by
  obtain ⟨x,h⟩ := h
  obtain ⟨t,ht,hq⟩ := (((eventually_eventually_nhds.mpr h).filter_mono nhdsWithin_le_nhds).and
    (hd x)).exists
  exact ⟨_, ht.and (ho.eventually_mem hq)⟩

private theorem transv {P : ℝ → Prop} (h : HasInterior P) {D : ℂ} (hd : ‖D‖ = 1) :
    HasInterior (fun t => P t ∧ dot D t ≠ 0) :=
  add_condition h (isOpen_ne_fun (continuous_dot _) continuous_const)
    (fun t => avoid_dot t hd)

private theorem avoid {P : ℝ → Prop} (h : HasInterior P) (s : ℝ) :
    HasInterior (fun t => P t ∧ ray t ≠ ray s ∧ ray t ≠ -ray s) := by
  refine add_condition h ?_ (fun t => (eventually_ray_ne t _).and (eventually_ray_ne t _))
  exact (isOpen_ne_fun continuous_ray continuous_const).inter
    (isOpen_ne_fun continuous_ray continuous_const)

private def step (H : Cover) (x : ℂ) (a c : Color) : Prop :=
  ∃ b, H.O x a b ∧ H.R x b c

private theorem path_step (h : step H x a c) : Path H x a c := by
  obtain ⟨b,⟨-,hb,y,hd,hy⟩,hc⟩ := h
  obtain ⟨t,ht⟩ := hc.binary
  have ho : HasInterior (H.Binary x {b,c}) := ⟨_, ht.eventually⟩
  have hn : ‖y-x‖ = 1 := by rwa [← dist_eq_norm,dist_comm]
  refine ⟨_,hn,(transv ho hn).mono fun t ht =>
    ⟨⟨ht.2,freq_trace ht.1 ⟨hd,hb,hy.right_mem⟩ ht.2⟩,
      fun s hs h₁ h₂ => .inl (push_trace hd hy ht.1 hs ht.2 h₁ h₂)⟩⟩

-- Two steps compose; now even coincident starting and ending rays are allowed.
private theorem path_comp (h : Path H x a b) (g : Path H x b c) :
    ∃ D : ℂ, ‖D‖ = 1 ∧ HasInterior (fun t => End H x c D t ∧
      ∀ s, dot D s ≠ 0 → Can H x a c D s t) := by
  obtain ⟨D,hd,h⟩ := h
  obtain ⟨E,he,g⟩ := g
  refine ⟨_,hd,(transv g hd).mono ?_⟩
  rintro t ⟨⟨⟨het,hf⟩,het'⟩,hdt⟩
  refine ⟨⟨hdt,hf⟩,fun s hs => flex_extend hs het ?_⟩
  apply (avoid (avoid (transv h he) s) t).mono
  rintro u ⟨⟨⟨⟨-,hu⟩,heu⟩,hsu,hsu'⟩,htu,htu'⟩
  exact ⟨heu, flex_trans (hu s hs hsu.symm (fun e => hsu' (by rw [e,neg_neg])))
    (het' u heu htu htu')⟩

private theorem path_of_walk (h : Relation.TransGen (step H x) a b) :
    Path H x a b := by
  induction h with
  | single h => exact path_step h
  | tail _ g ih =>
    obtain ⟨D,hd,h⟩ := path_comp ih (path_step g)
    exact ⟨_,hd,h.mono fun t ht => ⟨ht.1,fun s hs _ _ => ht.2 s hs⟩⟩

private theorem closed_solid (h : Relation.TransGen (step H x) a a) : H.Solid x a := by
  obtain ⟨D,-,ho⟩ := path_comp (path_of_walk h) (path_of_walk h)
  have ht : HasInterior fun t => H.ThroughTangent x a t ∨ H.ThroughTangent x a (t+3) := by
    apply ho.mono
    rintro t ⟨⟨hd,hf⟩,hg⟩
    have hh := hg t hd
    rw [Can,div_self hd] at hh
    exact tangent_of_tail (contains_halfLine trace_closed hf hh)
  obtain ⟨s,hs⟩ : H.Through x a := by
    obtain ⟨t,h|h⟩ := ht.exists <;> exact ⟨_,h⟩
  obtain ⟨t,(h|h),hne,hne'⟩ := (avoid ht s).exists
  · exact ⟨_,_,h,hs,hne,hne'⟩
  · refine ⟨_,_,h,hs,?_,?_⟩
    · rw [ray_add_three]
      exact fun e => hne' (by rw [← e,neg_neg])
    · rwa [ray_add_three,Ne,neg_inj]

private theorem reverse_path (h : Relation.TransGen (step H x) a c) :
    ∃ b, H.O x a b ∧ ∀ d, H.O x c d → Relation.TransGen (step H x) d b := by
  induction h with
  | single h =>
    obtain ⟨b,hb,hr⟩ := h
    exact ⟨_,hb, fun d hd => .single ⟨_,hd.symm,hr.symm⟩⟩
  | tail _ g ih =>
    obtain ⟨b,hb,h⟩ := ih
    obtain ⟨e,he,hr⟩ := g
    exact ⟨_,hb,fun d hd => Relation.TransGen.trans
      (.single ⟨_,hd.symm,hr.symm⟩) (h _ he)⟩

theorem alternating (h : Relation.TransGen (fun i k => ∃ j, H.O x i j ∧ H.R x j k) a a) :
    H.Solid x a ∧ H.Tame x a := by
  obtain ⟨b,hb,hr⟩ := reverse_path h
  exact ⟨closed_solid h,hb.symm.tame (closed_solid (hr b hb))⟩

end OAI.Geometry.PlaneColoring.Cover
