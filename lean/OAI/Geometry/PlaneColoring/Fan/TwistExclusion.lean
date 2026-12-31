module

public import OAI.Geometry.PlaneColoring.Fan.PatchRealization

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Fan

open Set Filter _root_.Topology
open scoped InnerProductSpace

/-! ## Strict sides -/

section

variable {H : Cover} {x y : ℂ} {a : Color} {u : Bool} {t : ℝ}

/-- Approach x strictly to one side of a neighbor's unit circle. -/
def side (x y : ℂ) (u : Bool) : Filter ℂ := 𝓝[{z | Sign u z y}] x

lemma sign_side (x y u) : ∀ᶠ z in side x y u, Sign u z y :=
  self_mem_nhdsWithin

lemma side_le (hd : dist x y = 1) (u) : side x y u ≤ 𝓝[≠] x := by
  apply nhdsWithin_mono
  rintro z hz rfl
  change Sign _ _ _ at hz
  rw [Sign,hd] at hz
  cases u <;> exact lt_irrefl (1:ℝ) hz

lemma side_neBot (hd : dist x y = 1) (u) : (side x y u).NeBot := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  cases u
  · change x ∈ closure (Metric.ball y 1)
    rw [closure_ball _ one_ne_zero]; exact hd.le
  · have e : {z | Sign true z y} = (Metric.closedBall y 1)ᶜ := by
      ext; simp [Sign]
    rw [e,closure_compl,interior_closedBall _ one_ne_zero]
    exact not_lt.mpr hd.ge

lemma side_seen (hm : a ∈ H.M x) (y : ℂ) :
    Seen H (side x y false) a ∨ Seen H (side x y true) a := by
  by_contra! hn
  have n := eventually_nhdsWithin_iff.mp (not_frequently.mp hn.1)
  have p := eventually_nhdsWithin_iff.mp (not_frequently.mp hn.2)

  obtain ⟨z,hz,he⟩ := ((H.frequently_interior (H.mem_M.mp hm)).and_eventually
    (eventually_eventually_nhds.mpr (n.and p))).exists
  have : z ∈ interior (Metric.sphere y 1) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [he, mem_interior_iff_mem_nhds.mp hz] with w e h
    exact le_antisymm (not_lt.mp fun gt => e.2 gt h) (not_lt.mp fun lt => e.1 lt h)
  rw [interior_sphere _ one_ne_zero] at this
  exact this

/-- Positive (true) or negative (false) projection. -/
def Project (u : Bool) (t : ℝ) (v : ℂ) :=
  if u then 0 < ⟪ray t, v⟫_ℝ else ⟪ray t, v⟫_ℝ < 0

lemma project_side (hd : dist x y = 1) (hp : Project (!u) t (y-x)) :
    beam x t ≤ side x y u := by
  refine le_inf (beam_le_nhds _ _) (le_principal_iff.mpr ?_)
  cases u
  · exact Cover.dist_closer hd hp
  · exact Cover.dist_farther hd hp

private lemma translate_side (hd : dist x y = 1) (hp : Project u t (y-x)) :
    Tendsto (fun z => z + (y-x)) (beam x t) (side y x u) := by
  have hp' : Project (!u) t (x-y) := by
    rw [← neg_sub y x]
    cases u <;> simpa only [Project,Bool.false_eq_true,Bool.not_false,Bool.not_true,
      ↓reduceIte,inner_neg_right,neg_neg_iff_pos,neg_pos] using hp
  refine Tendsto.mono_right ?_ (project_side ((dist_comm ..).trans hd) hp')
  apply tendsto_beam_iff.mpr
  constructor
  · simpa using (tendsto_id'.mpr (beam_le_nhds x t)).add_const (y-x)
  · simpa only [show ∀ z : ℂ, z + (y-x) - y = z-x by intro; abel] using tendsto_normalize_beam x t

lemma tangent_other (hd : dist x y = 1) (ht : H.Tangent x a t)
    (hp : Project u t (y-x)) :
    ∃ b, b ≠ a ∧ Seen H (side y x u) b := by
  by_contra! hn
  obtain ⟨z,hz,hs⟩ := (Frequently.and_eventually ht
    ((translate_side hd hp).eventually (eventually_seen H _))).exists
  have uniq (b) (hb : b ∈ H.M (z+(y-x))) : b = a :=
    by_contra fun ne => hn b ne (hs _ hb)
  obtain ⟨b,hb⟩ := H.M_nonempty (z+(y-x))
  have eq : H.M (z+(y-x)) = {a} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨uniq b hb ▸ hb,uniq⟩
  exact H.interior_dist_ne (H.M_eq_singleton.mp eq) hz (by simpa [dist_eq_norm] using
    ((dist_comm ..).trans hd : dist y x = 1))

end

/-! ## Twist exclusions -/

section

variable {H : Cover} {x y z : ℂ} {u : Bool} {K : Set ℂ}

lemma Sign.eventually_left (h : Sign u x y) :
    ∀ᶠ z in 𝓝 x, Sign u z y := (sign_isOpen u y).eventually_mem h

lemma Sign.eventually_right (h : Sign u x y) :
    ∀ᶠ z in 𝓝 y, Sign u x z :=
  h.symm.eventually_left.mono fun _ hz => hz.symm

lemma Sign.cross (h : Sign u x y) (h' : Sign (!u) z y)
    (hc : IsPreconnected K) (hx : x ∈ K) (hz : z ∈ K) :
    ∃ w ∈ K, dist w y = 1 := by
  have f : Continuous (fun x => dist x y) := by fun_prop
  cases u
  · exact hc.intermediate_value hx hz f.continuousOn ⟨le_of_lt h,le_of_lt h'⟩
  · exact hc.intermediate_value hz hx f.continuousOn ⟨le_of_lt h',le_of_lt h⟩

/-- Opposite signs in the two orders of limits. -/
def Twist (l k : Filter ℂ) :=
  ∃ u, (∀ᶠ x in l, ∀ᶠ y in k, Sign u x y) ∧
    (∀ᶠ y in k, ∀ᶠ x in l, Sign (!u) y x)

namespace Twist

variable {l k : Filter ℂ} {a : Color}

lemma symm (h : Twist l k) : Twist k l :=
  h.elim fun u ⟨f,g⟩ => ⟨!u,g,by rwa [Bool.not_not]⟩

lemma of_side (hl : l ≤ side x y u) (hk : k ≤ side y x (!u)) :
    Twist l k := by
  refine ⟨u, ?_, ?_⟩
  · exact ((sign_side ..).filter_mono hl).mono fun _ hs =>
      hs.eventually_right.filter_mono (hk.trans nhdsWithin_le_nhds)
  · exact ((sign_side ..).filter_mono hk).mono fun _ hs =>
      hs.eventually_right.filter_mono (hl.trans nhdsWithin_le_nhds)

lemma excludes (h : Twist l k) (hr : Runs H x l a) : ¬ Seen H k a := by
  intro hs
  obtain ⟨u,f,g⟩ := h
  obtain ⟨w,hw,f⟩ := (Frequently.and_eventually hr f).exists
  obtain ⟨y,hy,g,sg⟩ := (Frequently.and_eventually hs (g.and f)).exists
  obtain ⟨z,hz,sg'⟩ := (Frequently.and_eventually hr g).exists
  have hK := H.straddle (x := y) isPreconnected_connectedComponentIn
    (connectedComponentIn_subset (H a) x)
  cases u
  · exact hK ⟨_,hw,sg.symm⟩ ⟨_,hz,sg'⟩ hy
  · exact hK ⟨_,hz,sg'⟩ ⟨_,hw,sg.symm⟩ hy

lemma crosses [k.NeBot] (h : Twist l k) (hK : K ∈ k) (hc : IsPreconnected K) :
    ∀ᶠ x in l, ∃ y ∈ K, dist y x = 1 := by
  obtain ⟨u,f,g⟩ := h
  obtain ⟨z,g,hz⟩ := (g.and (eventually_mem_set.mpr hK)).exists
  filter_upwards [f,g] with x f s'
  obtain ⟨w,s,hw⟩ := (f.and (eventually_mem_set.mpr hK)).exists
  exact s.symm.cross s' hc hw hz

end Twist

/-- A patch on one side with colors within p excludes interface p
arbitrarily nearby on the opposite side. -/
lemma Patch.no_meets {l} (h : Patch x l) (hl : l ≤ side x y u)
    {p : Palette} (hs : ∀ a, Seen H l a → a ∈ p) :
    ¬ Meets H (side y x (!u)) p := by
  intro m
  obtain ⟨K,sub,hc,hx⟩ := h.accum
    (((sign_side ..).filter_mono hl).and (eventually_seen H l))
  obtain ⟨w,hw⟩ := closure_nonempty_iff.mp ⟨_,hx⟩
  have e := (sub hw).1.eventually_right.filter_mono
    (show side y x (!u) ≤ 𝓝 y from nhdsWithin_le_nhds)
  obtain ⟨z,mz,s,s'⟩ := (Frequently.and_eventually m (e.and (sign_side ..))).exists
  obtain ⟨v,hv,s''⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually s'.eventually_right).exists
  obtain ⟨z',hz,d⟩ := s.cross s''.symm hc hw hv
  obtain ⟨a,b,-,rfl,edge⟩ := mz
  exact edge.live.2 z' ((dist_comm ..).trans d) (fun _ ha => hs _ ((sub hz).2 _ ha))

variable {a : Color} {t : ℝ}

lemma through_excludes (hd : dist x y = 1) (ht : H.ThroughTangent x a t)
    (hp : Project u t (y-x)) :
    ¬ Seen H (side y x u) a := by
  have hp' : beam x t ≤ side x y (!u) := project_side hd (by simpa)
  exact (Twist.of_side hp' (by rw [Bool.not_not])).excludes ht

end

end OAI.Geometry.PlaneColoring.Fan
