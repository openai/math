module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Node


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

variable {H Q : Type} [Group H] [TopologicalSpace H] [Group Q] [TopologicalSpace Q]

/-- Data to evaluate homogeneous cochains for `ι` on stars at node `n`. -/
structure Seat (n : Node) (ι : H →ₜ* Q) where
  K : Subgroup G
  t : G
  q : K →ₜ* Q
  isOpen : IsOpen (K : Set G)
  ker_le : n.ker ≤ K
  q_ker (k : K) : (k : G) ∈ n.ker → q k = 1
  hit_stab (k : K) : t⁻¹ * (k : G) * t ∈ n.dec → ∃ h, ι h = q k
  full : Bool
  full_top : full = true → K = ⊤

namespace Seat
variable {n : Node} {ι : H →ₜ* Q} (s : Seat n ι)

/-- Tuple represents tags of the label. The witness `u` right translates
all inputs into K. -/
def Tags (F : Finset ℝ) (x : Paint) (g : ℝ → Q) : Prop :=
  ∃ u : G, u * s.t ∈ n.dec ∧ ∀ i ∈ F, ∃ h : x i * u ∈ s.K, s.q ⟨_, h⟩ = g i

/-- Label belongs to the sector. -/
def Hit (F : Finset ℝ) (x : Paint) : Prop := ∃ g, s.Tags F x g

lemma extend_q : ∃ f : G → Q, Continuous f ∧ ∀ a (h : a ∈ s.K), f a = s.q ⟨a,h⟩ := by
  classical
  have hc : IsClopen {a | a ∈ s.K} := ⟨s.K.isClosed_of_isOpen s.isOpen, s.isOpen⟩
  let r (a : G) := if a ∈ s.K then a else 1
  have hr (a) : r a ∈ s.K := by unfold r; split <;> simp_all
  have cr : Continuous r :=
    .if (by rw [hc.frontier_eq]; simp) continuous_id continuous_const
  refine ⟨_, s.q.continuous.comp (cr.subtype_mk hr), fun a h => ?_⟩
  exact congrArg s.q (Subtype.ext (show r a = a from _root_.ite_eq_left h))

variable {s} {F F' : Finset ℝ} {x y : Paint} {g g' : ℝ → Q}

lemma Tags.hit (h : s.Tags F x g) : s.Hit F x := ⟨_,h⟩

lemma hit_iff :
    s.Hit F x ↔ ∃ u : G, u * s.t ∈ n.dec ∧ ∀ i ∈ F, x i * u ∈ s.K := by
  constructor
  · rintro ⟨_,u,hu,h⟩
    exact ⟨u,hu,fun i hi => (h i hi).choose⟩
  · rintro ⟨u,hu,h⟩
    obtain ⟨f,_,e⟩ := s.extend_q
    exact ⟨fun i => f (x i * u), u, hu, fun i hi => ⟨h i hi,(e _ _).symm⟩⟩

lemma hit_full (e : s.full = true) : s.Hit F x :=
  hit_iff.mpr ⟨s.t⁻¹, by simp, fun _ _ => by rw [s.full_top e]; trivial⟩

lemma Tags.mono (h : s.Tags F x g) (le : F' ⊆ F) : s.Tags F' x g := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨u,hu,fun i hi => h i (le hi)⟩

lemma Hit.mono (h : s.Hit F x) (le : F' ⊆ F) : s.Hit F' x :=
  h.elim (fun _ k => (k.mono le).hit)

lemma Tags.rel (h : s.Tags F x g) (e : n.Rel F x y) : s.Tags F y g := by
  obtain ⟨u,hu,h⟩ := h
  obtain ⟨d,hd,e⟩ := e
  refine ⟨d⁻¹ * u, by rw [mul_assoc]; exact n.dec.mul_mem (n.dec.inv_mem hd) hu,
    fun i hi => ?_⟩
  obtain ⟨hk,eq⟩ := h i hi
  let k : s.K := ⟨_,hk⟩
  have e' := (e i hi).mul_right (d⁻¹ * u)
  rw [← mul_assoc (x i * d), mul_inv_cancel_right] at e'
  let b : s.K := ⟨_,s.ker_le e'⟩
  have hv : (k*b : s.K).val = y i * (d⁻¹ * u) := mul_inv_cancel_left _ _
  refine ⟨hv ▸ (k*b).property, ?_⟩
  rw [show (⟨_,_⟩ : s.K) = k*b from Subtype.ext hv.symm, map_mul, s.q_ker b e', mul_one]
  exact eq

lemma Hit.rel (h : s.Hit F x) (e : n.Rel F x y) : s.Hit F y :=
  h.elim (fun _ k => (k.rel e).hit)

/-- Tags are unique up to simultaneous right translation. -/
lemma Tags.translate (h : s.Tags F x g) (h' : s.Tags F x g') :
    ∃ d, ∀ i ∈ F, g' i = g i * ι d := by
  obtain rfl|⟨j,hj⟩ := F.eq_empty_or_nonempty
  · exact ⟨1, by simp⟩
  obtain ⟨u,hu,h⟩ := h
  obtain ⟨v,hv,h'⟩ := h'
  let k : s.K := ⟨u⁻¹ * v, by
    simpa using s.K.mul_mem (s.K.inv_mem (h j hj).choose) (h' j hj).choose⟩
  have hk : s.t⁻¹ * (u⁻¹ * v) * s.t ∈ n.dec := by
    simpa [mul_assoc] using n.dec.mul_mem (n.dec.inv_mem hu) hv
  obtain ⟨d,hd⟩ := s.hit_stab k hk
  refine ⟨d,fun i hi => ?_⟩
  rw [← (h' i hi).choose_spec, ← (h i hi).choose_spec, hd, ← map_mul]
  exact congrArg s.q (Subtype.ext (show x i * v = x i * u * (u⁻¹ * v) by simp))

lemma label_hit (s : Seat n ι) (F) : n.Label F (s.Hit F) := by
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have h : ∀ᶠ y in nhds x, ∀ i : F, y i * (x i)⁻¹ ∈ s.K := by
      rw [Filter.eventually_all]
      exact fun i => ((continuous_paint i).mul continuous_const).continuousAt
        (s.isOpen.mem_nhds (by simp))
    filter_upwards [h] with y hy
    apply propext
    rw [hit_iff, hit_iff]
    refine exists_congr fun u => and_congr_right fun _ => forall₂_congr fun i hi => ?_
    simpa using s.K.mul_mem_cancel_left (hy ⟨i,hi⟩) (y := x i * u)
  · exact fun e => propext ⟨fun h => h.rel e, fun h => h.rel e.symm⟩

/-- Continuous choice locally on a sector. -/
lemma Hit.eventually_tags (h : s.Hit F x) :
    ∃ f : Paint → ℝ → Q, Continuous f ∧ ∀ᶠ y in nhds x, s.Tags F y (f y) := by
  obtain ⟨u,hu,h⟩ := hit_iff.mp h
  obtain ⟨f,cf,e⟩ := s.extend_q
  refine ⟨fun y i => f (y i * u), continuous_pi fun i =>
    cf.comp ((continuous_paint i).mul continuous_const), ?_⟩
  have : ∀ᶠ y in nhds x, ∀ i : F, y i * u ∈ s.K := by
    rw [Filter.eventually_all]
    exact fun i => ((continuous_paint i).mul continuous_const).continuousAt
      (s.isOpen.mem_nhds (h i i.property))
  exact this.mono fun y hy => ⟨u,hu,fun i hi => ⟨hy ⟨i,hi⟩, (e _ _).symm⟩⟩

variable {X : Type*}

/-- To verify a function is a label, give a locally constant formula in tags. -/
lemma label_of_tags (f : Paint → X) (b : (ℝ → Q) → X) (z : X)
    (hb : IsLocallyConstant b)
    (h : ∀ x g, s.Tags F x g → f x = b g)
    (k : ∀ x, ¬s.Hit F x → f x = z) : n.Label F f := by
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : s.Hit F x
    · obtain ⟨g,cg,e⟩ := hx.eventually_tags
      filter_upwards [e, (hb.comp_continuous cg).eventually_eq x] with y hy eq
      rw [h x _ e.self_of_nhds, h y _ hy]
      exact eq
    · filter_upwards [(s.label_hit F).lc.eventually_eq x] with y hy
      rw [k x hx, k y (hy.symm ▸ hx)]
  · intro x y e
    by_cases hx : s.Hit F x
    · obtain ⟨g,hg⟩ := hx
      rw [h x g hg, h y g (hg.rel e)]
    · rw [k x hx, k y (fun hy => hx (hy.rel e.symm))]

open Classical in
/-- Read from (arbitrarily chosen) tags on sector; zero otherwise. -/
def byTag (s : Seat n ι) (F : Finset ℝ) [Zero X] (b : (ℝ → Q) → X)
    (x : Paint) : X :=
  if h : s.Hit F x then b h.choose else 0

lemma byTag_miss [Zero X] (b : (ℝ → Q) → X) (hx : ¬s.Hit F x) :
    s.byTag F b x = 0 := _root_.dite_eq_right hx

lemma Tags.byTag [Zero X] (h : s.Tags F x g) (b : (ℝ → Q) → X)
    (hb : ∀ g' d, (∀ i ∈ F, g' i = g i * ι d) → b g' = b g) :
    s.byTag F b x = b g := by
  rw [Seat.byTag, _root_.dite_eq_left h.hit]
  obtain ⟨d,hd⟩ := h.translate h.hit.choose_spec
  exact hb _ d hd

variable {H' Q' H'' Q'' : Type}
    [Group H'] [TopologicalSpace H'] [Group Q'] [TopologicalSpace Q']
    [Group H''] [TopologicalSpace H''] [Group Q''] [TopologicalSpace Q'']
    {n' n'' : Node} {ι' : H' →ₜ* Q'} {ι'' : H'' →ₜ* Q''}

/-- A change of seats, suitable for comparing the ambient-cochain systems.
Every sector input at the target is in the source sector, with compatible tags.
The ambient-group map needn't be a homomorphism (Shapiro uses affine). -/
@[ext]
structure Change (s : Seat n ι) (s' : Seat n' ι') where
  le : n ≤ n'
  φ : H' →ₜ* H
  ψ : C(Q', Q)
  comm (a : Q') (d : H') : ψ (a * ι' d) = ψ a * ι (φ d)
  tags {F₁ : Finset ℝ} {x₁ : Paint} {g₁ : ℝ → Q'} :
    s'.Tags F₁ x₁ g₁ → s.Tags F₁ x₁ (ψ ∘ g₁)

namespace Change
variable {s' : Seat n' ι'} {s'' : Seat n'' ι''}

lemma hit (c : Change s s') (h : s'.Hit F x) : s.Hit F x :=
  h.elim (fun _ k => (c.tags k).hit)

abbrev refl (s : Seat n ι) : Change s s where
  le := le_rfl
  φ := ContinuousMonoidHom.id _
  ψ := ContinuousMap.id _
  comm _ _ := rfl
  tags h := h

abbrev trans (c : Change s s') (c' : Change s' s'') : Change s s'' where
  le := c.le.trans c'.le
  φ := c.φ.comp c'.φ
  ψ := c.ψ.comp c'.ψ
  comm _ _ := by rw [ContinuousMap.comp_apply, c'.comm, c.comm]; rfl
  tags h := c.tags (c'.tags h)

end Change

/-- Criterion for tag compatibility (last field of `Change`), for affine changes. -/
lemma Tags.change {s' : Seat n' ι'} {g₁ : ℝ → Q'} (h : s'.Tags F x g₁)
    (le : n ≤ n') (ψ : Q' → Q)
    (inc : s'.K ≤ s.K) (a : s.K)
    (ht : s'.t⁻¹ * (a : G) * s.t ∈ n.dec)
    (hq : ∀ k : s'.K, s.q ⟨k,inc k.property⟩ * s.q a = ψ (s'.q k)) :
    s.Tags F x (ψ ∘ g₁) := by
  obtain ⟨u, hu, h⟩ := h
  have : u * (a : G) * s.t ∈ n.dec := by
    simpa [mul_assoc] using n.dec.mul_mem (Node.dec_antitone le hu) ht
  refine ⟨_, this, fun i hi => ?_⟩
  obtain ⟨hx,e⟩ := h i hi
  rw [← mul_assoc, Function.comp_apply, ← e, ← hq, ← map_mul]
  exact ⟨s.K.mul_mem (inc hx) a.property,rfl⟩

lemma Tags.change₀ {s' : Seat n' ι'} {g₁ : ℝ → Q'} (h : s'.Tags F x g₁)
    (le : n ≤ n') (ψ : Q' → Q)
    (inc : s'.K ≤ s.K)
    (ht : s'.t⁻¹ * s.t ∈ n.dec)
    (hq : ∀ k : s'.K, s.q ⟨k,inc k.property⟩ = ψ (s'.q k)) :
    s.Tags F x (ψ ∘ g₁) :=
  h.change le ψ inc 1 (by simpa) (fun k => by simpa only [map_one,mul_one] using hq k)

end Seat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
