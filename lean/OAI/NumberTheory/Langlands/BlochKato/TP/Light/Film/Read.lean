module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Film.Pair

/-!
# Light: anchor tests detect

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light

namespace Film

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
  {D : Type} [AddCommGroup D] {p : Film K E A D}
  {d : D} {a b : Pole K} {F G : Profile K} {r : ℝ}


section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

lemma pin_anchor {x : Pin} {a : Anchor K} (hx : 0 ≤ x) (ha : 0 ≤ a) :
    Pole.pin K x ⊓ Pole.anchor a = 0 :=
  Prod.ext (inf_eq_right.mpr hx) (inf_eq_left.mpr ha)

private lemma anchor_read (t : Reads F a b) : ∃ x : Anchor K, 0 ≤ x ∧ a = Pole.anchor x := by
  obtain ⟨_,_,s,_,⟨x,_,h,rfl,_⟩,_,rfl,_⟩ := t
  exact ⟨(s : ℝ) • x,smul_nonneg s.coe_nonneg h.left,(map_smul _ (s : ℝ) _).symm⟩

end

namespace Lit
variable (l : p.Lit R)
include l

lemma read_mem (g : Gentle F) {x : A} :
    x ∈ p.z F d ↔ x ∈ p.w d ∧ ∀ a b, Reads F a b → x ∈ p.pair a b d := by
  simpa only [Submodule.span_singleton_le_iff_mem, pair] using
    l.read g d (Submodule.span E.R {x})

variable [R.Valid]

lemma z_zero (d) : p.z 0 d = p.w d := by
  have := l.clear
  have h := l.z_le Gentle.zero d
  rcases le_or_gt (p.u d) 0 with hu|hu
  · exact le_antisymm h ((l.w_bot hu).le.trans bot_le)
  rcases le_or_gt (p.v d) 0 with hv|hv
  · exact le_antisymm h ((l.turn.w_bot hv).le.trans bot_le)
  apply (l.small_z Gentle.zero d).eq (l.small d) h
  rw [spanLen,l.length,spanLen,l.high R.rated_zero hu hv]
  simp [R.energy_zero,hu.le,hv.le]


lemma detect (g : Gentle F) {z} (hz : z ∈ p.w d)
    (k : ∀ a : Anchor K, 0 ≤ a → ∃ h b : Pin, 0 ≤ h ∧ 0 ≤ b ∧
      z ∈ p.marked F (Pole.anchor a) (d + p.x (Pole.pin K h) + p.y (Pole.pin K b))) :
    z ∈ p.z F d := by
  refine (l.read_mem g).mpr ⟨hz,fun a b t => ?_⟩
  obtain ⟨a,ha,rfl⟩ := anchor_read t
  obtain ⟨b,hb,rfl⟩ := anchor_read t.dual
  obtain ⟨_,_,i,j,w⟩ := k a ha
  rw [← l.pair_reflect (pin_anchor i ha) (pin_anchor j hb)]
  refine ⟨hz, ?_⟩
  exact (sup_le (((l.read g _ _).mp le_rfl).2 _ _ t) le_sup_left) w

lemma covers (g : Gentle F) (c : Covered F a b) :
    (p.beam R).Covers F a b := by
  obtain ⟨r,m⟩ := c R
  refine ⟨r,fun _ x y => ?_⟩
  have h := l.guard m g Gentle.zero Gentle.zero x y
  simp only [l.z_zero,cut_zero,sub_zero,cut_x,cut_y] at h
  exact h

lemma cover (g : R.Rated F r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (c : Covered F a b) (w : p.Wide r (d - p.x a)) :
    p.w (d - p.y b) ≤ p.marked F a d :=
  l.valid.propagate g.gentle ha hb (l.covers g.gentle c) (w.high g)

end Lit
end Film
end OAI.NumberTheory.Langlands.BlochKato.TP.Light
