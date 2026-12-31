module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RectFlags.Rectangle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.KernelLaws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationLabel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slab

/-! Obtaining slot kernel laws from rectangular location. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.RectFlags

open Profile

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [Group G] [BorelSpace G] [IsTopologicalGroup G]
variable {L : ℝ} {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α] [RankCC α]
variable {B : Box L} {m : ℝ} {K : Profile G → α} (r : RectFlags G α B m)

lemma laws (h : ∀ f, r.Located f (K f)) (top : r.test B Set.univ = ⊥) :
    Tape.IsSlotKernel K B m where
  nonneg := r.nonneg
  gap_le f g := (h g).bound (h f).cand
  rank f := (h f).rank
  profile := (h B.profile).greatest.unique (r.located_test le_rfl .univ).greatest |>.trans top
  zero := by
    refine eq_of_le_of_rk_ge le_top ?_
    have rk := (h 0).rank
    rw [inf_eq_left.mpr (show (0 : Profile G) ≤ B.profile from bot_le),mass_zero,mul_zero] at rk
    exact sub_nonpos.mp rk.le
  sup f g := by
    have anti : Antitone K := by
      intro x y le
      apply gap_nonpos.mp
      simpa [tsub_eq_zero_of_le le] using (h x).bound (h y).cand
    exact le_antisymm (le_inf (anti le_sup_left) (anti le_sup_right))
      ((h _).greatest.2 (((h f).cand.mono inf_le_left).sup ((h g).cand.mono inf_le_right)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.RectFlags

end

/-! Glue compatible kernels on boxes to a source kernel. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape

open Profile

lemma Label.greatest_eq {α : Type*} [PartialOrder α] [Top α] {p : α → Prop} {x}
    (h : IsGreatest {y | p y} x) : greatest p = x := by
  have H := Exists.intro x h
  rw [greatest, dite_eq_left H]
  exact H.choose_spec.unique h

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
variable {L : ℝ} {α : Type*} [Lattice α] [BoundedOrder α]

def glue (k : Box L → Profile G → α) (f : Profile G) : α :=
  Label.greatest (fun x => ∀ B, x ≤ k B f)

variable [Group G] [BorelSpace G] [IsTopologicalGroup G] [Ranked α]

structure Cover (k : Box L → Profile G → α) (m : ℝ) : Prop where
  pos : 0 < L
  kernel (B) : IsKernel (k B) m
  clip (B f) : k B (f ⊓ B.profile) = k B f
  res {B C f} : C ≤ B → f ≤ C.profile → k B f = k C f

namespace Cover

variable {k : Box L → Profile G → α} {m : ℝ}
variable (h : Cover k m)
include h

private lemma fitted {B : Box L} {f} (le : f ≤ B.profile) (C : Box L) :
    k B f ≤ k C f := by
  have bound : f ⊓ C.profile ≤ B.profile ⊓ C.profile := inf_le_inf le le_rfl
  rw [← h.clip C f]
  rcases Box.profile_inf (G := G) B C with e|⟨D,hD,hD',e⟩
  · rw [e] at bound
    rw [le_antisymm bound bot_le, (h.kernel _).zero]
    exact le_top
  rw [e] at bound
  rw [h.res hD' bound, ← h.res hD bound]
  exact (h.kernel B).anti inf_le_left

lemma glue_fit {B : Box L} {f} (le : f ≤ B.profile) : glue k f = k B f :=
  Label.greatest_eq ⟨h.fitted le,fun _ hy => hy B⟩

lemma le_glue (f : Profile G) : ∀ x, x ≤ glue k f ↔ ∀ B, x ≤ k B f := by
  refine Box.cover_induction h.pos (P := fun f => ∀ x, x ≤ glue k f ↔ ∀ B, x ≤ k B f)
    ?_ ?_ f
  · intro B g le x
    rw [h.glue_fit le]
    exact ⟨fun hx C => hx.trans (h.fitted le C),fun hx => hx B⟩
  · intro g i _ hg hi x
    have H (x) : x ≤ glue k g ⊓ glue k i ↔ ∀ B, x ≤ k B (g ⊔ i) := by
      simp_rw [le_inf_iff,hg,hi,fun B => (h.kernel B).sup,le_inf_iff,forall_and]
    have eq : glue k (g ⊔ i) = glue k g ⊓ glue k i :=
      Label.greatest_eq ⟨(H _).mp le_rfl,fun _ => (H _).mpr⟩
    rw [eq]
    exact H x

lemma glue_sup (f g) : glue k (f ⊔ g) = glue k f ⊓ glue k g := by
  apply eq_of_forall_le_iff
  intro x
  simp_rw [le_inf_iff,h.le_glue,fun B => (h.kernel B).sup,le_inf_iff,forall_and]

lemma glued : IsKernel (glue k) m where
  nonneg := (h.kernel ⟨⟨0,L,h.pos,by simp⟩,1,zero_lt_one⟩).nonneg
  zero := top_unique ((h.le_glue _ _).mpr fun B => (h.kernel B).zero.ge)
  sup := h.glue_sup
  gap_le f g := by
    refine Box.cover_induction h.pos
      (P := fun g => gap (glue k f) (glue k g) ≤ m * (g-f).mass) ?_ ?_ g
    · intro B i le
      rw [h.glue_fit le]
      exact (gap_mono_left ((h.le_glue f _).mp le_rfl B) _).trans ((h.kernel B).gap_le ..)
    · intro i j d hi hj
      have mass := mass_sup_add_mass_inf (i-f) (j-f)
      have dz := d.mono (tsub_le_self (a := i) (b := f)) (tsub_le_self (a := j) (b := f))
      rw [disjoint_iff_inf_le] at dz
      have e : (i ⊔ j) - f = (i-f) ⊔ (j-f) :=
        eq_of_forall_ge_iff fun _ => by simp only [tsub_le_iff_right,sup_le_iff]
      rw [show _ = (0 : Profile G) from le_antisymm dz bot_le,mass_zero,add_zero, ← e] at mass
      rw [mass,mul_add,h.glue_sup]
      have e := gap_sup_add_gap_inf (glue k f) (glue k f) (glue k i) (glue k j)
      rw [inf_idem] at e
      exact (le_add_of_nonneg_left (gap_nonneg ..)).trans (e.trans (add_le_add hi hj))

end Cover
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape

end
end
