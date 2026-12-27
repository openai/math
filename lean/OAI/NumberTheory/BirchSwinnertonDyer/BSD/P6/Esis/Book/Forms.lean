module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.FormsSmooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Signed

/-!
## Flat-coordinate forms on a Book
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate Matrix Module Function Set Metric Filter
open scoped Topology ContDiff

noncomputable section

namespace BSD.P6.Esis

namespace Book
variable {D t : ℕ} {X : Type} [TopologicalSpace X] {B : Scene X}
variable (b : Book D t B) {α β : B.Form} {M N : Label D} {x : Plane t}

open Edge

abbrev pull (M : Label D) : B.Form →ₐ[ℂ] (flat t).Form :=
  (flat t).pull B.toStage (b.ch M)

lemma pull_apply (M α x) :
    b.pull M α x = Blade.pull ((flat t).D B.toStage (b.ch M) x) (α (b.ch M x)) := rfl

lemma pull_eq_iff (M) (hx : 0 < x.1.im) :
    b.pull M α x = b.pull M β x ↔ α (b.ch M x) = β (b.ch M x) :=
  (b.local_ch M x hx).choose_spec.pull_eq_iff

lemma pull_eq_zero (M) (hx : 0 < x.1.im) :
    b.pull M α x = 0 ↔ α (b.ch M x) = 0 := by
  simpa using b.pull_eq_iff (α := α) (β := 0) M hx

lemma pull_ext (h : ∀ M x, 0 < x.1.im → b.pull M α x = b.pull M β x) : α = β := by
  funext q
  obtain ⟨M,x,hx,rfl⟩ := b.onto q
  exact (b.pull_eq_iff _ hx).mp (h _ _ hx)

lemma pull_fn (M v) :
    b.pull M (B.fn v) = (flat t).fn (fun x => v (b.ch M x)) :=
  (flat t).pull_fn ..

lemma pull_smul_fn (M) (v : X → ℂ) (α) :
    b.pull M (v • α) = (fun x => v (b.ch M x)) • b.pull M α :=
  (flat t).pull_smul_fn ..

lemma pull_part (M n α) :
    b.pull M (B.part n α) = (flat t).part n (b.pull M α) :=
  (flat t).pull_part ..

lemma pull_bar (M α) :
    b.pull M (B.bar α) = (flat t).bar (b.pull M α) :=
  (flat t).pull_bar ..

lemma pull_odd (M α) :
    b.pull M (B.odd α) = (flat t).odd (b.pull M α) :=
  (flat t).pull_odd ..

lemma deg_iff {n} :
    B.Deg n α ↔ ∀ M x, 0 < x.1.im → Blade.Deg n (b.pull M α x) := by
  rw [Stage.deg_iff]
  constructor
  · intro h M x _
    change Blade.part _ _ = _
    rw [← (flat t).part_apply, ← pull_part, h]
  · intro h
    apply b.pull_ext
    intro M x hx
    rw [pull_part, Stage.part_apply]
    exact h M x hx

lemma good_pull (M) (hx : 0 < x.1.im) :
    (flat t).Good (b.pull M α) x ↔ B.Good α (b.ch M x) :=
  (b.local_ch M x hx).choose_spec.good_iff.symm

lemma good_iff :
    (∀ q, B.Good α q) ↔ ∀ M x, 0 < x.1.im → (flat t).Good (b.pull M α) x := by
  refine ⟨fun h M x hx => (b.good_pull M hx).mpr (h _), fun h q => ?_⟩
  obtain ⟨M,x,hx,rfl⟩ := b.onto q
  exact (b.good_pull M hx).mp (h M x hx)

lemma pull_d (M) (hx : 0 < x.1.im) (ha : B.Good α (b.ch M x)) :
    b.pull M (B.d α) x = (flat t).d (b.pull M α) x :=
  (ha.d_pull (b.smoothAt M hx)).symm

lemma compact_iff [NeZero D] :
    IsCompact (B.supp α) ↔
      ∀ M, ∀ᶠ z in comap Complex.im atTop, ∀ v, b.pull M α (z,v) = 0 := by
  have pos : ∀ᶠ z in comap Complex.im atTop, 0 < z.im :=
    tendsto_comap.eventually (eventually_gt_atTop 0)
  constructor
  · intro h M
    filter_upwards [pos, b.avoids h M] with z hz hnot v using
      (b.pull_eq_zero M hz).mpr (B.eq_zero_of_notMem_supp (hnot v))
  · intro h
    obtain ⟨K,hK,hs⟩ := b.compact_hull (S := {x | α x ≠ 0}) fun M => by
      filter_upwards [pos, h M] with z hz hh v hv using hv ((b.pull_eq_zero M hz).mp (hh v))
    have := B.t2
    exact hK.of_isClosed_subset (B.isClosed_supp _) (closure_minimal hs hK.isClosed)

lemma pull_switch (γ : Mob) (M α x) (hx : 0 < x.1.im) :
    (flat t).pull (flat t) (move γ) (b.pull (tag γ M) α) x = b.pull M α x := by
  rw [pull, (move_smoothAt γ hx).pull_pull (b.smoothAt _ (move_pos γ hx))]
  exact (flat t).pull_congr _ ((near_high hx).mono fun _ h => b.switch γ M _ h) α

lemma pull_periodic (M α n x) (hx : 0 < x.1.im) :
    b.pull M α (addL n x) = b.pull M α x := by
  have e := (addL_smoothAt n x).pull_pull
    (b.smoothAt (x := addL n x) M hx) α
  rw [Stage.pull_apply, D_addL] at e
  erw [Blade.pull_id] at e
  exact e.trans ((flat t).pull_congr _ ((near_high hx).mono fun _ h => b.periodic M n _ h) α)


lemma exists_form (f : Label D → (flat t).Form)
    (switch : ∀ γ M x, 0 < x.1.im →
      (flat t).pull (flat t) (move γ) (f (tag γ M)) x = f M x)
    (periodic : ∀ M n x, 0 < x.1.im → f M (addL n x) = f M x) :
    ∃ α, ∀ M x, 0 < x.1.im → b.pull M α x = f M x := by
  have well (q : X) :
      ∃ α, ∀ M x, 0 < x.1.im → b.ch M x = q → b.pull M α x = f M x := by
    obtain ⟨M,x,hx,rfl⟩ := b.onto q
    obtain ⟨g,hg⟩ := b.local_ch M x hx
    let α := B.pull (flat t) g (f M)
    refine ⟨α, fun N y hy e => ?_⟩
    obtain ⟨γ,n,rfl,rfl⟩ := b.trans' hy hx e
    rw [← b.pull_switch γ N α y hy, ← switch γ N y hy]
    apply Stage.pull_eq
    rw [← b.pull_periodic _ α n _ (move_pos γ hy), ← periodic _ n _ (move_pos γ hy)]
    exact hg.pull_left _
  choose α hα using well
  exact ⟨(fun q => α q q), fun M x hx => hα _ M x hx rfl⟩


section Fresh
variable [NeZero D]

/-- Trace-free under level change by determinant-one matrices. -/
def Fresh (α : B.Form) : Prop :=
  ∀ M x, 0 < x.1.im → ∑ g, b.pull (incl D g * M) α x = 0

lemma fresh_zero : b.Fresh 0 := fun _ _ _ => by simp

variable {b}

lemma Fresh.add (h : b.Fresh α) (k : b.Fresh β) : b.Fresh (α+β) := fun M x hx => by
  simp [Finset.sum_add_distrib, h M x hx, k M x hx]

lemma Fresh.sub (h : b.Fresh α) (k : b.Fresh β) : b.Fresh (α-β) := fun M x hx => by
  simp [Finset.sum_sub_distrib, h M x hx, k M x hx]

lemma Fresh.neg (h : b.Fresh α) : b.Fresh (-α) := fun M x hx => by simp [h M x hx]

lemma Fresh.smul (h : b.Fresh α) (c : ℂ) : b.Fresh (c • α) := fun M x hx => by
  simp [← Finset.smul_sum, h M x hx]

lemma Fresh.part (h : b.Fresh α) (n) : b.Fresh (B.part n α) := fun M x hx => by
  simp only [pull_part, Stage.part_apply, ← map_sum, h M x hx, map_zero]

lemma Fresh.bar (h : b.Fresh α) : b.Fresh (B.bar α) := fun M x hx => by
  simp only [pull_bar, Stage.bar_apply, ← map_sum, h M x hx, map_zero]

lemma Fresh.d (h : b.Fresh α) (ha : ∀ q, B.Good α q) : b.Fresh (B.d α) := fun M x hx => by
  have e : (flat t).Agree x (∑ g, b.pull (incl D g * M) α) 0 := by
    filter_upwards [near_high hx] with y hy
    rw [Finset.sum_apply, h M y hy]; rfl
  have w := (flat t).d_congr e
  rwa [map_sum, Finset.sum_apply, map_zero, Pi.zero_apply,
    ← Finset.sum_congr (g := fun g => (flat t).d (b.pull (incl D g * M) α) x)
      rfl (fun g _ => b.pull_d _ hx (ha _))] at w

end Fresh

/-- Transforms by the sign under all signed permutations of the fibers. -/
def Accent (α : B.Form) : Prop :=
  ∀ (g : Signed t) M x, 0 < x.1.im →
    (flat t).pull (flat t) g.page (b.pull M α) x =
      (Signed.sign g : ℤ) • b.pull M α x

lemma accent_zero : b.Accent 0 := fun _ _ _ _ => by simp


lemma pull_page (g : Signed t) (α x) :
    (flat t).pull (flat t) g.page α x =
      Blade.pull g.page.toLinearMap (α (g.page x)) := by
  have d : (flat t).D (flat t) g.page x = g.page.toLinearMap :=
    Stage.D_linear g.page.toLinearMap x
  rw [Stage.pull_apply, d]
  rfl

lemma accent_iff :
    b.Accent α ↔ ∀ (g : Signed t) M x, 0 < x.1.im →
      Blade.pull g.page.toLinearMap (b.pull M α (g.page x)) =
        (Signed.sign g : ℤ) • b.pull M α x := by
  simp only [Accent, pull_page]

section Accent

variable {b}

lemma Accent.add (h : b.Accent α) (k : b.Accent β) : b.Accent (α+β) := fun g M x hx => by
  rw [map_add, map_add, Pi.add_apply, h g M x hx, k g M x hx, ← smul_add]
  rfl

lemma Accent.sub (h : b.Accent α) (k : b.Accent β) : b.Accent (α-β) := fun g M x hx => by
  rw [map_sub, map_sub, Pi.sub_apply, h g M x hx, k g M x hx, ← smul_sub]
  rfl

lemma Accent.neg (h : b.Accent α) : b.Accent (-α) := fun g M x hx => by
  rw [map_neg, map_neg, Pi.neg_apply, h g M x hx, ← smul_neg]
  rfl

lemma Accent.smul (h : b.Accent α) (c : ℂ) : b.Accent (c • α) := fun g M x hx => by
  rw [map_smul, map_smul, Pi.smul_apply, h g M x hx, smul_comm]
  rfl

lemma Accent.part (h : b.Accent α) (n) : b.Accent (B.part n α) := fun g M x hx => by
  rw [pull_part, Stage.pull_part, Stage.part_apply, h g M x hx, map_zsmul]
  rfl

lemma Accent.bar (h : b.Accent α) : b.Accent (B.bar α) := fun g M x hx => by
  rw [pull_bar, Stage.pull_bar, Stage.bar_apply, h g M x hx, map_zsmul]
  rfl

lemma Accent.d (h : b.Accent α) (ha : ∀ q, B.Good α q) : b.Accent (B.d α) :=
  fun g M x hx => by
    have e : (flat t).Agree x ((flat t).pull (flat t) g.page (b.pull M α))
        ((Signed.sign g : ℤ) • b.pull M α) :=
      (near_high hx).mono fun _ hy => h g M _ hy
    have gp : (flat t).Good (b.pull M α) (g.page x) :=
      (b.good_pull (x := g.page x) _ hx).mpr (ha _)
    have hp : (flat t).Smooth (flat t) g.page :=
      Stage.smooth_linear g.page.toLinearMap
    rw [(flat t).pull_eq _ (b.pull_d (x := g.page x) _ hx (ha _)), ← gp.d_pull (hp x),
      (flat t).d_congr e, map_zsmul, Pi.smul_apply, b.pull_d M hx (ha _)]

end Accent

lemma pull_turn {g : Signed t} {f : X → X}
    (hf : B.Smooth B.toStage f)
    (he : ∀ M x, 0 < x.1.im → f (b.ch M x) = b.ch M (g.page x))
    (α M) (hx : 0 < x.1.im) :
    b.pull M (B.pull B.toStage f α) x = (flat t).pull (flat t) g.page (b.pull M α) x := by
  have hp : (flat t).Smooth (flat t) g.page :=
    Stage.smooth_linear g.page.toLinearMap
  unfold pull
  rw [(b.smoothAt M hx).pull_pull (hf _),
    (hp x).pull_pull (b.smoothAt (x := g.page x) M hx)]
  exact Stage.pull_congr _ _ ((near_high hx).mono fun _ h => he _ _ h) _

lemma accent_iff_turn (f : Signed t → X → X)
    (hf : ∀ g, B.Smooth B.toStage (f g))
    (he : ∀ g M x, 0 < x.1.im → f g (b.ch M x) = b.ch M (g.page x)) :
    b.Accent α ↔ ∀ g, B.pull B.toStage (f g) α = (Signed.sign g : ℤ) • α := by
  constructor
  · intro h g
    apply b.pull_ext
    intro M x hx
    rw [b.pull_turn (hf g) (he g) _ _ hx, map_zsmul]
    exact h g M x hx
  · intro h g M x hx
    rw [← b.pull_turn (hf g) (he g) _ _ hx, h, map_zsmul]
    rfl

lemma pull_relabel {f : X → X}
    (hf : B.Smooth B.toStage f)
    (he : ∀ x, 0 < x.1.im → f (b.ch M x) = b.ch N x)
    (α) (hx : 0 < x.1.im) :
    b.pull M (B.pull B.toStage f α) x = b.pull N α x := by
  unfold pull
  rw [(b.smoothAt M hx).pull_pull (hf _)]
  exact Stage.pull_congr _ _ ((near_high hx).mono fun _ h => he _ h) _

lemma fresh_iff_step [NeZero D] (f : Step D → X → X)
    (hf : ∀ g, B.Smooth B.toStage (f g))
    (he : ∀ g M x, 0 < x.1.im → f g (b.ch M x) = b.ch (incl D g * M) x) :
    b.Fresh α ↔ ∑ g, B.pull B.toStage (f g) α = 0 := by
  constructor
  · intro h
    apply b.pull_ext
    intro M x hx
    rw [map_sum, Finset.sum_apply, map_zero]
    exact Eq.trans (Finset.sum_congr rfl fun g _ => b.pull_relabel (hf g) (he g M) _ hx)
      (h M x hx)
  · intro h M x hx
    calc
      _ = ∑ g, b.pull M (B.pull B.toStage (f g) α) x :=
        Finset.sum_congr rfl fun g _ => (b.pull_relabel (hf g) (he g M) _ hx).symm
      _ = 0 := by rw [← Finset.sum_apply, ← map_sum, h, map_zero]; rfl

end Book

end BSD.P6.Esis

end
end OAI.NumberTheory.BirchSwinnertonDyer
