module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.Obs

/-!
# Cost of finitary predicates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout

open Filter Set
open scoped ENNReal Topology

variable {W : Field} {α β γ : Type}

structure Code (A : Obs W α) where
  β : Type
  [fin : Finite β]
  f : β → α
  test : Obs W β
  same : A = test.sub f

attribute [instance] Code.fin

def push (A : Obs W α) {β : Type} [Finite β] (f : β → α) : Obs W β :=
  Obs.mkFinite (fun i => (fun x => x ∘ f) '' A.test i) (by
    rintro i m _ ⟨x,h,rfl⟩
    exact ⟨m • x,A.stable i m h,rfl⟩)

theorem sub_push {A : Obs W α} {s : Set α} [Finite s] (h : On A.test s) :
    (push A (Subtype.val : s → α)).sub Subtype.val = A :=
  le_antisymm (by
    rintro i x ⟨y,hy,e⟩
    exact h (fun a ha => congrFun e ⟨a,ha⟩) hy) (fun _ _ hx => ⟨_,hx,rfl⟩)

instance (A : Obs W α) : Nonempty (Code A) := by
  obtain ⟨s,fin,h⟩ := A.small
  have := fin.fintype
  exact ⟨⟨s,_,_,(sub_push h).symm⟩⟩

def readout (A B : Obs W α) (c : Code B) (i : W.I) :=
  (W.S i).h ((push A c.f).test i) (c.test.test i)

private theorem local_le {S : Seed} [Finite α] {A B C : Set (α → S.D)}
    (a : Pre.stable S.M A) (b : Pre.stable S.M B) (c : Pre.stable S.M C)
    (le : A ∩ B ⊆ C) : S.h A C ≤ S.h A B := by
  have h : Pre.stable S.M (A ∩ B) := fun m _ t => ⟨a m t.1,b m t.2⟩
  calc
    _ ≤ S.h A (A ∩ B) := S.laws.mono a a c h Subset.rfl le
    _ ≤ _ := by simpa [S.laws.self a] using S.laws.inter a a b

variable {A B C : Obs W α} {i : W.I}

/-- Compare readouts along a refinement. -/
private theorem project_read [Finite β] (g : β → α) (c : Code B) (f : c.β → β)
    (e : g ∘ f = c.f) :
    readout A B c i = (W.S i).h ((push A g).test i) ((c.test.sub f).test i) := by
  have img : (fun x => x ∘ f) '' (push A g).test i = (push A c.f).test i := by
    rw [← e]; exact image_image ..
  unfold readout
  rw [← img,← (W.S i).laws.preimage ((push A g).stable i) (c.test.stable i)
    (fun _ _ => rfl)]
  rfl

private theorem compare_read (b : Code B) (c : Code C)
    (le : A.test i ∩ B.test i ⊆ C.test i) :
    readout A C c i ≤ readout A B b i := by
  rw [project_read (Sum.elim b.f c.f) c Sum.inr rfl,project_read (Sum.elim b.f c.f) b Sum.inl rfl]
  refine local_le ((push _ _).stable i) ((b.test.sub Sum.inl).stable i)
    ((c.test.sub Sum.inr).stable i) ?_
  rintro _ ⟨⟨x,h,rfl⟩,t⟩
  conv at le => rw [b.same,c.same]
  exact le ⟨h,t⟩

def read (A B : Obs W α) (i : W.I) := readout A B (Classical.ofNonempty) i

theorem read_code (b : Code B) : read A B i = readout A B b i :=
  le_antisymm (compare_read _ _ inter_subset_right) (compare_read _ _ inter_subset_right)

theorem read_sub [Finite β] (f : β → α) (Q : Obs W β) :
    read A (Q.sub f) i = (W.S i).h ((push A f).test i) (Q.test i) :=
  read_code ⟨β,f,Q,rfl⟩

theorem read_finite [Finite α] :
    read A B i = (W.S i).h (A.test i) (B.test i) := by
  refine (read_sub id B).trans ?_
  rw [show (push A id).test i = A.test i from image_id _]

theorem read_local (le : A.test i ∩ B.test i ⊆ C.test i) :
    read A C i ≤ read A B i := compare_read _ _ le

theorem read_zero (le : A.test i ⊆ B.test i) : read A B i = 0 := by
  obtain ⟨b⟩ : Nonempty (Code B) := inferInstance
  rw [read_code b]
  have le' : (push A b.f).test i ⊆ b.test.test i := by
    rintro _ ⟨x,h,rfl⟩
    rw [b.same] at le
    exact le h
  exact le_antisymm (((W.S i).laws.mono ((push A _).stable i) (b.test.stable i)
    (b.test.stable i) (b.test.stable i) le' Subset.rfl).trans_eq
      ((W.S i).laws.self (b.test.stable i))) zero_le

theorem read_mono (le : A.test i ⊆ C.test i) : read A B i ≤ read C B i :=
  (W.S i).laws.mono ((push A _).stable i) ((push C _).stable i) (Obs.stable _ i)
    (Obs.stable _ i) (image_mono le) Subset.rfl

theorem read_pre (f : α → β) (P : Obs W β)
    (eq : (fun x => x ∘ f) '' P.test i = A.test i) :
    read P (B.sub f) i = read A B i := by
  obtain ⟨b⟩ : Nonempty (Code B) := inferInstance
  conv => lhs; rw [b.same]
  rw [read_code b]
  refine (read_sub (f ∘ b.f) b.test).trans ?_
  unfold readout
  congr 1
  exact ((congrArg (Set.image (fun x => x ∘ b.f)) eq.symm).trans (image_image ..)).symm

theorem read_pull (f : α → β) :
    read (A.sub f) (B.sub f) i ≤ read A B i := by
  obtain ⟨b⟩ : Nonempty (Code B) := inferInstance
  conv => lhs; rw [b.same]
  rw [read_code b]
  refine (read_sub (f ∘ b.f) b.test).trans_le ?_
  refine (W.S i).laws.mono ((push _ _).stable i) ((push _ _).stable i) (b.test.stable i)
    (b.test.stable i) ?_ Subset.rfl
  rintro _ ⟨x,h,rfl⟩
  exact ⟨x ∘ f,h,rfl⟩

private theorem read_two [Finite β] (f : β → α) (P Q : Obs W β) :
    read A ((P ⊓ Q).sub f) i ≤ read A (P.sub f) i + read (A ⊓ P.sub f) (Q.sub f) i := by
  rw [read_sub,read_sub,read_sub]
  have e : (push (A ⊓ P.sub f) f).test i = (push A f).test i ∩ P.test i :=
    image_inter_preimage ..
  rw [e]
  exact (W.S i).laws.inter ((push A _).stable i) (P.stable i) (Q.stable i)

theorem read_pay :
    read A (B ⊓ C) i ≤ read A B i + read (A ⊓ B) C i := by
  obtain ⟨b⟩ : Nonempty (Code B) := inferInstance
  obtain ⟨c⟩ : Nonempty (Code C) := inferInstance
  rw [b.same,c.same]
  exact read_two (Sum.elim b.f c.f) (b.test.sub Sum.inl) (c.test.sub Sum.inr)

@[no_expose] def fee (A B : Obs W α) := (W.u.map fun i => W.s i * read A B i).lim

theorem fee_limit (A B : Obs W α) :
    Tendsto (fun i => W.s i * read A B i) W.u (𝓝 (fee A B)) :=
  (W.u.map _).le_nhds_lim

theorem fee_pay (A B C : Obs W α) :
    fee A (B ⊓ C) ≤ fee A B + fee (A ⊓ B) C :=
  le_of_tendsto_of_tendsto' (fee_limit ..) ((fee_limit ..).add (fee_limit ..)) (fun _ =>
    (mul_le_mul_right read_pay _).trans_eq (mul_add ..))

theorem fee_mono' (B : Obs W α) (le : ∀ᶠ i in W.u, A.test i ⊆ C.test i) :
    fee A B ≤ fee C B :=
  le_of_tendsto_of_tendsto (fee_limit ..) (fee_limit ..) <|
    le.mono fun _ h => mul_le_mul_right (read_mono h) _

theorem fee_local (le : A ⊓ B ≤ C) : fee A C ≤ fee A B :=
  le_of_tendsto_of_tendsto' (fee_limit ..) (fee_limit ..) (fun i =>
    mul_le_mul_right (read_local (le i)) _)

theorem fee_mono (B : Obs W α) (h : A ≤ C) : fee A B ≤ fee C B :=
  fee_mono' B (.of_forall h)

theorem fee_anti (A : Obs W α) (h : B ≤ C) : fee A C ≤ fee A B :=
  fee_local (inf_le_right.trans h)

theorem fee_triangle (A B C : Obs W α) : fee A C ≤ fee A B + fee B C :=
  ((fee_anti _ inf_le_right).trans (fee_pay A B C)).trans (add_le_add le_rfl (fee_mono _ inf_le_right))

theorem fee_zero' (le : ∀ᶠ i in W.u, A.test i ⊆ B.test i) : fee A B = 0 :=
  tendsto_nhds_unique (fee_limit ..) (tendsto_const_nhds.congr' <|
    le.mono fun _ h => by simp only [read_zero h,mul_zero])

theorem fee_zero (le : A ≤ B) : fee A B = 0 := fee_zero' (.of_forall le)

theorem fee_pre (P : Obs W β) (f : α → β)
    (eq : ∀ i, (fun x => x ∘ f) '' P.test i = A.test i) :
    fee P (B.sub f) = fee A B := by
  refine tendsto_nhds_unique (fee_limit ..) ((fee_limit ..).congr fun i => ?_)
  rw [read_pre _ _ (eq i)]

theorem fee_proj (A : Obs W β) (B : Obs W α) (f : α → β) (hf : Function.Injective f) :
    fee A (B.sub f) = fee (A.project f hf) B :=
  fee_pre A f (fun _ => rfl)

theorem fee_pull (A B : Obs W α) (f : α → β) :
    fee (A.sub f) (B.sub f) ≤ fee A B :=
  le_of_tendsto_of_tendsto' (fee_limit ..) (fee_limit ..) (fun _ =>
    mul_le_mul_right (read_pull f) _)

theorem fee_impossible (hx : A.Possible) (hy : ¬B.Possible) : fee A B = ⊤ := by
  refine tendsto_nhds_unique (fee_limit ..) (tendsto_const_nhds.congr' ?_)
  have : ∀ᶠ i in W.u, ¬ (B.test i).Nonempty := Ultrafilter.eventually_not.mpr hy
  filter_upwards [hx,this] with i ha hb
  have e : read A B i = ⊤ := by
    refine top_unique (le_trans ?_ (read_local (C := ⊥) (fun _ h => False.elim (hb ⟨_,h.2⟩))))
    change ⊤ ≤ read A ((⊥ : Obs W Empty).sub Empty.elim) i
    rw [read_sub]
    exact ((W.S i).laws.empty ((push A _).stable i) (ha.image _)).ge
  rw [e,ENNReal.mul_top (W.pos _)]

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout
