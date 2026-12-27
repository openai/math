module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Signature
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Station


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat

noncomputable section

namespace BSD.P4.Motion.Scene

variable {M C : Type*} [Category* M] [Category* C] [Preadditive M] [Preadditive C]
  [HasBinaryBiproducts M]

variable {F : M ⥤ C} (sc : Scene F)

def exactData : Env.ExactData M where
  confl S := Confl F S.f S.g
  mono_f _ h := by have := sc.faithful; exact h.infl.mono
  epi_g _ h := by have := sc.faithful; exact h.defl.epi
  prop_f _ h _ := sc.lift_ker h
  prop_g _ h _ := sc.desc_coker h
  infl _ _ := Infl F
  id_mem _ := infl F _
  comp_mem _ _ _ _ _ := Infl.comp
  confl_of_infl _ _ _ hi := by
    obtain ⟨Q, q, h⟩ := sc.coker hi
    exact .inr ⟨Q, q, h.zero, h⟩
  push _ h _ := sc.push h.infl

variable [HasFiniteBiproducts M]

abbrev envelope := Env.Envelope sc.exactData
abbrev inc : M ⥤ sc.envelope := Env.inc _
abbrev represented := sc.inc.essImage

lemma exact : sc.exactData.mapsSES sc.inc := Env.inc_mapsSES _

lemma infl_inc {X Y} {i : X ⟶ Y} (hi : Infl F i) : Mono (sc.inc.map i) :=
  sc.exact.mono hi

lemma defl_inc {X Y} {p : X ⟶ Y} (hp : Defl F p) : Epi (sc.inc.map p) := by
  obtain ⟨K, k, h⟩ := sc.ker hp
  exact (@Env.inc_mapsSES _ _ _ _ _ (.mk k p h.zero) h).epi_g

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

open scoped ZeroObject

lemma sumClosed : SumClosed sc.represented where
  zero := ⟨0, ⟨sc.inc.mapZeroObject⟩⟩
  iso e := fun ⟨X, ⟨i⟩⟩ => ⟨X, ⟨i ≪≫ e⟩⟩
  biprod := by
    rintro _ _ ⟨X, ⟨i⟩⟩ ⟨Y, ⟨j⟩⟩
    exact ⟨X ⊞ Y, ⟨sc.inc.mapBiprod _ _ ≪≫ biprod.mapIso i j⟩⟩

variable {A : Type*} [Category* A] [Abelian A]

section
variable [F.Additive] (G : C ⥤ A) [G.Additive]

omit [HasFiniteBiproducts M] in
lemma mapsSES : sc.exactData.mapsSES (F ⋙ G) := by
  intro S h
  change Confl F _ _ at h
  obtain ⟨s⟩ := h.splits
  exact (s.map G).shortExact

/-- Lift a ground additive realization through the envelope. -/
abbrev eval := Env.lift _ _ (sc.mapsSES G)

def evalIso : sc.inc ⋙ sc.eval G ≅ F ⋙ G :=
  Env.liftIso _ _ _
end

variable [F.Additive]

section
variable {X Y : M} (f : X ⟶ Y)

def evalApp (G : C ⥤ A) [G.Additive] (X : M) :
    (sc.eval G).obj (sc.inc.obj X) ≅ G.obj (F.obj X) :=
  (sc.evalIso G).app X

lemma eval_iso (G : C ⥤ A) [G.Additive] :
    G.map (F.map f) = (sc.evalApp G X).inv ≫ (sc.eval G).map (sc.inc.map f) ≫
      (sc.evalApp G Y).hom := by
  change (F ⋙ G).map f = (sc.evalIso G).inv.app X ≫
    (sc.inc ⋙ sc.eval G).map f ≫ (sc.evalIso G).hom.app Y
  rw [(sc.evalIso G).hom.naturality, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

lemma defl_of_inc [Epi (sc.inc.map f)] : Defl F f := by
  refine Barr.of_epic _ (fun G _ => ?_)
  rw [sc.eval_iso f G]
  infer_instance

lemma infl_of_inc [Mono (sc.inc.map f)] : Infl F f := by
  refine Barr.of_monic _ (fun G _ => ?_)
  rw [sc.eval_iso f G]
  infer_instance

end

lemma kernel_epi {X Y} (f : X ⟶ Y) (hX : sc.represented X) (hY : sc.represented Y) [Epi f] :
    sc.represented (kernel f) := by
  obtain ⟨_, ⟨i⟩⟩ := hX
  obtain ⟨_, ⟨j⟩⟩ := hY
  obtain ⟨g, hg⟩ := sc.inc.map_surjective (i.hom ≫ f ≫ j.inv)
  have : Epi (sc.inc.map g) := by rw [hg]; infer_instance
  obtain ⟨K, k, h⟩ := sc.ker (sc.defl_of_inc g)
  have e : ((ShortComplex.mk k g h.zero).map sc.inc).ShortExact := sc.exact h
  exact ⟨K, ⟨e.fIsKernel.conePointUniqueUpToIso (kernelIsKernel (sc.inc.map g)) ≪≫
    kernel.mapIso _ _ i j (by simp [hg])⟩⟩

lemma exact_inc {S : ShortComplex M} (h : ContractsMiddle (S.map F)) :
    (S.map sc.inc).Exact ∧ sc.represented (kernel (S.map sc.inc).f) := by
  obtain ⟨I, J, p, i, q, j, hp, hj, hpi, hqj, e⟩ := sc.factor_contraction h
  have := sc.infl_inc hj
  have := sc.defl_inc hp
  have he : ((ShortComplex.mk i q e.zero).map sc.inc).ShortExact := sc.exact e
  have lift : sc.represented (kernel (sc.inc.map S.f)) := by
    rw [← hpi, Functor.map_comp]
    have : Mono (sc.inc.map i) := he.mono_f
    exact sc.sumClosed.iso (kernelCompMono (sc.inc.map p) (sc.inc.map i)).symm
      (sc.kernel_epi _ ⟨_, ⟨Iso.refl _⟩⟩ ⟨_, ⟨Iso.refl _⟩⟩)
  refine ⟨?_, lift⟩
  rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero]
  change kernel.ι (sc.inc.map S.g) ≫ cokernel.π (sc.inc.map S.f) = 0
  refine he.exact.comp_eq_zero ?_ ?_
  · change _ ≫ sc.inc.map q = 0
    rw [← cancel_mono (sc.inc.map j), Category.assoc, ← sc.inc.map_comp, hqj,
      kernel.condition, zero_comp]
  · change sc.inc.map i ≫ _ = 0
    rw [← cancel_epi (sc.inc.map p), ← Category.assoc, ← sc.inc.map_comp, hpi,
      cokernel.condition, comp_zero]

lemma cokernel_mono {X Y} (f : X ⟶ Y) (hX : sc.represented X) (hY : sc.represented Y) [Mono f] :
    sc.represented (cokernel f) := by
  obtain ⟨_, ⟨i⟩⟩ := hX
  obtain ⟨_, ⟨j⟩⟩ := hY
  obtain ⟨g, hg⟩ := sc.inc.map_surjective (i.hom ≫ f ≫ j.inv)
  have : Mono (sc.inc.map g) := by rw [hg]; infer_instance
  obtain ⟨Q, q, h⟩ := sc.coker (sc.infl_of_inc g)
  have e : ((ShortComplex.mk g q h.zero).map sc.inc).ShortExact := sc.exact h
  exact ⟨Q, ⟨e.gIsCokernel.coconePointUniqueUpToIso (cokernelIsCokernel (sc.inc.map g)) ≪≫
    cokernel.mapIso _ _ i j (by simp [hg])⟩⟩

omit [F.Additive] in
lemma lift_short (S : ShortComplex sc.envelope) (h₁ : sc.represented S.X₁)
    (h₂ : sc.represented S.X₂) (h₃ : sc.represented S.X₃) :
    ∃ T : ShortComplex M, Nonempty (T.map sc.inc ≅ S) := by
  obtain ⟨_, ⟨i⟩⟩ := h₁
  obtain ⟨_, ⟨j⟩⟩ := h₂
  obtain ⟨_, ⟨k⟩⟩ := h₃
  obtain ⟨f, hf⟩ := sc.inc.map_surjective (i.hom ≫ S.f ≫ j.inv)
  obtain ⟨g, hg⟩ := sc.inc.map_surjective (j.hom ≫ S.g ≫ k.inv)
  have w : f ≫ g = 0 := sc.inc.map_injective (by simp [hf, hg])
  refine ⟨.mk f g w, ⟨ShortComplex.isoMk i j k ?_ ?_⟩⟩
  · change i.hom ≫ S.f = sc.inc.map f ≫ j.hom
    simp [hf]
  · change j.hom ≫ S.g = sc.inc.map g ≫ k.hom
    simp [hg]

/-- Testing in the envelope via a conservative family of realizations
of the ground category. -/
theorem tests {ι : Type*} (G : ι → C ⥤ A) [∀ i, (G i).Additive]
    (hz : ∀ {X Y} (f : X ⟶ Y), (∀ i, (G i).map f = 0) → f = 0)
    (hc : ∀ S : ShortComplex C, (∀ i, (S.map (G i)).Exact) → ContractsMiddle S) :
    Tests sc.represented (fun i => sc.eval (G i)) where
  toSumClosed := sc.sumClosed
  kernel_epi := sc.kernel_epi
  cokernel_mono := sc.cokernel_mono
  map_zero_reflect := by
    rintro X Y f ⟨_, ⟨i⟩⟩ ⟨_, ⟨j⟩⟩ h
    obtain ⟨g, hg⟩ := sc.inc.map_surjective (i.hom ≫ f ≫ j.inv)
    have := sc.faithful
    have h' : g = 0 := by
      apply F.map_injective
      rw [F.map_zero]
      refine hz _ (fun t => ?_)
      rw [sc.eval_iso, hg, Functor.map_comp, Functor.map_comp, h t]
      simp
    rw [← cancel_mono j.inv, ← cancel_epi i.hom, ← hg, h', Functor.map_zero, zero_comp, comp_zero]
  lift_reflect S h₁ h₂ h₃ h := by
    obtain ⟨T, ⟨e⟩⟩ := sc.lift_short S h₁ h₂ h₃
    obtain ⟨a, b⟩ := sc.exact_inc (S := T) (hc _ fun i =>
      ShortComplex.exact_of_iso (T.mapNatIso (sc.evalIso (G i)))
        (ShortComplex.exact_of_iso ((sc.eval (G i)).mapShortComplex.mapIso e.symm) (h i)))
    exact ⟨ShortComplex.exact_of_iso e a,
      sc.sumClosed.iso (kernel.mapIso _ _ (ShortComplex.π₁.mapIso e) (ShortComplex.π₂.mapIso e)
        e.hom.comm₁₂.symm) b⟩

end BSD.P4.Motion.Scene

namespace BSD.P4.Motion.Entries
variable {I : Type*}
variable {M P : Type*} [Category* M] [Preadditive M] [HasBinaryBiproducts M]
  [HasFiniteBiproducts M] [Category* P] [Preadditive P] [HasFiniteBiproducts P]

abbrev cellTest {F : M ⥤ (I → P)} [F.Additive] (sc : Scene F) (i : I) :
    sc.envelope ⥤ Env.FreeAb P :=
  sc.eval (Pi.eval _ i ⋙ Env.free P)

lemma free_contracts (S : ShortComplex P) (h : (S.map (Env.free P)).Exact) :
    ContractsMiddle S :=
  Barr.contracts S (fun H _ => ShortComplex.exact_of_iso (S.mapNatIso (Env.freeLiftIso H))
    (h.map (Env.freeLift H)))

/-- Cell evaluation tests. -/
theorem tests {F : M ⥤ (I → P)} [F.Additive] (sc : Scene F) :
    Tests sc.represented (cellTest sc) :=
  sc.tests (fun i => Pi.eval _ i ⋙ Env.free P)
    (fun _ h => funext fun i => (Env.free P).map_injective
      ((h i).trans ((Env.free P).map_zero _ _).symm))
    (fun S h => contracts S (fun i => free_contracts _ (h i)))

end BSD.P4.Motion.Entries

end
end OAI.NumberTheory.BirchSwinnertonDyer
