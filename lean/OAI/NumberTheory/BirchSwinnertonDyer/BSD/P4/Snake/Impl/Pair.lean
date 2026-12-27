module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Impl.Shape

/-!
# Pair existence via CRT; negatives are twisted positives in reverse
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Impl
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject
open Category Preadditive

variable {ι T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {S : Scene ι T}

open QSlot

lemma cart_ses {A B D H : C} {i : A ⟶ B} {p : B ⟶ D} (s : IsSES i p) (g : H ⟶ D) :
    ∃ f, IsSES f (pullback.fst g p) ∧ f ≫ pullback.snd _ _ = i := by
  obtain ⟨f,f₁,f₂⟩ := (IsPullback.of_hasPullback g p).exists_lift 0 i (by rw [s.zero, zero_comp])
  have := s.epi
  have := s.mono
  refine ⟨f, ⟨.of_isKernel f₁ ?_, mono_of_mono_fac f₂, inferInstance⟩, f₂⟩
  exact KernelFork.IsLimit.ofι _ _
    (fun a z => s.lift (a ≫ pullback.snd ..) (by rw [assoc, ← pullback.condition,
      ← assoc, z, zero_comp]))
    (fun a z => pullback.hom_ext (by rw [assoc, f₁, comp_zero, z]) (by rw [assoc, f₂, s.lift_f]))
    (fun _ _ m hm => by rw [← cancel_mono i, s.lift_f, ← hm, assoc, f₂])

lemma ses_neg {A B D : C} {f : A ⟶ B} {g : B ⟶ D} (s : IsSES f g) :
    IsSES (-f) g := by
  let e : A ≅ A := ⟨-𝟙 _, -𝟙 _, by simp, by simp⟩
  simpa [e] using ses_pre s e

lemma reverse_shape {E H X : T ⥤ C} {d : Cut T} {s : E ⟶ X} {t : E ⟶ H}
    (P : PShape d s t) :
    ∃ (a : H ⟶ tw E d) (b : X ⟶ tw E d),
      Nonempty (NShape d a b) ∧ s ≫ b = outMul E d + t ≫ a := by
  let a := -((turn H (add_neg_cancel _)).inv ≫ twMap P.gr (d : T))
  have h : IsSES a (twMap s d) :=
    ses_neg (ses_pre (ses_tw P.ses _) (turn _ (add_neg_cancel _)).symm)
  have z : P.gr ≫ (outMul E d + t ≫ a) = 0 := by
    rw [comp_add, P.comm_assoc, comp_neg, in_turn_assoc, out_nat, add_neg_cancel]
  refine ⟨a, _, ⟨_, h, ?_⟩, P.ses.g_desc _ z⟩
  have := P.ses.epi
  rw [← cancel_epi s, P.ses.g_desc_assoc, add_comp, out_nat, assoc, h.zero, comp_zero, add_zero]

variable [LinearOrder ι] {K : Finset ι} {j : ι} {E X H : Bundle S C}

lemma p_pack (q : PReq K j H X) {s : E.obj ⟶ H.obj} {t : E.obj ⟶ X.obj}
    (P : PShape (S.div K j) s t)
    (h : ∀ i (hi : i ∈ K), map [S.cut (i,j)] s ≫ (q.arm hi).ar _ .refl =
      map [S.cut (i,j)] t) : Nonempty (PPair q) := by
  refine ⟨E, On.ofHom s, On.ofHom t, ?_, ?_⟩
  · intro i hi F e
    rw [← cancel_epi (E.res e), On.res_assoc _ .nil, On.res _ .nil,
      On.res _ .refl, On.ar_eq, On.ar_eq, On.ofHom_hom, On.ofHom_hom, ← assoc]
    erw [h i hi]
    rfl
  · rw [On.ofHom_hom, On.ofHom_hom]
    exact P

lemma n_pack (q : NReq K j H X) {s : H.obj ⟶ E.obj} {t : X.obj ⟶ E.obj}
    (P : NShape (S.div K j) s t)
    (h : ∀ i (hi : i ∈ K), (q.arm hi).ar _ .refl ≫ map [S.cut (i,j)] s =
      map [S.cut (i,j)] t) : Nonempty (NPair q) := by
  refine ⟨E, On.ofHom s, On.ofHom t, ?_, ?_⟩
  · intro i hi F e
    rw [← cancel_epi (X.res e), On.res_assoc _ .refl, On.res _ .nil,
      On.res _ .nil, On.ar_eq, On.ar_eq, On.ofHom_hom, On.ofHom_hom, ← assoc]
    erw [h]
    rfl
  · simpa

lemma arm_le (S : Scene ι T) (j : ι) {i : ι} (hi : i ∈ K) :
    S.cut (i,j) ≤ S.div K j :=
  le_sum (List.mem_map_of_mem (mem_arms.mpr ⟨hi,rfl⟩))

lemma global_arm (q : PReq K j H X) :
    ∃ g : H.obj ⟶ QSlot X.obj [S.div K j], ∀ i (hi : i ∈ K),
      g ≫ shrink X.obj (arm_le S j hi) = H.π _ ≫ (q.arm hi).ar _ .refl := by
  obtain ⟨g,t⟩ := glue (X.regular (forest_arms K j))
    (fun e he => H.π _ ≫ (q.arm (mem_arms.mp he).1).ar [e] (.mem <| by
      rw [← (mem_arms.mp he).2]; exact .head ..)) (by
      rintro ⟨i,l⟩ h ⟨k,m⟩ h'
      obtain ⟨hi,a⟩ : i ∈ K ∧ l = j := mem_arms.mp h
      obtain ⟨hk,b⟩ : k ∈ K ∧ m = j := mem_arms.mp h'
      subst l; subst m
      change (H.π _ ≫ (q.arm hi).ar _ .refl) ≫ X.res .tail =
        (H.π _ ≫ (q.arm hk).ar _ .refl) ≫ X.res .head
      rw [assoc, assoc, ← On.res, ← On.res, Bundle.π_res_assoc, Bundle.π_res_assoc]
      rcases lt_trichotomy i k with a | rfl | a
      · rw [q.agree hi hk a _ _ .head]
      · rfl
      · rw [q.agree hk hi a _ _ .tail])
  exact ⟨g, fun _ hi => t _ (mem_arms.mpr ⟨hi,rfl⟩)⟩

lemma pos_exists (q : PReq K j H X) : Nonempty (PPair q) := by
  obtain ⟨g,h⟩ := global_arm q
  have reg : Reg X.obj (S.div K j) := regular_sum (X.regular (forest_arms K j))
  obtain ⟨_, ses, e⟩ := cart_ses (ses_in reg) g
  refine p_pack (E := ⟨_, .ext ses (.twist X.good _) H.good⟩) q ⟨_, ses, e⟩ ?_
  intro i hi
  erw [← cancel_epi (π _ [S.cut (i,j)]), π_map_assoc, π_map, ← h i hi,
    pullback.condition_assoc]
  unfold shrink
  erw [π_res]

lemma neg_exists (q : NReq K j H X) : Nonempty (NPair q) := by
  obtain ⟨P⟩ := pos_exists (⟨q.arm, q.agree⟩ : PReq K j X H)
  obtain ⟨a,b,⟨N⟩,h⟩ := reverse_shape P.shape
  refine n_pack (E := P.bundle.twist _) q N ?_
  intro i hi
  have leg : map [S.cut (i,j)] P.short.hom ≫ (q.arm hi).ar _ .refl =
      map [S.cut (i,j)] P.top.hom := by
    have w := P.leg hi _ .refl
    rw [P.short.ar_eq, P.top.ar_eq] at w
    exact w
  have := P.shape.ses.epi
  have : Epi (map [S.cut (i,j)] P.short.hom) := epi_of_epi_fac (π_map _ _)
  erw [← cancel_epi (map [S.cut (i,j)] P.short.hom), ← assoc, leg,
    ← QSlot.map_comp, ← QSlot.map_comp, h, map_add', map_out _ (arm_le S j hi), zero_add]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Impl
