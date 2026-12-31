module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Basin

/-!
# The left exact part of vertical descent
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open DC Function Lens

variable {R M N L : Type} [Ring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L]
  {f : M →ₗ[R] N} {g : N →ₗ[R] L}

/-- Left exact at the two submodules. -/
structure Lining (f : M →ₗ[R] N) (g : N →ₗ[R] L)
    (A : Submodule R M) (B : Submodule R N) : Prop where
  inj : A ⊓ LinearMap.ker f = ⊥
  ex : A.map f = B ⊓ LinearMap.ker g

lemma coat_iff {A : Submodule R M} {B : Submodule R N} {C : Submodule R L} :
    Coat f g A B C ↔ Lining f g A B ∧ B.map g = C := by
  constructor
  · rintro ⟨hf,hg,h⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [eq_bot_iff]
      rintro x ⟨hx,he⟩
      exact congrArg Subtype.val ((map_eq_zero_iff _ h.inj (x := ⟨x,hx⟩)).mp (Subtype.ext he))
    · apply le_antisymm
      · rintro _ ⟨x,hx,rfl⟩
        exact ⟨hf x hx, congrArg Subtype.val (h.zero ⟨x,hx⟩)⟩
      · rintro y ⟨hy,he⟩
        obtain ⟨x,hx⟩ := (h.ex ⟨y,hy⟩).mp (Subtype.ext he)
        exact ⟨x,x.2,congrArg Subtype.val hx⟩
    · refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (fun y => hg y)) ?_
      intro z hz
      obtain ⟨y,he⟩ := h.surj ⟨z,hz⟩
      exact ⟨y,y.2,congrArg Subtype.val he⟩
  · rintro ⟨h,rfl⟩
    have hf x (hx : x ∈ A) : f x ∈ B ⊓ LinearMap.ker g := by
      rw [← h.ex]; exact ⟨x,hx,rfl⟩
    refine ⟨fun x hx => (hf x hx).1,fun y hy => ⟨y,hy,rfl⟩,?_,?_,?_⟩
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have : x.1 ∈ A ⊓ LinearMap.ker f := ⟨x.2,congrArg Subtype.val hx⟩
      rw [h.inj] at this
      exact Subtype.ext this
    · intro y
      constructor
      · intro hy
        have : y.1 ∈ A.map f := by
          rw [h.ex]; exact ⟨y.2,congrArg Subtype.val hy⟩
        obtain ⟨x,hx,he⟩ := this
        exact ⟨⟨x,hx⟩,Subtype.ext he⟩
      · rintro ⟨x,rfl⟩
        exact Subtype.ext (hf _ x.2).2
    · rintro ⟨_,y,hy,rfl⟩
      exact ⟨⟨y,hy⟩,rfl⟩

namespace Bar

variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
local notation "D" => Twist P S

variable {t : Bar P S B} {X : Twist P S → Submodule R M} {Y : Twist P S → Submodule R N} {Z : Twist P S → Submodule R L}

private lemma above (hx : t.Seed X) (d : D) : ∃ e, d ≤ e ∧ t.High e := by
  obtain ⟨_,⟨e,he⟩,h,-⟩ := hx.finite_sat d
  exact ⟨e,h e he⟩

lemma sat_lining (hx : t.Seed X)
    (h : ∀ d, t.High d → Lining f g (X d) (Y d)) (d : D) :
    Lining f g (t.sat X d) (t.sat Y d) := by
  obtain ⟨u,du,hu⟩ := above hx d
  constructor
  · exact bot_unique ((inf_le_inf (show t.sat X d ≤ X u from
      fun _ hx => mem_sat.mp hx u hu du) le_rfl).trans_eq (h u hu).inj)
  · apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      have all e (he : t.High e) (de : d ≤ e) : f x ∈ Y e ⊓ LinearMap.ker g := by
        rw [← (h e he).ex]
        exact ⟨x,mem_sat.mp hx e he de,rfl⟩
      exact ⟨mem_sat.mpr (fun e he de => (all e he de).1), (all u hu du).2⟩
    · rintro y ⟨hy,ky⟩
      have all e (he : t.High e) (de : d ≤ e) : y ∈ (X e).map f := by
        rw [(h e he).ex]; exact ⟨mem_sat.mp hy e he de,ky⟩
      obtain ⟨x,xu,ex⟩ := all u hu du
      refine ⟨x,mem_sat.mpr ?_,ex⟩
      intro v hv dv
      obtain ⟨z,zv,ez⟩ := all v hv dv
      obtain ⟨w,b,hw⟩ := above hx (u+(v-d))
      have uw := (le_add_of_nonneg_right (sub_nonneg.mpr dv)).trans b
      have vw : v ≤ w := by
        rw [← add_sub_assoc,add_comm,add_sub_assoc] at b
        exact (le_add_of_nonneg_right (sub_nonneg.mpr du)).trans b
      have zero : x-z ∈ X w ⊓ LinearMap.ker f := by
        refine ⟨(X w).sub_mem (hx.mono hu hw uw xu) (hx.mono hv hw vw zv), ?_⟩
        simp [ex,ez]
      rw [(h w hw).inj, Submodule.mem_bot, sub_eq_zero] at zero
      exact zero.symm ▸ zv

end Bar

namespace Score

variable {D : Type} [AddCommMonoid D] (s : Score D)
  {p : D → Submodule R M} {q : D → Submodule R N}

lemma lift_ker (f : M →ₗ[R] N) :
    (s.lift (fun _ => LinearMap.ker f)).space = LinearMap.ker (Lens.map f).f := by
  simpa using congrArg DC.Sub.space
    (s.lift_comap (p := fun _ => ⊥) f (fun _ _ _ _ => le_rfl))

lemma lift_lining (hp : s.Ramp p) (hq : s.Ramp q)
    (h : ∀ d, Lining f g (p d) (q d)) :
    Lining (Lens.map f).f (Lens.map g).f (s.lift p).space (s.lift q).space where
  inj := by
    rw [← s.lift_ker f, ← DC.Sub.inf_space, ← s.lift_inf hp (fun _ _ _ _ => le_rfl)]
    simp [fun d => (h d).inj]
  ex := by
    rw [← DC.Sub.map_space, ← s.lift_map, ← s.lift_ker g, ← DC.Sub.inf_space,
      ← s.lift_inf hq (fun _ _ _ _ => le_rfl)]
    simp_rw [fun d => (h d).ex]

end Score

lemma vertical_of_coat {D : Type} [PartialOrder D] {F G H : Fabric R D}
    {f : F.A ⟶d G.A} {g : G.A ⟶d H.A}
    (h : ∀ d, Coat f.f g.f (F.w d).space (G.w d).space (H.w d).space) :
    F.Vertical G H f g := by
  simp only [Coat] at h
  choose hf hg k using h
  exact ⟨fun d x => hf d x,fun d x => hg d x,k⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
