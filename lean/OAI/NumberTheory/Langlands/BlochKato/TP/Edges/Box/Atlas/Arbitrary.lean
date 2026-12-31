module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box.Regular
public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.API

/-!
# Arbitrary and generous budgets
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box.Atlas
open ED ED.Torsion

open Code Wall

variable {E : Point} {R Γ : Type} [CommRing R] [Algebra K0 R] [Module E.R R]
  [AddCommGroup Γ] [Module ℝ Γ] [Lattice Γ] [IsOrderedAddMonoid Γ]
  [PosSMulMono ℝ Γ] [Division] [TorsionData] [TorsionLaws] [Division.Laws]
variable {b : Box E R Γ}
variable [Phases] [InfiniteLaws]

variable (a : b.Atlas) (h : b.Valid) (sep : b.Separates rect)
include a h sep

theorem clean (C) : b.wall.Clean (b.W C) := by
  obtain ⟨A,_,e,⟨ha,_⟩,_⟩ := h.buffer rect C 0
  have r := a.regular h rectTrack sep ha
  intro l t ht
  exact Clean.subset ((a.proper rectTrack ha).clean h r)
    (h.mono (show C ≤ A from e ▸ inf_le_left)) ht

theorem meet (A B) (l) :
    b.cut (A ⊓ B) l = b.cut A l ∩ b.cut B l := by
  unfold cut
  rw [h.meet]
  refine Set.Subset.antisymm (Set.subset_inter (b.wall.cut_mono (fun _ x => x.1) _)
    (b.wall.cut_mono (fun _ x => x.2) _)) ?_
  rintro u ⟨⟨ma,ua⟩,⟨mb,ub⟩⟩
  refine ⟨⟨ma,mb⟩,fun t ht => ?_⟩
  obtain ⟨x,mx,rx⟩ := ua _ ht
  obtain ⟨y,my,ry⟩ := ub _ ht
  have e := a.clean h sep (A ⊔ B) ht (h.mono le_sup_left mx) (h.mono le_sup_right my) rx ry
  exact ⟨x,⟨mx,e.symm ▸ my⟩,rx⟩

theorem zero (C) : b.cut C 0 = b.W C := by
  obtain ⟨A,B,rfl,⟨ha,_⟩,⟨hb,_⟩⟩ := h.buffer rect C 0
  rw [a.meet h sep,h.meet]
  unfold cut
  rw [(a.proper rectTrack ha).zero_cut h,(a.proper rectTrack hb).zero_cut h]
  rfl

theorem sup (C) (l m) : b.cut C (l ⊔ m) = b.cut C l ∩ b.cut C m := by
  obtain ⟨A,B,rfl,⟨ha,ga⟩,⟨hb,gb⟩⟩ := h.buffer rect C (-charge (l ⊔ m))
  rw [a.meet h sep,a.meet h sep,a.meet h sep]
  unfold cut
  rw [(a.proper rectTrack ha).sup_cut h (a.regular h rectTrack sep ha) ga,
    (a.proper rectTrack hb).sup_cut h (a.regular h rectTrack sep hb) gb]
  exact inf_inf_inf_comm ..

theorem column [PhaseLaws] [UnaryLaws] (C)
    {ι : Type} [Fintype ι] (f : Module.Basis ι K0 (code 4 0))
    (η : P) (v : ι → R) (hv : ∀ i, v i ∈ b.W C)
    (line : ∀ i j,
      b.wall.Rel 4 (shift4 (-η) (f i)) (shift4 (-η) (f j)) (v i) (v j))
    (c : ι → K0) (hc : ∑ i, c i * (f i : P → K0) 0 = 0) :
    ∑ i, c i • v i ∈ b.cut C (Finsupp.single (red η) 1) := by
  obtain ⟨A,B,rfl,⟨ha,ga⟩,⟨hb,gb⟩⟩ := h.buffer rect C (-sumWidth 4)
  rw [a.meet h sep]
  exact ⟨(a.proper rectTrack ha).column_cut h ga f η v
    (fun i => h.mono inf_le_left (hv i)) line c hc,
    (a.proper rectTrack hb).column_cut h gb f η v
    (fun i => h.mono inf_le_right (hv i)) line c hc⟩

theorem spill {C l} (g : b.Wide rect C) (neg : b.good rect C (-charge l)) :
    ∃ j : (a.plot rect C).X (-charge l) →ₗ[E.R] b.W C,
      Function.Injective j ∧
      b.cut C l = Set.range (fun x => (j x : R)) ∧
      ∀ x, (a.plot rect C).stamp 0 C (j x) = (a.plot rect C).place l x := by
  have p := a.proper rectTrack g
  let i := LinearEquiv.ofBijective _ ⟨p.inject p.here,p.onto p.here⟩
  refine ⟨i.symm.toLinearMap ∘ₗ _, i.symm.injective.comp
    (p.place_injective (a.regular h rectTrack sep g) neg), ?_, fun x => i.apply_symm_apply _⟩
  refine Set.Subset.antisymm ?_ ?_
  · intro u k
    obtain ⟨x,hx⟩ := (p.cut_iff h neg ⟨u,k.1⟩).mp k
    exact ⟨x,congrArg Subtype.val (i.symm_apply_eq.mpr hx)⟩
  · rintro _ ⟨x,rfl⟩
    exact (p.cut_iff h neg _).mpr ⟨x,(i.apply_symm_apply _).symm⟩

theorem spill_pair {C l S} (t : b.Track S) (sp : b.Separates S)
    (g : b.Wide S C) (neg : b.good S C (-charge l)) :
    ∃ (j : (a.plot rect C).X (-charge l) →ₗ[E.R] R)
      (π : (a.plot rect C).X (-charge l) →ₗ[E.R] (a.plot S C).X (-charge l)),
      Function.Injective j ∧ Function.Surjective π ∧
      b.cut C l = Set.range j ∧ ∀ x, π x = 0 ↔ j x ∈ S.Z C := by
  obtain ⟨j,hj,r,d⟩ := a.spill h sep (t.wider g) (t.better neg)
  obtain ⟨i,hi,s⟩ := a.project t g
  refine ⟨(b.W C).subtype ∘ₗ j,i _,Subtype.val_injective.comp hj,s _ neg,r,fun x => ?_⟩
  have p := a.proper t g
  rw [show ((b.W C).subtype ∘ₗ j) x = j x from rfl,
    ←p.ker p.here,←hi.stamp p.here p.here.shift (j x) _ rfl,d, Canvas.place]
  have e : Tests (strip l) (-charge l) 0 :=
    along_tests (theta_mem _) (by simp [charge])
  rw [hi.act neg p.zero e]
  exact (map_eq_zero_iff _ (p.place_injective (a.regular h t sp g) neg)).symm
