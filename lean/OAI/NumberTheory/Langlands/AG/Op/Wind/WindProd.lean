module

public import OAI.NumberTheory.Langlands.AG.Op.Wind
public import OAI.NumberTheory.Langlands.External

/-!
# Product covers
-/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Op.Wind
open Space

variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)]

lemma iso {X Y : Space k} (f : X ⟶ Y) [IsIso f] : Wind f 0 :=
  Strong.wind (by simpa using BEquiv.strong_iso f)

lemma prod_map {X Y X' Y' : Space k}
    {f : X ⟶ Y} {g : X' ⟶ Y'} {d e : ℤ} (h : Wind f d) (h' : Wind g e) :
    Wind (prod.map f g) (d + e) :=
  (h.base (prod.map_fst_pb f X')).comp (h'.base (prod.map_snd_pb Y g))

variable {I : Type} [fi : Fintype I] {X Y : I → Space k}
  {f : ∀ i, X i ⟶ Y i} {d : I → ℤ}

lemma pi_map (h : ∀ i, Wind (f i) (d i)) :
    Wind (pi.map f) (∑ i, d i) := by
  classical
  induction I, fi using wide.inductionF with
  | empty =>
    have := pi.map_iso f isEmptyElim
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact iso _
  | step I ih =>
    let i : I := Classical.choice inferInstance
    rw [Fintype.sum_eq_add_sum_subtype_ne d i]
    exact ((h i).prod_map (ih i fun j => h j)).base (pi.separate_pb i f)

variable {J : Type} {k₀ : J → I} {A B : J → Space k}
  {g : ∀ j, A j ⟶ B j}
  {P : Space k} {u : P ⟶ pi A} {p : P ⟶ pi X}

/-- Apply replacements in some coordinates. -/
lemma replace (inj : Function.Injective k₀) (b : ∀ j, X (k₀ j) ⟶ B j)
    (s : IsPullback u p (pi.map g) (pi.lift fun j => pi.π X (k₀ j) ≫ b j))
    (hx : ∀ i, Wind (f i) (d i))
    (hg : ∀ j, Wind (pb.snd (g j) (b j) ≫ f (k₀ j)) (d (k₀ j))) :
    Wind (p ≫ pi.map f) (∑ i, d i) := by
  have localClaim (i : I) : ∃ (W : Space k) (v : P ⟶ W) (q : W ⟶ X i),
      Wind (q ≫ f i) (d i) ∧ v ≫ q = p ≫ pi.π X i ∧
      ∀ j (e : i = k₀ j), ∃ a : W ⟶ A j, v ≫ a = u ≫ pi.π A j ∧
        a ≫ g j = q ≫ eqToHom (congrArg X e) ≫ b j := by
    by_cases w : ∃ j, i = k₀ j
    · obtain ⟨j,rfl⟩ := w
      refine ⟨_, pb.lift (u ≫ pi.π A j) (p ≫ pi.π X (k₀ j))
        (congrArg (· ≫ pi.π B j) s.w), _, hg j, rfl, ?_⟩
      intro j' e
      obtain rfl := inj e
      exact ⟨pb.fst ..,rfl,pb.condition ..⟩
    · exact ⟨X i,p ≫ pi.π X i,𝟙 _,hx i,rfl,fun j e => (w ⟨j,e⟩).elim⟩
  choose W v q hv hp vo using localClaim
  choose a ha ha' using fun j => vo (k₀ j) j rfl
  obtain ⟨t,t₁,t₂⟩ := s.exists_lift
    (pi.lift fun j => pi.π W (k₀ j) ≫ a j) (pi.map q)
    (pi.hom_ext fun j => congrArg (pi.π W (k₀ j) ≫ ·) (ha' j))
  have vt : pi.lift v ≫ t = 𝟙 P :=
    s.hom_ext (by rw [Category.assoc,t₁]; exact pi.hom_ext ha)
      (by rw [Category.assoc,t₂]; exact pi.hom_ext hp)
  refine of_surjective (g := t) ?_ (fun x => ⟨ptMap (pi.lift v) x, ?_⟩)
  · rw [← Category.assoc, t₂]
    exact pi_map hv
  · simp [← ptMap_comp,vt]

end OAI.NumberTheory.Langlands.AG.Op.Wind
