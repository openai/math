module

public import OAI.NumberTheory.Langlands.AG.Higher.Pages
public import OAI.NumberTheory.Langlands.AG.Higher.Run.Banner
public import OAI.NumberTheory.Langlands.AG.Higher.Splash

/-!
# Dimension conditions for singular chains

Weft for k-point subsets over a simplex = facewise expected dimension.
A support on X×Y gives a listello on Y of singular simplices pulling
it to weft. Light means a listello is stable under facets and under
generic fillings in a chart. Combine light conditions to establish
solid in an affine chart, thus to prove the royal property of a family.
`roof`: such families based on the coordinate faces.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher

open Langlands
open _root_.CategoryTheory Space

open _root_.Topology Filter simplex
open scoped RatTopology

variable {k : Type} [Field k] {X Y E F : Space k} {n m : ℕ}

def Weft (i : ℤ) (s : Set (pad X n).BasePts) : Prop :=
  ∀ ⦃m⦄ (e : Fin m → Fin n), Function.Injective e →
    Thin ((rush X e).app ⁻¹' s) (i+m-1)

def warp (i : ℤ) (s : Set (X ×ₛ Y).BasePts) : Listello Y :=
  fun _ => {f | Weft i ((post X f).app ⁻¹' s)}

lemma Weft.thin {i : ℤ} {s : Set (pad X n).BasePts} (h : Weft i s) : Thin s (i+n-1) := by
  have := h id Function.injective_id
  rw [rush_id] at this
  exact this

lemma warp_stable (i : ℤ) (s : Set (X ×ₛ Y).BasePts) : Run.Stable (warp i s) := by
  intro n x hx j m e he
  have := hx (j.succAbove ∘ e) (Fin.succAbove_right_injective.comp he)
  rw [← rush_comp] at this; exact this

variable [ChowBM k] [Biv (Space k)] [Orientation k] [Desk k]
variable [Good X] {i : ℤ} {s : Set (pad X n).BasePts}

lemma Weft.sub (h : Weft i s) {u} (e : u ⊆ s) : Weft i u :=
  fun _ _ f => (h _ f).sub (Set.preimage_mono e)

lemma Thin.flat [Good Y] {d : ℕ} {f : Y ⟶ X} (hf : BFlat f d) {s : Set X.BasePts}
    (h : Thin s i) : Thin (f.app ⁻¹' s) (i+d) := by
  refine Thin.sub ?_ (Set.preimage_mono (sub_veil s))
  rw [← tr_pre,thin_tr ((veil_closed s).cstr.pre_noeth (continuous_ptMap _)),← sub_neg_eq_add]
  exact hf.dimLE_pre (mass_int.mp h)

lemma Weft.facets {s : Set (pad X (n+1)).BasePts} (h : Thin s (i+n))
    (g : ∀ j : Fin (n+1), Weft i ((rush X j.succAbove).app ⁻¹' s)) : Weft i s := by
  intro m e he
  by_cases hs : Function.Surjective e
  · have hm : m = n+1 := by simpa using Fintype.card_congr (Equiv.ofBijective e ⟨he,hs⟩)
    exact (h.flat (rush_smooth hs).flat).mono (by omega)
  obtain ⟨j,hj⟩ : ∃ j, j ∉ Set.range e := not_forall.mp hs
  choose a ha using fun b => Fin.exists_succAbove_eq (show e b ≠ j from fun eq => hj ⟨_,eq⟩)
  have ha : j.succAbove ∘ a = e := funext ha
  rw [← ha] at he ⊢
  rw [← rush_comp]; exact g j a he.of_comp

lemma weft_tr {s : Set (pad X n).Pt} (h : IsConstructible s) :
    Weft i (tr s) ↔ Clean i s := by
  unfold Weft Clean
  simp only [← tr_pre, thin_tr (h.pre_noeth (continuous_ptMap _))]

omit [ChowBM k] [Biv (Space k)] [Orientation k] [Desk k] [Good X] in
lemma enumerate {ι : Type} [Finite ι] (s : Set ι) :
    ∃ n, ∃ e : Fin n → ι, Function.Injective e ∧ Set.range e = s := by
  let := Fintype.ofFinite s
  let e := (Fintype.equivFin s).symm
  exact ⟨_,Subtype.val ∘ e, Subtype.val_injective.comp e.injective,
    (e.surjective.range_comp _).trans (Subtype.range_val)⟩

lemma Weft.any (h : Weft i s) (e : Fin m → Fin n) :
    Thin ((rush X e).app ⁻¹' s) (i+m-1) := by
  obtain ⟨l,b,hb,p⟩ := enumerate (Set.range e)
  choose a t using fun x => p.ge (Set.mem_range_self (f:=e) x)
  have ha : Function.Surjective a := by
    intro y
    obtain ⟨x,hx⟩ := p.le (Set.mem_range_self y)
    exact ⟨x,hb ((t x).trans hx)⟩
  have lm : l ≤ m := by simpa using Fintype.card_le_of_surjective a ha
  rw [← show b ∘ a = e from funext t,← rush_comp]
  exact ((h b hb).flat (rush_smooth ha).flat).mono (by omega)

lemma Weft.pre (h : Weft i s) (e : Fin m → Fin n) : Weft i ((rush X e).app ⁻¹' s) := by
  intro _ b _
  have := h.any (e ∘ b)
  rw [← rush_comp] at this; exact this

section
variable {ι : Type} [Finite ι]

/-- Packet stability and persistence under generic fillings
in the chart `u`. Splash uses `ι` directions. -/
structure Light (P : Listello Y) (u : E ⟶ Y) (ι : Type) [Finite ι] : Prop where
  stable : Run.Stable P
  move {n : ℕ} {f : Fin (n+1) → Sig E n} (σ : Splash f ι) :
    (∀ j, (f j ≫ u) ∈ P n) →
    ∀ᶠ a in wide Set.univ, (σ.fill a ≫ u) ∈ P (n+1)

lemma warp_light [Good E] (t : Set (X ×ₛ Y).BasePts) (u : E ⟶ Y)
    (c : IsConstructible ((post X u).app ⁻¹' t))
    (h : Thin ((post X u).app ⁻¹' t) (i+Nat.card ι)) :
    Light (warp i t) u ι where
  stable := warp_stable ..
  move {n f} σ hf := by
    have faces (j) : Weft i ((post X (f j)).app ⁻¹' ((post X u).app ⁻¹' t)) := hf j
    refine (σ.moves c h (fun j => (faces j).thin.mono (by omega))).mono fun a ha => ?_
    refine Weft.facets (i:=i) ha fun j => ?_
    have q := faces j; rw [← σ.fill_edge a j] at q; exact q

end

section
omit [Good X]
variable {P Q : Listello Y} {u : E ⟶ Y} {ι : Type} [Finite ι]

lemma Light.inf (h : Light P u ι) (g : Light Q u ι) : Light (P ⊓ Q) u ι where
  stable _ _ h' j := ⟨h.stable h'.1 j, g.stable h'.2 j⟩
  move σ hf := (h.move σ (fun j => (hf j).1)).and (g.move σ (fun j => (hf j).2))

lemma light_all {J : Type*} [Finite J] (p : J → Listello Y) (h : ∀ j, Light (p j) u ι) :
    Light (fun n => {x | ∀ j, x ∈ p j n}) u ι where
  stable _ _ h' i j := (h j).stable (h' j) i
  move σ hf := eventually_all.mpr fun j => (h j).move σ (fun i => hf i j)

/-- Adding or changing conditions automatic throughout the chart. -/
lemma Light.adjust (h : Light P u ι) (s : Run.Stable Q)
    (e : ∀ n (x : Sig E n), (x ≫ u) ∈ P n ↔ (x ≫ u) ∈ Q n) :
    Light Q u ι where
  stable := s
  move σ hf :=
    (h.move σ (fun i => (e _ _).mpr (hf i))).mono fun _ => (e _ _).mp

lemma wide_plane (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [Desk k]
    (ι : Type) [Finite ι] : (wide (Set.univ : Set (plane k ι).BasePts)).NeBot :=
  wide_ne ⟨fun _ => 0,trivial⟩

lemma Light.solid (h : Light P u ι) (e : E ≅ plane k ι)
    (r : Y ⟶ E) (lift : ∀ n, ∀ x ∈ P n, (x ≫ r) ≫ u = x) : Run.Solid P := by
  have : Nonempty (Sig Y 1) := ⟨baseConst _ (show (plane k ι).BasePts from fun _ => 0) ≫ e.inv ≫ u⟩
  apply Run.solid h.stable
  intro n f hf rim
  obtain ⟨σ⟩ := (rim.map r).splash e
  have := wide_plane k ι
  obtain ⟨a,ha⟩ := (h.move σ fun i => by rw [lift n _ (hf i)]; exact hf _).exists
  exact ⟨_,ha,fun i => by rw [← Category.assoc,σ.fill_edge,lift _ _ (hf i)]⟩

end

section
omit [ChowBM k] [Biv (Space k)] [Orientation k] [Desk k] [Good X]

def Inside (s : Set (Fin n)) (p : Y ⟶ simplex k n) : Prop :=
  ∀ ⦃A⦄ (y : Y A), ∀ j ∉ s, (p.app y).val j = 0

lemma Inside.comp {s} {p : Y ⟶ simplex k n} (h : Inside s p) (g : E ⟶ Y) :
    Inside s (g ≫ p) := fun _ y => h (g.app y)

lemma inside_arrow (a : Fin m → Fin n) : Inside (k:=k) (Set.range a) (arrow a) :=
  fun _ x _ => arrow_out x

lemma Inside.factor {p : Y ⟶ simplex k n} {a : Fin m → Fin n}
    (h : Inside (Set.range a) p) (ha : Function.Injective a) :
    ∃ g, g ≫ arrow a = p := by
  choose g e using fun A (x : Y A) => relift ha (h x)
  exact ⟨⟨g _,fun f x => arrow_inj ha (by rw [e,Hom.naturality,Hom.naturality,e])⟩,
    Space.hom_ext e⟩

lemma Inside.facet {p : Y ⟶ simplex k (n+1)} {s} (h : Inside s p)
    {j} (hj : j ∉ s) : ∃ g, g ≫ facet j = p :=
  Inside.factor (fun _ x i hi => by simp at hi; subst i; exact h x _ hj)
    Fin.succAbove_right_injective

lemma Inside.retract {p : Y ⟶ simplex k n} {a : Fin m → Fin n}
    (h : Inside (Set.range a) p) {b} (hb : Function.LeftInverse b a) :
    (p ≫ arrow b) ≫ arrow a = p := by
  obtain ⟨g,rfl⟩ := h.factor hb.injective
  rw [Category.assoc g (arrow a),simplex.comp,hb.id,id_arrow,Category.comp_id]

def roof (P : Listello Y) (p : Y ⟶ simplex k n) : Run.Menu Y (Fin n) :=
  fun s n => {x | x ∈ P n ∧ Inside s (x ≫ p)}

variable {P : Listello Y} {p : Y ⟶ simplex k n}

lemma roof_stable (h : Run.Stable P) (p : Y ⟶ simplex k n) (s) :
    Run.Stable (roof P p s) :=
  fun _ _ hx j => ⟨h hx.1 j,(show Inside _ _ from hx.2).comp (facet j)⟩

lemma roof_royal
    (h : ∀ m (a : Fin (m+1) → Fin n), Function.Injective a →
      Run.Solid (roof P p (Set.range a))) :
    Run.Royal (roof P p) where
  mono _ _ he _ _ hx :=
    ⟨hx.1,fun _ y j hj => hx.2 y j (fun u => hj (he u))⟩
  solid {s} hs := by
    obtain ⟨m,a,ha,rfl⟩ := enumerate s
    cases m
    · obtain ⟨_,i,-⟩ := hs; exact Fin.elim0 i
    · exact h _ _ ha

lemma roof_flag {x : Sig Y (n+1)} {p : Y ⟶ simplex k (n+1)}
    (e : x ≫ p = 𝟙 _)
    (h : ∀ m (a : Fin m → Fin (n+1)), (arrow a ≫ x) ∈ P m) :
    Run.Flag (roof P p) x :=
  fun _ a => ⟨h _ _,by rw [Category.assoc,e,Category.comp_id]; exact inside_arrow _⟩

lemma void_unique (h : ∀ A : CommAlgCat.{0} k, Subsingleton A → Subsingleton (Y A)) :
    Subsingleton (Sig Y 0) :=
  ⟨fun _ _ => Space.hom_ext fun A x => (h A (subsingleton_of_zero_eq_one (by simpa using x.prop))).allEq _ _⟩

instance : Subsingleton (Sig (simplex k n) 0) :=
  void_unique fun _ _ => inferInstanceAs (Subsingleton (Subtype _))

instance {ι : Type} : Subsingleton (Sig (plane k ι) 0) :=
  void_unique fun A _ => inferInstanceAs (Subsingleton (ι → A))

instance [Subsingleton (Sig E 0)] [Subsingleton (Sig F 0)] :
    Subsingleton (Sig (E ×ₛ F) 0) :=
  ⟨fun _ _ => prod.hom_ext (Subsingleton.elim ..) (Subsingleton.elim ..)⟩

end

lemma Light.roof {P : Listello Y} {p : Y ⟶ simplex k n}
    {ι : Type} [Finite ι] {u : E ⟶ Y} (h : Light P u ι)
    {s} (hs : Inside s (u ≫ p)) :
    Light (roof P p s) u ι :=
  h.adjust (roof_stable h.stable p s)
    (fun _ x => ⟨fun hx => ⟨hx,hs.comp x⟩,fun hx => hx.1⟩)
