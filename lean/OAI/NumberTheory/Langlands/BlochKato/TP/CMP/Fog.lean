module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

/-!
# Localizing a slot

A fog is a realization of the union, up to isomorphism. E.g., interleaved
systems can use literally the same ambient complex.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

variable {R D : Type} [Ring R]
  [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]

structure Fog (F : Fabric R D) (K : Set D) (Z : DC R) where
  emb (d) : F.slot K d ⟶d Z

namespace Fog
variable {F : Fabric R D} {K : Set D} {Z : DC R}
variable (φ : Fog F K Z)

structure Good (s : Set D) : Prop where
  inj : ∀ {d}, d ∈ s → Function.Injective (φ.emb d).f
  cover : ∀ z : Z, ∃ d ∈ s, ∃ x, (φ.emb d).f x = z
  up : ∀ {d d'}, d ∈ s → d' ∈ s → ∀ (le : d ≤ d') x,
    (φ.emb d').f ((F.up K le).f x) = (φ.emb d).f x

def strand (d : D) : Submodule R Z := (φ.emb d).f.range

variable {φ} {s : Set D} {d d' : D}

lemma Good.mono (g : φ.Good s) (hd : d ∈ s) (hd' : d' ∈ s) (le : d ≤ d') :
    φ.strand d ≤ φ.strand d' := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, g.up hd hd' le x⟩

lemma Good.desc (g : φ.Good s) (ds : DirectedOn (· ≤ ·) s) {Y : DC R}
    (f : ∀ d, d ∈ s → F.slot K d ⟶d Y)
    (comm : ∀ {d e} (h : d ∈ s) (k : e ∈ s) (le : d ≤ e) x,
      (f e k).f ((F.up K le).f x) = (f d h).f x) :
    ∃ a : Z ⟶d Y, ∀ d (h : d ∈ s) x, a.f ((φ.emb d).f x) = (f d h).f x := by
  have : ∀ z : Z, ∃ y, ∀ d (h : d ∈ s) x, (φ.emb d).f x = z → y = (f d h).f x := by
    intro z
    obtain ⟨e, k, w, rfl⟩ := g.cover z
    refine ⟨(f e k).f w, fun d h x hw => ?_⟩
    obtain ⟨u,h',l,m⟩ := ds d h e k
    rw [← comm k h' m, ← comm h h' l]
    congr 1
    apply g.inj h'
    rw [g.up k h', g.up h h', hw]
  choose a ha using this
  have eq d (h : d ∈ s) x := ha _ d h x rfl
  let b : Z →ₗ[R] Y :=
    { toFun := a
      map_add' := by
        intro z w
        obtain ⟨d,h,x,rfl⟩ := g.cover z
        obtain ⟨e,k,y,rfl⟩ := g.cover w
        obtain ⟨u,h',l,m⟩ := ds d h e k
        rw [← g.up h h' l, ← g.up k h' m, ← map_add, eq u h', eq u h', eq u h', map_add]
      map_smul' := by
        intro r z
        obtain ⟨d,h,x,rfl⟩ := g.cover z
        rw [← map_smul, eq d h, eq d h, map_smul]
        rfl }
  refine ⟨⟨b, ?_, ?_⟩, eq⟩
  · intro z; obtain ⟨d,h,x,rfl⟩ := g.cover z
    dsimp only [b, LinearMap.coe_mk, AddHom.coe_mk]
    rw [eq d h, DC.Hom.d_f, DC.Hom.d_f, eq d h]
  · intro i z; obtain ⟨d,h,x,rfl⟩ := g.cover z
    dsimp only [b, LinearMap.coe_mk, AddHom.coe_mk]
    rw [eq d h, DC.Hom.p_f, DC.Hom.p_f, eq d h]

section Refit
variable {K' : Set D}
variable {F' : Fabric R D} (φ : Fog F K Z)

/-- Transport along an interleaving (input: a shifted map of slots). -/
def refit {u : D} (t : ∀ d, F'.slot K' d ⟶d F.slot K (d+u)) : Fog F' K' Z where
  emb d := (φ.emb (d+u)).comp (t d)

variable {φ}
lemma Good.refit (g : φ.Good s) {u : D} (t : ∀ d, F'.slot K' d ⟶d F.slot K (d+u))
    (add : ∀ d ∈ s, d+u ∈ s)
    (inj : ∀ d ∈ s, Function.Injective (t d).f)
    (comp : ∀ {d e}, d ∈ s → e ∈ s → ∀ (h : d ≤ e) x,
      (t e).f ((F'.up K' h).f x) =
        (F.up K (add_le_add_left h _)).f ((t d).f x))
    (cof : ∀ d ∈ s, ∃ e ∈ s, ∃ le : d ≤ e+u,
      (F.up K le).f.range ≤ (t e).f.range) :
    (φ.refit t).Good s where
  inj h := (g.inj (add _ h)).comp (inj _ h)
  up h k l x := by
    simp only [Fog.refit, DC.Hom.comp_f, LinearMap.comp_apply]
    rw [comp h k, g.up (add _ h) (add _ k)]
  cover z := by
    obtain ⟨d,h,x,rfl⟩ := g.cover z
    obtain ⟨e,k,l,p⟩ := cof d h
    obtain ⟨y,m⟩ := p ⟨x,rfl⟩
    exact ⟨e,k,y, by simp only [Fog.refit, DC.Hom.comp_f, LinearMap.comp_apply]; rw [m, g.up h (add _ k)]⟩

end Refit

omit [AddCommGroup D] [IsOrderedAddMonoid D] in
private lemma mem_sup {X : DC R} {f : D → DC.Sub X} (mono : Monotone f)
    (ne : s.Nonempty) (dir : DirectedOn (· ≤ ·) s)
    {x} (hx : x ∈ (⨆ d : s, f d).space) : ∃ d ∈ s, x ∈ (f d).space := by
  rw [DC.Sub.iSup_space] at hx
  have := ne.coe_sort
  have dr : Directed (· ≤ ·) (fun d : s => (f d).space) := by
    intro d e; obtain ⟨z,h,l,m⟩ := dir _ d.2 _ e.2
    exact ⟨⟨z,h⟩, mono l, mono m⟩
  obtain ⟨d,h⟩ := (Submodule.mem_iSup_of_directed _ dr).mp hx
  exact ⟨d,d.2,h⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma exists_good (ne : s.Nonempty) (dir : DirectedOn (· ≤ ·) s)
    (inj : ∀ d ∈ s, ∀ e ∈ s, ∀ h : d ≤ e, Function.Injective (F.up K h).f) :
    ∃ (Z : DC R) (φ : Fog F K Z), φ.Good s := by
  let A := ⨆ d : s, F.den K d
  let B := ⨆ d : s, F.w d
  have a d (h : d ∈ s) : F.den K d ≤ A :=
    le_iSup (fun t : s => F.den K t) ⟨d,h⟩
  have b d (h : d ∈ s) : F.w d ≤ B := le_iSup (fun t : s => F.w t) ⟨d,h⟩
  let ψ : Fog F K (A.interval B) := ⟨fun d =>
    if h : d ∈ s then DC.Sub.push (a d h) (b d h) else 0⟩
  have eq d (h : d ∈ s) x :
      (ψ.emb d).f ((F.rf K d).f x) = (A.cut B).f ⟨x,b d h x.2⟩ := by
    simp only [ψ, dite_eq_left h]; rfl
  refine ⟨_, ψ, ?_, ?_, ?_⟩
  · intro d h; rw [injective_iff_map_eq_zero]
    intro x; obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
    rw [eq d h, A.cut_zero]; intro hx
    obtain ⟨e,k,i⟩ := mem_sup (F.den_mono K) ne dir hx
    obtain ⟨u,v,l,m⟩ := dir d h e k
    apply inj d h u v l
    rw [map_zero, F.up_rf, F.rf_zero]
    exact F.den_mono _ m i
  · intro z; obtain ⟨x,rfl⟩ := A.cut_surj B z
    obtain ⟨d,h,i⟩ := mem_sup F.mono ne dir x.2
    exact ⟨d,h,_,eq d h ⟨x,i⟩⟩
  · intro d e h k l x; obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
    rw [F.up_rf, eq e k, eq d h]

end Fog
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP

