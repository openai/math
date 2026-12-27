module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExpMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LieExact

/-!
# Exactness on period lattices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.GS

section

variable {K : Type} [RCLike K] {G H I : GS K}
  [G.IsSmooth] [H.IsSmooth] [I.IsSmooth]

lemma injective_onLattice (u : G ⟶ H)
    (hu : ∀ {S : Type} [CommRing S] (f : K →+* S), Function.Injective (u.app f)) :
    Function.Injective u.onLattice :=
  fun _ _ h => Subtype.ext (injective_lie u hu (congrArg Subtype.val h))

lemma exact_onLattice (u : G ⟶ H) (v : H ⟶ I)
    (hu : ∀ {S : Type} [CommRing S] (f : K →+* S), Function.Injective (u.app f))
    (h : ∀ {S : Type} [CommRing S] (f : K →+* S), Function.Exact (u.app f) (v.app f)) :
    Function.Exact u.onLattice v.onLattice := by
  have hl := exact_lie u v h
  intro y
  constructor
  · intro hy
    obtain ⟨x,hx⟩ := (hl y).mp (congrArg Subtype.val hy)
    refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    rw [mem_lattice]
    apply hu (.id K)
    rw [map_zero, u.app_exp, hx]
    exact y.property
  · rintro ⟨x,rfl⟩
    exact Subtype.ext ((hl _).mpr ⟨x,rfl⟩)

namespace SmoothExact

variable {u : G ⟶ H} {v : H ⟶ I}

omit [I.IsSmooth] in
lemma injective_onLattice (h : SmoothExact u v) : Function.Injective u.onLattice :=
  GS.injective_onLattice u h.injective

lemma exact_onLattice (h : SmoothExact u v) :
    Function.Exact u.onLattice v.onLattice :=
  GS.exact_onLattice u v h.injective h.exact

/-- Surjectivity on lattices iff injectivity on components. -/
lemma surjective_onLattice_iff (h : SmoothExact u v) :
    Function.Surjective v.onLattice ↔ ∀ x : G.pt (.id K),
      u.app (.id K) x ∈ H.exp.range → x ∈ G.exp.range := by
  constructor
  · rintro surj x ⟨y,hy⟩
    have hv : I.exp (v.lie y) = 0 := by
      rw [← v.app_exp, hy]
      exact (h.exact _ _).mpr ⟨x,rfl⟩
    obtain ⟨z,hz⟩ := surj ⟨v.lie y, hv⟩
    obtain ⟨a,ha⟩ := (h.exact_lie (y-z)).mp (by
      rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hz.symm)
    refine ⟨a,h.injective (.id K) ?_⟩
    have : H.exp z = 0 := z.property
    rw [u.app_exp, ha, map_sub, this, sub_zero, hy]
  · intro inj z
    obtain ⟨y,hy⟩ := h.surjective_lie z
    obtain ⟨x,hx⟩ := (h.exact _ (H.exp y)).mp (by
      rw [v.app_exp, hy]
      exact z.property)
    obtain ⟨a,ha⟩ := inj x ⟨y,hx.symm⟩
    refine ⟨⟨y-u.lie a, ?_⟩, Subtype.ext ?_⟩
    · rw [mem_lattice, map_sub, ← u.app_exp, ha, hx, sub_self]
    · change v.lie (y-u.lie a) = _
      rw [map_sub, hy, (h.exact_lie _).mpr ⟨a,rfl⟩, sub_zero]

lemma surjective_onLattice (h : SmoothExact u v) (hG : Function.Surjective G.exp) :
    Function.Surjective v.onLattice :=
  h.surjective_onLattice_iff.mpr fun x _ => hG x

lemma surjective_exp (h : SmoothExact u v) (hG : Function.Surjective G.exp)
    (hI : Function.Surjective I.exp) :
    Function.Surjective H.exp := by
  intro y
  obtain ⟨z,hz⟩ := hI (v.app (.id K) y)
  obtain ⟨b,hb⟩ := h.surjective_lie z
  obtain ⟨x,hx⟩ := (h.exact _ (y-H.exp b)).mp (by
    rw [map_sub, v.app_exp, hb, hz, sub_self])
  obtain ⟨a,rfl⟩ := hG x
  exact ⟨u.lie a + b, by rw [map_add, ← u.app_exp, hx, sub_add_cancel]⟩

end SmoothExact

end

namespace SmoothExact

variable {R : Type} [CommRing R] {G H I : GS R} [G.IsSmooth] [H.IsSmooth] [I.IsSmooth]
  {u : G ⟶ H} {v : H ⟶ I}

omit [I.IsSmooth] in
lemma injective_onBetti [Algebra R ℂ] (h : SmoothExact u v) :
    Function.Injective u.onBetti :=
  (h.bc (algebraMap R ℂ)).injective_onLattice

lemma exact_onBetti [Algebra R ℂ] (h : SmoothExact u v) :
    Function.Exact u.onBetti v.onBetti :=
  (h.bc (algebraMap R ℂ)).exact_onLattice

omit [I.IsSmooth] in
lemma injective_onRealLattice [Algebra R ℝ] (h : SmoothExact u v) :
    Function.Injective u.onRealLattice :=
  (h.bc (algebraMap R ℝ)).injective_onLattice

lemma exact_onRealLattice [Algebra R ℝ] (h : SmoothExact u v) :
    Function.Exact u.onRealLattice v.onRealLattice :=
  (h.bc (algebraMap R ℝ)).exact_onLattice

lemma surjective_onRealLattice_iff [Algebra R ℝ] (h : SmoothExact u v) :
    Function.Surjective v.onRealLattice ↔ ∀ x : G.pts ℝ,
      u.onPts ℝ x ∈ (H.expOver ℝ).range → x ∈ (G.expOver ℝ).range :=
  (h.bc (algebraMap R ℝ)).surjective_onLattice_iff

end SmoothExact

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
