module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Separation
public import OAI.NumberTheory.Langlands.BlochKato.TP.CapLabel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Trunc

/-!
# Tall columns activate through a piecewise cap

TP Y7. Map tallness across cost filtrations and truncation; activate piecewise columns
using the cap/projector laws over localization germs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Matrix ED Cap

variable {R S U d α : Type} [CommRing R] [CommRing S] [Fintype d]
  [AddCommGroup U] [Lattice U] {B : Budget R U} {B' : Budget S U}

theorem Tall.map (φ : R →+* S) (hφ : ∀ ⦃a x⦄, x ∈ B.box a → φ x ∈ B'.box a)
    {s : d → R} {f} (h : Tall B s f) : Tall B' (φ ∘ s) f := by
  obtain ⟨u,v,huv,⟨r,e,p⟩,r',e',p'⟩ := h.pair
  exact ⟨fun i => hφ (h.paid i), u,v,huv,
    ⟨φ ∘ r, by rw [← RingHom.map_dotProduct, e, map_one], fun i => hφ (p i)⟩,
    φ ∘ r', by rw [← RingHom.map_dotProduct, e', map_one], fun i => hφ (p' i)⟩

theorem Lenses.map (φ : R →+* S) (hφ : ∀ ⦃a x⦄, x ∈ B.box a → φ x ∈ B'.box a)
    {s : α → d → R} {e p f} (h : Lenses B e p s f) :
    Lenses B' (φ ∘ e) (p.map φ) (fun i => φ ∘ s i) f where
  tall i := (h.tall i).map _ hφ
  sees i a b c := by simpa using congr_arg φ (h.sees i a b c)
  fix i := by
    have eq : (φ ∘ e) i • (φ ∘ s i) = φ ∘ (e i • s i) := by ext; simp
    rw [eq]
    ext j; rw [← RingHom.map_mulVec, h.fix]; rfl

omit [Fintype d] in
theorem switch_map (φ : R →+* S) (e : α → R) (s : α → d → R) (a : Finset α) :
    switch (φ ∘ e) (fun i => φ ∘ s i) a = φ ∘ switch e s a := by
  ext
  simp [switch, Finset.sum_apply]

variable [Quartic] [Package] [Algebra K0 R] [Algebra K0 S]

/-- A line with a tall unimodular column. -/
def Focus (B : Budget R U) (x : Line R) (f : U) : Prop :=
  ∃ p s, Caps p x ∧ Projects p s ∧ Tall B s f

theorem Focus.map (φ : R →ₐ[K0] S) (hφ : ∀ ⦃a x⦄, x ∈ B.box a → φ x ∈ B'.box a)
    {x f} (h : Focus B x f) : Focus B' (Cap.map φ x) f :=
  let ⟨_,_,c,p,t⟩ := h
  ⟨_,_,c.map φ,p.map φ.toRingHom,t.map φ.toRingHom hφ⟩

theorem Focus.truncate {x f} (h : Focus B x f) :
    Focus B.inside (Cap.map B.truncateAlg x) f :=
  h.map _ (fun _ _ hx => B.cut_mem 1 hx)

theorem activate {x : α → Line R} {f : α → U} (hx : ∀ i, Focus B (x i) (f i))
    {y : Label R α} {p} (hp : Caps p (Cap.lookup _ (y.map x))) :
    ∃ s, Lenses B (Label.cell y) p s f := by
  classical
  choose q s c g t using hx
  have h (r) : Projects (p.map (Label.germ r)) ((Label.germ r) ∘ s (y r)) := by
    have z := hp.map (Cap.germ r)
    rw [germ_lookup] at z
    exact ((g _).map (Label.germ r)).iff.mpr
      ((caps_iff ((c _).map (Cap.germ r)) _).mp z)
  refine ⟨s,t,fun i a b k => Label.germ_ext fun r => ?_,fun i => ?_⟩
  · simp only [map_mul, Label.germ_cell]
    split
    · subst i; rw [mul_one, mul_one]; exact (h r).cross ..
    · simp
  · rw [Matrix.mulVec_smul]
    ext j
    apply Label.germ_ext
    intro r
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, Label.germ_cell]
    split
    · subst i; rw [RingHom.map_mulVec, (h r).mulVec]; rfl
    · simp

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
