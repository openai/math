module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Show.KSim

/-! The open-closed triangle for compact pushforward. -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.Moon.Box.Show

variable {I : Type*} [Quiver I] {X Y U Z : Land}
  {p : Nat.Primes} {f : X ⟶ Y} {j : U ⟶ X} {i : Z ⟶ X}

/-- Three diagrams fit in a triangle at a vertex, compatibly with
a collection of loops at that vertex. -/
def Trio (x : I) (P : (x ⟶ x) → Prop) (A B C : Show I X) : Prop :=
  ∃ (a : A.obj x ⟶ B.obj x) (b : B.obj x ⟶ C.obj x) (c : _),
  Triangle a b c ∧ ∀ t, P t →
    A.map t ≫ a = a ≫ B.map t ∧
    B.map t ≫ b = b ≫ C.map t ∧
    C.map t ≫ c = c ≫ A.map t

variable {A A' B B' C C' : Show I X} {x : I} {P : (x ⟶ x) → Prop}

private lemma sandwich {S T S' T' : Box X} {s : S ⟶ S} {t : T ⟶ T}
    {s' : S' ⟶ S'} {t' : T' ⟶ T'} {u : S ⟶ S'} [IsIso u] {v : T ⟶ T'}
    {a : S ⟶ T} (h : s ≫ a = a ≫ t)
    (hu : s ≫ u = u ≫ s') (hv : t ≫ v = v ≫ t') :
    s' ≫ inv u ≫ a ≫ v = (inv u ≫ a ≫ v) ≫ t' := by
  rw [← cancel_epi u, ← Category.assoc, ← hu]
  simp
  rw [← Category.assoc, h, Category.assoc, hv]

lemma Trio.sim (h : Trio x P A B C) (ha : A ≈₀ A') (hb : B ≈₀ B') (hc : C ≈₀ C') :
    Trio x P A' B' C' := by
  obtain ⟨a,b,c,r,n⟩ := h
  obtain ⟨u,d,_,nu⟩ := ha
  obtain ⟨v,e,_,nv⟩ := hb
  obtain ⟨w,g,_,nw⟩ := hc
  refine ⟨inv (u x) ≫ a ≫ v x, inv (v x) ≫ b ≫ w x, inv (w x) ≫ c ≫ u x,
    r.equiv (u x) (v x) (w x) (by simp) (by simp) (by simp) (d x) (e x) (g x), ?_⟩
  intro t ht
  obtain ⟨l,m,n'⟩ := n t ht
  exact ⟨sandwich l (nu t) (nv t), sandwich m (nv t) (nw t), sandwich n' (nw t) (nu t)⟩

private lemma square {S T : Box X} {s : S ⟶ S} {t : T ⟶ T} {a : S ⟶ T}
    (f : X ⟶ Y) (h : s ≫ a = a ≫ t) :
    km f s ≫ km f a = km f a ≫ km f t := by rw [← km_comp, h, km_comp]

lemma Trio.shr (h : Trio x P A B C) (f : X ⟶ Y) :
    Trio x P (A.shr f) (B.shr f) (C.shr f) := by
  obtain ⟨a,b,c,s,n⟩ := h
  refine ⟨_, _, _, s.km f, fun t ht => ?_⟩
  obtain ⟨l,m,r⟩ := n t ht
  exact ⟨square f l, square f m, square f r⟩

lemma cut (v : Y.Inv p) (hf : Compact f) (hj : Op j) (hi : Cl i)
    (e : Set.range i = (Set.range j)ᶜ) (h : Good p A) (x : I) :
    Trio x (fun t => Deg 0 (A.map t))
      ((A.over j).shr (j ≫ f)) (A.shr f) ((A.over i).shr (i ≫ f)) := by
  have t : Trio x (fun t => Deg 0 (A.map t)) ((A.over j).lt hj.et) A ((A.over i).rt i) := by
    obtain ⟨_,s,n⟩ := localization hj hi e (A.obj x)
    exact ⟨_, _, _, s, fun _ ht => ⟨lev_nat .., runit_nat .., n _ ht⟩⟩
  apply (t.shr f).sim
  · symm
    exact (shr_comp v hf (hf.pre_op hj) (h.over _)).trans
      ((shr_et (v.pull f) hj.et hj.sepMap (h.over _)).shr f)
  · rfl
  · symm
    exact (shr_comp v hf (hf.pre_imm hi.imm) (h.over _)).trans
      ((shr_proper (v.pull f) hi.proper (h.over _)).shr f)

end BSD.Moon.Box.Show

end OAI.NumberTheory.BirchSwinnertonDyer
