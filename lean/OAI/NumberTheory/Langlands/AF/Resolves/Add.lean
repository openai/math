module

public import OAI.NumberTheory.Langlands.AF.ResolveDefs
import OAI.NumberTheory.Langlands.AF.Resolves.Lift

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace AF.Resolves

variable {C D : Ac} [Abel D] {i : AF C D} (hi : i.Resolves)
variable {G : Type*} [AddCommGroup G] {φ : C → G}
include hi

lemma compare (ha : i.RelAdditive φ) {A B A' B'} {k : Mor A B} {k' : Mor A' B'}
    {Y : D} {p : Mor (i B) Y} {p' : Mor (i B') Y}
    (hp : ShortExactA (i.map k) p) (hp' : ShortExactA (i.map k') p') :
    φ B - φ A = φ B' - φ A' := by
  let f := bip.desc p (-p')
  obtain ⟨W, ⟨e⟩⟩ := hi.sub (f.ker.incl ≫ₐ (i.bipIso B B').inv)
    (f.ker.short.monic.seq (i.bipIso B B').inv_monic)
  let l := e.hom ≫ₐ f.ker.incl
  have lm := e.hom_monic.seq f.ker.short.monic
  have hl : ExactA l f := (ExactA.epi_seq e.hom_epic).2 f.exact_ker
  have key {R S K} {q : Mor (i R) Y} {q' : Mor (i S) Y} {k : Mor K R}
      (hp : ShortExactA (i.map k) q) (u : Mor (i W) (i R)) (v : Mor (i W) (i S))
      (hu : ∀ z, q (u z) = q' (v z))
      (hpb : ∀ x y, q x = q' y → ∃! z, u z = x ∧ v z = y) :
      φ W = φ K + φ S := by
    obtain ⟨s, rfl⟩ := hi.full v
    let g := bip.lift u (i.map s)
    have hg : g.Monic := by
      intro x y h
      have h1 : u y = u x := by simpa [g] using congrArg (fun p => bip.fst.act p) h.symm
      have h2 : i.map s y = i.map s x := by simpa [g] using congrArg (fun p => bip.snd.act p) h.symm
      exact (hpb _ _ (hu x)).unique ⟨rfl, rfl⟩ ⟨h1, h2⟩
    obtain ⟨t, ht⟩ := hg.exists_lift (bip.lift (i.map k) 0) (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨z, ⟨h, h'⟩, _⟩ := hpb (i.map k x) 0 (by simp [hp.exact.apply_eq_zero])
      exact ⟨z, by simp [g, h, h']⟩)
    obtain ⟨a, rfl⟩ := hi.full t
    have ht' := Mor.congr ht

    have ha1 (x) : u (i.map a x) = i.map k x := by
      simpa [g] using congrArg (fun p => bip.fst.act p) (ht' x)
    have ha2 (x) : i.map s (i.map a x) = 0 := by
      simpa [g] using congrArg (fun p => bip.snd.act p) (ht' x)
    refine ha (f := a) (g := s) ⟨?_, ?_, ?_⟩
    · intro x y h
      exact hp.monic (by rw [← ha1, ← ha1, h])
    · intro x; constructor
      · intro hx
        obtain ⟨y, hy⟩ := hp.exact.exists_of_eq_zero (y := u x) (by simp [hu, hx])
        exact ⟨y, hg (by simp [g, ha1, ha2, hy, hx])⟩
      · rintro ⟨y, rfl⟩; exact ha2 y
    · intro x
      obtain ⟨y, hy⟩ := hp.epic (q' x)
      obtain ⟨z, ⟨_, hz⟩, _⟩ := hpb y x hy
      exact ⟨z, hz⟩
  let u := l ≫ₐ bip.fst
  let v := l ≫ₐ bip.snd
  have hu (z) : p (u z) = p' (v z) := sub_eq_zero.mp (by
    simpa [u, v, sub_eq_add_neg, f, bip.desc] using hl.apply_eq_zero z)
  have hpb x y (h : p x = p' y) : ∃! z, u z = x ∧ v z = y := by
    obtain ⟨z, hz⟩ := hl.exists_of_eq_zero (y := bip.pair x y) (by simp [f, bip.desc, h])
    refine ⟨z, ⟨by simp [u, hz], by simp [v, hz]⟩, ?_⟩
    rintro z' ⟨rfl, rfl⟩
    apply lm
    change l z' = l z
    simp [hz, u, v]
  have h1 := key hp u v hu hpb
  have h2 := key hp' v u (fun z => (hu z).symm) (fun x y h => by
    simpa only [and_comm] using hpb _ _ h.symm)
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, ← h2, h1, add_comm])

public theorem lift_additive (ha : i.RelAdditive φ) :
    ∃ ψ : D → G, (∀ ⦃X Y Z⦄ ⦃f : Mor X Y⦄ ⦃g : Mor Y Z⦄,
      ShortExactA f g → ψ Y = ψ X + ψ Z) ∧ ∀ A, ψ (i A) = φ A := by
  have hex (Y : D) : ∃ v : G, ∀ {A B} {k : Mor A B} {p : Mor (i B) Y},
      ShortExactA (i.map k) p → v = φ B - φ A := by
    obtain ⟨B, p, hp⟩ := hi.cover Y
    obtain ⟨A, k, hk⟩ := hi.present hp
    exact ⟨_, fun h => hi.compare ha hk h⟩
  choose ψ hψ using hex
  refine ⟨ψ, ?_, ?_⟩
  · intro X Y Z f g h
    obtain ⟨B, p, hp⟩ := hi.cover Y
    obtain ⟨A, k, hk⟩ := hi.present hp
    obtain ⟨L, _, _, _, hl, _, hq, _⟩ := hi.adjacent h hk
    rw [hψ _ hk, hψ _ hq, hψ _ hl, add_comm, sub_add_sub_cancel]
  · intro X
    obtain ⟨B, p, hp⟩ := hi.cover (i X)
    obtain ⟨f, rfl⟩ := hi.full p
    obtain ⟨A, k, hk⟩ := hi.present hp
    rw [hψ _ hk, ha hk, add_sub_cancel_left]

end AF.Resolves
end OAI.NumberTheory.Langlands
