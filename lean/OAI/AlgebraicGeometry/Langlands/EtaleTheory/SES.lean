module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inclusion
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Psh.Psh

/-! # The Kummer exact sequence -/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Site

variable {X Y : Spc}

/-- Kummer power endomorphism. -/
noncomputable def Gm.power (X : Spc) (n : ℕ) : (Gm X).Hom (Gm X) where
  app _ := n • AddMonoidHom.id _
  natural _ _ _ := map_nsmul ..

namespace Mu

variable [Concrete] {n : ℕ} [NeZero n]

omit [Concrete] in
private lemma near_lift {S : Site} {p : S.Pt X} {f : Y ⟶ X}
    (h : ∃ q : S.Pt Y, q.map f = p) : ∃ t, t ≫ f = p.x := by
  obtain ⟨q,rfl⟩ := h
  exact ⟨q.x,rfl⟩

lemma ses (hn : InvertibleOn X n) :
    Psh.LocalSES etale (inclusion hn) (Gm.power X n) := by
  intro p
  constructor
  · refine (injective_iff_map_eq_zero _).mpr ?_
    intro x hx
    obtain ⟨M,a,rfl⟩ := Psh.exists_germ _ x
    rw [Psh.Hom.stalk_germ, Psh.germ_eq_zero] at hx
    obtain ⟨N,f,e⟩ := hx
    refine (Psh.germ_eq_zero _ M a).mpr ⟨N,f,?_⟩
    have hi : Function.Injective ((inclusion hn).app N.u) :=
      asUnit_injective (hn.pull N.u)
    apply hi
    rwa [map_zero, ← Psh.Hom.res]
  · intro x
    constructor
    · intro hx
      obtain ⟨M,a,rfl⟩ := Psh.exists_germ _ x
      rw [Psh.Hom.stalk_germ, Psh.germ_eq_zero] at hx
      obtain ⟨N,f,e⟩ := hx
      rw [Psh.Hom.res] at e
      obtain ⟨b,hb⟩ := exists_asUnit (hn.pull N.u) ((Gm X).res f.map f.over a) e
      refine ⟨(Mu X n).psh.germ N b, ?_⟩
      erw [Psh.Hom.stalk_germ, ← Psh.germ_res _ f]
      exact congrArg _ hb
    · rintro ⟨y,rfl⟩
      obtain ⟨M,a,rfl⟩ := Psh.exists_germ _ y
      rw [Psh.Hom.stalk_germ, Psh.Hom.stalk_germ]
      have : (Gm.power X n).app M.u ((inclusion hn).app M.u a) = 0 :=
        asUnit_killed (hn.pull M.u) a
      rw [this,map_zero]
  · intro x
    obtain ⟨M,a,rfl⟩ := Psh.exists_germ _ x
    let q : etale.Pt M.U := ⟨p.probe,M.t⟩
    obtain ⟨V,f,hf,⟨b,hb⟩,h⟩ := Gm.root_near q (hn.pull M.u q) a
    obtain ⟨t,ht⟩ := near_lift h
    let N : etale.Nhd p.x := ⟨V,f ≫ M.u, etale.comp hf M.chart, t,
      by rw [← Category.assoc, ht]; exact M.w⟩
    let g : M ⟶ N := ⟨f,rfl,ht⟩
    refine ⟨(Gm X).germ N b, ?_⟩
    rw [Psh.Hom.stalk_germ, ← Psh.germ_res _ g]
    exact congrArg _ hb

end Mu

lemma Gm.power_H (S : Site) (n i : ℕ) (x : (Gm X).H S i) :
    (power X n).H S i x = n • x := by
  induction n with
  | zero =>
    have h : power X 0 = 0 := by
      ext Y u y
      exact zero_smul ℕ _
    rw [h,Psh.Hom.zero_H,zero_smul]
    rfl
  | succ n ih =>
    have h : power X (n+1) = power X n + (Gm X).id := by
      ext Y u y
      exact succ_nsmul _ _
    rw [h,Psh.Hom.add_H,Psh.id_H,AddMonoidHom.add_apply,ih,succ_nsmul]
    rfl

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
