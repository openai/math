module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Tame
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Globalize

/-! An isogeny criterion for cartesian replacement: cofinally often a neighborhood upstairs maps to one downstairs by a good arrow. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open CategoryTheory NumberTheory.Langlands.AG Space

variable {S : Site} {X T P U V : Spc}
variable {u : X ⟶ T} {x : P ⟶ X}

/-- Cofinality of good arrows amongst arrows between pointed neighborhoods. -/
def Anchor (S : Site) (u : X ⟶ T) (x : P ⟶ X)
    (Good : ∀ {V W : Spc} (y : V ⟶ T) (z : W ⟶ X) (f : W ⟶ V),
      f ≫ y = z ≫ u → Prop) : Prop :=
  ∀ (M : S.Nhd (x ≫ u)) (N : S.Nhd x) (f : N.U ⟶ M.U),
    f ≫ M.u = N.u ≫ u → N.t ≫ f = M.t →
    ∃ (M' : S.Nhd (x ≫ u)) (N' : S.Nhd x) (a : M ⟶ M') (b : N ⟶ N')
      (f' : N'.U ⟶ M'.U) (w : f' ≫ M'.u = N'.u ≫ u),
      N'.t ≫ f' = M'.t ∧ f' ≫ a.map = b.map ≫ f ∧ Good M'.u N'.u f' w

variable (A : Coeff T) (i : ℕ)

variable {Good : ∀ {V W : Spc} (y : V ⟶ T) (z : W ⟶ X) (f : W ⟶ V),
  f ≫ y = z ≫ u → Prop}
variable {p : ℕ}

lemma Anchor.base (h : Anchor S u x Good) (B : Psh T)
    (iso : ∀ ⦃V W : Spc⦄ (y : V ⟶ T) (z : W ⟶ X) (f : W ⟶ V) (e),
      Good y z f e → Isogeny p (B.res f e)) :
    Isogeny p (B.base S u (y:=x) rfl) := by
  constructor
  · intro a ha
    obtain ⟨M,c,rfl⟩ := B.exists_germ a
    let K := M.pull u x rfl
    let g : K.U ⟶ M.U := pb.snd ..
    have wg : g ≫ M.u = K.u ≫ u := (pb.condition ..).symm
    rw [B.base_germ u rfl M K g wg rfl] at ha
    obtain ⟨N,d,hd⟩ := ((B.pull u).germ_eq_zero ..).mp ha
    let f := d.map ≫ g
    have wf : f ≫ M.u = N.u ≫ u := by
      rw [← d.over, Category.assoc, wg, ← Category.assoc]
    have z : B.res f wf c = 0 :=
      (B.res_res g d.map wg (congrArg (· ≫ u) d.over) _).symm.trans hd
    obtain ⟨M',N',a,b,F,wF,_,e,hF⟩ :=
      h M N f wf (congrArg (· ≫ g) d.under)
    have z' : B.res F wF (B.res _ a.over c) = 0 := by
      rw [Psh.res_res]
      refine (DFunLike.congr_fun (B.res_congr e) c).trans
        ((B.res_res f b.map wf (congrArg (· ≫ u) b.over) _).symm.trans ?_)
      rw [z,map_zero]
    obtain ⟨k,hk⟩ := (iso _ _ _ _ hF).inj _ z'
    exact ⟨k,by rw [← B.germ_res a, ← map_nsmul, hk, map_zero]⟩
  · intro c
    obtain ⟨N,c,rfl⟩ := (B.pull u).exists_germ c
    obtain ⟨M',N',_,b,F,wF,hp,_,hF⟩ :=
      h (.self S _) N (N.u ≫ u) rfl (congrArg (· ≫ u) N.w)
    obtain ⟨k,a,e⟩ := (iso _ _ _ _ hF).surj ((B.pull u).res _ b.over c)
    exact ⟨k,B.germ M' a,by rw [B.base_germ u rfl M' N' F wF hp,e,map_nsmul,
      (B.pull u).germ_res b]⟩

lemma Anchor.cx (h : Anchor S u x Good)
    (iso : ∀ ⦃V W : Spc⦄ (y : V ⟶ T) (z : W ⟶ X) (f : W ⟶ V) (e),
      Good y z f e → Isogeny p ((A.res f e).H i)) :
    Isogeny p ((A.base S u (y:=x) rfl).H i) := by
  have h0 := h.base (p:=p) (A.H i) (by
    intro V W y z f e g
    rw [Coeff.H_res]; exact iso _ _ _ _ g)
  refine h0.transfer _ _ (A.stalkH_bijective ..) ((A.pull u).stalkH_bijective ..) ?_
  intro c
  obtain ⟨M,c,rfl⟩ := (A.H i).exists_germ c
  let K := M.pull u x rfl
  let g : K.U ⟶ M.U := pb.snd ..
  have wg : g ≫ M.u = K.u ≫ u := (pb.condition ..).symm
  rw [Coeff.stalkH_germ, (A.H i).base_germ u rfl M K g wg rfl, Coeff.H_res]
  refine Eq.trans ?_ ((A.pull u).stalkH_germ K i _).symm
  exact Cx.comm_H (fun j a => (A.term j).base_germ u rfl M K g wg rfl a) i c

lemma anchor_loose (r : Radar X) (h : ∀ q : properSite.Pt X, Anchor properSite u q.x Good)
    (iso : ∀ ⦃V W : Spc⦄ (y : V ⟶ T) (z : W ⟶ X) (f : W ⟶ V) (e),
      Good y z f e → ∀ i, Isogeny p ((A.res f e).H i)) :
    Isogeny p (((loosen properSite A).pull u).HH properSite i) := by
  let S := properSite
  let a := tameBase S A u
  let b := loosen S (A.pull u)
  have ha : Isogeny p (a.HH S i) := by
    apply globalize r _ i
    intro q j
    have t : Isogeny p ((a.app q.x).H j) :=
      Anchor.cx A j (h q) (fun _ _ _ _ _ _ g => iso _ _ _ _ g j)
    have t2 : ((loosen S (tame S (A.pull u))).app q.x).QI :=
      tame_stiff (A := A.pull u) S (𝟙 X) q.x
    refine t.reflected _ _ (tame_stiff S u q.x j) (t2 j) ?_
    intro c
    exact Cx.comm_H (fun n z => (loose_map S a q.x n z).symm) j c
  have e : (loosen properSite A).pull u = b.comp a := by
    ext; exact (loose_base S u _ _ _).symm
  rw [e,Coeff.Hom.comp_HH]
  exact ha.transfer (.id _) (b.HH S i) Function.bijective_id
    ((loose_local S (A.pull u)).qi i) (fun _ => rfl)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
