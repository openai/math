module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Finitary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.NoethDerived

/-!
Every complex with noetherian cohomology has a noetherian
subcomplex quasi-isomorphic to it.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory CategoryTheory.Limits
variable {X : Land} {A B C : Box X} {i : ℤ}

theorem Noeth.pullback_epic (b : Noeth B)
    {u : A.raw B} (d : u.Closed i) (e : u.Epic) :
    ∃ S : A.Sub, Noeth S.sub ∧ (u.comp S.ι).Epic := by
  obtain ⟨S,m⟩ := b.holds (fun S : Pieces A => S.1.map d)
    ((directed_pieces _).mono_comp _ (g := Sub.map d) (fun _ _ => Sub.map_mono d))
  refine ⟨_,S.2,fun x t => ?_⟩
  obtain ⟨v,rfl⟩ := e x t
  obtain ⟨_,n,h⟩ := noeth_stalk x v
  obtain ⟨_,k,r⟩ := m ⟨_,n⟩ x ⟨v,h,rfl⟩
  exact ⟨⟨_,k⟩,r⟩

namespace DNoeth

/-- A small noetherian kernel whose quotient lowers the top bound. -/
private theorem step (a : DNoeth A) (l : A.LE i) :
    ∃ S : A.Sub, Noeth S.sub ∧ S.quot.LE (i-1) := by
  obtain ⟨T,n,e⟩ := a.noeth.pullback_epic A.closed_classMap A.epic_classMap
  let S := T.map A.cycles.closed_ι ⊓ A.tau i
  refine ⟨S,(n.map A.cycles.closed_ι).smaller_sub inf_le_left,?_⟩
  have z (x) (t : A.H.stalk x) : Hmap (dcl S.π) x t = 0 := by
    induction t using DG.induction with
    | add _ _ p q => rw [map_add,p,q,add_zero]
    | deg j t d =>
      obtain lt|le := lt_or_ge i j
      · rw [l.raw x lt d,map_zero]
      obtain ⟨v,dv,rfl⟩ := e.lift_deg (A.closed_classMap.comp T.closed_ι).deg x d
      rw [add_zero,sub_zero] at dv
      have w : (A.stalk x).Deg j v.val.val := DG.Sub.dg_deg.mp (DG.Sub.dg_deg.mp dv)
      have m : v.val.val ∈ S x := ⟨⟨_,v.2,rfl⟩,w.mem_tau le v.val.prop⟩
      rw [S.closed_π.Hmap_dcl]
      change (S.closed_π.hom x).H ((A.stalk x).cl _ v.val.prop) = 0
      rw [DG.Hom.H_cl,DG.cl_eq_zero]
      change (S.quot.stalk x).Boundary (S.π x _)
      rw [(S.π_eq_zero ..).mpr m]
      exact DG.boundary_zero _
  have tr := S.ses.triangle
  have mon : (Hmap S.ses.δ).Monic := by
    intro x
    refine (injective_iff_map_eq_zero _).mpr fun t h => ?_
    obtain ⟨_,rfl⟩ := (tr.right.hmap tr.dg x t).mp h
    exact z _ _
  have b : S.sub.RawLE i := le_tau.mp inf_le_right
  exact mon.le tr.dh.deg_Hmap (by rw [sub_add_cancel]; exact b.derived.raw)

private theorem ker_comp {u : A.raw B} {v : B.raw C}
    {p : u.Closed 0} {q : v.Closed 0}
    (n : Noeth p.ker.sub) (m : Noeth q.ker.sub) :
    Noeth (q.comp p).ker.sub := by
  let S := (q.comp p).ker
  have e : p.ker ≤ S := by
    intro x t h
    change v x (u x t) = 0
    rw [show u x t = 0 from h,map_zero]
  refine n.of_exact m (u := Sub.inclusion e) (v := S.restrict q.ker u (fun _ _ h => h)) ?_
  intro x t
  exact ⟨fun h => ⟨⟨_,congrArg Subtype.val h⟩,rfl⟩, by
    rintro ⟨w,rfl⟩
    exact Subtype.ext w.prop⟩

private theorem acyclic_quot {b : ℤ} (d : ℕ)
    (a : DNoeth A) (l : A.LE i) (g : A.RawGE b) (h : i < b+d) :
    ∃ B : Box X, ∃ u : A.raw B, ∃ c : u.Closed 0,
      Noeth c.ker.sub ∧ u.Epic ∧ IsZero B := by
  induction d generalizing i A with
  | zero =>
    exact ⟨A,_,closed_rid A,
      Noeth.zero (fun _ t => Subtype.ext t.prop),fun _ t => ⟨t,rfl⟩,
      g.derived.isZero l (by omega)⟩
  | succ d ih =>
    obtain ⟨S,n,r⟩ := step a l
    obtain ⟨B,u,c,m,e,z⟩ := ih (S.ses.triangle.dNoeth_right n.derived a) r
      (S.epic_π.ge₀ S.closed_π.deg g) (by omega)
    have t : Noeth S.closed_π.ker.sub :=
      n.smaller_sub (fun _ _ h => (S.π_eq_zero ..).mp h)
    exact ⟨B,_,c.comp S.closed_π,ker_comp t m,e.comp S.epic_π,z⟩

theorem finite_qi (a : DNoeth A) : ∃ S : A.Sub, Noeth S.sub ∧ S.ι.QI 0 := by
  obtain ⟨b,g⟩ := A.bdd
  obtain ⟨i,l⟩ := a.bdd
  obtain ⟨B,u,c,n,e,z⟩ := acyclic_quot ((i-b).toNat+1) a l g (by omega)
  refine ⟨_,n,c.ker.closed_ι.qi_iff.mpr ?_⟩
  exact (c.ses_ker e).triangle.les.isIso_iff.mpr z

end DNoeth
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
