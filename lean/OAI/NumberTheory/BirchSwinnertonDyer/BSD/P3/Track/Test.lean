module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Fan

/-! # Cofinal tests for shift compatibility

For a system with monic increases, relations between shift
extensions are already forced by a cofinal subsystem.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track
open P2 SharedCat _root_.CategoryTheory CategoryTheory

attribute [local instance 2000] Preorder.smallCategory

variable {I J K : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  [Finite K] [LinearOrder K]
  {T U V : Type*} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [PartialOrder U] [IsOrderedAddMonoid U]
  [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V]
  {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]
  {X : Sh I T C} {Y : Sh J U D} {Z : Sh K V E}

@[expose] def Rigid (X : Sh I T C) : Prop :=
  ∀ {x x' : T} (i : x ⟶ x'), Mono ((Γ X).map i)

section
variable {F : C ⥤ D} {τ : TMap T U} (S : Txn F τ X Y) {d : T} {e : U}

theorem cofinal_rel (r : Rigid Y) {f : Sat X X d} {g : Sat Y Y e}
    (fee : Txn.Fee τ τ d e)
    (h : ∀ x, ∃ y ≥ x,
      F.map (f.Γ.app y (y+d) le_rfl) ≫ (S.app (y+d)).hom =
        (S.app y).hom ≫ g.Γ.app (τ y) (τ (y+d)) (fee le_rfl)) :
    S.Rel S f g := by
  refine .mk' fee (fun x => ?_)
  obtain ⟨y,i,u⟩ := h x
  have j : x+d ≤ y+d := by gcongr
  have := r (homOfLE (τ.monotone j))
  rw [← cancel_mono ((Γ Y).map (homOfLE (τ.monotone j))),Category.assoc,Category.assoc,
    ← S.naturality j,← Category.assoc,← Functor.map_comp,Sat.post,Sat.post,
    ← f.Γ.pre (homOfLE i) le_rfl, Functor.map_comp,Category.assoc,u, ← Category.assoc,
    S.naturality, Category.assoc,Sat.pre]

structure Determining (S : Txn F τ X Y) : Prop where
  rigid : Rigid Y
  high : ∀ y, ∃ x, y ≤ τ x
  ext : ∀ {d} {g g' : Sat Y Y d}, g.Γ = g'.Γ → g = g'

namespace Determining
variable {S} (D₀ : Determining S)
include D₀

theorem unique {f : Sat X X d} {g g' : Sat Y Y e}
    (r : S.Rel S f g) (r' : S.Rel S f g') : g = g' := by
  refine D₀.ext (Sat.ext fun x y h => ?_)
  obtain ⟨t,u⟩ := D₀.high (y-e)
  have ux := (le_sub_iff_add_le.mpr h).trans u
  have i := r.fee (le_refl (t+d))
  have j := (sub_le_iff_le_add.mp u).trans i
  have := D₀.rigid (homOfLE j)
  rw [← cancel_mono ((Γ Y).map (homOfLE j)),Sat.post,Sat.post,
    ← g.Γ.pre (homOfLE ux) i, ← g'.Γ.pre (homOfLE ux) i]
  congr 1
  rw [← cancel_epi (S.app t).hom,r.comm t (t+d) le_rfl |>.symm,r'.comm t (t+d) le_rfl]

theorem commute {d' e'} {f : Sat X X d} {g : Sat Y Y e}
    {f' : Sat X X d'} {g' : Sat Y Y e'}
    (r : S.Rel S f g) (r' : S.Rel S f' g') (h : f.Commutes f') :
    g.Commutes g' := by
  apply D₀.unique (r.comp r')
  rw [h]
  exact (r'.comp r).relax _ _ (r.comp r').fee

theorem transfer [F.Additive]
    {P : Type*} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    {M : Type*} [Category* M] [Preadditive M] {W : P ⥤ M}
    {r : P → T} {s : P → U}
    {f : ∀ {p}, Sat W W p → Sat X X (r p)}
    {g : ∀ {p}, Sat W W p → Sat Y Y (s p)}
    (fee : ∀ p, τ.lin (r p) = s p)
    (h : Sat.Transfer.Laws (τ := r) f)
    (k : ∀ {p} (x : Sat W W p), S.Rel S (f x) (g x)) :
    Sat.Transfer.Laws (τ := s) g where
  mono _ _ u := by rw [← fee,← fee]; exact τ.lin.monotone' (h.mono u)
  zero_le := by simpa [fee] using τ.lin.monotone' h.zero_le
  add_le p q := by simpa [fee] using τ.lin.monotone' (h.add_le p q)
  relax _ x := by
    apply D₀.unique (k _)
    rw [h.relax]
    exact (k x).relax _ _ (Txn.fee_iff.mpr (fee _).ge)
  add x y := by
    apply D₀.unique (k _)
    rw [h.add]
    exact (k x).add (k y)
  id := by
    apply D₀.unique (k _)
    rw [h.id]
    exact (Txn.Rel.id S).relax _ _ (Txn.fee_iff.mpr (fee _).ge)
  comp x y := by
    apply D₀.unique (k _)
    rw [h.comp]
    exact ((k x).comp (k y)).relax _ _ (Txn.fee_iff.mpr (fee _).ge)

end Determining
end

variable [HasVectors C] [HasVectors D] [HasVectors E]

@[expose] def Sample [VectorSpan C] (s : Set (Pt X)) (d : T) : Prop :=
  ∀ x, ∃ y ≥ x,
    Concentrated X y ∧ Vec.Span {v | Pt.mk y v ∈ s} ∧
    Vec.Spanned ((Γ X).obj (y+d))

section
variable {F : C ⥤ D} {τ : TMap T U} (S : Txn F τ X Y) [Vec.Push F]
  {d : T} {e : U} {f : Sat X X d} {g : Sat Y Y e}

theorem match_pt (h : τ.lin d = e) (k : S.Rel S f g) (x : Pt X) :
    g.pt (S.pt x) = S.pt (f.pt x) :=
  Pt.eq_of_le (k.pt x) (by simp [τ.add,h])

variable [VectorSpan C] [VectorSpan D] [Vec.SpanPush F]

theorem rel_sample (r : Rigid Y) (fee : τ.lin d = e)
    {s : Set (Pt X)} (hs : Sample s d)
    (h : ∀ x ∈ s, g.pt (S.pt x) ≤ S.pt (f.pt x)) :
    S.Rel S f g := by
  refine cofinal_rel S r (Txn.fee_iff.mpr fee.ge) fun x => ?_
  obtain ⟨y,hy,-,a,b⟩ := hs x
  refine ⟨y,hy,(a.push F).ext (((b.push F).iso (S.app _)).spanned) ?_⟩
  rintro _ ⟨v,hv,rfl⟩
  rw [Vec.ap_comp,Vec.ap_comp,Vec.push_ap]
  obtain ⟨_,t⟩ := g.pt_le_iff.mp (h ⟨y,v⟩ hv)
  exact t.symm

theorem sample_image (high : ∀ y, ∃ x, y ≤ τ x) (fee : τ.lin d = e)
    {s : Set (Pt X)} (hs : Sample s d) :
    Sample (S.pt '' s) e := by
  intro y
  obtain ⟨x,hx⟩ := high y
  obtain ⟨z,xz,c,a,b⟩ := hs x
  refine ⟨τ z,hx.trans (τ.monotone xz),S.conc c,?_,?_⟩
  · apply ((a.push F).iso (S.app z)).mono
    rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨⟨z,v⟩, hv, rfl⟩
  · rw [← fee, ← τ.add]
    exact ((b.push F).iso (S.app _)).spanned

end

section
variable {μ : BiAdd C D E} [Vec.Prod μ] {τ : TMap₂ T U V} (S : Stack μ τ X Y Z)
  {d : T} {e : V} {f : Sat X X d} {g : Sat Z Z e}

theorem stack_match (x : Pt X) (y : Pt Y) (c : Concentrated Y y.deg)
    (h : (S.right c).Rel (S.right c) f g) :
    g.pt (S.pt x y) ≤ S.pt (f.pt x) y := by
  rw [g.pt_le_iff]
  refine ⟨h.fee le_rfl,?_⟩
  have a := h.comm x.deg (x.deg+d) le_rfl
  rw [Stack.right_app,Stack.right_app] at a
  have b := congrArg (fun t => Vec.ap t (Vec.prod μ x.val y.val)) a
  dsimp only at b
  erw [Vec.ap_comp,Vec.ap_comp] at b
  erw [Vec.prod_ap μ x.val y.val,Vec.ap_id] at b
  exact b.symm

variable [VectorSpan C] [VectorSpan D] [VectorSpan E] [Vec.SpanProd μ]

theorem stack_sample (r : Rigid Z) (fee : τ.lin₁ d = e)
    {s : Set (Pt X)} (hs : Sample s d) {t : Set (Pt Y)} (ht : Sample t 0)
    (h : ∀ x ∈ s, ∀ y ∈ t, g.pt (S.pt x y) ≤ S.pt (f.pt x) y)
    {u} (c : Concentrated Y u) :
    (S.right c).Rel (S.right c) f g := by
  obtain ⟨y,uy,cy,b,-⟩ := ht u
  apply S.rel_right_of_ge r c cy uy
  refine cofinal_rel _ r (Txn.fee_iff.mpr fee.ge) fun x₀ => ?_
  obtain ⟨x,i,-,a,v⟩ := hs x₀
  refine ⟨x,i,?_⟩
  rw [Stack.right_app,Stack.right_app]
  refine (a.prod b μ).ext (((v.prod b μ).iso (S.app _ y)).spanned) ?_
  rintro _ ⟨p,hp,q,hq,rfl⟩
  erw [Vec.ap_comp,Vec.ap_comp,Vec.prod_ap μ p q,Vec.ap_id]
  obtain ⟨_,w⟩ := g.pt_le_iff.mp (h ⟨x,p⟩ hp ⟨y,q⟩ hq)
  exact w.symm

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track
