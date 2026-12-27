module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Generator
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Baer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Ops

/-!
Noetherian subcomplexes cover every box. Likewise for graded
subobjects, even with a fixed single-degree constraint (allowing
the Baer test to reduce to noetherian sheaves in degree zero).
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open CategoryTheory Plate

variable {X Y : Land} {A B : Box X} {i : ℤ}

namespace Noeth

protected theorem prod (a : Noeth A) (b : Noeth B) : Noeth (A.prod B) :=
  a.of_exact b (Box.prod.ses A B).exact

protected theorem raise (a : Noeth A) (i) : Noeth (A.raise i) :=
  a.of_epic (A.bij_raiser i).epic

theorem map {S : A.Sub} (n : Noeth S.sub)
    {u : A.raw B} (d : u.Closed i) : Noeth (S.map d).sub := by
  refine (n.range (d.comp S.closed_ι)).smaller_sub ?_
  rintro x _ ⟨a,h,rfl⟩
  exact ⟨⟨a,h⟩,rfl⟩

end Noeth

/-- A homogeneous germ lies in a noetherian graded subsheaf
concentrated in its degree. -/
theorem noeth_stalk_single (x : X.Pt) (t : A.stalk x)
    (d : (A.stalk x).Deg i t) :
    ∃ S : A.asGraded.Sub, Noeth S.sub ∧ S.sub.RawSingle i ∧ t ∈ S x := by
  revert t x
  apply A.germ_ind_sep i
  intro Y f hf _ s ds y
  have p : PureValues f s := fun y => ⟨_,sec.deg_iff.mp ds y⟩
  refine ⟨_,p.noeth hf,?_,p.mem hf y⟩
  have h := AddSpan.le f s (fun x => (A.stalk x).slice i) (sec.deg_iff.mp ds)
  intro x t
  exact DG.Sub.dg_deg.mpr (h x t.2)

/-- Noetherian sheaves in degree zero generate. -/
theorem noeth_germGen : GermGen (fun G : Box X => Noeth G ∧ G.RawSingle 0) := by
  intro A x i t d
  obtain ⟨S,n,s,h⟩ := noeth_stalk_single x t d
  refine ⟨_, ⟨n.raise (-i),by simpa using s.raise (-i)⟩,
    A.ofGraded.comp (S.ι.comp (S.sub.lower (-i))),?_,⟨t,h⟩,rfl⟩
  simpa using raw.deg_comp A.deg_ofGraded (raw.deg_comp S.closed_ι.deg (S.sub.closed_lower (-i)).deg)

theorem of_baer_noeth {I : Box X}
    (h : ∀ G, Noeth G → G.RawSingle 0 → BaerTest I G) : I.Inj :=
  of_baer _ (fun _ n => n.2) noeth_germGen (fun _ n => h _ n.1 n.2)

/-- Adjoin d of a graded subsheaf and obtain a subcomplex. -/
theorem adjoin_d {S : A.asGraded.Sub} (n : Noeth S.sub) :
    ∃ T : A.Sub, Noeth T.sub ∧ S ≤ T.bare := by
  let d := Noeth.closed_grade A.closed_differential.deg
  let P := S ⊔ S.map d
  have diff (x) (t) (m : t ∈ P x) : (A.stalk x).d t ∈ P x := by
    obtain ⟨a,h,_,⟨b,_,rfl⟩,rfl⟩ := DG.Sub.mem_sup.mp m
    change (A.stalk x).d (a + (A.stalk x).d b) ∈ _
    rw [map_add,DG.d_d,add_zero]
    exact (show S.map d ≤ P from le_sup_right) x ⟨a,h,rfl⟩
  exact ⟨P.rearm diff,n.sup (n.map d), show S ≤ P from le_sup_left⟩

theorem noeth_stalk (x : X.Pt) (t : A.stalk x) :
    ∃ S : A.Sub, Noeth S.sub ∧ t ∈ S x := by
  induction t using DG.induction with
  | deg _ t d =>
    obtain ⟨_,n,_,h⟩ := noeth_stalk_single x t d
    obtain ⟨_,m,e⟩ := adjoin_d n
    exact ⟨_,m,e x h⟩
  | add _ _ h k =>
    obtain ⟨_,n,h⟩ := h
    obtain ⟨_,m,k⟩ := k
    exact ⟨_,n.sup m,DG.Sub.mem_sup.mpr ⟨_,h,_,k,rfl⟩⟩

/-- Noetherian subboxes form a directed set. -/
def Pieces (A : Box X) : Set A.Sub := { S | Noeth S.sub }

instance : Nonempty (Pieces A) := ⟨⟨_,Noeth.sub_bot _⟩⟩

theorem directed_pieces (A : Box X) : Directed (· ≤ ·) (Subtype.val : Pieces A → _) :=
  fun a b => ⟨⟨_,Noeth.sup a.2 b.2⟩,le_sup_left,le_sup_right⟩

/-- A map from a noetherian box into a pullback lands
in a noetherian piece from downstairs. -/
theorem Noeth.range_piece {B : Box Y} (n : Noeth A) (f : X ⟶ Y)
    (u : A.raw (Box.pull f B)) :
    ∃ S : B.Sub, Noeth S.sub ∧ ∀ x t, u x t ∈ S (f x) := by
  obtain ⟨S,h⟩ := n.range_one u (fun S : Pieces B => S.1.pull f)
    ((directed_pieces _).mono_comp _ (g := Sub.pull f) (fun _ _ e => Sub.pull_mono f e)) (by
      intro x t
      obtain ⟨_,n,h⟩ := noeth_stalk (f x) (u x t)
      exact ⟨⟨_,n⟩,h⟩)
  exact ⟨_,S.2,h⟩

theorem Noeth.factor {B : Box Y} (n : Noeth A) (f : X ⟶ Y)
    {u : A.raw (Box.pull f B)} (d : u.Closed i) :
    ∃ S : B.Sub, Noeth S.sub ∧ ∃ v : A.raw (Box.pull f S.sub),
      v.Closed i ∧ (rp f S.ι).comp v = u := by
  obtain ⟨S,m,h⟩ := n.range_piece f u
  have j := S.closed_ι.rp f
  have b : (rp f S.ι).Monic := fun x => S.monic_ι (f x)
  obtain ⟨v,rfl⟩ := b.exists_lift j.deg u (fun x t => ⟨⟨_,h x t⟩,rfl⟩)
  exact ⟨_,m,v,b.closed j (d.cast (zero_add _).symm),rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
