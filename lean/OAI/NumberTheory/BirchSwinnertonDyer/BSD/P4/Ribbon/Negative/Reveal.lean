module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Negative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Table.Stake
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.AbsoluteCell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SliceExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Restrict.Concord

/-!
# Negative insertion and detection

At any support containing the axes, take any diagram tagged as
sections or bands of the negative cube. Absolute exactness below
top; read detects top into a sufficiently long band *at any
place*.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat

namespace P4.Ribbon.Negative
open Log _root_.HomologicalComplex HomologicalComplex

variable {C : Context} {ι : Type} {J : Finset ι}
variable {X : Corners J → Ribbon} {f : ι → ℝ} (h : Negative X f)
variable (hx : ∀ s, (X s).Valid C)
variable {S : Subring C.R.A} {A : Type*} [Category* A]
variable (F : RawOver S ⥤ A) (Y : Subsets J ⥤ A)

structure TagE (a : Wide.Pole (Place ℚ)) where
  hi : ∀ s, ((X s).wide C).High a
  tag : ∀ s, Tag F (Y.obj s) (((X s).wide C).E a)
  moves : ∀ ⦃s t⦄ (g : s ⟶ t), (tag s).Travels (tag t)
    (Y.map g) (((h.static hx).E a hi).map g)

structure TagB (v : Place ℚ) (k l : ℝ) where
  tag : ∀ s, Tag F (Y.obj s) ((((X s).wide C).band v).B k l)
  moves : ∀ ⦃s t⦄ (g : s ⟶ t), (tag s).Travels (tag t)
    (Y.map g) (((h.static hx).B v k l).map g)


variable {F Y}

section transfer

variable {P : Type*} [Category* P] [Preadditive P] [HasFiniteBiproducts P]
variable {I K : Type} [Preorder I] [Preorder K]

private structure Mark (F : RawOver S ⥤ A) (g : P ⥤ RawOver S)
    (z : K ⥤ P) (Y : K ⥤ A) where
  tag : ∀ k, Tag F (Y.obj k) (g.obj (z.obj k)).raw
  moves : ∀ ⦃i j⦄ (a : i ⟶ j), (tag i).Travels (tag j) (Y.map a) (g.map (z.map a)).raw

variable {g : P ⥤ RawOver S} {y y' : K ⥤ A}

private def Mark.align {z : K ⥤ P} (m : Mark F g z y) :
    y ≅ z ⋙ g ⋙ F :=
  NatIso.ofComponents (fun k => (m.tag k).chart) (fun a => (m.moves a).comm)

variable [Finite I] [Finite K]

private lemma Mark.absolute [Preadditive A] [HasFiniteBiproducts A] [g.Additive] [F.Additive]
    {z : K ⥤ P} (m : Mark F g z y)
    (d : Cell K) (n) (abs : AbsoluteExactAt (d.cochain z) n) :
    AbsoluteExactAt (d.cochain y) n :=
  (d.absoluteExactAt_map (g ⋙ F) abs).onIso (d.cochainFunctor.mapIso m.align.symm)


private lemma Mark.detect [Abelian A] [g.Additive] [F.Additive]
    {c : Cell I} {d : Cell K} (u : c.Direction d) (z : I ⥤ P)
    (m : Mark F g (u.lo z) y) (m' : Mark F g (u.hi z) y') (φ : y ⟶ y')
    (hw : ∀ k, (m.tag k).Travels (m'.tag k) (φ.app k)
      (g.map ((u.transition z).app k)).raw)
    (n) (abs : AbsoluteExactAt (c.cochain z) n) :
    Mono (homologyMap (d.cochainMap φ) n) := by
  let z' := z ⋙ g ⋙ F
  let e : y ≅ u.lo z' := m.align
  let e' : y' ≅ u.hi z' := m'.align
  have comm : φ ≫ e'.hom = e.hom ≫ u.transition z' := by
    ext k
    exact (hw k).comm
  let H := d.cochainFunctor ⋙ homologyFunctor A _ n
  have : Mono (H.map (u.transition z')) :=
    ((u.cochain_exactAt_iff z' n).mp (c.absoluteExactAt_map (g ⋙ F) abs).exactAt).2
  change Mono (H.map φ)
  have : Mono (H.map φ ≫ H.map e'.hom) := by
    rw [← H.map_comp, comm, H.map_comp]
    infer_instance
  exact mono_of_mono _ (H.map e'.hom)

end transfer


variable (hs : C.inBlock ((X (finish J)).axes C) ≤ S)

include h hx hs in
private lemma exists_table :
    ∃ (W : WX C) (i : W.α), (Glass.clear C.R).live (W.support i) ≤ S ∧
      Nonempty (W.Table X f) := by
  obtain ⟨W,i,cov,e⟩ := (hx (finish J)).block.exists_exact
  have c (s : Corners J) : W.Covers ((X s).axes C) i :=
    cov.mono ((h.toFinish s).live _)
  choose p hp using fun s => (c s).lays (hx s)
  exact ⟨W,i,by rw [e]; exact hs, ⟨⟨h,p,hp⟩⟩⟩

variable {h hx}
variable {a : Wide.Pole (Place ℚ)} {v : Place ℚ} {k l : ℝ}

section
variable {W : WX C}

private abbrev evaluate (i : W.α)
    (hs : (Glass.clear C.R).live (W.support i) ≤ S) : W.vp ⥤ RawOver S :=
  VP.evalOver i ⋙ RawOver.enlarge hs

private lemma TagE.high (e : h.TagE hx F Y a) [Nonempty W.α] (d : W.Table X f) :
    d.deal.High (P2.Ctrl.const _ a) :=
  fun s => ((d.deal.records s).high _).mpr (fun _ => e.hi s)

end

variable (h hx) in
private lemma transfer {s t} (g : s ⟶ t) :
    (h.primal hx).map g = ((X s).wire C).res ((X t).wire C) :=
  (h.primal_restrict g.le).res_eq (hx s) (hx t)


variable [LinearOrder ι]
include hs

section
variable [Preadditive A] [HasFiniteBiproducts A] [F.Additive]

lemma TagE.exact (e : h.TagE hx F Y a) (n : ℤ) (hn : n < J.card) :
    AbsoluteExactAt ((cubeFr J).cochain Y) n := by
  obtain ⟨W,i,sup,⟨d⟩⟩ := h.exists_table hx hs
  have : Nonempty W.α := ⟨i⟩
  refine Mark.absolute (F := F) (g := evaluate i sup)
    ⟨e.tag, ?_⟩ _ n (d.absoluteE (e.high d) n hn)
  intro s t g
  rw [d.deal.E_map]
  refine (e.moves g).congr ?_
  rw [Wide.Static.E_map, Wide.Hom.congr_onE (h.transfer hx g)]
  rfl

lemma TagB.exact (b : h.TagB hx F Y v k l) (n : ℤ) (hn : n < J.card) :
    AbsoluteExactAt ((cubeFr J).cochain Y) n := by
  obtain ⟨W,i,sup,⟨d⟩⟩ := h.exists_table hx hs
  have : Nonempty W.α := ⟨i⟩
  refine Mark.absolute (F := F) (g := evaluate i sup)
    ⟨b.tag, ?_⟩ _ n
    (d.absoluteB (Places.const _ v) (P2.Ctrl.const _ k) (P2.Ctrl.const _ l) n hn)
  intro s t g
  rw [d.deal.B_map]
  refine (b.moves g).congr ?_
  rw [Wide.Static.B_map, Wide.Band.Hom.congr_app (congrArg (·.localMap v) (h.transfer hx g))]
  rfl

end

/-- Detection at the top (or lower), into one band. -/
lemma TagE.detect [Abelian A] [F.Additive] (e : h.TagE hx F Y a) (v : Place ℚ) :
    ∃ l, ∀ k (hk : k = -a v) {Y' : Subsets J ⥤ A}
      (b : h.TagB hx F Y' v k l) (φ : Y ⟶ Y'),
      (∀ s, (e.tag s).Travels (b.tag s) (φ.app s)
        (((X s).wide C).read v l (e.hi s) hk.le)) →
      ∀ n : ℤ, n ≤ J.card → Mono (homologyMap ((cubeFr J).cochainMap φ) n) := by
  obtain ⟨W,i,sup,⟨d⟩⟩ := h.exists_table hx hs
  have : Nonempty W.α := ⟨i⟩
  let V := Places.const W.b.u v
  obtain ⟨L,w⟩ := d.absolutePrism (e.high d) V
  refine ⟨L i, fun k hk {Y'} b φ hw n hn => ?_⟩
  have q : V.get (P2.Ctrl.const _ a) = -P2.Ctrl.const _ k := by
    ext
    simp [V, hk]
  refine Mark.detect (F := F) (g := evaluate i sup) (WX.Deal.ray (cubeFr J)) _
    ⟨e.tag, ?_⟩ ⟨b.tag, ?_⟩ φ ?_ n (w q le_rfl n hn)
  · intro s t g
    rw [d.deal.prism_bottom]
    refine (e.moves g).congr ?_
    rw [Wide.Static.E_map, Wide.Hom.congr_onE (h.transfer hx g)]
    rfl
  · intro s t g
    rw [d.deal.prism_top]
    refine (b.moves g).congr ?_
    rw [Wide.Static.B_map, Wide.Band.Hom.congr_app (congrArg (·.localMap v) (h.transfer hx g))]
    rfl
  · intro s
    rw [d.deal.prism_read (hk := by rw [q, neg_neg])]
    exact hw s

end P4.Ribbon.Negative
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
