module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Represent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Timed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Shiny

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Fast13.DecorTransfer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.StrictExtension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SplitSquare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Removals.RemovalsContract

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open BSD.P3.Stars BSD.SharedCat

namespace BSD.P6.Gear.DyeImpl

variable {I G : Type} [Group G] {u : Aster I G → Prop}
  {C : Type*} [Category* C] [Preadditive C] [FDel C]
  {X : Subtype u ⥤ C} {ℓ : ℝ} {bw : I → ℝ} {R : Ink X}

def decor (h : Gleam X R) (s : Shiny X R ℓ bw) : Decor X where
  mark := h.mark
  map_mem := s.map
  comp_mem := h.comp

lemma detects (h : Gleam X R) (s : Shiny X R ℓ bw) (p : Placid X) :
    (decor h s).Detects := by
  intro c k A f hl hr
  have : IsSplitEpi (P3.Stars.arrow X c.leftMeet k.left k.meet) := p.split _ rfl rfl
  let sq := SplitSquare.ofIsPullback (p.pullback c k)
  exact h.detect f (s.map _) (s.map _) ⟨_,_,sq.total⟩ hl hr

lemma multipatch (h : Gleam X R) (s : Shiny X R ℓ bw)
    (A : Subtype u) (w : Swatch I) (onA : w.On A.val) :
    ∃ f, R A A f ∧ Del 0 f ∧ ∀ B (t : Trim A.val B.val), ∃ g,
      let r : X.obj A ⟶ X.obj B := X.map (homOfLE t.le)
      f ≫ r = r ≫ g ∧ (w.Inside B.val → g = 𝟙 _) ∧ (w.Miss B.val → g = 0) := by
  classical
  obtain ⟨keys,b⟩ := w
  induction keys using Finset.induction_on with
  | empty =>
    have rid := s.map (𝟙 A); rw [X.map_id] at rid
    refine ⟨𝟙 _,rid,Del.id _,fun B t => ⟨𝟙 _,(Category.id_comp _).trans (Category.comp_id _).symm,
      fun _ => rfl, fun ⟨i,hi,_⟩ => (Finset.notMem_empty i hi).elim⟩⟩
  | @insert i k _ ih =>
    obtain ⟨f,rf,df,hf⟩ := s.flash A i (onA i (Finset.mem_insert_self ..))
      _ _ _ (b i).lt (b i).margin_pos
    obtain ⟨g,rg,dg,hg⟩ := ih (fun j hj => onA j (Finset.mem_insert_of_mem hj))
    refine ⟨_,h.comp rf rg,df.comp_zero dg,fun B t => ?_⟩
    obtain ⟨f',ef,if',mf⟩ := hf B t
    obtain ⟨g',eg,ig,mg⟩ := hg B t
    refine ⟨f' ≫ g',?_,?_,?_⟩
    · rw [Category.assoc,eg,← Category.assoc,ef,Category.assoc]
    · intro inn
      rw [if' (inn i (Finset.mem_insert_self ..)),Category.id_comp]
      exact ig (fun j hj => inn j (Finset.mem_insert_of_mem hj))
    · rintro ⟨j,hj,m⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [mf m,zero_comp]
      · rw [mg ⟨j,hj,m⟩,comp_zero]

lemma tests [LinearOrder I] [HasFiniteBiproducts C] (h : Gleam X R) (s : Shiny X R ℓ bw)
    (p : Placid X) :
    (decor h s).Tests ℓ bw where
  detects := detects h s p
  patches A w hi := by
    obtain ⟨f,r,d,e⟩ := multipatch h s A w hi
    refine ⟨f,r,d,fun B t => ?_⟩
    obtain ⟨g,eq,i,m⟩ := e B t
    exact ⟨fun k => by rw [eq,i k,Category.comp_id], fun k => by rw [eq,m k,comp_zero]⟩
  insert := by
    intro J e b T X t ht
    obtain ⟨r,hr⟩ := s.undo e b
    exact r.contractible (by linarith) (fun _ _ _ i => ht _ _ _ (hr i).1 (hr i).2)


variable [LinearOrder I] [HasFastSums C]

lemma lifted (h : Gleam X R) (s : Shiny X R ℓ bw)
    {Y : Subtype u ⥤ FKar C} (e : X ⋙ FKar.of C = Y)
    (p : Placid Y) :
    ∃ d : Decor Y, d.Tests ℓ bw ∧
      ∀ {A B} (f : X.obj A ⟶ X.obj B),
        (eqToIso e).inv.app A ≫ (FKar.of C).map f ≫ (eqToIso e).hom.app B ∈ d.mark A B →
          R A B f := by
  subst e
  refine ⟨_,tests (Ink.push_gleam _ h) (Ink.push_shiny _ s) p,?_⟩
  intro A B f
  change Ink.push (FKar.of C) R A B (𝟙 _ ≫ (FKar.of C).map f ≫ 𝟙 _) → _
  erw [Category.comp_id,Category.id_comp,Ink.push_map]
  exact id

public theorem dyed {d : Base I G} (hp : Stage d ℓ u) (hx : Fast12 X ℓ bw)
    (h : Gleam X R) (s : Shiny X R ℓ bw) :
    ∃ t : Scene d X, t.Productive ℓ bw R := by
  obtain ⟨Y,hy,e⟩ := (hx.map (FKar.of C)).strict13 hp
  let t : Scene d X := ⟨hp.domain,Y,hy.fastPlacid.placid,⟨eqToIso e.symm⟩⟩
  obtain ⟨D,hd,hf⟩ := lifted h s e.symm (t.placid.restrict _)
  refine ⟨t,Scene.productive_relation (fun i j f => f ∈ D.mark i j) hf ?_⟩
  intro k A B firm T

  obtain ⟨S,g⟩ := hy.decor_split hp D hd A firm.1 0 k (by rw [sub_zero]; exact firm.2)
  obtain ⟨f,a,b,hf⟩ := g B T
  exact ⟨S,f,a,b,fun n i j => hf.mem n i j⟩

end BSD.P6.Gear.DyeImpl

end OAI.NumberTheory.BirchSwinnertonDyer
