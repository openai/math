module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Carpet
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Decor

/-!
# Structural wires

Degree-preserving decorated slot permutations. This includes the
structural isomorphisms, even tensored by other symbols. Hence the
required integrality and movement estimates. Also: the sum
splitting rule and its persistence in tensor context.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting
open OAI.NumberTheory.HeckeWeil AR G C02

namespace Loom

variable {c : Loom} {A B C D : c.studio.Obj} {f : c.studio.Hom A B}

lemma congr_app {g} (e : f = g) (a) : f a = g a := by rw [e]

def Trim (f : c.studio.Hom A B) :=
  ∀ a, Decor (A.pal a) (B.pal a) (f a)

open Wire

/-- Locally carries identical pieces. -/
def Plain (f : c.studio.Hom A B) :=
  ∀ (a) (i : A.shape.Slot a),
    ∃ (τ : Type) (_ : Fintype τ) (l : τ → A.shape.Slot a) (r : τ → B.shape.Slot a)
      (x : Dye c.S (c.g.R a) τ), i ∈ Set.range l ∧
      Dye.Part l x (A.pal a) ∧ Dye.Part r x (B.pal a) ∧
      f a * fwd _ l = fwd _ r

namespace Plain

lemma trim (p : Plain f) (h : c.studio.IsIso f) : Trim f :=
  fun a => Decor.test_plain ⟨h.inv a,congr_app h.inv_comp a,congr_app h.comp_inv a⟩ (p a)

lemma identity (A : c.studio.Obj) : Plain (c.studio.id A) :=
  fun _ i => ⟨_,_,_,_,_,⟨i,rfl⟩,Dye.part_refl _,Dye.part_refl _,Matrix.one_mul _⟩

lemma into_left (p : Plain f) (C : c.studio.Obj) :
    Plain (c.studio.comp (c.studio.inl B C) f) := by
  intro a i
  obtain ⟨_,_,l,r,x,h,hl,hr,e⟩ := p a i
  refine ⟨_,_,l,_,x,h,hl,hr.trans (Dye.pair_left (B.shape.fork C.shape a) _ _),?_⟩
  exact (Matrix.mul_assoc ..).trans ((congrArg (_ * ·) e).trans (fwd_comp ..))

lemma inl (B C : c.studio.Obj) : Plain (c.studio.inl B C) := by
  simpa only [Builder.Preadd.comp_id] using (identity B).into_left C

lemma into_right (p : Plain f) (C : c.studio.Obj) :
    Plain (c.studio.comp (c.studio.inr C B) f) := by
  intro a i
  obtain ⟨_,_,l,r,x,h,hl,hr,e⟩ := p a i
  refine ⟨_,_,l,_,x,h,hl,hr.trans (Dye.pair_right (C.shape.fork B.shape a) _ _),?_⟩
  exact (Matrix.mul_assoc ..).trans ((congrArg (_ * ·) e).trans (fwd_comp ..))

lemma inr (C B : c.studio.Obj) : Plain (c.studio.inr C B) := by
  simpa only [Builder.Preadd.comp_id] using (identity B).into_right C

lemma copair {u : c.studio.Hom A C} {v : c.studio.Hom B C} (p : Plain u) (q : Plain v) :
    Plain (c.studio.copair u v) := by
  intro a i
  rcases (A.shape.fork B.shape a).cover i with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · obtain ⟨_,_,l,r,x,⟨i,rfl⟩,hl,hr,e⟩ := p a i
    refine ⟨_,_,_,r,x,⟨i,rfl⟩,hl.trans (Dye.pair_left (A.shape.fork B.shape a) _ _),hr,?_⟩
    rw [← fwd_comp,← Matrix.mul_assoc]
    exact (congrArg (· * _) (congr_app (c.studio.copair_inl u v) a)).trans e
  · obtain ⟨_,_,l,r,x,⟨i,rfl⟩,hl,hr,e⟩ := q a i
    refine ⟨_,_,_,r,x,⟨i,rfl⟩,hl.trans (Dye.pair_right (A.shape.fork B.shape a) _ _),hr,?_⟩
    rw [← fwd_comp,← Matrix.mul_assoc]
    exact (congrArg (· * _) (congr_app (c.studio.copair_inr u v) a)).trans e

lemma tensor {g : c.studio.Hom C D} (p : Plain f) (q : Plain g) :
    Plain (c.studio.tensor f g) := by
  intro d i
  obtain ⟨a,b,h,i,j,rfl⟩ := A.shape.cat_cover C.shape i
  obtain ⟨_,_,l,r,x,⟨i,rfl⟩,hl,hr,e⟩ := p a i
  obtain ⟨_,_,s,t,y,⟨j,rfl⟩,hs,ht,e'⟩ := q b j
  refine ⟨_,_,_,_,_,⟨(i,j),rfl⟩,
    (hl.tensor (c.g.zip h) hs).trans (Palette.part A.pal C.pal h),
    (hr.tensor (c.g.zip h) ht).trans (Palette.part B.pal D.pal h),?_⟩
  change Ribbon.tensor f g d * fwd _ (fun v => A.shape.cat C.shape h (Prod.map l s v)) =
    fwd _ (fun v => B.shape.cat D.shape h (Prod.map r t v))
  erw [← fwd_comp,← Matrix.mul_assoc,(Ribbon.sec f g h).col,
    Matrix.mul_assoc,← tensor_fwd (c.g.zip h),← tensor_mul,e,e',tensor_fwd,fwd_comp]

end Plain

namespace Trim

lemma tensor {g : c.studio.Hom C D} (h : Trim f) (k : Trim g) :
    Trim (c.studio.tensor f g) := by
  intro d
  refine Decor.pack (A.shape.divides C.shape d) (B.shape.divides D.shape d) ?_
  rintro ⟨⟨a,b⟩,p⟩
  exact ⟨_,_,_,Palette.part A.pal C.pal p,Palette.part B.pal D.pal p,
    (h a).tensor (c.g.zip p) (k b),(Ribbon.sec f g p).col⟩

lemma plusMap {g : c.studio.Hom C D} (h : Trim f) (k : Trim g) :
    Trim (c.studio.plusMap f g) :=
  fun a => Decor.pair (A.shape.fork C.shape a) (B.shape.fork D.shape a) (h a) (k a) _
    (congr_app (c.studio.plusMap_inl f g) a)
    (congr_app (c.studio.plusMap_inr f g) a)

section
variable (A B C : c.studio.Obj)

lemma identity : Trim (c.studio.id A) :=
  fun _ => Decor.one _

lemma braid : Trim (c.studio.braid A B) := by
  intro d
  refine Decor.pack (A.shape.divides B.shape d) (A.shape.revDiv B.shape d) ?_
  rintro ⟨⟨a,b⟩,p⟩
  exact ⟨_,_,_,Palette.part A.pal B.pal p,Palette.part B.pal A.pal (Grading.rev p),
    ⟨Equiv.prodComm ..,fun _ => c.g.twist p,rfl,Dye.tensor_swap ..⟩,
    (Ribbon.braid_sec A.shape B.shape p).col⟩

open Plain

lemma flip : Trim (c.studio.flip A B) :=
  (copair (inr B A) (inl B A)).trim (c.studio.flip_iso A B)

lemma plusAssoc : Trim (c.studio.plusAssoc A B C) :=
  (copair (copair (inl A _) ((inl B C).into_right A))
    ((inr B C).into_right A)).trim (c.studio.plusAssoc_iso A B C)

lemma tailFlip : Trim (c.studio.tailFlip A B C) :=
  (Trim.identity A).plusMap (flip B C)

lemma disLeft : Trim (c.studio.disLeft A B C) :=
  (copair ((Plain.identity A).tensor (inl B C))
    ((Plain.identity A).tensor (inr B C))).trim (c.studio.disLeft_iso A B C)

lemma disRight : Trim (c.studio.disRight A B C) :=
  (copair ((inl A B).tensor (Plain.identity C))
    ((inr A B).tensor (Plain.identity C))).trim (c.studio.disRight_iso A B C)

end
end Trim

variable [RecognitionAPI.{1}] [CutAPI.{1}] [Cell.ExactTheory]

open Ledger

lemma Trim.reg (h : Trim f) (x : c.carpet.Cut A) :
    c.carpet.Reg (c.carpet.map f x) ↔ c.carpet.Reg x :=
  forall_congr' fun a => (h a).reg (x a)

lemma Trim.deg (h : Trim f) (x : c.carpet.Cut A) :
    c.carpet.deg (c.carpet.map f x) = c.carpet.deg x :=
  (tally_deg B.pal (Ledger.map f x)).same (tally_deg A.pal x)
    (fun a => (h a).deg (x a))

lemma Trim.move (h : Trim f) : c.carpet.Move f 0 where
  reg := h.reg
  lip _ _ := by simp [h.deg]

lemma Trim.integral (h : Trim f) : c.carpet.Integral f where
  reg := reg_graph f
  le := by
    have e : c.studio.pair (c.studio.id A) f =
        c.studio.inl A B + c.studio.comp (c.studio.inr A B) f := by
      rw [Builder.Preadd.pair, c.studio.comp_id]
    rw [Carpet.graph,e]
    exact ge_of_eq <|
      (tally_deg (Palette.pair A.pal B.pal)
        (Ledger.map (Ribbon.inl A.shape B.shape + (Ribbon.inr A.shape B.shape).comp f) ⊤)).same
        (tally_deg A.pal ⊤) (fun a => (h a).deg_graph (A.shape.fork B.shape a) Chip.reg_top)

lemma standard (c : Loom) : c.carpet.Standard where
  id A := (Trim.identity A).integral
  flip A B := (Trim.flip A B).integral
  plusAssoc A B C := (Trim.plusAssoc A B C).integral
  tailFlip A B C := (Trim.tailFlip A B C).integral
  braid A B := (Trim.braid A B).integral
  disLeft A B C := (Trim.disLeft A B C).integral
  disRight A B C := (Trim.disRight A B C).integral

lemma plus_apply (x : c.carpet.Cut A) (y : c.carpet.Cut B) (a) :
    c.carpet.plus x y a = Chip.pair (A.shape.fork B.shape a) (x a) (y a) :=
  (Chip.pair_eq _ _ _).symm

lemma plus_reg (x : c.carpet.Cut A) (y : c.carpet.Cut B) :
    c.carpet.Reg (c.carpet.plus x y) ↔ c.carpet.Reg x ∧ c.carpet.Reg y := by
  change (∀ a, (c.carpet.plus x y a).Reg) ↔ _
  simp only [plus_apply]
  exact (forall_congr' fun a => Chip.reg_pair (A.shape.fork B.shape a) (x a) (y a)).trans forall_and

lemma plus_deg {x : c.carpet.Cut A} {y : c.carpet.Cut B}
    (hx : c.carpet.Reg x) (hy : c.carpet.Reg y) :
    c.carpet.deg (c.carpet.plus x y) = c.carpet.deg x + c.carpet.deg y := by
  refine (tally_deg (Palette.pair A.pal B.pal) (c.carpet.plus x y)).same
    ((tally_deg A.pal x).add (tally_deg B.pal y)) ?_
  intro a
  rw [plus_apply]
  exact Chip.deg_pair _ _ _ (hx a) (hy a)

lemma split_of_trim {u : c.studio.Hom A C} {v : c.studio.Hom B C}
    (h : Trim (c.studio.copair u v)) :
    c.carpet.Split u v := by
  have e (x y) :
      c.carpet.block u v x y = c.carpet.map (c.studio.copair u v) (c.carpet.plus x y) := by
    have gc : GaloisConnection (c.carpet.map (c.studio.copair u v))
        (c.carpet.comap (c.studio.copair u v)) :=
      c.carpet.gc _
    unfold Carpet.plus Carpet.block
    rw [gc.l_sup,← c.carpet.map_comp,← c.carpet.map_comp,
      c.studio.copair_inl,c.studio.copair_inr]
  constructor
  · intro x y
    rw [e,h.reg,plus_reg]
  · intro x y hx hy
    rw [e,h.deg,plus_deg hx hy]

lemma sym (c : Loom) : c.carpet.Sym where
  split_ctx H A B := split_of_trim (Trim.disLeft H A B)
  braid_ctx H A B := ((Trim.identity H).tensor (Trim.braid A B)).move

end Loom
end OAI.NumberTheory.BSD.RADCOM.C03.Casting
