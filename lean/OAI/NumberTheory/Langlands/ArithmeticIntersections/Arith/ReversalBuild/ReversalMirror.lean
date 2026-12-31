module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalBuild.ReversalProtoTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Segment
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval

/-!
# From a segment-spanning reversal on forms to a reversal
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalBuild

open scoped Ac

variable {R : Arith}

section

open bip

variable {C : Ac} [Abel C] {X Y : C}

theorem onto (q : Sq X Y) : snd.push q.rel = ⊤ :=
  top_unique fun y _ => by
    obtain ⟨x, h⟩ := q.exists_has y
    exact ⟨pair x y, h, snd_pair ..⟩

theorem single (q : Sq X Y) : inr.pull q.rel = ⊥ :=
  bot_unique fun y h => by
    rw [Mor.mem_pull] at h
    exact q.single (x := 0) (by simpa only [pair, Mor.map_zero, zero_add]) (by simp [pair])

theorem hi (q : Sq X Y) : q.hi = fst.push q.rel := by
  simp [Sq.hi, Sq.pull]

theorem lo (q : Sq X Y) : q.lo = inl.pull q.rel :=
  Sb.ext fun x => by
    rw [Sq.mem_lo, Mor.mem_pull]
    simp only [Sq.has, pair, Mor.map_zero, add_zero]

def makeSq (U : Sb (bip X Y)) (hs : inr.pull U = ⊥) (ho : snd.push U = ⊤) :
    Sq X Y where
  rel := U
  single := by
    intro x y z h k
    apply sub_eq_zero.mp
    change y - z ∈ (⊥ : Sb Y)
    rw [← hs, Mor.mem_pull]
    simpa [pair] using U.sub_mem h k
  onto y := by
    obtain ⟨p, hp, rfl⟩ : y ∈ snd.push U := by rw [ho]; trivial
    exact ⟨fst.act p, by simpa⟩

variable [Abel C.op] {X Y : C.op} (q : Sq X Y)

def hop : Sq X.unop Y.unop :=
  makeSq q.rel.unop
    ((Sb.unop_push snd q.rel).symm.trans (by rw [onto, Sb.unop_top]))
    ((Sb.unop_pull inr q.rel).symm.trans (by rw [single, Sb.unop_bot]))

theorem hi_hop : (hop q).hi = q.lo.unop := by
  rw [hi, lo, Sb.unop_pull]; rfl

theorem lo_hop : (hop q).lo = q.hi.unop := by
  rw [lo, hi, Sb.unop_push]; rfl

end

/-- The segment facts we'll use from the envelope development. -/
structure Segments (R : Arith) : Prop where
  unique {X Y : R.G} (L : Form X) (M N : Form Y) (q : Sq X Y) :
    L.Segment M q → L.Segment N q → M = N
  realizes {X Y : R.G} (L : Form X) (q : Sq X Y) :
    L.d q.lo ≠ ⊥ → L.d q.hi ≠ ⊥ → ∃ M, L.Segment M q

variable {S : (opGen R.toGen).Over}

structure Mirror (S : (opGen R.toGen).Over) where
  flip (X : R.G.op) : Form X.unop → Form (R := S.toArith) X
  d_flip {X : R.G.op} (L : Form X.unop) (U : Sb X) :
    (flip X L).d U = L.d U.unop - L.d ⊤
  Integral_flip {X Y : R.G.op} (L : Form X.unop) (M : Form Y.unop) (f : Mor X Y) :
    (flip X L).Integral (flip Y M) f ↔ M.Integral L f.unop
  plus {X Y : R.G.op} (L : Form X.unop) (M : Form Y.unop) :
    flip (bip X Y) (L.bip M) = (flip X L).bip (flip Y M)
  tensor {X Y : R.G.op} (L : Form X.unop) (M : Form Y.unop) :
    flip (X ⊗ₒ Y) (L.tensor M) = (flip X L).tensor (flip Y M)
  unit : flip (tUnit R.G.op) R.unit.form = S.toArith.unit.form
  interval {Y} (N : Form (R := S.toArith) Y) :
    ∃ X L, (flip X L).Interval N

namespace Mirror

open CategoryTheory.Langlands

variable (m : Mirror S) {X Y : R.G.op}

theorem deg_flip (L : Form X.unop) : (m.flip X L).deg = -L.deg := by
  apply EReal.coe_injective
  rw [← Form.d_top, d_flip, Sb.unop_top, Form.d_top]
  simp

theorem ne_bot (L : Form X.unop) (U : Sb X) :
    (m.flip X L).d U ≠ ⊥ ↔ L.d U.unop ≠ ⊥ := by
  rw [d_flip, Form.d_top, sub_eq_add_neg, EReal.add_ne_bot_iff]; simp

theorem segment (q : Sq X Y) (L : Form X.unop) (M : Form Y.unop)
    (h : L.Segment M (hop q)) : (m.flip X L).Segment (m.flip Y M) q where
  rat := by
    erw [← m.plus, ne_bot]
    exact h.rat
  left := by
    erw [← m.plus, d_flip, d_flip]
    change (L.bip M).d (hop q).rel - (L.bip M).d ⊤ = _
    rw [h.right, lo_hop, Form.d_top, Form.d_top, Form.d_top, Form.deg_bip]
    rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← EReal.coe_neg, ← EReal.coe_add]
    congr 2
    ring
  right := by
    erw [← m.plus, d_flip, d_flip, Form.d_top (m.flip Y M), deg_flip]
    change (L.bip M).d (hop q).rel - (L.bip M).d ⊤ = _
    rw [h.left, hi_hop, Form.d_top, Form.d_top, Form.deg_bip]
    simp only [sub_eq_add_neg, ← EReal.coe_neg, add_assoc, ← EReal.coe_add, neg_add]

theorem surjective (hr : Segments R) (hs : Segments S.toArith) :
    Function.Surjective (m.flip Y) := by
  intro N
  obtain ⟨X, L, q, h⟩ := m.interval N
  have hl : (m.flip X L).d q.hi ≠ ⊥ := h.left ▸ h.rat
  have hk : (m.flip X L).d q.lo ≠ ⊥ :=
    (EReal.add_ne_bot_iff.mp (h.right ▸ h.rat)).1
  rw [ne_bot] at hl hk
  obtain ⟨M, e⟩ := hr.realizes L (hop q) (lo_hop q ▸ hl) (hi_hop q ▸ hk)
  exact ⟨M, hs.unique _ _ _ q (m.segment q L M e) h⟩

theorem injective : Function.Injective (m.flip X) := by
  intro L M h
  apply le_antisymm
  · rw [Form.le_iff]
    apply (m.Integral_flip (X := X) (Y := X) M L (aid X)).mp
    rw [h]
    exact Form.integral_aid _
  · rw [Form.le_iff]
    apply (m.Integral_flip (X := X) (Y := X) L M (aid X)).mp
    rw [h]
    exact Form.integral_aid _

@[instance_reducible] def opF (C : Ac) : Contra C C.op where
  obj X := X.op
  map f := f.op
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

@[instance_reducible] def opMon (C : Ac) [Tensor C] : (opF C).Monoidal where
  mul _ _ := .refl _
  unit := .refl _
  mul_nat f g := by
    change aid _ ≫ₐ f ⊗ₐ g = f ⊗ₐ g ≫ₐ aid _
    simp
  assoc X Y Z := by
    let a := (tAssoc X Y Z).inv
    change (a ≫ₐ aid _) ≫ₐ aid _ ⊗ₐ aid _ = (aid _ ≫ₐ aid _ ⊗ₐ aid _) ≫ₐ a
    simp
  braid X Y := by
    let b := (tBraid X Y).inv
    change b ≫ₐ aid _ = aid _ ≫ₐ b
    simp
  lunit X := by
    let l := (tLUnit X).inv
    change (l ≫ₐ aid _) ≫ₐ aid _ ⊗ₐ aid _ = l
    simp
  runit X := by
    let r := (tRUnit X).inv
    change (r ≫ₐ aid _) ≫ₐ aid _ ⊗ₐ aid _ = r
    simp

@[instance_reducible] def opUnit (C : Ac) : AntiUnit (opF C) (opF C.op) where
  app _ := .refl _
  natural f := by
    change f ≫ₐ aid _ = aid _ ≫ₐ f
    simp

theorem respects (C : Ac) [Tensor C] : (opUnit C).Respects (opMon C) (opMon C.op) where
  unit := Mor.seq_aid (aid (tUnit C))
  mul X Y := by
    change aid X ⊗ₐ aid Y ≫ₐ aid _ ≫ₐ aid _ = aid _
    simp

theorem fit (A : R.Bundle) (M : Form A.gen) (h : A.form = M) :
    A.Fits M.rep (.refl _) := h ▸ ⟨A.integral_toRep, A.integral_ofRep⟩

@[instance_reducible] def forward : ReverseHalf R S.toArith where
  g := opF R.G
  mon := opMon R.G
  rank _ := rfl
  frame A := (m.flip A.gen.op A.form).represented.choose
  integral' A B f :=
    (m.Integral_flip (X := B.gen.op) (Y := A.gen.op) B.form A.form f.op).trans
      (Bundle.integral_form A B f)
  deg' A := (m.deg_flip (X := A.gen.op) A.form).trans (congrArg Neg.neg A.deg_form)
  fits_unit' := fit _ _ m.unit.symm
  fits_mul' A B := by
    change ((m.flip A.gen.op A.form).rep.tensor (m.flip B.gen.op B.form).rep).Fits
      (m.flip (A.gen.op ⊗ₒ B.gen.op) (A.tensor B).form).rep (.refl _)
    apply fit
    exact ((m.tensor (X := A.gen.op) (Y := B.gen.op) A.form B.form).symm.trans
      (congrArg (m.flip _) (A.tensor_form B)))

variable (u : ∀ Z : R.G.op, Form (R := S.toArith) Z → Form Z.unop)
  (hu : ∀ Z N, m.flip Z (u Z N) = N)

include hu in
theorem unflip (L : Form X.unop) : u X (m.flip X L) = L :=
  m.injective (hu _ _)

include hu in
theorem tensor_u (L : Form (R := S.toArith) X) (N : Form (R := S.toArith) Y) :
    u (X ⊗ₒ Y) (L.tensor N) = (u X L).tensor (u Y N) := by
  apply m.injective (X := X ⊗ₒ Y)
  rw [m.tensor, hu, hu, hu]

@[instance_reducible] def back : ReverseHalf S.toArith R where
  g := opF R.G.op
  mon := opMon R.G.op
  rank _ := rfl
  frame A := (u A.gen A.form).represented.choose
  integral' A B f := by
    have h := m.Integral_flip (u A.gen A.form) (u B.gen B.form) f
    rw [hu, hu] at h
    exact h.symm.trans (Bundle.integral_form A B f)
  deg' A := by
    have h := m.deg_flip (u A.gen A.form)
    rw [hu, Bundle.deg_form] at h
    rw [h, neg_neg]; rfl
  fits_unit' := fit R.unit _ (m.injective (m.unit.trans (hu _ _).symm))
  fits_mul' A B :=
    fit ((u A.gen A.form).rep.tensor (u B.gen B.form).rep)
      (u (A.tensor B).gen (A.tensor B).form)
      ((m.tensor_u u hu (X := A.gen) (Y := B.gen) A.form B.form).symm.trans
        (congrArg (u (A.tensor B).gen) (A.tensor_form B)))

include hu in
theorem reversal : Nonempty (Reversal R S.toArith) :=
  ⟨{ toReverseHalf := m.forward
     back := m.back u hu
     ret := {
       iso := opUnit R.G
       respects := respects R.G
       fits' A :=
         fit A (u A.gen.op (m.flip A.gen.op A.form).rep.form)
           ((m.unflip u hu (X := A.gen.op) A.form).symm.trans
             (congrArg (u A.gen.op) (m.flip A.gen.op A.form).form_rep.symm)) }
     coret := {
       iso := opUnit R.G.op
       respects := respects R.G.op
       fits' A :=
         fit A (m.flip A.gen (u A.gen A.form).rep.form)
           ((hu A.gen A.form).symm.trans
             (congrArg (m.flip A.gen) (u A.gen A.form).form_rep.symm)) }
     tri' _ := rfl
     cotri' _ := rfl }⟩

include m in
theorem reversal_of_segments (hr : Segments R) (hs : Segments S.toArith) :
    Nonempty (Reversal R S.toArith) :=
  m.reversal (fun _ M => (m.surjective hr hs M).choose)
    (fun _ M => (m.surjective hr hs M).choose_spec)

end Mirror
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalBuild
