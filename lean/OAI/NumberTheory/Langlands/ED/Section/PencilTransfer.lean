module

public import OAI.NumberTheory.Langlands.ED.Section.Lift
import OAI.NumberTheory.Langlands.ED.PencilBasic

/-!
# Transfer between domains

If two fronts generate the same positives, the sections equivalence
relates the two kinds of pencil data, including propagation of
exactness on arrows.

Also: transfer of pencil-shaped exact sequences.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Section

open scoped Ac
open Division Division.Laws

variable {d : Type} [Fintype d] [Division] [Laws] {C : Ac} [Abel C] {R : Ac}
  {J : Deck d C} {D : Set (Width d)}
  {X Y Z : C}

open Mor bip

variable {T : Target R} {A B : Diagram d R} {E : Set (Width d)}

omit [Laws] [Division] [Fintype d] in
lemma front (hd : IsDomain D) : Front D := ⟨hd.nonempty, hd.axis⟩

/-- A section realizing pencil data. -/
structure Model (J : Deck d C) (T : Target R) (E : Set (Width d)) (A : Diagram d R) where
  F : Frag (J.Pos E) R
  exact : Exact T F
  i : ∀ W, Mor (A W) (F (J.line W))
  p : ∀ W, Mor (F (J.line W)) (A W)
  natI : A.Natural (J.restrict F) E i
  natP : (J.restrict F).Natural A E p
  inv : ∀ W ∈ E, i W ≫ₐ p W = aid _ ∧ p W ≫ₐ i W = aid _

namespace Model

lemma exists_model (J : Deck d C) (ht : T.Effective) (ha : IsPencil T E A) :
    Nonempty (Model J T E A) := by
  obtain ⟨_,h,i,p,m,n,e⟩ := lift_section J (front ha.domain) ht (isPencil_iff_isCore.mp ha).2
  exact ⟨_,h.toExact,i,p,m,n,e⟩

def iso (a : Model J T E A) {W} (hw : W ∈ E) : IsoA (A W) (a.F (J.line W)) :=
  ⟨_,_,(a.inv W hw).1,(a.inv W hw).2⟩

@[instance_reducible]
def down (a : Model J T E A) (s : D ⊆ E) : Model J T D A :=
  let h {X} (hx : J.Pos D X) : J.Pos E X :=
    hx.subset (J.closed_pos E) fun _ hw => .line (s hw)
  ⟨a.F.restrict (fun _ => h),
   ⟨fun {_ _ _} hx hz {_ _} => a.exact.short (h hx) (h hz)⟩,
   a.i, a.p, (fun _ _ hw hv => a.natI (s hw) (s hv)),
   (fun _ _ hw hv => a.natP (s hw) (s hv)), fun W hw => a.inv W (s hw)⟩

lemma pull (a : Model J T E A) (b : Model J T E B) (he : Front E) (ht : T.Effective)
    {f} (hf : A.Natural B E f) :
    ∃ u, a.F.Natural b.F u ∧ ∀ W ∈ E, u (J.line W) = a.p W ≫ₐ f W ≫ₐ b.i W :=
  b.exact.full he ht (a.natP.seq (hf.seq b.natI))

lemma push (a : Model J T E A) (b : Model J T E B) {u} (hu : a.F.Natural b.F u) :
    A.Natural B E (fun W => a.i W ≫ₐ u (J.line W) ≫ₐ b.p W) := by
  have n : (J.restrict a.F).Natural (J.restrict b.F) E (fun W => u (J.line W)) :=
    fun _ _ hw hv _ => hu (.line hw) (.line hv) _
  exact a.natI.seq (n.seq b.natP)

end Model

section Wrap

omit [Laws] [Division]
variable {X Y Z X' Y' Z' : R}

lemma short_wrap (ht : T.Effective) (x : IsoA X X') (y : IsoA Y Y') (z : IsoA Z Z')
    (f : Mor X Y) (g : Mor Y Z) :
    T.short (x.inv ≫ₐ f ≫ₐ y.hom) (y.inv ≫ₐ g ≫ₐ z.hom) ↔ T.short f g :=
  ⟨fun h => ht.iso h x.symm y.symm z.symm (by simp) (by simp),
   fun h => ht.iso h x y z (by simp) (by simp)⟩

lemma arrow_wrap {P} (hp : ClosedArrow T P) (x : IsoA X X') (y : IsoA Y Y') (f : Mor X Y) :
    P (x.inv ≫ₐ f ≫ₐ y.hom) ↔ P f :=
  ⟨hp.retract _ _ _ _ x.hom_inv y.hom_inv (by simp) (by simp),
   hp.retract _ _ _ _ x.inv_hom y.inv_hom (by simp) (by simp)⟩

end Wrap

theorem transfer (J : Deck d C) (ht : T.Effective)
    (hd : Front D) (he : IsDomain E) (s : D ⊆ E)
    (pos : ∀ W ∈ E, J.Pos D (J.line W)) : CoreExtension T D E := by
  have up {X} (hx : J.Pos E X) : J.Pos D X := hx.subset (J.closed_pos D) pos
  have dn {X} (hx : J.Pos D X) : J.Pos E X :=
    hx.subset (J.closed_pos E) (fun _ hw => .line (s hw))
  have nat {A B} (a : Model J T E A) (b : Model J T E B) (u) :
      (a.down s).F.Natural (b.down s).F u ↔ a.F.Natural b.F u :=
    ⟨fun h _ _ hx hy => h (up hx) (up hy), fun h _ _ hx hy => h (dn hx) (dn hy)⟩
  constructor
  · intro A ha
    obtain ⟨F,h,e⟩ := lift_section J hd ht ha
    have h' : LinearSection T (F.restrict (fun _ => up)) :=
      ⟨⟨fun {_ _ _} hx hz {_ _} => h.short (up hx) (up hz)⟩,
       fun a _ hx => h.scalar a (up hx)⟩
    exact ⟨_, isPencil_iff_isCore.mpr ⟨he, h'.restrict (front he) ht⟩, e⟩
  · intro A B f ha hb hf
    obtain ⟨a⟩ := Model.exists_model J ht ha
    obtain ⟨b⟩ := Model.exists_model J ht hb
    obtain ⟨u,nu,eu⟩ := (a.down s).pull (b.down s) hd ht hf
    have eq W (hw : W ∈ D) : u (J.line W) = a.p W ≫ₐ f W ≫ₐ b.i W := eu W hw
    refine ⟨_, a.push b ((nat a b u).mp nu), fun W hw => ?_⟩
    rw [eq W hw, Mor.seq_assoc, Mor.seq_assoc, ← Mor.seq_assoc, (a.inv W (s hw)).1,
      (b.inv W (s hw)).1, aid_seq, seq_aid]
  · intro A B f g ha hb hf hg e W hw
    obtain ⟨a⟩ := Model.exists_model J ht ha
    obtain ⟨b⟩ := Model.exists_model J ht hb
    obtain ⟨u,nu,eu⟩ := a.pull b (front he) ht hf
    obtain ⟨v,nv,ev⟩ := a.pull b (front he) ht hg
    have h := (b.down s).exact.faithful hd ht ((nat a b u).mpr nu) ((nat a b v).mpr nv)
      (fun W hw => by rw [eu W (s hw), ev W (s hw), e W hw]) (pos W hw)
    apply (b.iso hw).hom_isIso.cancel_right.mp
    apply (a.iso hw).inv_isIso.cancel_left.mp
    rw [eu W hw, ev W hw] at h
    exact h
  · intro A B G f g ha hb hg hf h e W hw
    obtain ⟨a⟩ := Model.exists_model J ht ha
    obtain ⟨b⟩ := Model.exists_model J ht hb
    obtain ⟨c⟩ := Model.exists_model J ht hg
    obtain ⟨u,nu,eu⟩ := a.pull b (front he) ht hf
    obtain ⟨v,nv,ev⟩ := b.pull c (front he) ht h
    have iff W (hw : W ∈ E) : T.short (u (J.line W)) (v (J.line W)) ↔ T.short (f W) (g W) := by
      rw [eu W hw, ev W hw]
      exact short_wrap ht (a.iso hw) (b.iso hw) (c.iso hw) (f W) (g W)
    exact (iff W hw).mp ((a.down s).exact.propagate hd ht (b.down s).exact (c.down s).exact
      ((nat a b u).mpr nu) ((nat b c v).mpr nv)
      (fun W hw => (iff W (s hw)).mpr (e W hw)) (pos W hw))
  · intro A B f ha hb hf P hp h W hw
    obtain ⟨a⟩ := Model.exists_model J ht ha
    obtain ⟨b⟩ := Model.exists_model J ht hb
    obtain ⟨u,nu,eu⟩ := a.pull b (front he) ht hf
    have iff W (hw : W ∈ E) : P (u (J.line W)) ↔ P (f W) := by
      rw [eu W hw]
      exact arrow_wrap hp (a.iso hw) (b.iso hw) (f W)
    exact (iff W hw).mp ((a.down s).exact.arrow (b.down s).exact ((nat a b u).mpr nu) hp
      (fun W hw => (iff W (s hw)).mpr (h W hw)) (pos W hw))

theorem exact_pair (J : Deck d C) (ht : T.Effective) (ha : IsPencil T D A)
    {U V W} (hu : U ∈ D) (hv : V ∈ D) (hw : W ∈ D)
    {a b : Arrow U V} {c e : Arrow V W}
    (s : ShortExactA (lift (J.line.map a) (J.line.map b))
      (desc (-J.line.map e) (J.line.map c))) :
    T.short (lift (A.map a) (A.map b)) (desc (-A.map e) (A.map c)) := by
  obtain ⟨m⟩ := Model.exists_model J ht ha
  apply ht.iso_bip (m.exact.pair ht hu hv hw s)
    (m.iso hu).symm (m.iso hv).symm (m.iso hw).symm
    (m.natP hu hv _) (m.natP hu hv _) _ (m.natP hv hw _)
  rw [neg_seq, seq_neg]
  exact congrArg Neg.neg (m.natP hv hw e)

end OAI.NumberTheory.Langlands.ED.Section
