module

public import OAI.NumberTheory.BSD.RADCOM.C10.Collage.Gather
public import OAI.NumberTheory.BSD.RADCOM.C10.Collage.Table
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Retag
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Law
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.UnivLaws
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

/-!
# Gather slot tables

Given tables for the individual slots we can tensor their inclusions
(after retagging to disjoint colors) to get a table for the gather.

* This construction is independent of colors up to retagging.
  The proof needs only compatible splits.
* For arbitrary splits, the gathered inclusion is still the product
  precomposed with an explicit permutation arrow. No such arrow is
  necessary on the board side because the factors are pairwise apart,
  thanks to our colors.

End of file: explicit collage used in the construction.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Ob Arr

variable {s : Kit}

namespace Desk.Table

variable [s.AtomLaw]
variable {a b c : Desk} {X Y : s.N.Ob} {f g : s.N.Arr}

theorem retag (t : a.Table s X f) (e : a.Iso b) :
    b.Table s X (e.retag s ⊚ f) :=
  ⟨by wt, Mono.comp (e.retag_iso s).mono t.mono (by wt), by rw [im_comp, t.im, e.map_core s]⟩

theorem mul (t : a.Table s X f) (u : b.Table s Y g) (j : Desk.Sum a b c) :
    c.Table s (X * Y) (f * g) :=
  ⟨by rw [j.board s]; wt, t.mono.mul u.mono, by rw [im_mul, t.im, u.im, j.core s]⟩

theorem empty (a : Desk) [IsEmpty a.I] [IsEmpty a.P.J] :
    a.Table s 1 1 := by
  have hb : a.board s = 1 := by
    rw [a.board_eq]
    simp [Kit.anc, Kit.plate, Kit.pinWindows]
  have hc : a.core s = (a.board s).full := by
    rw [core, s.atom_free]
    · exact inf_eq_right.mpr le_rfl
    · exact QMat.ext (fun i _ => isEmptyElim i)
    · exact fun k => Empty.elim k
    · rfl
  exact ⟨by rw [hb]; wt, mono_one, by rw [hc, hb, ← Ob.id_one, im_id]⟩

end Desk.Table

namespace Gather.Palette

variable {I : Type} [Finite I] {P : Pins I}
variable {C D E : Type} [Fintype C] [Fintype D] [Fintype E]
variable {x : E → Ctx P} (p : Palette x)

/-- Table arrow of gather. -/
def arr (f : E → s.N.Arr) : s.N.Arr :=
  Finset.univ.ten (fun a => (p.colorIso a).retag s ⊚ f a)

theorem arr_single [Subsingleton E] (f : E → s.N.Arr) (a : E) :
    p.arr f = (p.single a).retag s ⊚ f a := by
  have : (Finset.univ : Finset E) = {a} :=
    Finset.ext (fun b => by simp [Subsingleton.elim b a])
  rw [arr, this]
  simp
  rfl

theorem arr_good {e : C ⊕ D ≃ E} (he : GoodSplit e) (f : E → s.N.Arr) :
    p.arr f =
      (p.restrict (Function.Embedding.inl.trans e.toEmbedding)).arr (fun c => f (e (.inl c))) *
      (p.restrict (Function.Embedding.inr.trans e.toEmbedding)).arr (fun d => f (e (.inr d))) :=
  he.ten _

variable [s.AtomLaw] {f : E → s.N.Arr} {X : E → s.N.Ob}

theorem table (t : ∀ a, (x a).toDesk.Table s (X a) (f a)) :
    p.gather.toDesk.Table s (Finset.univ.ten X) (p.arr f) := by
  cases isEmpty_or_nonempty E
  · let : IsEmpty p.gather.I := ⟨fun a => isEmptyElim a.1⟩
    let : IsEmpty p.gather.P.J := ⟨fun b => isEmptyElim b.1⟩
    simpa [arr] using Desk.Table.empty (s := s) p.gather.toDesk
  refine GoodSplit.induction (fun S _ _ =>
    ∀ (u : S → Ctx P) (q : Palette u) (Y : S → s.N.Ob) (g : S → s.N.Arr),
      (∀ a, (u a).toDesk.Table s (Y a) (g a)) →
        q.gather.toDesk.Table s (Finset.univ.ten Y) (q.arr g)) ?_ ?_ E x p X f t
  · intro S _ _ u q Y g h
    rw [q.arr_single g default]
    simpa [Finset.univ_unique] using (h default).retag (q.single default)
  · intro S A B _ _ _ _ _ _ ih₁ ih₂ e he u q Y g h
    rw [q.arr_good he, he.ten]
    let l := Function.Embedding.inl.trans e.toEmbedding
    let r := Function.Embedding.inr.trans e.toEmbedding
    exact Desk.Table.mul
      (ih₁ _ (q.restrict l) (Y ∘ l) (g ∘ l) (fun _ => h _))
      (ih₂ _ (q.restrict r) (Y ∘ r) (g ∘ r) (fun _ => h _))
      (q.split (Split.ofEquiv e)).toSum

private theorem retag_split {l : C ↪ E} {r : D ↪ E} (g : Split l r) (q : Palette x) :
    (p.iso q).retag s =
      ((p.restrict l).iso (q.restrict l)).retag s *
      ((p.restrict r).iso (q.restrict r)).retag s :=
  (p.split g).toSum.retag s (q.split g).toSum _ _ _ rfl rfl

theorem retag_arr [Nonempty E] (q : Palette x)
    (t : ∀ a, (x a).toDesk.Table s (X a) (f a)) :
    (p.iso q).retag s ⊚ p.arr f = q.arr f := by
  refine GoodSplit.induction (fun S _ _ =>
    ∀ (u : S → Ctx P) (p₁ p₂ : Palette u) (Y : S → s.N.Ob) (g : S → s.N.Arr),
      (∀ a, (u a).toDesk.Table s (Y a) (g a)) →
        (p₁.iso p₂).retag s ⊚ p₁.arr g = p₂.arr g)
    ?_ ?_ E x p q X f t
  · intro S _ _ u p₁ p₂ Y g h
    rw [p₁.arr_single g default, p₂.arr_single g default,
      ← comp_assoc, ← Desk.Iso.retag_trans]
    rfl

  · intro S A B _ _ _ _ _ _ ih₁ ih₂ e he u p₁ p₂ Y g h
    let l := Function.Embedding.inl.trans e.toEmbedding
    let r := Function.Embedding.inr.trans e.toEmbedding
    have hl := (p₁.restrict l).table (X := Y ∘ l) (f := g ∘ l) (fun _ => h _)
    have hr := (p₁.restrict r).table (X := Y ∘ r) (f := g ∘ r) (fun _ => h _)
    rw [p₁.retag_split (Split.ofEquiv e), p₁.arr_good he, p₂.arr_good he]
    exact (comp_mul_comp
      (hl.on.tgt.trans (Desk.Iso.src_retag s _).symm)
      (hr.on.tgt.trans (Desk.Iso.src_retag s _).symm)).symm.trans
      (congrArg₂ (· * ·)
        (ih₁ _ _ _ (Y ∘ l) (g ∘ l) (fun _ => h _))
        (ih₂ _ _ _ (Y ∘ r) (g ∘ r) (fun _ => h _)))

private theorem leaf_apart :
    Pairwise (fun a b => ((p.leaf a).board s).Apart ((p.leaf b).board s)) := by
  intro a b h
  have hs : Sep (p.leaf a).shade (p.leaf b).shade :=
    fun _ _ e => h (congrArg Sigma.fst (p.shade.injective e))
  have hp : Sep (p.leaf a).paint (p.leaf b).paint :=
    fun _ _ e => h (congrArg Sigma.fst (p.paint.injective e))
  obtain ⟨_, ⟨u⟩⟩ := Desk.exists_sum (p.leaf a).toDesk (p.leaf b).toDesk hs hp
  exact u.apart s

theorem arr_split (e : C ⊕ D ≃ E)
    (t : ∀ a, (x a).toDesk.Table s (X a) (f a)) :
    p.arr f =
      (p.restrict (Function.Embedding.inl.trans e.toEmbedding)).arr (fun c => f (e (.inl c))) *
      (p.restrict (Function.Embedding.inr.trans e.toEmbedding)).arr (fun d => f (e (.inr d)))
        ⊚ splitTen X e := by
  have on := fun a => ((t a).retag (p.colorIso a)).on
  have h := splitTen_nat_on (X := X) e on
  rw [splitTen_of_apart (e := e) (h := p.leaf_apart), id_comp (by wt)] at h
  exact h

end Gather.Palette

namespace Islands

variable {Ω : Samples} {g : Prog s Ω} {ι : Type} [Fintype ι]
variable (A : Islands g ι)
variable {C : Type} [Fintype C] [Nonempty C]

theorem built_gather (j : C → ι) (p : Gather.Palette (A.c ∘ j)) :
    A.Built j p.gather (p.arr (A.f ∘ j)) := by
  refine GoodSplit.induction (fun S _ _ =>
    ∀ (k : S → ι) (p : Gather.Palette (A.c ∘ k)), A.Built k p.gather (p.arr (A.f ∘ k)))
    ?_ ?_ C j p
  · intro S _ _ k p
    rw [p.arr_single _ default]
    exact .one k default _ (p.single default) rfl
  · intro S L R _ _ _ _ _ _ ih₁ ih₂ e he k p
    rw [p.arr_good he]
    let d := p.split (Split.ofEquiv e)
    exact .split k _ e he
      (ih₁ _ (p.restrict (Function.Embedding.inl.trans e.toEmbedding)))
      (ih₂ _ (p.restrict (Function.Embedding.inr.trans e.toEmbedding)))
      d.toSum d.left_comm d.right_comm

/-- Gathered collage. -/
def canvas : Collage A where
  c j := (Gather.choose (A.c ∘ j)).gather
  f j := (Gather.choose (A.c ∘ j)).arr (A.f ∘ j)

theorem built_canvas (j : C → ι) :
    A.Built j (A.canvas.c j) (A.canvas.f j) :=
  A.built_gather j (Gather.choose _)

namespace Good

variable {A}

theorem weighs_canvas (h : A.Good) (j : C → ι) :
    (A.canvas.c j).Weighs (A.cov j) :=
  (Gather.choose (A.c ∘ j)).weighs (A.X ∘ j) (fun a => h.weighs (j a))

theorem table_canvas [s.AtomLaw] (h : A.Good) (j : C → ι) :
    (A.canvas.c j).toDesk.Table s (A.obj j) (A.canvas.f j) :=
  (Gather.choose (A.c ∘ j)).table (X := A.stack.part ∘ j) (f := A.f ∘ j) (fun a => h.table (j a))

end Good
end Islands
end OAI.NumberTheory.BSD.RADCOM.C10

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Ob Arr

variable {s : Kit} [s.AtomLaw] [s.PPLaw]

section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {P : Pins I} {Q : Pins J} {R : Pins K}

/-- Readings respect a change of colors. -/
theorem Ctx.Iso.read_eq {a b : Ctx P} (i : a.Iso b)
    {X} {f : s.N.Arr} (t : a.toDesk.Table s X f)
    {Y} (T : Term s P Y) :
    b.read (i.retag s ⊚ f) T = a.read f T := by
  refine (t.retag i.toIso).read_eq_of_map_eq T (by wt) ?_
  rwₒ [comp_mul_id, map_comp, t.map_read, T.equivariant i]

/-- Readings respect products, on a term using just right-hand slots. -/
theorem Ctx.Sum.read_lift_right
    {e : PinEmb P R} {e' : PinEmb Q R} {a : Ctx P} {b : Ctx Q} {c : Ctx R}
    (j : Ctx.Sum e e' a b c)
    {f g : s.N.Arr} {X Y}
    (ta : a.toDesk.Table s X f) (tb : b.toDesk.Table s Y g)
    {Z} (T : Term s Q Z) :
    c.read (f * g) (T.lift e') = X.full * b.read g T := by
  refine (ta.mul tb j.toSum).read_eq_of_map_eq _ (by wt) ?_
  rwₒ [mul_assoc, map_mul_cut, map_full, ta.im, tb.map_read, Term.eval_lift]
  exact (j.toSum.eval_right j.right_comm T).symm

end

namespace Islands.Good

variable {Ω : Samples} {g : Prog s Ω} {ι : Type} [Fintype ι]
variable {A : Islands g ι}
variable {C D E : Type} [Fintype C] [Fintype D] [Fintype E] [Nonempty D] [Nonempty E]
variable (h : A.Good)
include h

theorem canvas_read_eq (k : D → ι) (q : Gather.Palette (A.c ∘ k))
    {Y} (T : Term s (g.geo.P.repeat D) Y) :
    A.canvas.read k T = q.gather.read (q.arr (A.f ∘ k)) T := by
  let p := Gather.choose (A.c ∘ k)
  rw [← p.retag_arr q (f := A.f ∘ k) (X := A.stack.part ∘ k) (fun _ => h.table _)]
  exact ((p.iso q).read_eq (h.table_canvas k) T).symm

theorem map_canvas_read_lift (k : E → ι) (e : C ⊕ D ≃ E)
    {Y} (T : Term s (g.geo.P.repeat D) Y) :
    (splitTen (fun a => A.stack.part (k a)) e * Y.id).map
        (A.canvas.read k (T.lift (g.geo.P.repeatEmb
          (Function.Embedding.inr.trans e.toEmbedding)))) =
      (A.obj (fun c => k (e (.inl c)))).full * A.canvas.read (fun d => k (e (.inr d))) T := by
  let l := Function.Embedding.inl.trans e.toEmbedding
  let r := Function.Embedding.inr.trans e.toEmbedding
  let p := Gather.choose (A.c ∘ k)
  let f := A.f ∘ k
  let X := A.stack.part ∘ k
  let T' := T.lift (g.geo.P.repeatEmb r)
  rw [h.canvas_read_eq (fun d => k (e (.inr d))) (p.restrict r)]

  have hl := (p.restrict l).table (X := X ∘ l) (f := f ∘ l) (fun _ => h.table _)
  have hr := (p.restrict r).table (X := X ∘ r) (f := f ∘ r) (fun _ => h.table _)
  let j := p.split (Split.ofEquiv e)
  refine Eq.trans ?_ (j.read_lift_right hl hr T)
  have ht := hl.mul hr j.toSum
  symm
  have htg : (splitTen X e).tgt =
      Finset.univ.ten (X ∘ l) * Finset.univ.ten (X ∘ r) :=
    tgt_splitTen ..
  change p.gather.read _ T' = (splitTen X e * Y.id).map (p.gather.read (p.arr f) T')
  apply ht.read_eq_of_map_eq
  · wt
  have ha : p.arr f = (p.restrict l).arr (f ∘ l) * (p.restrict r).arr (f ∘ r) ⊚ splitTen X e :=
    p.arr_split e (fun _ => h.table _)
  have htab := p.table (X := X) (f := f) (fun _ => h.table _)
  change (_ * Y.id).map ((splitTen X e * Y.id).map _) = _
  rwₒ [← map_comp, ← comp_mul_id, ← ha, htab.map_read]

end Islands.Good
end OAI.NumberTheory.BSD.RADCOM.C10
