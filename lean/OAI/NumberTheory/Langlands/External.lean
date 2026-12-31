module

public import OAI.NumberTheory.Langlands.AG.Space.External
public import OAI.NumberTheory.Langlands.AG.Op.Bind
public import OAI.NumberTheory.Langlands.AG.BivHomotopy

/-!
# External products of operations

On spaces. Use `Op.outer` for two operations, `Op.family` for finitely many.
-/

public section
noncomputable section

open CategoryTheory hiding pi prod
namespace OAI.NumberTheory.Langlands.AG
open Space
variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)]
  {ι : Type}

section

variable {X X' Y Y' : Space k} {f : Y ⟶ X} {g : Y' ⟶ X'}
  {A B : ι → Space k} {r : ∀ i, B i ⟶ A i}

omit [Biv (Space k)] in
lemma BRep.prod_map (hf : BRep f) (hg : BRep g) : BRep (prod.map f g) :=
  prod.map_stable _ BRep.comp BRep.base hf hg

lemma BRep.pi_map [Finite ι] (hr : ∀ i, BRep (r i)) : BRep (pi.map r) :=
  pi.map_stable _ BRep.iso BRep.comp BRep.base hr

lemma BProper.prod_map (hf : BProper f) (hg : BProper g) : BProper (prod.map f g) :=
  prod.map_stable _ BProper.comp BProper.base hf hg

lemma BProper.pi_map [Finite ι] (hr : ∀ i, BProper (r i)) : BProper (pi.map r) :=
  pi.map_stable _ BProper.iso BProper.comp BProper.base hr

end

namespace Op

/-! ## Two operations -/

section
variable {X X' Y Y' : Space k} {f : Y ⟶ X} {g : Y' ⟶ X'}

/-- External product of two operations. -/
@[expose] def outer (α : Op f) (β : Op g) : Op (prod.map f g) :=
  (α.base (prod.map_fst_pb _ _)).thenAs
    (β.base (prod.map_snd_pb _ _)) rfl

variable (α : Op f) (β : Op g)

lemma HasDegree.outer {α : Op f} {β : Op g} {i j : ℤ}
    (ha : α.HasDegree i) (hb : β.HasDegree j) :
    (α.outer β).HasDegree (i + j) :=
  (ha.base _).thenAs (hb.base _) _

lemma Strong.outer {α : Op f} {β : Op g} {i j : ℤ}
    (ha : α.Strong i) (hb : β.Strong j) :
    (α.outer β).Strong (i + j) :=
  (ha.base _).thenAs (hb.base _) _

lemma Homotopy.outer {α : Op f} {β : Op g} {i j : ℤ}
    (ha : α.Homotopy i) (hb : β.Homotopy j) :
    (α.outer β).Homotopy (i + j) :=
  (ha.base _).thenAs (hb.base _) _

lemma outer_flip (hf : BRep f) (hg : BRep g) :
    α.outer β =
      (β.base (prod.map_snd_pb _ _)).thenAs
        (α.base (prod.map_fst_pb _ _)) rfl := by
  have t : IsPullback (prod.map (𝟙 _) g) (prod.map f (𝟙 _))
      (prod.map f (𝟙 _)) (prod.map (𝟙 _) g) :=
    prod.map_pb (.id_horiz f) (.id_vert g)
  have h := interchange (α.base (prod.map_fst_pb _ _))
    (β.base (prod.map_snd_pb _ _)) (hf.prod_map (.id _)) (BRep.prod_map (.id _) hg) t
    (k := prod.map f g) rfl rfl
  rw [base_base, base_base] at h
  exact h.symm

lemma outer_base (hf : BRep f) (hg : BRep g)
    {T T' U U' : Space k}
    {q : U ⟶ T} {a : U ⟶ Y} {b : T ⟶ X}
    {q' : U' ⟶ T'} {a' : U' ⟶ Y'} {b' : T' ⟶ X'}
    (s : IsPullback a q f b) (s' : IsPullback a' q' g b') :
    (α.outer β).base (prod.map_pb s s') =
      (α.base s).outer (β.base s') := by
  erw [outer, thenAs_base _ _ (hf.prod_map (.id _)) (BRep.prod_map (.id _) hg)
      (prod.map_pb s (.id_vert b')) (prod.map_pb (.id_vert a) s') (r := prod.map q q') rfl, outer]
  simp only [base_base]
  rfl

variable {Z Z' : Space k} {p : Z ⟶ Y} {q : Z' ⟶ Y'}
  (γ : Op p) (δ : Op q)

/-- Compose on second leg. -/
lemma outer_then_right (hf : BRep f) (hg : BRep g) (hq : BRep q)
    {v : Z' ⟶ X'} (e : q ≫ g = v) :
    α.outer (β.thenAs δ e) =
    (α.outer β).thenAs (δ.base (prod.map_snd_pb _ _))
      (congrArg (prod.map f) e) := by
  subst v
  rw [outer, outer, thenAs_base β δ hg hq (prod.map_snd_pb Y _) (prod.map_snd_pb _ _)
      (r := prod.map _ (q ≫ g)) rfl]
  exact (assoc _ _ _ (hf.prod_map (.id _)) (BRep.prod_map (.id _) hg)
    (BRep.prod_map (.id _) hq) ..).symm

lemma outer_then_left (hf : BRep f) (hg : BRep g) (hp : BRep p)
    {u : Z ⟶ X} (e : p ≫ f = u) :
    (α.thenAs γ e).outer β =
    (α.outer β).thenAs (γ.base (prod.map_fst_pb _ _))
      (congrArg (fun s => prod.map s g) e) := by
  subst u
  rw [outer_flip _ _ (hp.comp hf) hg, outer_flip _ _ hf hg,
    thenAs_base α γ hf hp (prod.map_fst_pb _ Y') (prod.map_fst_pb _ _)
      (r := prod.map (p ≫ f) _) rfl]
  exact (assoc _ _ _ (BRep.prod_map (.id _) hg) (hf.prod_map (.id _))
    (hp.prod_map (.id _)) ..).symm


lemma outer_thenAs (hf : BRep f) (hg : BRep g) (hp : BRep p) (hq : BRep q)
    {u : Z ⟶ X} {v : Z' ⟶ X'} (e : p ≫ f = u) (e' : q ≫ g = v) :
    (α.thenAs γ e).outer (β.thenAs δ e') =
      (α.outer β).thenAs (γ.outer δ) (congrArg₂ prod.map e e') := by
  subst u
  rw [outer_then_right _ _ _ (hp.comp hf) hg hq, outer_then_left _ _ _ hf hg hp]
  exact assoc _ _ _ (hf.prod_map hg) (hp.prod_map (.id _)) (BRep.prod_map (.id _) hq) ..

lemma outer_equiv (hf : BEquiv f) (hg : BEquiv g) (h : BEquiv (prod.map f g)) :
    hf.op.outer hg.op = h.op := by
  rw [outer, hf.op_base, hg.op_base]
  exact BEquiv.then_equiv ..

lemma outer_unit (X X' : Space k) :
    (unit X).outer (unit X') = unit (X ×ₛ X') :=
  outer_equiv ..

end

/-! ## Finite families -/

open Classical in
/-- External product of a finite family. -/
def family {ι : Type} [Finite ι] {X Y : ι → Space k} {f : ∀ i, Y i ⟶ X i}
    (α : ∀ i, Op (f i)) : Op (pi.map f) :=
  if h : Nonempty ι then
    let i := choice h
    let tail := family fun j : wide.Tail i => α j
    ((α i).outer tail).base (pi.separate_pb i f)
  else
    have := not_nonempty_iff.mp h
    have := pi.map_iso f isEmptyElim
    (BEquiv.iso _).op
termination_by Nat.card ι
decreasing_by exact wide.tail_lt _


variable {X Y : ι → Space k} {f : ∀ i, Y i ⟶ X i}
  (α : ∀ i, Op (f i))

lemma family_empty [Finite ι] [IsEmpty ι] :
    family α = (have := pi.map_iso f isEmptyElim; (BEquiv.iso _).op) := by
  rw [family, dite_eq_right (not_nonempty_iff.mpr inferInstance)]

lemma family_step [Finite ι] [h : Nonempty ι] (i : ι) (e : i = Classical.choice h) :
    family α =
      ((α i).outer (family fun j : wide.Tail i => α j)).base (pi.separate_pb i f) := by
  rw [family, dite_eq_left h, e]

section
variable [fi : Finite ι]

lemma family_base (hf : ∀ i, BRep (f i))
    {T U : ι → Space k} {q : ∀ i, U i ⟶ T i}
    {a : ∀ i, U i ⟶ Y i} {b : ∀ i, T i ⟶ X i}
    (s : ∀ i, IsPullback (a i) (q i) (f i) (b i)) :
    (family α).base (pi.map_pb s) = family fun i => (α i).base (s i) := by
  induction ι, fi using wide.induction with
  | empty => rw [family_empty, family_empty]; exact BEquiv.op_base _ _
  | step ι ih =>
    let i : ι := Classical.choice inferInstance
    rw [family_step α i rfl, family_step (fun j => (α j).base (s j)) i rfl,
      ← ih i (fun j => α j) (fun j => hf j) (fun j => s j),
      ← outer_base _ _ (hf i) (BRep.pi_map fun j : wide.Tail i => hf j), base_base, base_base]
    rfl

lemma family_thenAs {Z : ι → Space k} {g : ∀ i, Z i ⟶ Y i} {q : ∀ i, Z i ⟶ X i}
    (β : ∀ i, Op (g i)) (hf : ∀ i, BRep (f i)) (hg : ∀ i, BRep (g i))
    (e : ∀ i, g i ≫ f i = q i) :
    family (fun i => (α i).thenAs (β i) (e i)) =
      (family α).thenAs (family β) (congrArg pi.map (funext e)) := by
  induction ι, fi using wide.induction with
  | empty =>
    rw [family_empty, family_empty, family_empty]
    exact (BEquiv.then_equiv ..).symm
  | step ι ih =>
    let i : ι := Classical.choice inferInstance
    have ra := BRep.pi_map fun j : wide.Tail i => hf j
    have rb := BRep.pi_map fun j : wide.Tail i => hg j
    erw [family_step _ i rfl, family_step α i rfl, family_step β i rfl,
      ih i _ _ (fun j => hf j) (fun j => hg j),
      outer_thenAs _ _ _ _ (hf i) ra (hg i) rb]
    exact thenAs_base _ _ ((hf i).prod_map ra) ((hg i).prod_map rb) ..

lemma family_unit (X : ι → Space k) :
    family (fun i => unit (X i)) = unit (pi X) := by
  induction ι, fi using wide.induction with
  | empty => rw [family_empty]; rfl
  | step ι ih =>
    let i : ι := Classical.choice inferInstance
    rw [family_step _ i rfl, ih i]
    erw [outer_unit]
    exact unit_base (pi.separate X i)

end

variable [fi : Fintype ι] {d : ι → ℤ}

lemma family_stable
    (P : ∀ {X Y : Space k} {f : Y ⟶ X}, Op f → ℤ → Prop)
    (iso : ∀ {X Y} (f : Y ⟶ X) [IsIso f], P (BEquiv.iso f).op 0)
    (bin : ∀ {X Y X' Y'} {f : Y ⟶ X} {g : Y' ⟶ X'}
      {α : Op f} {β : Op g} {i j}, P α i → P β j → P (α.outer β) (i + j))
    (base : ∀ {X Y T U} {f : Y ⟶ X} {a : U ⟶ Y} {g : U ⟶ T} {b : T ⟶ X}
      {α : Op f} {i}, P α i → ∀ (s : IsPullback a g f b), P (α.base s) i)
    (h : ∀ i, P (α i) (d i)) :
    P (family α) (∑ i, d i) := by
  classical
  induction ι, fi using wide.inductionF with
  | empty =>
    have := pi.map_iso f isEmptyElim
    rw [family_empty, Finset.univ_eq_empty, Finset.sum_empty]
    exact iso _
  | step ι ih =>
    let i : ι := Classical.choice inferInstance
    rw [family_step α i rfl, Fintype.sum_eq_add_sum_subtype_ne d i]
    exact base (bin (h i) (ih i _ fun j => h j)) _

variable {α}

lemma HasDegree.family (h : ∀ i, (α i).HasDegree (d i)) :
    (family α).HasDegree (∑ i, d i) :=
  family_stable α HasDegree (fun {_ _} _ [_] => BEquiv.op_degree _)
    HasDegree.outer HasDegree.base h

lemma Strong.family (h : ∀ i, (α i).Strong (d i)) :
    (family α).Strong (∑ i, d i) :=
  family_stable α Strong BEquiv.strong_iso
    Strong.outer (fun h s => Strong.base h s) h

lemma Homotopy.family (h : ∀ i, (α i).Homotopy (d i)) :
    (family α).Homotopy (∑ i, d i) :=
  family_stable α Homotopy BEquiv.homotopy_iso
    Homotopy.outer (fun h s => Homotopy.base h s) h

end Op
end OAI.NumberTheory.Langlands.AG
