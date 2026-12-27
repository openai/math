module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fringe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Tint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Dress.High
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PinBatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Point
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy

/-!
# Ingredients for paying for pin batches

* A disjoint pin family using masks.
* Assembly from two-piece colours.
* Absolute projector factorization.
-/

/-!
# A moderate disjoint pin family
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P5.Windfall

open P2 P4 BSD.Bound Log SharedCat Twist

namespace Tidebag

variable {α α' : Type}

/-- A moderate disjoint pin family, encoded by its masked sums. The size
hypothesis on the indexing set is separate. Masked sums are assumed
uniformly controlled on the whole family. -/
structure Pool (b : Budget α) (β : α → Type) [∀ i, DecidableEq (β i)] where
  val (i : α) (s : Finset (β i)) : Pole
  nonneg (i s) : 0 ≤ val i s
  union (i) {s t} : Disjoint s t → val i (s ∪ t) = val i s + val i t
  separated (i) {s t} : Disjoint s t → apart (val i s) (val i t)
  controlled {γ : Type} (q : γ → α) (s : ∀ j, Finset (β (q j))) :
    Controlled (b.u ∘ q) (fun j => val (q j) (s j))

variable {b : Budget α}

def fringe (f : Fringe b) : Pool b f.fiber where
  val := f.patch
  nonneg := f.patch_nonneg
  union := f.patch_add
  separated := f.patch_apart
  controlled q s :=
    let f' := f.reindex (c := b.comp q) q (Lin.refl _)
    Controlled.pole_smul (f'.pins.mask_controlled s) f'.depth.expLin

namespace Pool

variable {β : α → Type} [∀ i, DecidableEq (β i)] (p : Pool b β)

def pull (q : α' → α) : Pool (b.comp q) (fun i => β (q i)) where
  val i := p.val (q i)
  nonneg _ := p.nonneg _
  union _ := p.union _
  separated _ := p.separated _
  controlled r := p.controlled (q ∘ r)

def pole (m : ∀ i, Finset (β i)) : Cut (Ctrl b.u Pole) :=
  ⟨⟨_, p.controlled id m⟩, fun _ => p.nonneg _ _⟩

abbrev cut (m : ∀ i, Finset (β i)) : Cut (OTb b Unit) := unaryCut () (p.pole m)

lemma pole_sup {m n} (h : Disjoint m n) : p.pole (m ⊔ n) = p.pole m + p.pole n :=
  Subtype.ext (Ctrl.ext (funext fun i => p.union i (Pi.disjoint_iff.mp h i)))

lemma pole_apart {m n} (h : Disjoint m n) : apart (p.pole m).val (p.pole n).val :=
  fun i => p.separated i (Pi.disjoint_iff.mp h i)

lemma cut_sup {m n} (h : Disjoint m n) : p.cut (m ⊔ n) = p.cut m + p.cut n := by
  rw [cut, p.pole_sup h]
  exact Subtype.ext (unary_add ..)

lemma cut_bot : p.cut ⊥ = 0 := by
  have h := p.cut_sup (disjoint_bot_left (a := ⊥))
  rw [sup_idem] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

variable [∀ i, Fintype (β i)]

lemma cut_mono : Monotone p.cut := by
  intro m n le
  conv_rhs => rw [← sup_sdiff_cancel_right le, p.cut_sup disjoint_sdiff_self_right]
  exact le_add_of_nonneg_right (p.cut _).prop

lemma cut_charge (m n) : p.cut (m ⊔ n) ≤ p.cut m + p.cut n := by
  rw [← sup_sdiff_self_right, p.cut_sup disjoint_sdiff_self_right]
  exact add_le_add le_rfl (p.cut_mono sdiff_le)

lemma cut_sum (m) : p.cut m + p.cut mᶜ = p.cut ⊤ := by
  rw [← p.cut_sup disjoint_compl_right, sup_compl_eq_top]

end Pool
end Tidebag

end BSD.P5.Windfall
end

/-!
# Coloured inclusion and its cost
-/

@[expose] public noncomputable section

namespace BSD.P5.Windfall

namespace Tidebag

open P2 _root_.CategoryTheory CategoryTheory Limits SharedCat QSlot

variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {p q r : Cut T}

section

variable {C : Type*} [Category* C] [Abelian C] {F : T ⥤ C} (e : Tint (QSlot F [r]) p q)

/-- Inclusion of a summand, via the colour projecting away the image of
increase by `p`. Same factorization of the projector as in
`OAI/NumberTheory/BirchSwinnertonDyer/BSD/P4/PinBatch.lean` (`Resolvent.slot`). -/
def into : QSlot F [p] ⟶ QSlot F [r] :=
  descNat [p] (π F [r] ≫ e.proj) fun d a ha => by
    have h : a = p := List.mem_singleton.mp ha
    subst a
    let i : d - p.val ⟶ d := homOfLE (sub_le_self _ p.prop)
    change F.map i ≫ (π F [r]).app d ≫ _ = 0
    rw [(π F [r]).naturality_assoc]
    change _ ≫ inc _ _ _ ≫ e.proj.app d = 0
    rw [e.left, comp_zero]

theorem π_into : π F [p] ≫ into e = π F [r] ≫ e.proj :=
  π_descNat ..

theorem shrink_into (h : p ≤ r) : shrink F h ≫ into e = e.proj := by
  rw [← cancel_epi (π F [r]), shrink, π_res_assoc, π_into]

theorem proj_shrink (h : p ≤ r) : e.proj ≫ shrink F h = shrink F h := by
  refine NatTrans.ext (funext fun d => ?_)
  rw [NatTrans.comp_app]
  apply (e.splits d).ext
  · rw [← Category.assoc, e.left, zero_comp]
    have hi : inc (QSlot F [p]) p d = 0 := killed F List.mem_cons_self d
    have nat : inc _ p d ≫ (shrink F h).app d = _ ≫ inc _ p d := (shrink F h).naturality _
    rw [nat, hi, comp_zero]
  · rw [← Category.assoc, e.right]

theorem into_shrink (h : p ≤ r) : into e ≫ shrink F h = 𝟙 _ := by
  rw [← cancel_epi (π F [p]), ← Category.assoc, π_into, Category.assoc, proj_shrink,
    shrink, π_res, Category.comp_id]

theorem into_shrink_compl (h : q ≤ r) : into e ≫ shrink F h = 0 := by
  have hc : e.proj = 𝟙 _ - e.symm.proj := e.symm.proj_symm
  rw [← cancel_epi (π F [p]), ← Category.assoc, π_into, Category.assoc, hc]
  erw [Preadditive.sub_comp, Category.id_comp, proj_shrink, sub_self, comp_zero, comp_zero]

end

variable {I : Type} [Finite I] [LinearOrder I] {W : Store} {X : Sh I T (Obj W.O)} (u : Dress W X)

theorem match_tint (e : Tint X p q) (j : Tint u.Y p q) :
    u.MatchHom u e.proj j.proj := by
  rw [Dress.matchHom_iff']
  refine NatTrans.ext (funext fun d => ?_)
  let sharp := (Functor.whiskeringRight (Chart I) _ _).obj (Obj.change W.relax)
  let rinsed := (Functor.whiskeringRight (Chart I) _ _).obj (Obj.change W.rinse)
  exact ((j.splits d).map sharp).commute ((e.splits d).map rinsed)
    ⟨_, u.link.hom.naturality _⟩ ⟨_, u.link.hom.naturality _⟩

theorem match_into (e : Tint (QSlot X [r]) p q) (j : Tint (QSlot u.Y [r]) p q) :
    (u.slot [p]).MatchHom (u.slot [r]) (into e) (into j) := by
  apply Dress.matchHom_of_pi
  rw [π_into, π_into]
  exact (u.matchHom_pi [r]).comp (match_tint (u.slot [r]) e j)

end Tidebag

end BSD.P5.Windfall
end

/-!
# Off-diagonal orthogonality
-/

@[expose] public noncomputable section

namespace BSD.P5.Windfall

namespace Tidebag

open _root_.CategoryTheory CategoryTheory Limits P4 Leg Log

variable {I : Type} {R : Type*} [Ring R] {L : Plot R} {b : Budget I} {S : I → Subring R}
  {U : VP L b S} {β : I → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

private theorem raw_desc_lift {ι : Type} [Fintype ι] [DecidableEq ι]
    {Y : Raw R} {X : ι → Raw R} (q : ∀ i, Y ⟶ X i) (t : ∀ i, X i ⟶ Y)
    (split : ∀ i, t i ≫ q i = 𝟙 _) (orth : Pairwise fun i j => (q i ≫ t i) ≫ (q j ≫ t j) = 0) :
    Raw.sumDesc t ≫ Raw.sumLift q = 𝟙 _ := by
  refine Raw.sumIncl_ext fun i => Raw.sumProj_ext fun j => ?_
  rw [Raw.sumIncl_desc_assoc, Category.assoc, Raw.lift_sumProj, Category.comp_id]
  by_cases h : i = j
  · subst j; rw [split, Raw.sumIncl_proj]
  rw [Raw.sumIncl_proj_ne h]
  have h' : (t i ≫ q i) ≫ t i ≫ q j ≫ t j ≫ q j = t i ≫ q j := by rw [split, split]; simp
  rw [← h', Category.assoc, ← Category.assoc (q i), ← Category.assoc (q j),
    ← Category.assoc (q i ≫ _), orth h, zero_comp, comp_zero]

abbrev dot (β : I → Type) (i : Σ k, β k) : Finset (β i.1) := {i.2}

/-- Batch assembly and disassembly. Each coloured projection factors as
projection onto some summand followed by inclusion. Assume these factors
given in batch (`q` and `t`), concretely splitting the dot projector.
Then batch projection and inclusion are inverse isomorphisms. -/
theorem assemble {proj bat} (A : BatchLocal U β proj)
    (B : BatchLocal ((VP.fan β).obj U) (fun i => β i.1) bat)
    (stable : ∀ m, bat (fun i => m i.1) = (VP.fan β).map (proj m))
    (orth : ∀ m n, Disjoint m n → proj m ≫ proj n = 0)
    {X : VP.Batched L b S β} {q : (VP.fan β).obj U ⟶ X} {t : X ⟶ (VP.fan β).obj U}
    (qt : q ≫ t = bat (dot β)) (tq : t ≫ q = 𝟙 _)
    (h : b.Batch β) :
    (VP.adj h).lift q ≫ (VP.adj h).desc t = 𝟙 _ ∧ (VP.adj h).desc t ≫ (VP.adj h).lift q = 𝟙 _ := by
  constructor
  · rw [BatchAdj.lift_desc, qt]
    exact A.sum_proj B stable h
  refine VP.Hom.ext fun i => ?_
  rw [VP.Hom.raw_comp, VP.adj_desc_raw, VP.adj_lift_raw]
  refine raw_desc_lift (Y := U.raw i) (X := fun j => X.raw ⟨i, j⟩)
    (fun j => q.raw ⟨i, j⟩) (fun j => t.raw ⟨i, j⟩)
    (fun j => congrArg (fun f => f.raw ⟨i, j⟩) tq) ?_
  classical
  let m (j : β i) : ∀ k, Finset (β k) := Function.update ⊥ i {j}
  let e (j : β i) : U.raw i ⟶ U.raw i := (q ≫ t).raw ⟨i, j⟩
  have he (j) : e j = (proj (m j)).raw i := by
    unfold e
    rw [qt, B.locality ⟨i, j⟩ (n := fun p => m j p.1) (by simp [m, dot]), stable]
    rfl
  intro j k ne
  have dis : Disjoint (m j) (m k) := by
    refine Pi.disjoint_iff.mpr fun l => ?_
    by_cases h : l = i
    · subst l; simpa [m]
    · simp [m, h]
  change e j ≫ e k = 0
  rw [he, he, ← VP.Hom.raw_comp, orth _ _ dis]; rfl

open P2

section

universe h

variable {P Q : Type*} [Category.{h} P] [Category.{h} Q]
    [Preadditive P] [Preadditive Q]
    {p : P ⥤ Q} {t : Q ⥤ P} [p.Additive] [t.Additive] (a : BatchAdj p t)
    {X : Obj P} {x : P} {Y : Obj Q} {y : Q}
    {r : RepBy X x} {s : RepBy Y y}

set_option backward.isDefEq.respectTransparency false

lemma rel_lift {f : (Obj.change p).obj X ⟶ Y} {g : p.obj x ⟶ y} (h : (r.change p).Rel s f g) :
    r.Rel (s.change t) (a.change.lift f) (a.lift g) := by
  rw [BatchAdj.lift_eq, BatchAdj.lift_eq]
  have diag : r.Rel ((r.change p).change t) (a.change.diag X) (a.diag x) := r.rel_changeNat _
  exact diag.comp (h.change _)

lemma rel_desc {f : Y ⟶ (Obj.change p).obj X} {g : y ⟶ p.obj x} (h : s.Rel (r.change p) f g) :
    (s.change t).Rel r (a.change.desc f) (a.desc g) := by
  rw [BatchAdj.desc_eq, BatchAdj.desc_eq]
  have fold : ((r.change p).change t).Rel r (a.change.fold X) (a.fold x) := r.rel_changeNat _
  exact (h.change _).comp fold

end

local notation "fan" => VP.fan (L := L) (b := b) (S := S) β

/-- Assembly on represented objects; `e` identifies the pulled sections of
the whole with the corresponding sections of the whole on the larger index.
Choose the representative of those sections accordingly (`he`). -/
theorem collect {proj bat} (A : BatchLocal U β proj)
    (B : BatchLocal ((fan).obj U) (fun i => β i.1) bat)
    (stable : ∀ m, bat (fun i => m i.1) = (fan).map (proj m))
    (orth : ∀ m n, Disjoint m n → proj m ≫ proj n = 0)
    {W} {r : RepBy W U}
    {V} {s : RepBy V ((fan).obj U)}
    (e : (Obj.change (fan)).obj W ≅ V)
    (he : (r.change (fan)).Rel s e.hom (𝟙 _))
    {X} (rep : (reps _).essImage X)
    {q : V ⟶ X} {t : X ⟶ V}
    (qt : s.Rel s (q ≫ t) (bat (dot β))) (tq : t ≫ q = 𝟙 _)
    (h : b.Batch β) :
    let read := (VP.adj h).change.lift (e.hom ≫ q)
    let join := (VP.adj h).change.desc (t ≫ e.inv)
    read ≫ join = 𝟙 _ ∧ join ≫ read = 𝟙 _ := by
  obtain ⟨Y, ⟨x⟩⟩ := RepBy.exists_repBy rep
  obtain ⟨ij, ji⟩ := assemble A B stable orth (q := s.send x q) (t := x.send s t)
    (by rw [← RepBy.send_comp, qt.send])
    (by rw [← RepBy.send_comp, tq, RepBy.send_id]) h
  have hi := rel_lift (VP.adj h) (he.comp (s.rel_send x q))
  have he' : s.Rel (r.change (fan)) e.inv (𝟙 _) := he.symm (i := Iso.refl _)
  have hj := rel_desc (VP.adj h) ((x.rel_send s t).comp he')
  rw [Category.id_comp] at hi
  rw [Category.comp_id] at hj
  exact ⟨(hi.comp hj).inject (by rw [ij]; exact .id _),
    (hj.comp hi).inject (by rw [ji]; exact .id _)⟩

end Tidebag

end BSD.P5.Windfall

end
end OAI.NumberTheory.BirchSwinnertonDyer
