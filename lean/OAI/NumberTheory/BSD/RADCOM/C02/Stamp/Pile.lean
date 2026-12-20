module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Basic

/-!
# Piles

Quotient monoid of caged card arrays (up to layout renaming and column isomorphism).
We allow a bounded weight on columns; it doesn't affect the price. We'll use it
for the picker rule.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open scoped Classical
open OAI.NumberTheory.BSD.RADCOM.Layout

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

/-- A weighted array of cards. -/
structure Scroll (S : Setup K I) (D : Decor τ) where
  lay : Layout τ
  card : I → Card K D lay
  caged : Caged S.u card
  wt : ∀ i, (card i).X → ℕ
  bound : ∃ N, ∀ i x, wt i x ≤ N

namespace Scroll

variable {g h k : Scroll S D}

abbrev X (g : Scroll S D) (i : I) := (g.card i).X

structure Iso (g h : Scroll S D) (e : Hom g.lay h.lay) (i : I) (f : g.X i ≃ h.X i) :
    Prop where
  rel (p x y) : (g.card i).view.rel p x y ↔ (h.card i).view.rel p (f x) (f y)
  score (x) : (g.card i).s x = (h.card i).s (f x)
  T (r x) : (g.card i).T r x = (h.card i).T (e.relabel D.alpha r) (f x)
  wt (x) : g.wt i x = h.wt i (f x)

def Rel (g h : Scroll S D) : Prop := ∃ e, ∀ᶠ i in S.u, ∃ f, Iso g h e i f

lemma Rel.refl (g : Scroll S D) : Rel g g :=
  ⟨.refl _, Eventually.of_forall fun _ =>
    ⟨.refl _, fun _ _ _ => .rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩⟩

lemma Rel.symm : Rel g h → Rel h g := by
  rintro ⟨e, p⟩
  refine ⟨e.symm, ?_⟩
  filter_upwards [p] with i hp
  obtain ⟨f,H⟩ := hp
  refine ⟨f.symm, ?_, ?_, ?_, ?_⟩
  · intros; rw [H.rel, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · intro; rw [H.score, Equiv.apply_symm_apply]
  · intros; rw [H.T, Hom.relabel_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · intro; rw [H.wt, Equiv.apply_symm_apply]

lemma Rel.trans : Rel g h → Rel h k → Rel g k := by
  rintro ⟨e,p⟩ ⟨d,q⟩
  refine ⟨e.trans d, ?_⟩
  filter_upwards [p,q] with i hp hq
  obtain ⟨f,H⟩ := hp
  obtain ⟨a,B⟩ := hq
  exact ⟨f.trans a, fun _ _ _ => (H.rel ..).trans (B.rel ..),
    fun _ => (H.score _).trans (B.score _),
    fun _ _ => by erw [Hom.relabel_trans]; exact (H.T ..).trans (B.T ..),
    fun _ => (H.wt _).trans (B.wt _)⟩

instance setoid : Setoid (Scroll S D) := ⟨Rel, Rel.refl, Rel.symm, Rel.trans⟩

lemma Iso.gen {e i f} (H : Iso g h e i f) :
    Gen.Iso (D.rename e (g.card i)) (h.card i) f := by
  refine ⟨H.rel, H.score, fun r x => ?_⟩
  change (g.card i).T ((e.relabel D.alpha).symm r) x = _
  rw [H.T, Equiv.apply_symm_apply]
  rfl

lemma Rel.live : Rel g h → (Live S.u g.card ↔ Live S.u h.card) := by
  rintro ⟨e,p⟩
  rw [← live_rename_iff e]
  exact eventually_congr (p.mono fun _ h => h.choose_spec.gen.ne_iff)

lemma Rel.val [ScoreAPI] (F : Hand s D) :
    Rel g h → F.val g.card = F.val h.card := by
  rintro ⟨e,p⟩
  rw [← F.rename g.caged e]
  exact F.val_iso (g.caged.rename e) h.caged (p.mono fun _ h => ⟨_,h.choose_spec.gen⟩)

@[instance_reducible] def mul (g h : Scroll S D) : Scroll S D where
  lay := g.lay ++ₗ h.lay
  card i := D.prod (g.card i) (h.card i)
  caged := g.caged.mul h.caged
  wt i x := g.wt i x.1 + h.wt i x.2
  bound := by
    obtain ⟨a,p⟩ := g.bound
    obtain ⟨b,q⟩ := h.bound
    exact ⟨a+b, fun _ _ => Nat.add_le_add (p ..) (q ..)⟩

lemma Rel.mul {h' : Scroll S D} : Rel g h → Rel k h' → Rel (g.mul k) (h.mul h') := by
  rintro ⟨e,p⟩ ⟨d,q⟩
  refine ⟨e.append d, ?_⟩
  filter_upwards [p,q] with i hp hq
  obtain ⟨f,H⟩ := hp
  obtain ⟨a,B⟩ := hq
  refine ⟨f.prodCongr a, fun _ _ _ => and_congr (H.rel ..) (B.rel ..),
    fun _ => congrArg₂ (·+·) (H.score _) (B.score _), ?_,
    fun _ => congrArg₂ (·+·) (H.wt _) (B.wt _)⟩
  refine (forall_pack _).mpr fun r s x => ?_
  erw [Hom.relabel_append]
  exact congrArg₂ (·*·) (H.T r x.1) (B.T s x.2)

lemma mul_comm (g h : Scroll S D) : Rel (g.mul h) (h.mul g) := by
  refine ⟨.swap _ _, Eventually.of_forall fun i =>
    ⟨.prodComm _ _, fun _ _ _ => and_comm, fun _ => add_comm .., ?_,
      fun _ => add_comm ..⟩⟩
  refine (forall_pack _).mpr fun r s x => ?_
  erw [Hom.relabel_swap]
  exact _root_.mul_comm ..

lemma mul_assoc (g h k : Scroll S D) : Rel ((g.mul h).mul k) (g.mul (h.mul k)) := by
  refine ⟨.assoc _ _ _, Eventually.of_forall fun i =>
    ⟨.prodAssoc _ _ _, fun _ _ _ => and_assoc, fun _ => add_assoc .., ?_,
      fun _ => add_assoc ..⟩⟩
  refine (forall_pack _).mpr ((forall_pack _).mpr fun r s t x => ?_)
  erw [Hom.relabel_assoc]
  exact _root_.mul_assoc ..

@[instance_reducible] def plain {g : I → Card K D L} (p : Caged S.u g) : Scroll S D :=
  ⟨L, g, p, fun _ _ => 0, 0, fun _ _ => le_rfl⟩

@[instance_reducible] def one : Scroll S D := plain (caged_idCard K S.u D empty)

omit [CharZero K] in
lemma wire_unit {R : Type} [Finite R] [Subsingleton R] (a b : R) :
    (Gen.wire K R 0).T a b = 1 := by
  rw [Subsingleton.elim b a]
  exact Matrix.one_apply_eq _

lemma one_mul (g : Scroll S D) : Rel (one.mul g) g := by
  refine ⟨.left _, Eventually.of_forall fun i =>
    ⟨.uniqueProd _ (D.Let empty), ?_, fun _ => zero_add _, ?_, fun _ => zero_add _⟩⟩
  · exact fun _ _ _ => and_iff_right (fun _ => Subsingleton.elim ..)
  · refine (forall_pack _).mpr fun r s x => ?_
    change (Gen.wire K (D.Let empty) 0).T r x.1 * (g.card i).T s x.2 =
      (g.card i).T s x.2
    rw [wire_unit, _root_.one_mul]

end Scroll

def Pile (S : Setup K I) (D : Decor τ) :=
  Quotient (Scroll.setoid (S := S) (D := D))

def Scroll.pile (g : Scroll S D) : Pile S D := Quotient.mk _ g

lemma Scroll.Rel.pile {g h : Scroll S D} (r : g.Rel h) : g.pile = h.pile :=
  Quotient.sound r

@[elab_as_elim, cases_eliminator]
lemma Pile.ind {motive : Pile S D → Prop} (x) (mk : ∀ g, motive (Scroll.pile g)) : motive x :=
  Quotient.inductionOn x mk

namespace Pile

instance : One (Pile S D) := ⟨Scroll.one.pile⟩
instance : Mul (Pile S D) := ⟨Quotient.map₂ Scroll.mul (fun _ _ p _ _ q => Scroll.Rel.mul p q)⟩

instance : CommMonoid (Pile S D) where
  mul_assoc x y z := by cases x; cases y; cases z; exact (Scroll.mul_assoc ..).pile
  mul_comm x y := by cases x; cases y; exact (Scroll.mul_comm ..).pile
  one_mul x := by cases x; exact (Scroll.one_mul _).pile
  mul_one x := by cases x; exact ((Scroll.mul_comm ..).trans (Scroll.one_mul _)).pile

def Live (x : Pile S D) : Prop :=
  Quotient.lift (fun g : Scroll S D => Stamp.Live S.u g.card)
    (fun _ _ r => propext (Scroll.Rel.live r)) x

@[simp] lemma live_mul (x y : Pile S D) : (x * y).Live ↔ x.Live ∧ y.Live := by
  cases x; cases y; exact live_mul_iff

@[simp] lemma live_one : (1 : Pile S D).Live := live_idCard ..

end Pile

def Caged.pile {g : I → Card K D L} (hg : Caged S.u g) : Pile S D := (Scroll.plain hg).pile

lemma Scroll.pile_mul (g h : Scroll S D) : (g.mul h).pile = g.pile * h.pile := rfl

lemma Caged.pile_mul {M : Layout τ} {g : I → Card K D L} {h : I → Card K D M}
    (hg : Caged S.u g) (hh : Caged S.u h) :
    (hg.mul hh).pile = hg.pile * hh.pile := rfl

lemma Caged.pile_rename {M : Layout τ} {g : I → Card K D L} (hg : Caged S.u g)
    (e : Hom L M) : (hg.rename e).pile = hg.pile := by
  symm
  refine Scroll.Rel.pile ⟨e, Eventually.of_forall fun i =>
    ⟨.refl _, fun _ _ _ => .rfl, fun _ => rfl, ?_, fun _ => rfl⟩⟩
  intro r x
  change (g i).T r x = (g i).T ((e.relabel D.alpha).symm (e.relabel D.alpha r)) x
  rw [Equiv.symm_apply_apply]

namespace Hand

variable [ScoreAPI] (F : Hand s D)

def price : Pile S D → WithBot (Money s.u) :=
  Quotient.lift (fun g : Scroll S D => F.val g.card)
    (fun _ _ r => Scroll.Rel.val F r)

lemma price_ne_bot {x : Pile S D} : F.price x ≠ ⊥ ↔ x.Live := by
  obtain ⟨g⟩ := x; exact F.ne_bot g.caged

lemma price_mul (x y : Pile S D) : F.price (x * y) = F.price x + F.price y := by
  obtain ⟨g⟩ := x; obtain ⟨h⟩ := y
  exact F.prod g.caged h.caged

lemma price_one : F.price 1 = 0 := by
  exact (F.val_tax Layout.empty).trans (by rw [tax_empty, WithBot.coe_zero])

lemma price_pow (x : Pile S D) (n : ℕ) : F.price (x ^ n) = n • F.price x := by
  induction n with
  | zero => rw [pow_zero, price_one, zero_smul]
  | succ n ih => rw [pow_succ, price_mul, ih, succ_nsmul]

lemma price_prod {ι : Type*} (t : Finset ι) (x : ι → Pile S D) :
    F.price (∏ i ∈ t, x i) = ∑ i ∈ t, F.price (x i) := by
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, price_one]
  | insert a t h ih => rw [Finset.prod_insert h, Finset.sum_insert h, price_mul, ih]

end Hand
end OAI.NumberTheory.BSD.RADCOM.Stamp
