module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Mat.Blocks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Operations
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FactorPrice

/-!
# Deck calculus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Flat
open scoped Classical

variable {J P Q : Type} {A B C D : Shape J}

/-- A deck realizes an address by a set of tuples in an ambient format:
think of the address labels as basis elements of a coordinate subspace.
This indirection is useful especially for block sums without the need
to explicitly pad matrices with zeros on mixed indices. -/
structure Deck (P : Type) (A : Shape J) where
  env : Shape J
  fmt : ∀ j, Format P (env j)
  code : ∀ j, A j → env j
  inj (j) : Function.Injective (code j)

namespace Deck

variable (F : Deck P A)

/-- Agreement of two labels at a position. -/
def agrees (j : J) (p : P) (a a' : A j) : Prop :=
  (F.fmt j).agrees p (F.code j a) (F.code j a')

theorem refl (j p a) : F.agrees j p a a := (F.fmt j).refl ..

/-- Inlay, respecting effective positions. -/
def Inlay (G : Deck P B) (f : ∀ j, A j → B j) : Prop :=
  ∀ j p a a', G.agrees j p (f j a) (f j a') ↔ F.agrees j p a a'

theorem inlay_id : F.Inlay F (fun _ a => a) := fun _ _ _ _ => Iff.rfl

section
variable {F} {G : Deck P B} {H : Deck P C}

theorem Inlay.injective {f} (h : F.Inlay G f) (j) : Function.Injective (f j) :=
  fun _ _ e => F.inj _ <| (F.fmt j).sep <| fun p => (h j p ..).mp (e ▸ G.refl ..)


theorem Inlay.comp {f g} (h : G.Inlay H g) (hf : F.Inlay G f) :
    F.Inlay H (fun j a => g j (f j a)) :=
  fun _ _ _ _ => (h ..).trans (hf ..)

theorem Inlay.symm {e : Reindex A B} (h : F.Inlay G (fun j => e j)) :
    G.Inlay F (fun j => e.symm j) := by
  intro j p b b'
  simpa using (h j p (e.symm j b) (e.symm j b')).symm
end

@[instance_reducible] def full (f : ∀ j, Format P (A j)) : Deck P A :=
  ⟨A,f,fun _ a => a,fun _ => Function.injective_id⟩

@[simp] theorem agrees_full (f : ∀ j, Format P (A j)) (j p a a') :
    (full f).agrees j p a a' ↔ (f j).agrees p a a' := Iff.rfl

theorem inlay_code : F.Inlay (full F.fmt) F.code := fun _ _ _ _ => Iff.rfl

@[instance_reducible] def leg (p : P) (A : Shape J) : Deck P A :=
  full fun j => .leg p (A j)

@[simp] theorem agrees_leg (p : P) (j q a a') :
    (leg p A).agrees j q a a' ↔ (p = q → a = a') := Iff.rfl

@[instance_reducible] def map (f : P → Q) : Deck Q A :=
  ⟨F.env,fun j => (F.fmt j).map f,F.code,F.inj⟩

@[simp] theorem agrees_map (f : P → Q) (j q a a') :
    (F.map f).agrees j q a a' ↔ ∀ p, f p = q → F.agrees j p a a' := Iff.rfl


theorem Inlay.map {F} {G : Deck P B} {f : ∀ j, A j → B j}
    (h : Inlay F G f) (u : P → Q) :
    (F.map u).Inlay (G.map u) f := by intro j p a a'; unfold Inlay at h; simp [h]

private theorem cong {E : Shape J} (M N : ∀ j, Format P (E j)) (c : ∀ j, A j → E j)
    (h) (e : ∀ j, M j = N j) :
    (⟨E,M,c,h⟩ : Deck P A) = ⟨E,N,c,h⟩ := by cases funext e; rfl

@[simp] theorem map_id : F.map id = F :=
  cong _ _ _ _ fun _ => Format.map_id _

@[simp] theorem map_map {R : Type} (f : P → Q) (g : Q → R) :
    (F.map f).map g = F.map (fun p => g (f p)) :=
  cong _ _ _ _ fun _ => Format.map_map ..

@[simp] theorem map_leg (p : P) (f : P → Q) :
    (leg p A).map f = leg (f p) A :=
  cong _ _ _ _ fun _ => Format.map_leg ..

variable (G : Deck P B)

/-- Product of decks. -/
@[instance_reducible] def prod : Deck P (A*B) where
  env := F.env * G.env
  fmt j := (F.fmt j).prod (G.fmt j)
  code j x := (F.code j x.1, G.code j x.2)
  inj j _ _ e := Prod.ext (F.inj j (congrArg Prod.fst e)) (G.inj j (congrArg Prod.snd e))

@[simp] theorem agrees_prod (j p x y) :
    (F.prod G).agrees j p x y ↔ F.agrees j p x.1 y.1 ∧ G.agrees j p x.2 y.2 := Iff.rfl


@[simp] theorem map_prod (f : P → Q) : (F.prod G).map f = (F.map f).prod (G.map f) :=
  cong _ _ _ _ fun _ => Format.map_prod ..

theorem Inlay.prod {F G} {H : Deck P C} {I : Deck P D}
    {f : ∀ j, A j → C j} {g : ∀ j, B j → D j} (hf : Inlay F H f) (hg : Inlay G I g) :
    (F.prod G).Inlay (H.prod I) (fun j x => (f j x.1,g j x.2)) :=
  fun _ _ _ _ => and_congr (hf ..) (hg ..)

theorem inlay_assoc (H : Deck P C) :
    ((F.prod G).prod H).Inlay (F.prod (G.prod H)) (fun j => Reindex.assoc A B C j) :=
  fun _ _ _ _ => and_assoc.symm

theorem inlay_swap :
    (F.prod G).Inlay (G.prod F) (fun j => Reindex.swap A B j) :=
  fun _ _ _ _ => and_comm

theorem inlay_unitL (E : Deck P (1 : Shape J)) :
    (E.prod F).Inlay F (fun j => Reindex.unitL A j) := by
  intro j p a a'
  exact (and_iff_right (show E.agrees j p a.1 a'.1 from E.refl ..)).symm

theorem inlay_unitR (E : Deck P (1 : Shape J)) :
    (F.prod E).Inlay F (fun j => Reindex.unitR A j) := by
  intro j p a a'
  exact (and_iff_left (show E.agrees j p a.2 a'.2 from E.refl ..)).symm

theorem inlay_left (b : ∀ j, B j) :
    F.Inlay (F.prod G) (fun j a => (a,b j)) :=
  fun _ _ _ _ => and_iff_left (G.refl ..)


theorem inlay_right (a : ∀ j, A j) :
    G.Inlay (F.prod G) (fun j b => (a j,b)) :=
  fun _ _ _ _ => and_iff_right (F.refl ..)

@[instance_reducible] def subset (f : ∀ j, B j → A j) (hf : ∀ j, Function.Injective (f j)) :
    Deck P B :=
  ⟨F.env,F.fmt,fun j b => F.code j (f j b),fun j => (F.inj j).comp (hf j)⟩

theorem inlay_subset (f : ∀ j, B j → A j) (hf) :
    (F.subset f hf).Inlay F f := fun _ _ _ _ => Iff.rfl

/-- Ambient support. -/
def On (j : J) (s : Set P) : Prop := (F.fmt j).On s

theorem On.mono {F : Deck P A} {j s t} (h : F.On j s) (i : s ⊆ t) :
    F.On j t := Format.On.mono h i

theorem On.map {F : Deck P A} {j s t} (h : F.On j s) {f : P → Q}
    (i : Set.MapsTo f s t) : (F.map f).On j t :=
  Format.On.map h i

theorem On.prod {F : Deck P A} {G : Deck P B} {j s} (h : F.On j s) (g : G.On j s) :
    (F.prod G).On j s := Format.On.prod h g

theorem on_leg {p : P} {s} (hp : p ∈ s) (A : Shape J) (j) :
    (leg p A).On j s := Format.leg_on hp _

end Deck

open Mat

variable {K : Type} [Field K]

namespace Mat


variable {f : ∀ j, A j → C j} {g : ∀ j, B j → D j}

theorem graph_mul_apply (j) (h : Function.Injective (f j))
    {U : Type} (x : Matrix (A j) U K) (a b) :
    (graph K f j * x) (f j a) b = x a b := by simp [graph, Matrix.mul_apply, h.eq_iff]

theorem mul_tr_graph_apply (j) (h : Function.Injective (g j))
    {U : Type} (x : Matrix U (B j) K) (a b) :
    (x * (graph K g).tr j) a (g j b) = x a b := by simp [graph, Matrix.mul_apply, h.eq_iff]

theorem tr_graph_graph (h : ∀ j, Function.Injective (f j)) :
    (graph K f).tr ◆ graph K f = 1 := by
  ext j a b
  simp only [mm_apply, tr_graph_mm_apply, one_apply]
  simp [graph, Matrix.one_apply,(h j).eq_iff,@eq_comm _ b a]

theorem in_range_of_ne (j) (x : Mat A B K) {c d}
    (h : (graph K f ◆ x ◆ (graph K g).tr) j c d ≠ 0) :
    c ∈ Set.range (f j) ∧ d ∈ Set.range (g j) := by
  obtain ⟨a,-,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨b,-,hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul ha)
  exact ⟨⟨a,by simpa [graph] using left_ne_zero_of_mul ha⟩,
    ⟨b,by simpa [graph] using right_ne_zero_of_mul hb⟩⟩

end Mat


namespace Deck

variable (F : Deck P A) (G : Deck P B)

/-- Extend by zero. -/
def pad (x : Mat A B K) : Mat F.env G.env K :=
  graph K F.code ◆ x ◆ (graph K G.code).tr

@[simp] theorem pad_apply (x : Mat A B K) (j a b) :
    F.pad G x j (F.code j a) (G.code j b) = x j a b := by
  rw [pad, mm_apply, graph_mul_apply _ (F.inj j), mm_apply, mul_tr_graph_apply _ (G.inj j)]

theorem pad_support {x : Mat A B K} {j a b} (h : F.pad G x j a b ≠ 0) :
    a ∈ Set.range (F.code j) ∧ b ∈ Set.range (G.code j) := Mat.in_range_of_ne _ _ h

@[simp] theorem pad_zero : F.pad G (0 : Mat A B K) = 0 := by simp [pad]

@[simp] theorem pad_add (x y : Mat A B K) :
    F.pad G (x+y) = F.pad G x + F.pad G y := by simp [pad]

@[simp] theorem pad_tr (x : Mat A B K) :
    G.pad F x.tr = (F.pad G x).tr := by simp [pad]

@[simp] theorem pad_smul (r) (x : Mat A B K) :
    F.pad G ((r : J → K) • x) = r • F.pad G x := by simp [pad]

theorem pad_mm (H : Deck P C) (x : Mat A B K) (y : Mat B C K) :
    F.pad H (x ◆ y) = F.pad G x ◆ G.pad H y := by
  simp only [pad, mm_assoc]
  rw [← mm_assoc (graph K G.code).tr, tr_graph_graph G.inj, one_mm]


theorem pad_kron (H : Deck P C) (I : Deck P D) (x : Mat A B K) (y : Mat C D K) :
    (F.prod H).pad (G.prod I) (x ⍟ y) = F.pad G x ⍟ H.pad I y := by
  unfold pad
  rw [← kron_mm, ← kron_mm, ← tr_kron, kron_graph, kron_graph]
  rfl

theorem pad_full (f : ∀ j, Format P (A j)) (g : ∀ j, Format P (B j)) (x : Mat A B K) :
    (full f).pad (full g) x = x := by ext j a b; exact pad_apply ..

/-- Edge tensor: decks together, coefficients padded. -/
@[instance_reducible]
def tensor (x : Mat A B K) (j : J) : Ten P K :=
  .of ((F.fmt j).prod (G.fmt j)) fun a => F.pad G x j a.1 a.2

/-- Family of tensor prices. -/
def cost (p : J → TF P K) (x : Mat A B K) (j : J) : WithBot ℝ :=
  p j (F.tensor G x j)


section

variable (p : J → TF P K)

@[simp] theorem cost_eq_bot (x : Mat A B K) (j) :
    F.cost G p x j = ⊥ ↔ x j = 0 := by
  rw [cost,(p j).eq_bot_iff,Ten.NZ,not_not]
  constructor
  · intro e
    ext a b
    rw [← F.pad_apply G x j a b]
    exact congrFun e (F.code j a,G.code j b)
  · intro e
    funext i
    change F.pad G x j i.1 i.2 = 0
    simp [pad,e]

@[simp] theorem cost_zero (j) :
    F.cost G p 0 j = ⊥ := by simp

theorem cost_tr (x : Mat A B K) :
    G.cost F p x.tr = F.cost G p x := by
  funext j
  apply (p j).iso
  refine { toEquiv := Equiv.prodComm .., agrees_iff := and_comm, val_eq := ?_ }
  intro i
  change F.pad G x j i.2 i.1 = G.pad F x.tr j i.1 i.2
  rw [pad_tr]; rfl

theorem cost_kron (H : Deck P C) (I : Deck P D) (x : Mat A B K) (y : Mat C D K) :
    (F.prod H).cost (G.prod I) p (x ⍟ y) = F.cost G p x + H.cost I p y := by
  funext j
  rw [Pi.add_apply,cost,cost,cost, ← TF.mul]
  apply (p j).iso
  refine { toFun := fun i => ((i.1.1,i.2.1),(i.1.2,i.2.2))
           invFun := fun i => ((i.1.1,i.2.1),(i.1.2,i.2.2))
           agrees_iff := and_and_and_comm
           val_eq := ?_ }
  intro i
  unfold tensor; rw [pad_kron]; rfl


theorem cost_smul (r : J → K) (x : Mat A B K) (j) :
    F.cost G p (r • x) j = (p j).logVal (r j) + F.cost G p x j := by
  rw [cost,cost,← TF.apply_smul]
  unfold tensor
  rw [pad_smul]
  rfl

theorem logVal_le (x : Mat A B K) (j a b) :
    (p j).logVal (x j a b) ≤ F.cost G p x j := by
  rw [← F.pad_apply G x j a b]
  exact (p j).entry_le (F.tensor G x j) (F.code j a,G.code j b)

theorem tensor_map (u : P → Q) (x : Mat A B K) (j) :
    (F.map u).tensor (G.map u) x j = (F.tensor G x j).push u :=
  Ten.of_fmt_eq (Format.map_prod ..).symm _

private theorem same_charge (p' : TF P K) (t u : Ten P K) (r : t.I → u.I → Prop)
    (h : Match (t.fmt.layout 0) (fun _ : Unit => t.val)
      (u.fmt.layout 0) (fun _ => u.val) r) :
    p' t = p' u := by
  have e := congrArg (fun a => Factor.price a p') (Factor.of_eq.mpr ⟨_,h⟩)
  simp [Factor.price_of,TF.price_eq_eval,finsum_eq_sum_of_fintype] at e
  exact e


variable {F G}

/-- Price does not see padding or inlay of address labels. -/
theorem cost_inlay {f} {H : Deck P C} (hf : F.Inlay H f)
    {g} {I : Deck P D} (hg : G.Inlay I g) (x : Mat A B K) :
    H.cost I p (graph K f ◆ x ◆ (graph K g).tr) = F.cost G p x := by
  funext j
  symm
  apply same_charge _ _ _ (fun i i' => ∃ a b, i = (F.code j a,G.code j b) ∧
    i' = (H.code j (f j a),I.code j (g j b)))
  constructor
  · rintro _ ⟨i,k⟩ h
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := F.pad_support G (a:=i) (b:=k) h
    exact ⟨_,a,b,rfl,rfl⟩
  · rintro _ ⟨i,k⟩ h
    obtain ⟨⟨c,rfl⟩,⟨d,rfl⟩⟩ := H.pad_support I (a:=i) (b:=k) h
    change H.pad I _ _ _ _ ≠ 0 at h
    rw [pad_apply] at h
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := in_range_of_ne j x h
    exact ⟨_,a,b,rfl,rfl⟩
  · rintro _ _ _ _ ⟨_,_,rfl,rfl⟩ ⟨_,_,rfl,rfl⟩ _
    exact and_congr (hf ..).symm (hg ..).symm
  · intros; rfl

  · rintro _ _ ⟨a,b,rfl,rfl⟩ _
    change F.pad G x _ _ _ = H.pad I _ _ _ _
    rw [pad_apply,pad_apply,mm_apply,graph_mul_apply _ (hf.injective j),
      mm_apply,mul_tr_graph_apply _ (hg.injective j)]

theorem cost_inlay_left {f} {H : Deck P C} (hf : F.Inlay H f)
    (G : Deck P B) (x : Mat A B K) :
    H.cost G p (graph K f ◆ x) = F.cost G p x := by
  simpa using cost_inlay p hf G.inlay_id x

end

private theorem stitch {I L M : Type} [Fintype I] [Fintype L] [Fintype M]
    (f : Format P I) (g : Format P L) (h : Format P M)
    (p : TF P K) (x : Matrix I L K) (y : Matrix L M K) :
    p.on (f.prod h) (fun z => (x * y) z.1 z.2) ≤
      p.on (f.prod g) (fun z => x z.1 z.2) + p.on (g.prod h) (fun z => y z.1 z.2) := by
  let src := (f.prod g).prod (g.prod h)
  let tgt := f.prod h
  let k : Ker (Box.of src) (Box.of tgt) K :=
    { val := fun z w =>
        if (z.1.1,z.1.2,z.2.2) = (w.1,z.2.1,w.2) then 1 else 0
      sep := Format.Sep.delta (F := src.prod tgt) (G := f.prod (g.prod h))
        (fun a => (a.1.1.1,a.1.1.2,a.1.2.2)) (fun a => (a.2.1,a.1.2.1,a.2.2))
        (fun _ _ _ e => ⟨e.1.1.1,e.1.1.2,e.1.2.2⟩)
        (fun _ _ _ e => ⟨e.2.1,e.1.2.1,e.2.2⟩) }
  let u (z : (I × L) × (L × M)) := x z.1.1 z.1.2 * y z.2.1 z.2.2

  have e : (fun z : I × M => (x*y) z.1 z.2) = k.act u := by
    funext z
    change (x*y) _ _ = ∑ᶠ w : (I × L) × (L × M), _
    simp [k, u, finsum_eq_sum_of_fintype, Fintype.sum_prod_type, ite_and,
      Matrix.mul_apply]
  rw [e]
  unfold TF.on
  rw [← TF.mul]
  apply p.act_le k
  intro i j
  simp only [k]
  split <;> simp

/-- Stitching charge. -/
theorem cost_mm (H : Deck P C) (p : J → TF P K) (x : Mat A B K) (y : Mat B C K) :
    F.cost H p (x ◆ y) ≤ F.cost G p x + G.cost H p y := by
  intro j
  rw [Pi.add_apply,cost,cost,cost]
  unfold tensor
  rw [F.pad_mm G,mm_apply]
  exact stitch ..


private theorem on_nonpos {I : Type} [Finite I] (f : Format P I) (p : TF P K)
    (x : I → K) (hx : f.Sep x) (h : ∀ i, p.logVal (x i) ≤ 0) :
    p.on f x ≤ 0 := by
  let k : Ker (Box.unit P) (Box.of f) K := ⟨fun _ => x,hx.snd⟩
  have e : x = k.act (fun _ => 1) := by
    funext i
    change _ = ∑ᶠ _ : Unit, 1 * x _
    simp [finsum_eq_sum_of_fintype]
  rw [e, ← p.apply_one]
  exact p.act_le _ (fun _ i => h i) _

theorem cost_full_one (f : ∀ j, Format P (A j)) (p : J → TF P K) :
    (full f).cost (full f) p 1 ≤ 0 := by
  intro j
  rw [cost]
  unfold tensor
  rw [pad_full,one_apply]
  apply on_nonpos
  · exact Format.Sep.delta (F := (f j).prod (f j)) _ _
      Format.morph_fst Format.morph_snd
  · intro i
    rw [Matrix.one_apply]
    split <;> simp

end Deck
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
