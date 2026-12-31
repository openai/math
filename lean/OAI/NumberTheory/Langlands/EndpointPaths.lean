module

public import OAI.NumberTheory.Langlands.WideA.AbelWide
public import OAI.NumberTheory.Langlands.SerreFractions
public import OAI.NumberTheory.Langlands.ActionA.Functor
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import OAI.NumberTheory.Langlands.Length.LengthBasic
public import OAI.NumberTheory.Langlands.AFBasic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Algebra.Ring.Real
import OAI.NumberTheory.Langlands.Length.SbDist
import Mathlib.Tactic.Linarith

/-!
# Faults and paths

Wide subcategories, actions and localizations at endpoints.

An object has, in each of a family of evaluations, a distinguished subobject.
An arrow may try to send the cuts into each other. Keep track of fault by a
possibly degenerate length; also allow exact sending.
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

variable {A C D : Ac.{0}}

/-- Object indices in an additive category. -/
structure Tags (C : Ac.{0}) where
  tag : C → Type
  zero : tag 0
  plus {X Y} : tag X → tag Y → tag (bip X Y)

namespace Tags

variable (p : Tags C)

structure Ob where
  base : C
  tag : p.tag base

def cat : Ac where
  Carrier := Ob p
  Hom X Y := Mor X.base Y.base
  id X := aid X.base
  seq f g := f ≫ₐ g
  id_seq f := Mor.aid_seq f
  seq_id f := Mor.seq_aid f
  seq_assoc f g h := Mor.seq_assoc f g h
  add_seq f f' g := Mor.add_seq f f' g
  seq_add f g g' := Mor.seq_add f g g'
  zero := ⟨0, p.zero⟩
  id_zero := Mor.aid_zero C
  plus X Y := ⟨_,p.plus X.tag Y.tag⟩
  fst := bip.fst
  snd := bip.snd
  inl := bip.inl
  inr := bip.inr
  inl_fst _ _ := bip.inl_fst ..
  inl_snd _ _ := bip.inl_snd ..
  inr_fst _ _ := bip.inr_fst ..
  inr_snd _ _ := bip.inr_snd ..
  total _ _ := bip.total ..

@[instance_reducible]
def forget : AF p.cat C where
  obj := Ob.base
  map f := f
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

/-- Arrow of tagged objects. -/
@[instance_reducible]
def arrow {X Y : p.cat} (f : Mor (p.forget X) (p.forget Y)) : Mor X Y := f

def liftIso {X Y : p.cat} (e : IsoA (p.forget X) (p.forget Y)) : IsoA X Y where
  hom := e.hom
  inv := e.inv
  hom_inv := e.hom_inv
  inv_hom := e.inv_hom

variable [Tensor A]

/-- Lift action. Arbitrary choice of tags. -/
@[instance_reducible]
def action (S : ActionA C A)
    (tensor : ∀ X : p.cat, ∀ a, p.tag (S (p.forget X) a)) : ActionA p.cat A where
  obj X a := ⟨_,tensor X a⟩
  map f g := p.arrow (S.map (p.forget.map f) g)
  map_aid X a := S.map_aid (p.forget X) a
  map_seq f g u v := S.map_seq (p.forget.map f) (p.forget.map g) u v
  add_map f g u := S.add_map (p.forget.map f) (p.forget.map g) u
  map_add f u v := S.map_add (p.forget.map f) u v
  unit X := p.liftIso (S.unit (p.forget X))
  assoc X a b := p.liftIso (S.assoc (p.forget X) a b)
  unit_nat f := S.unit_nat (p.forget.map f)
  assoc_nat f := S.assoc_nat (p.forget.map f)

end Tags

section Action

variable [Tensor A]

/-- A wide subcategory inherits action and structural isomorphisms. -/
structure Stable (P : WideA C) (S : ActionA C A) : Prop where
  map : ∀ ⦃X Y a b⦄ ⦃f : Mor X Y⦄, P.allows f → (g : Mor a b) → P.allows (S.map f g)
  unit (X) : P.allows (S.unit X).hom ∧ P.allows (S.unit X).inv
  assoc (X a b) : P.allows (S.assoc X a b).hom ∧ P.allows (S.assoc X a b).inv

@[instance_reducible]
def Stable.action {P : WideA C} {S : ActionA C A} (h : Stable P S) :
    ActionA P.cat A where
  obj X a := P.of (S (P.incl X) a)
  map f g := P.arrow (h.map (P.allows_incl f) g)
  map_aid X a := P.faithful (S.map_aid (P.incl X) a)
  map_seq f g u v := P.faithful (S.map_seq (P.incl.map f) (P.incl.map g) u v)
  add_map f g u := P.faithful (S.add_map (P.incl.map f) (P.incl.map g) u)
  map_add f u v := P.faithful (S.map_add (P.incl.map f) u v)
  unit X := P.iso (S.unit (P.incl X)) (h.unit _)
  assoc X a b := P.iso (S.assoc (P.incl X) a b) (h.assoc ..)
  unit_nat f := P.faithful (S.unit_nat (P.incl.map f))
  assoc_nat f u v := P.faithful (S.assoc_nat (P.incl.map f) u v)

end Action

/-- Localization between two wide subcategories. -/
structure Unlock (P Q : WideA C) : Prop where
  sub : ∀ ⦃X Y⦄ ⦃f : Mor X Y⦄, P.allows f → Q.allows f
  roof : ∀ ⦃X Y⦄ ⦃f : Mor X Y⦄, Q.allows f →
    ∃ (Z : C) (i : IsoA Z X), P.allows i.hom ∧ Q.allows i.inv ∧ P.allows (i.hom ≫ₐ f)

namespace Unlock

variable {P Q : WideA C} (h : Unlock P Q)

@[instance_reducible] def forward : AF P.cat Q.cat :=
  Q.lift P.incl (fun _ _ f => h.sub (P.allows_incl f))

/-- Identity on objects, biproducts, etc. -/
@[instance_reducible] def data : Serre.Data P.cat where
  Hom X Y := Mor (h.forward X) (h.forward Y)
  seq f g := f ≫ₐ g
  map f := h.forward.map f
  map_seq := h.forward.map_seq
  map_add := h.forward.map_add
  id_seq f := Mor.aid_seq f
  seq_id f := Mor.seq_aid f
  seq_assoc f g k := Mor.seq_assoc f g k
  add_seq f f' g := Mor.add_seq f f' g
  seq_add f g g' := Mor.seq_add f g g'

def denom {X Y : P.cat} (f : Mor X Y) : Prop := (h.forward.map f).IsIso

theorem frac : h.data.RightFrac h.denom where
  inverts := fun _ _ _ hx => hx
  cancel {X _ f g} e := by
    have fg : f = g := P.faithful (congrArg Q.incl.map e)
    refine ⟨X,aid X,(IsoA.refl (h.forward X)).hom_isIso,?_⟩
    rw [fg]
  roof {X Y} g := by
    change Mor (h.forward X) (h.forward Y) at g
    obtain ⟨Z,i,hs,t,u⟩ := h.roof (Q.allows_incl g)
    let j : IsoA (Q.of Z) (h.forward X) := Q.iso i ⟨h.sub hs,t⟩
    exact ⟨P.of Z,P.arrow hs,P.arrow u,j.hom_isIso,Q.faithful rfl⟩

@[instance_reducible] def desc (F : AF P.cat D) (hf : F.Inverts h.denom) : AF Q.cat D :=
  h.frac.desc _ hf

theorem desc_map (F : AF P.cat D) (hf : F.Inverts h.denom) {X Y} (f : Mor X Y) :
    (h.desc F hf).map (h.forward.map f) = F.map f :=
  h.frac.desc_map _ _ _

/-- Naturality out of the localization. -/
theorem natural {F G : AF Q.cat D} (t : ∀ X, Mor (F X) (G X))
    (hp : ∀ {X Y} (f : Mor X Y), F.map (h.forward.map f) ≫ₐ t _ =
      t _ ≫ₐ G.map (h.forward.map f))
    {X Y} (f : Mor X Y) :
    F.map f ≫ₐ t _ = t _ ≫ₐ G.map f :=
  h.frac.natural F G t hp f

theorem binaturality {F G : BiAF Q.cat A D} (t : ∀ X a, Mor (F X a) (G X a))
    (hp : ∀ {X Y a b} (f : Mor X Y) (g : Mor a b),
      F.map (h.forward.map f) g ≫ₐ t _ _ = t _ _ ≫ₐ G.map (h.forward.map f) g)
    {X Y a b} (f : Mor X Y) (g : Mor a b) :
    F.map f g ≫ₐ t _ _ = t _ _ ≫ₐ G.map f g := by
  have left : F.map f (aid a) ≫ₐ t _ _ = t _ _ ≫ₐ G.map f (aid a) :=
    h.natural (F := F.right a) (G := G.right a) (fun X => t X a)
      (fun m => hp m (aid a)) f
  have right : F.map (aid Y) g ≫ₐ t _ _ = t _ _ ≫ₐ G.map (aid Y) g :=
    hp (aid (P.of (Q.incl Y))) g
  rw [← Mor.seq_aid f, ← Mor.aid_seq g, F.map_seq, G.map_seq, Mor.seq_assoc, right,
    ← Mor.seq_assoc, left, Mor.seq_assoc]

def descMove [Tensor A] {S : ActionA C A} {T : ActionA D A}
    (ps : Stable P S) (qs : Stable Q S)
    {F : AF P.cat D} (hf : F.Inverts h.denom)
    (m : BiAI (T.pre F (AF.id A)) (ps.action.post F)) :
    BiAI (T.pre (h.desc F hf) (AF.id A)) (qs.action.post (h.desc F hf)) where
  app X a := m.app (P.of (Q.incl X)) a
  natural f g := by
    refine h.binaturality (F := T.pre (h.desc F hf) (AF.id A))
      (G := qs.action.post (h.desc F hf))
      (fun X a => (m.app (P.of (Q.incl X)) a).hom) ?_ f g
    intro X Y a b u v
    change T.map ((h.desc F hf).map (h.forward.map u)) v ≫ₐ (m.app Y b).hom =
      (m.app X a).hom ≫ₐ (h.desc F hf).map (h.forward.map (ps.action.map u v))
    erw [h.desc_map,h.desc_map]
    exact m.natural u v

end Unlock
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

variable {H : Ac.{0}} [Abel H]

section Defect
variable (l : Length H ℝ) {X Y Z : H}

def defect (U : Sb X) (V : Sb Y) (f : Mor X Y) :=
  l.sb U - l.sb (U ⊓ f.pull V)

theorem defect_nonneg (U : Sb X) (V : Sb Y) (f : Mor X Y) : 0 ≤ defect l U V f :=
  sub_nonneg.mpr (l.sb_mono inf_le_left)

theorem defect_of_sends {U : Sb X} {V : Sb Y} {f : Mor X Y} (h : f.Sends U V) :
    defect l U V f = 0 := by
  rw [defect,inf_eq_left.mpr (Mor.sends_iff_pull.mp h),sub_self]

theorem defect_pull (U : Sb X) (W : Sb Z) (f : Mor X Y) (g : Mor Y Z) :
    defect l U (g.pull W) f = defect l U W (f ≫ₐ g) := by
  rw [defect,defect,Mor.seq_pull]


theorem defect_eq (U : Sb X) (V : Sb Y) (f : Mor X Y) :
    defect l U V f = l.sb (f.push U) - l.sb (f.push U ⊓ V) := by
  rw [defect,← l.sb_push_add f U,← l.sb_push_add f (U ⊓ f.pull V),
    Mor.push_inf_pull, inf_assoc,inf_of_le_right (f.ker_le_pull V),
    add_sub_add_right_eq_sub]

theorem defect_push (U : Sb X) (W : Sb Z) (f : Mor X Y) (g : Mor Y Z) :
    defect l (f.push U) W g = defect l U W (f ≫ₐ g) := by
  rw [defect_eq,defect_eq,Mor.seq_push]

theorem defect_seq (U : Sb X) (V : Sb Y) (W : Sb Z) (f : Mor X Y) (g : Mor Y Z) :
    defect l U W (f ≫ₐ g) ≤ defect l U V f + defect l V W g := by
  rw [← defect_push, defect_eq l U, defect, defect]
  have h := l.sub_inf_le (g.pull W) (inf_le_right (a := f.push U) (b := V))
  have h' := l.sb_mono (inf_le_inf_right (g.pull W) (inf_le_left (a := f.push U) (b := V)))
  linarith only [h,h']

theorem pull_add_le (V : Sb Y) (f g : Mor X Y) :
    f.pull V ⊓ g.pull V ≤ (f + g).pull V := by
  intro x hx
  rw [Mor.mem_pull]
  simpa using V.add_mem (Mor.mem_pull.mp hx.1) (Mor.mem_pull.mp hx.2)

theorem defect_add (U : Sb X) (V : Sb Y) (f g : Mor X Y) :
    defect l U V (f+g) ≤ defect l U V f + defect l U V g := by
  rw [defect, defect, defect]
  have h := l.sub_inf_le (g.pull V) (inf_le_left (a := U) (b := f.pull V))
  rw [inf_assoc] at h
  linarith only [h, l.sb_mono (inf_le_inf_left U (pull_add_le V f g))]

theorem inv_pull_eq (U : Sb X) (e : IsoA X Y) : e.inv.pull U = e.hom.push U := by
  calc
    _ = e.hom.push (e.hom.pull (e.inv.pull U)) := by
      rw [Mor.push_pull,e.hom_epic.range,inf_top_eq]
    _ = _ := by rw [← Mor.seq_pull,e.hom_inv]; simp

theorem defect_inv (U : Sb X) (V : Sb Y) (e : IsoA X Y) :
    defect l V U e.inv = defect l U V e.hom + (l.sb V - l.sb U) := by
  rw [defect, inv_pull_eq, defect_eq, inf_comm, l.sb_push_monic e.hom_monic]
  abel

end Defect

open Filter Topology
variable {I : Type}

/-- An allowance for a family of faults. -/
structure Allow (I : Type) where
  holds : (I → ℝ) → Prop
  zero : holds 0
  add {f g} : holds f → holds g → holds (fun i => f i + g i)
  mono {f g} : 0 ≤ f → f ≤ g → holds g → holds f

namespace Allow

/-- Fault tending to zero. -/
def tiny (U : UFrame I) : Allow I where
  holds f := Tendsto f U.f (𝓝 0)
  zero := tendsto_const_nhds
  add h k := by simpa using h.add k
  mono h k g := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds g h k

/-- Fault ultimately bounded. -/
def finite (U : Filter I) : Allow I where
  holds f := ∃ c, ∀ᶠ i in U, f i ≤ c
  zero := ⟨0,Eventually.of_forall fun _ => le_rfl⟩
  add := by
    rintro _ _ ⟨c,h⟩ ⟨d,k⟩
    exact ⟨c+d,(h.and k).mono fun _ e => add_le_add e.1 e.2⟩
  mono _ h := fun ⟨c,k⟩ => ⟨c,k.mono fun i => le_trans (h i)⟩

theorem finite_of_tiny {U : UFrame I} {f} (h : (tiny U).holds f) : (finite U.f).holds f :=
  ⟨1,(show Tendsto f U.f (𝓝 0) from h).eventually
    (ge_mem_nhds (by norm_num))⟩

end Allow

variable {C : Ac.{0}}

/-- Categories by fault. -/
structure Panel (F : I → AF C H) where
  cut (i : I) (X : C) : Sb (F i X)
  fst (i : I) (X Y) : ((F i).map bip.fst).Sends (cut i (bip X Y)) (cut i X)
  snd (i : I) (X Y) : ((F i).map bip.snd).Sends (cut i (bip X Y)) (cut i Y)
  inl (i : I) (X Y) : ((F i).map bip.inl).Sends (cut i X) (cut i (bip X Y))
  inr (i : I) (X Y) : ((F i).map bip.inr).Sends (cut i Y) (cut i (bip X Y))

namespace Panel
variable {F : I → AF C H} (p : Panel F) (l : I → Length H ℝ)

def fault {X Y} (f : Mor X Y) (i) :=
  defect (l i) (p.cut i X) (p.cut i Y) ((F i).map f)

theorem fault_nonneg {X Y} (f : Mor X Y) : 0 ≤ p.fault l f :=
  fun _ => defect_nonneg ..

theorem fault_zero {X Y} {f : Mor X Y}
    (h : ∀ i, ((F i).map f).Sends (p.cut i X) (p.cut i Y)) :
    p.fault l f = 0 :=
  funext fun i => defect_of_sends _ (h i)

def exact : WideA C where
  allows {X Y} f := ∀ i, ((F i).map f).Sends (p.cut i X) (p.cut i Y)
  zero _ _ _ := by rw [Mor.sends_iff_pull]; simp
  id _ _ := by rw [Mor.sends_iff_pull]; simp
  neg _ _ _ h i := by rw [AF.map_neg, Mor.sends_iff_pull, Mor.neg_pull,
      ← Mor.sends_iff_pull]; exact h i
  add _ _ _ _ h k i := by
    rw [AF.map_add,Mor.sends_iff_pull]
    exact (le_inf (Mor.sends_iff_pull.mp (h i)) (Mor.sends_iff_pull.mp (k i))).trans
      (pull_add_le ..)
  seq _ _ _ _ _ h k i := by
    rw [AF.map_seq,Mor.sends_iff_pull,Mor.seq_pull]
    exact (Mor.sends_iff_pull.mp (h i)).trans
      (Mor.pull_mono _ (Mor.sends_iff_pull.mp (k i)))
  fst X Y i := p.fst i X Y
  snd X Y i := p.snd i X Y
  inl X Y i := p.inl i X Y
  inr X Y i := p.inr i X Y

theorem fault_allowed (w : Allow I) {X Y} {f : Mor X Y} (h : p.exact.allows f) :
    w.holds (p.fault l f) := by
  rw [p.fault_zero l h]
  exact w.zero

def approx (w : Allow I) : WideA C where
  allows f := w.holds (p.fault l f)
  zero _ _ := p.fault_allowed l w (p.exact.zero _ _)
  id X := p.fault_allowed l w (p.exact.id X)
  neg _ _ f h := by
    have : p.fault l (-f) = p.fault l f := by funext; simp [fault,defect]
    rwa [this]
  add _ _ _ _ h k := w.mono (p.fault_nonneg l _)
    (fun i => by simp only [fault, AF.map_add]; exact defect_add ..)
    (w.add h k)
  seq _ Y _ _ _ h k := w.mono (p.fault_nonneg l _)
    (fun i => by simp only [fault, AF.map_seq]; exact defect_seq _ _ (p.cut i Y) ..)
    (w.add h k)
  fst X Y := p.fault_allowed l w (p.exact.fst X Y)
  snd X Y := p.fault_allowed l w (p.exact.snd X Y)
  inl X Y := p.fault_allowed l w (p.exact.inl X Y)
  inr X Y := p.fault_allowed l w (p.exact.inr X Y)


/-- Cost of a formal inclusion. Charge lives on endpoint objects. -/
def gap (X Y : C) (i : I) : ℝ := (l i).sb (p.cut i Y) - (l i).sb (p.cut i X)

theorem fault_inv {X Y} (e : IsoA X Y) (i) :
    p.fault l e.inv i = p.fault l e.hom i + p.gap l X Y i :=
  defect_inv _ _ _ ((F i).iso e)

/-- Exact pull/push. -/
def TracksPull {X Y : C} (f : Mor X Y) : Prop :=
  ∀ i, ((F i).map f).pull (p.cut i Y) = p.cut i X
def TracksPush {X Y : C} (f : Mor X Y) : Prop :=
  ∀ i, ((F i).map f).push (p.cut i X) = p.cut i Y

theorem pull_exact {X Y} {f : Mor X Y} (h : p.TracksPull f) : p.exact.allows f :=
  fun i => Mor.sends_iff_pull.mpr (h i).ge
theorem push_exact {X Y} {f : Mor X Y} (h : p.TracksPush f) : p.exact.allows f :=
  fun i => Mor.sends_iff_push.mpr (h i).le

theorem pull_test {X Y Z} {f : Mor Y Z} (h : p.TracksPull f) (w : Allow I) (g : Mor X Y) :
    (p.approx l w).allows g ↔ (p.approx l w).allows (g ≫ₐ f) := by
  have : p.fault l g = p.fault l (g ≫ₐ f) := by
    funext i
    rw [fault, fault, AF.map_seq, ← defect_pull, h i]
  exact iff_of_eq (congrArg w.holds this)

theorem push_test {X Y Z} {f : Mor X Y} (h : p.TracksPush f) (w : Allow I) (g : Mor Y Z) :
    (p.approx l w).allows g ↔ (p.approx l w).allows (f ≫ₐ g) := by
  have : p.fault l g = p.fault l (f ≫ₐ g) := by
    funext i
    rw [fault, fault, AF.map_seq, ← defect_push, h i]
  exact iff_of_eq (congrArg w.holds this)

/-- Closure sufficient for the endpoint category: graph intersections
and images under sum onto one summand (put in an isomorphism). -/
structure Closed : Prop where
  graph : ∀ {X Y : C} (f : Mor X Y),
    ∃ (B : C) (e : IsoA B X), p.TracksPull (bip.lift e.hom (e.hom ≫ₐ f))
  sum : ∀ {X Y : C} (f : Mor Y X),
    ∃ (B : C) (e : IsoA X B), p.TracksPush (bip.desc e.hom (f ≫ₐ e.hom))

theorem _root_.OAI.NumberTheory.Langlands.WideA.allows_lift (w : WideA C)
    {X Y Z} {f : Mor X Y} {g : Mor X Z} (hf : w.allows f) (hg : w.allows g) :
    w.allows (bip.lift f g) :=
  w.add (w.seq hf (w.inl _ _)) (w.seq hg (w.inr _ _))

theorem _root_.OAI.NumberTheory.Langlands.WideA.allows_desc (w : WideA C)
    {X Y Z} {f : Mor Y X} {g : Mor Z X} (hf : w.allows f) (hg : w.allows g) :
    w.allows (bip.desc f g) :=
  w.add (w.seq (w.fst _ _) hf) (w.seq (w.snd _ _) hg)

theorem unlock (h : p.Closed) (w : Allow I) :
    Unlock p.exact (p.approx l w) where
  sub _ _ _ := p.fault_allowed l w
  roof := by
    intro X Y f hf
    obtain ⟨B,e,he⟩ := h.graph f
    have ht := p.pull_exact he
    refine ⟨B,e,?_,?_,?_⟩
    · simpa using p.exact.seq ht (p.exact.fst _ _)
    · rw [p.pull_test l he]
      rw [bip.seq_lift,e.inv_hom,e.inv_hom_seq]
      exact (p.approx l w).allows_lift ((p.approx l w).id _) hf
    · simpa using p.exact.seq ht (p.exact.snd _ _)

abbrev fine (U : UFrame I) := p.approx l (.tiny U)
abbrev coarse (U : UFrame I) := p.approx l (.finite U.f)

theorem unlock_coarse (h : p.Closed) (U : UFrame I) :
    Unlock (p.fine l U) (p.coarse l U) where
  sub _ _ _ := Allow.finite_of_tiny
  roof := by
    intro X Y f hf
    obtain ⟨Z,e,a,b,c⟩ := (p.unlock l h (.finite U.f)).roof hf
    exact ⟨Z,e,p.fault_allowed l (.tiny U) a,b,p.fault_allowed l (.tiny U) c⟩

end Panel
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
