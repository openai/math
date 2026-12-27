module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Urn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tiles.Slants
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fringe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Baskets
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZeroCart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic

/-!
# Fan covers on wires

A fan at A gives a batch of pieces N covering D. On sensed wires for
any words, we have a tiling at each sensor as soon as concentrated at A.
Thus the visible row splits. For urns with compatible pull and concentration
also at D, it's furthermore
a lifting cover (`Rig.Cover`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Tiles

open _root_.CategoryTheory CategoryTheory Finset

section
variable {ι P : Type*} [Category* P]
    {A D : P} {B C : ι → P}
    (d : A ⟶ D) (a : ∀ i, A ⟶ B i) (b : ∀ i, B i ⟶ D) (c : ∀ i, C i ⟶ D)

structure Tiling : Prop where
  via (i) : a i ≫ b i = d
  po (i) : ∃ l, IsPushout (a i) l (b i) (c i)
  other (i j) : i ≠ j → Lands (b i) (c j)
  inter (f : D ⟶ D) : (∀ i, Lands f (c i)) → Lands f d

variable {d a b c} [Fintype ι] [Preadditive P]

lemma Tiling.lands (h : Tiling d a b c) (q : ∀ i, D ⟶ B i)
    (hq : ∀ i, Lands (𝟙 _ - q i ≫ b i) (c i)) :
    Lands (𝟙 _ - ∑ i, q i ≫ b i) d := by
  classical
  refine h.inter _ (fun i => ?_)
  rw [← add_sum_erase _ _ (mem_univ i), ← sub_sub]
  exact (hq i).sub (Lands.sum _ (fun j hj =>
    (h.other j i (mem_erase.mp hj).1).pre _))

omit [Fintype ι] in
lemma Tiling.picks (h : Tiling d a b c) (hd : IsSplitMono d) (i : ι) :
    ∃ q, Lands (𝟙 _ - q ≫ b i) (c i) := by
  have : IsSplitMono (a i) :=
    IsSplitMono.mk' ⟨b i ≫ retraction d, by rw [← Category.assoc,h.via]; simp⟩
  exact pick ((h.po i).choose_spec)

end

section
variable {T P ι : Type*} [Preorder T] [Category* P] [Fintype ι] [DecidableEq ι]
    (X : T ⥤ P) (p : Finset ι → T)
def PatchPush : Prop :=
  ∀ s t, Disjoint s t →
    ∀ (a : p ∅ ⟶ p s) (a' : p ∅ ⟶ p t)
      (b : p s ⟶ p (s ∪ t)) (c : p t ⟶ p (s ∪ t)),
    IsPushout (X.map a) (X.map a') (X.map b) (X.map c)

def PatchPull : Prop :=
  ∀ s i, i ∉ s →
    ∀ (a : p (s ∪ {i})ᶜ ⟶ p sᶜ) (a' : p (s ∪ {i})ᶜ ⟶ p {i}ᶜ)
      (b : p sᶜ ⟶ p univ) (c : p {i}ᶜ ⟶ p univ),
    IsPullback (X.map a) (X.map a') (X.map b) (X.map c)

variable {X p} (hp : Monotone p) (po : PatchPush X p) (pb : PatchPull X p)
include hp po pb
lemma tiling {A D : T} {B C : ι → T}
    (ea : A = p ∅) (eb : B = fun i => p {i}) (ec : C = fun i => p {i}ᶜ)
    (ed : D = p Finset.univ)
    (d : A ⟶ D) (a : ∀ i, A ⟶ B i) (b : ∀ i, B i ⟶ D) (c : ∀ i, C i ⟶ D) :
    Tiling (X.map d) (fun i => X.map (a i)) (fun i => X.map (b i)) (fun i => X.map (c i)) := by
  subst A B C D
  constructor
  · intro; rw [← X.map_comp]; exact congrArg _ (Subsingleton.elim _ _)
  · intro i
    have hi := po {i} {i}ᶜ disjoint_compl_right (a i) (homOfLE (hp (Finset.empty_subset _)))
    rw [Finset.union_compl] at hi
    exact ⟨_, hi (b i) (c i)⟩
  · intro i j ne
    refine ⟨X.map (homOfLE (hp ?_)),?_⟩
    · simpa using Ne.symm ne
    · rw [← X.map_comp]; exact congrArg _ (Subsingleton.elim _ _)
  · intro f hf
    have h (s : Finset ι) : ∀ l : p sᶜ ⟶ p univ, Lands f (X.map l) := by
      induction s using Finset.induction_on with
      | empty =>
        rw [compl_empty]
        intro l
        exact ⟨f, by rw [Subsingleton.elim l (𝟙 _),X.map_id,Category.comp_id]⟩
      | @insert i s hi ih =>
        rw [Finset.insert_eq, union_comm]
        intro l
        let a : p (s ∪ {i})ᶜ ⟶ p sᶜ := homOfLE (hp (compl_le_compl subset_union_left))
        let a' : p (s ∪ {i})ᶜ ⟶ p {i}ᶜ := homOfLE (hp (compl_le_compl subset_union_right))
        let b : p sᶜ ⟶ p univ := homOfLE (hp (subset_univ _))
        rw [Subsingleton.elim l (a ≫ b), X.map_comp]
        exact Lands.pull (pb s i hi a a' b _) (ih b) (hf i)
    specialize h univ
    rw [compl_univ] at h
    exact h d

end

end BSD.P4.Tiles

namespace BSD.P4.Tiles
open _root_.CategoryTheory CategoryTheory P2 Log

variable {R : Realization} [R.World] {α I : Type}
    {u : Budget α} {V : α → AxBlock ℝ I}
    {β : α → Type}

variable {A D : Seen R u V}
    {B C : Seen R (u.comp (Sigma.fst (β := β))) (fun i => V i.1)}
    (d : A ⟶ D) (a : (Seen.reindex Sigma.fst).obj A ⟶ B)
    (b : B ⟶ (Seen.reindex Sigma.fst).obj D)
    (c : C ⟶ (Seen.reindex Sigma.fst).obj D)

def Batched : Prop :=
  ∀ s, Tiling (d s)
    (fun j : β s.i => a (s.atIndex ⟨s.i,j⟩))
    (fun j => b (s.atIndex ⟨s.i,j⟩)) (fun j => c (s.atIndex ⟨s.i,j⟩))

namespace Batched
variable {d a b c} (h : Batched d a b c)
include h

lemma via : a ≫ b = (Seen.reindex Sigma.fst).map d :=
  funext fun t => (h (t.atIndex t.i.1)).via t.i.2

variable [∀ i, Fintype (β i)]
lemma residual : Residual (Seen.adj β) d b c := by
  rintro q ⟨g,hg⟩
  have e (s) : Lands ((𝟙 D - (Seen.adj β).sum (q ≫ b) : D ⟶ D) s) (d s) := by
    change Lands (𝟙 _ - (Seen.adj β).sum (Y := D) (Y' := D) (q ≫ b) s) (d s)
    rw [Seen.adj_sum]
    exact (h s).lands (fun j => q (s.atIndex ⟨s.i,j⟩))
      (fun j => ⟨g (s.atIndex ⟨s.i,j⟩),congrFun hg (s.atIndex ⟨s.i,j⟩)⟩)
  exact ⟨_,funext fun s => (e s).choose_spec⟩

omit [∀ i, Fintype (β i)] in
lemma picks (hd : ∀ s, IsSplitMono (d s)) :
    ∃ q, Lands (𝟙 _ - q ≫ b) c := by
  choose q g e using fun s => (h s).picks (hd s)
  exact ⟨fun t => q (t.atIndex t.i.1) t.i.2,
    fun t => g (t.atIndex t.i.1) t.i.2,funext fun t => e (t.atIndex t.i.1) t.i.2⟩

lemma split [∀ i, Nonempty (β i)] (hd : ∀ s, IsSplitMono (d s)) :
    IsSplitEpi ((Seen.adj β).desc b) := by
  classical
  let r : D ⟶ A := fun s => retraction (d s)
  let w : (Seen.reindex (Sigma.fst (β := β))).obj A ⟶ (Seen.reindex Sigma.fst).obj A :=
    fun t => if t.i.2 = Classical.ofNonempty then 𝟙 _ else 0
  have hw : (Seen.adj β).sum w = 𝟙 _ := by
    funext s
    rw [Seen.adj_sum]
    change ∑ j : β s.i, (if j = Classical.ofNonempty then 𝟙 (A s) else 0) = 𝟙 _
    simp
  obtain ⟨q,hq⟩ := h.picks hd
  have hr : d ≫ r = 𝟙 _ := funext fun s => IsSplitMono.id (d s)
  exact IsSplitEpi.mk' ⟨_, ((Seen.adj β).lift_desc ..).trans (h.residual.correct hr h.via hq hw)⟩

variable {WA : Rig (saw R u V) A} {WD : Rig (saw R u V) D}
    {WB : Rig (saw ..) B}

variable {WC : Rig (saw ..) C}
    {U : Rig (saw ..) ((Seen.reindex (Sigma.fst (β := β))).obj A)}
    {T : Rig (saw ..) ((Seen.reindex (Sigma.fst (β := β))).obj D)}
    {ea : U.rep ⟶ WB.rep} {eb : WB.rep ⟶ T.rep}
    {ea' : U.rep ⟶ WC.rep} {ec : WC.rep ⟶ T.rep}

lemma cover_via [∀ i, DecidableEq (β i)] (fits : u.Batch β) (rd : WD.Represented)
    (k : ∀ i, β i)
    (ha : WA.Represented) (hd : WA.LSM WD d)
    (au : (WA.reindex Sigma.fst).LIso U (.refl _))
    (dt : (WD.reindex Sigma.fst).LIso T (.refl _))
    (hsm : IsSplitMono ea)
    (po : IsPushout ea ea' eb ec)
    (la : U.ap WB ea = a) (lb : WB.ap T eb = b) (lc : WC.ap T ec = c) :
    Rig.Cover (Seen.adj β) WB (WD.reindex Sigma.fst) b := by
  obtain ⟨q,lq,hq⟩ := pick_lift (w := U) (x := WB) (y := WC) (z := T) po
  rw [lb,lc] at hq
  exact h.residual.cover hd h.via hq
    (((U.lift_ap WB ea).congr la).replace au.symm WB.lIso_refl)
    (((WB.lift_ap T eb).congr lb).replace WB.lIso_refl dt.symm)
    (lq.replace dt.symm WB.lIso_refl)
    (Rig.cover_id β ha k) (Rig.resums_batch fits rd rd) (fun _ hl => hl.pull _ .rfl)

end Batched
end BSD.P4.Tiles

namespace BSD.P4

open Log P2 SharedCat Short _root_.CategoryTheory CategoryTheory Limits

section Γ
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C]
    {I T : Type} [Finite I] [LinearOrder I]
    [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
    {X : Sh I T C} {a b c d : T} {p q : Cut T}

lemma pushout_Γ (h : SlotAcyclic (RΓ X) [p,q]) (ha : Concentrated X a)
    (ab : a + p.val = b) (ac : a + q.val = c) (bd : b + q.val = d)
    (f : a ⟶ b) (g : a ⟶ c) (r : b ⟶ d) (s : c ⟶ d) :
    IsPushout ((Γ X).map f) ((Γ X).map g) ((Γ X).map r) ((Γ X).map s) :=
  let e := ΓzeroIso X
  (h.isPushout_H0 ab ac bd f g r s (ha.isZero 1 one_ne_zero)).of_iso
    (e.app _) (e.app _) (e.app _) (e.app _)
    (e.hom.naturality f) (e.hom.naturality g) (e.hom.naturality r) (e.hom.naturality s)

lemma pullback_Γ (h : SlotAcyclic (RΓ X) [p,q])
    (ab : a + p.val = b) (ac : a + q.val = c) (bd : b + q.val = d)
    (f : a ⟶ b) (g : a ⟶ c) (r : b ⟶ d) (s : c ⟶ d) :
    IsPullback ((Γ X).map f) ((Γ X).map g) ((Γ X).map r) ((Γ X).map s) := by
  let e := ΓzeroIso X
  have pb : IsPullback ((H0 (RΓ X)).map f) ((H0 (RΓ X)).map g)
      ((H0 (RΓ X)).map r) ((H0 (RΓ X)).map s) := by
    subst d c b
    exact h.nonneg.cartSq (fun _ => by infer_instance) a
  exact pb.of_iso (e.app _) (e.app _) (e.app _) (e.app _)
    (e.hom.naturality f) (e.hom.naturality g) (e.hom.naturality r) (e.hom.naturality s)

end Γ

variable {R : Realization} [R.World] {α I : Type} [Finite I] [LinearOrder I]
    {b : Budget α} {B : α → AxBlock ℝ I} {w : α → Wrd I}

namespace Short.Arena

variable (A : Arena b I)

lemma mono_Γ {x y : A.T} (f : x ⟶ y)
    (q : Cut (OTb b I)) (h : x + A.k q.val = y) :
    Mono ((Γ A.X).map f) := by
  have r : QSlot.Reg A.X (cutMap A.k q) :=
    QSlot.regular_singleton.mp (Panel.safe_one q A)
  have := r.mono_map f h.ge
  exact inferInstanceAs (Mono ((sections I _).map (A.X.map f)))

lemma mono_inc {x y : OTb b I} (h : x ≤ y) :
    Mono ((Γ A.X).map (homOfLE (A.k.monotone' h))) :=
  A.mono_Γ _ ⟨_, sub_nonneg.mpr h⟩ (by simp)

lemma pushout {u v w z : A.T} (i : I)
    (p q : Cut (Ctrl b.u Pole)) (hp : apart p.val q.val)
    (hu : Concentrated A.X u)
    (uv : u + A.k (Twist.unary i p.val) = v)
    (uw : u + A.k (Twist.unary i q.val) = w)
    (vz : v + A.k (Twist.unary i q.val) = z)
    (f : u ⟶ v) (g : u ⟶ w) (r : v ⟶ z) (s : w ⟶ z) :
    IsPushout ((Γ A.X).map f) ((Γ A.X).map g) ((Γ A.X).map r) ((Γ A.X).map s) :=
  pushout_Γ (A.sliced.cr i hp) hu uv uw vz f g r s

end Short.Arena

namespace Short

variable (R B w) (P : Panel b I)

/-- `Scan.up` for panel shelves. -/
abbrev rise {x y : OTb b I} (h : x ≤ y) : seat R B w x P ⟶ seat R B w y P :=
  Scan.up (.ord b I) (fun s => s.sense.slot (w s.i) (P.on s)) h

lemma rise_eq {x y : OTb b I} (h : x ≤ y) :
    rise R B w P h = (Step.inc h).arrow w := by
  funext s
  exact congrArg (sections I _).map (QSlot.Step.hom_eq_map _).symm

variable {R B w}

lemma Lit.split_rise {x y : OTb b I} (h : Lit R B w x .nil) (le : x ≤ y)
    (s : Sonde R b B) :
    IsSplitMono (rise R B w .nil le s) := by
  have m : Mono (rise R B w .nil le s) := (s.arena _).mono_inc le
  let pm := s.sense.isPMat (w s.i)
  let g : (Γ (s.sense.X (w s.i))).obj (plate s x) ⟶
      (Γ (s.sense.X (w s.i))).obj (plate s y) := rise R B w .nil le s
  have : Mono g := m
  exact pm.splitMono (pm.repr (h s)) g


variable {γ : Type} (r : γ → α)
variable {x : OTb b I} {y : OTb (b.comp r) I}

abbrev higherTw : OTb b I →+o OTb (b.comp r) I :=
  Twist.reindexHom r (.refl _)

omit [Finite I] [LinearOrder I] [R.World] in
lemma plate_higher (t : Sonde R (b.comp r) (B ∘ r)) (x : OTb b I) :
    plate t (higherTw r x) = plate (t.over b B r) x := by
  simp only [plate, Sonde.tw_apply, Dial.ord_eval, higherTw, Twist.reindexHom_apply,
    Twist.eval_reindex]

omit [Finite I] [LinearOrder I] [R.World] in
lemma plate_into (le : y ≤ higherTw r x)
    (t : Sonde R (b.comp r) (B ∘ r)) :
    plate t y ≤ plate (t.over b B r) x := by
  rw [← plate_higher]
  exact (plate t).monotone le

omit [Finite I] [LinearOrder I] [R.World] in
lemma plate_out (le : higherTw r x ≤ y)
    (t : Sonde R (b.comp r) (B ∘ r)) :
    plate (t.over b B r) x ≤ plate t y := by
  rw [← plate_higher]
  exact (plate t).monotone le

variable (R B w)

def into (le : y ≤ higherTw r x) :
    seat R (B ∘ r) (w ∘ r) y (P.pull r .rfl) ⟶
      (Seen.reindex r).obj (seat R B w x P) :=
  fun t => without_expected_type
    (Γ (t.sense.slot ((w ∘ r) t.i) ((P.pull r .rfl).on t))).map
      (homOfLE (plate_into r le t))

def outTo (le : higherTw r x ≤ y) :
    (Seen.reindex r).obj (seat R B w x P) ⟶
      seat R (B ∘ r) (w ∘ r) y (P.pull r .rfl) :=
  fun t => without_expected_type
    (Γ (t.sense.slot ((w ∘ r) t.i) ((P.pull r .rfl).on t))).map
      (homOfLE (plate_out r le t))

lemma into_eq (le : y ≤ higherTw r x) :
    into R B w P r le =
      (without_expected_type rise R (B ∘ r) (w ∘ r) (P.pull r .rfl) le) := by
  rfl

end Short

namespace Fringe

open Twist

variable (f : Fringe b) (i : I) (A : OTb b I)

def behind : OTb f.top I := f.up A + unary i f.rest

abbrev Sonde' (s : Sonde R b B) (j : f.fiber s.i) :
    Sonde R f.top (B ∘ f.drop) :=
  s.atIndex ⟨s.i,j⟩

variable (s : Sonde R b B)

abbrev part (t : Finset (f.fiber s.i)) : STw s.p I :=
  plate s (A + unary i (Ctrl.const b.u (f.patch s.i t)))

omit [Finite I] [LinearOrder I] [R.World] in section

lemma part_mono : Monotone (f.part i A s) := fun _ _ h =>
  (plate s).monotone (add_le_add le_rfl
    (unary_mono i ((Ctrl.constOrderHom _).monotone' (f.patch_mono s.i h))))

lemma part_empty : f.part i A s ∅ = plate s A := by simp [part, patch_empty]

lemma part_add {t u} (h : Disjoint t u) :
    f.part i A s t + plate s (unary i (Ctrl.const b.u (f.patch s.i u))) =
      f.part i A s (t ∪ u) := by
  unfold part
  change (plate s).lin _ + (plate s).lin _ = (plate s).lin _
  rw [← map_add,add_assoc,← unary_add,f.patch_add _ h]; rfl

lemma part_behind (j) :
    plate (f.Sonde' s j) (f.behind i A) = f.part i A s {j}ᶜ := by
  unfold behind part plate
  simp only [Sonde.tw_apply,Dial.ord_eval,eval_add,eval_unary]
  rfl

end

lemma patch_push (h : Lit R B w A .nil) :
    Tiles.PatchPush (Γ (s.sense.X (w s.i))) (f.part i A s) := by
  intro t u hu
  rw [f.part_empty]
  let p v : Cut (Ctrl b.u Pole) :=
    ⟨Ctrl.const b.u (f.patch s.i v), fun _ => f.patch_nonneg _ _⟩
  exact (s.arena (w s.i)).pushout i (p t) (p u) (fun _ => f.patch_apart _ hu)
    (h s) ((plate s).add ..).symm ((plate s).add ..).symm (f.part_add i A s hu)

lemma patch_pull :
    Tiles.PatchPull (Γ (s.sense.X (w s.i))) (f.part i A s) := by
  intro t j hj
  let p v : Cut (Ctrl b.u Pole) :=
    ⟨Ctrl.const b.u (f.patch s.i v), fun _ => f.patch_nonneg _ _⟩
  have hp : apart (p {j}).val (p t).val :=
    fun _ => f.patch_apart _ (by simpa)
  apply pullback_Γ ((s.arena (w s.i)).sliced.cr i hp)
  · exact (f.part_add i A s (t := (t ∪ {j})ᶜ) (u := {j}) (by simp)).trans
      (congrArg (f.part i A s) (by ext; simp; grind))
  · exact (f.part_add i A s (t := (t ∪ {j})ᶜ) (u := t)
        (disjoint_compl_left.mono_right Finset.subset_union_left)).trans
      (congrArg (f.part i A s) (by ext; simp; grind))
  · exact (f.part_add i A s (t := tᶜ) disjoint_compl_left).trans
      (congrArg (f.part i A s) (by ext; simp; tauto))

namespace Fan

variable {f i A} {D : OTb b I} {N : OTb f.top I}
    (F : f.Fan i A N D)
include F

omit [Finite I] [LinearOrder I] [R.World] in section

lemma add_behind :
    f.behind i A + unary i f.piece = f.up D := by
  rw [F.up_eq,F.small,behind,add_right_comm]

lemma behind_le : f.behind i A ≤ f.up D :=
  (le_add_of_nonneg_right (unary_nonneg i f.piece_nonneg)).trans_eq F.add_behind

lemma part_N (j) :
    plate (f.Sonde' s j) N = f.part i A s {j} := by
  rw [F.small]
  unfold part plate
  simp only [Sonde.tw_apply,Dial.ord_eval,eval_add,eval_unary]
  rfl

lemma part_D : plate s D = f.part i A s Finset.univ := by
  rw [F.large]
  unfold part plate
  simp only [Sonde.tw_apply,Dial.ord_eval,eval_add,eval_unary]
  rfl

end

variable (R B w)

abbrev inward (P : Panel b I) :
    seat R (B ∘ f.drop) (w ∘ f.drop) N (P.pull f.drop .rfl) ⟶
      (Seen.reindex f.drop).obj (seat R B w D P) :=
  into R B w P f.drop F.ND

variable {R B w}

lemma batched (h : Lit R B w A .nil) :
    Tiles.Batched (β := f.fiber)
      (rise R B w .nil F.AD) (outTo R B w .nil f.drop F.AN)
      (F.inward R B w .nil)
      (into R B w .nil f.drop F.behind_le) := by
  intro s
  exact without_expected_type Tiles.tiling (f.part_mono i A s) (f.patch_push i A s h)
    (f.patch_pull i A s)
    (f.part_empty i A s).symm (funext (F.part_N s)) (funext (f.part_behind i A s))
    (F.part_D s)
    (homOfLE ((plate s).monotone F.AD))
    (fun j => homOfLE (plate_out f.drop F.AN (f.Sonde' s j)))
    (fun j => homOfLE (plate_into f.drop F.ND (f.Sonde' s j)))
    (fun j => homOfLE (plate_into f.drop F.behind_le (f.Sonde' s j)))

lemma split (h : Lit R B w A .nil) :
    IsSplitEpi ((Seen.adj f.fiber).desc (Y := seat R B w D .nil) (F.inward R B w .nil)) :=
  (F.batched h).split (h.split_rise F.AD)

end Fan
end Fringe

namespace Urn

variable (u : Urn R b B w)

abbrev wire (x : OTb b I) : Rig (saw R b B) (seat R B w x .nil) :=
  u.scan.rig x

lemma wire_repr {x} (hx : Concentrated u.X x) : (u.wire x).Represented :=
  u.scan.repr hx

lemma wire_lit {x} (hx : Concentrated u.X x) : Lit R B w x .nil :=
  fun s => (u.scan.test s).conc hx

lemma wire_ap {x y} (le : x ≤ y) :
    (u.wire x).ap (u.wire y) ((Γ u.X).map (homOfLE le)) =
      rise R B w .nil le :=
  u.scan.ap_up le

lemma wire_lsm {x y} (hx : Concentrated u.X x) (le : x ≤ y) :
    (u.wire x).LSM (u.wire y) (rise R B w .nil le) := by
  let g := (Γ u.X).map (homOfLE le)
  have : Mono g := u.arena.mono_inc le
  have h := u.scan.pm.splitMono (u.scan.pm.repr hx) g
  rw [← u.wire_ap le]
  exact @Rig.lsm_ap _ _ _ _ _ _ _ _ _ _ h

section
variable {γ : Type} (r : γ → α)
    (v : Urn R (b.comp r) (B ∘ r) (w ∘ r))
    {x : OTb b I} {y : OTb (b.comp r) I}

abbrev higherWire (x : OTb b I) :
    Rig (saw R (b.comp r) (B ∘ r)) ((Seen.reindex r).obj (seat R B w x .nil)) :=
  without_expected_type v.wire (higherTw r x)

lemma higherWire_repr (h : Concentrated v.X (higherTw r x)) :
    (higherWire r v x).Represented :=
  without_expected_type v.wire_repr h

lemma wire_into (le : y ≤ higherTw r x) :
    (v.wire y).ap (higherWire r v x) ((Γ v.X).map (homOfLE le)) =
      into R B w .nil r le :=
  without_expected_type v.wire_ap le

lemma wire_out (le : higherTw r x ≤ y) :
    (higherWire r v x).ap (v.wire y) ((Γ v.X).map (homOfLE le)) =
      outTo R B w .nil r le :=
  without_expected_type v.wire_ap le

variable {u r v}

lemma Pulls.sameWire (p : u.Pulls r .rfl v) (x) :
    ((u.wire x).reindex r).LIso (higherWire r v x) (.refl _) :=
  without_expected_type p.lIso x

end

variable {u} {f : Fringe b}
    {v : Urn R f.top (B ∘ f.drop) (w ∘ f.drop)}
    {i : I} {A D : OTb b I} {N : OTb f.top I}

lemma Pulls.cover (p : u.Pulls f.drop .rfl v)
    (F : f.Fan i A N D) (h : Concentrated u.X A)
    (hd : Concentrated u.X D) :
    Rig.Cover (Seen.adj f.fiber) (v.wire N) ((u.wire D).reindex f.drop)
      (F.inward R B w .nil) := by
  have h' : Concentrated v.X (f.up A) := p.conc h
  have a : f.up A ≤ f.behind i A :=
    le_add_of_nonneg_right (Twist.unary_nonneg i f.rest_nonneg)
  let po := v.arena.pushout i ⟨f.piece, f.piece_nonneg⟩ ⟨f.rest, f.rest_nonneg⟩
    f.piece_apart h' F.small.symm rfl F.up_eq.symm
    (homOfLE F.AN) (homOfLE a) (homOfLE F.ND) (homOfLE F.behind_le)
  let g := (Γ v.X).map (homOfLE F.AN)
  have : Mono g := v.arena.mono_inc F.AN
  have hs : IsSplitMono g := v.scan.pm.splitMono (v.scan.pm.repr h') g
  exact (F.batched (u.wire_lit h)).cover_via (WB := v.wire N)
    (WC := v.wire (f.behind i A)) f.fits (u.wire_repr hd) f.first (u.wire_repr h) (u.wire_lsm h F.AD)
    (p.sameWire A) (p.sameWire D) hs po
    (wire_out f.drop v F.AN) (wire_into f.drop v F.ND) (wire_into f.drop v F.behind_le)

end Urn

lemma Catalog.batch_test {M : ModelPlan} {n : ℕ∞} (C : Catalog R M n)
    (hw : M.OK n b B w)
    {f : Fringe b} {i : I} {A D : OTb b I} {N : OTb f.top I}
    (F : f.Fan i A N D) (ha : A.WideWith hw.margin)
    {Y} {v : Rig (saw R b B) Y} (hv : v.Represented)
    {g : seat R B w D .nil ⟶ Y}
    (hg : ((C.scan (hw.reindex f.drop .rfl)).rig N).Lift (v.reindex f.drop)
      (F.inward R B w .nil ≫ (Seen.reindex f.drop).map g)) :
    ((C.scan hw).rig D).Lift v g :=
  let h := (C.frame hw).toInertia
  ((C.urn_pulls hw f.drop .rfl).cover F (h.inZero ha) (h.inZero (F.wideD ha))).test
    (Rig.resums_batch f.fits ((C.urn hw).wire_repr (h.inZero (F.wideD ha))) hv)
    hg

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
