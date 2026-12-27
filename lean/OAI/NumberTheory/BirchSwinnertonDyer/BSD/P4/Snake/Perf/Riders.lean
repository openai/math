module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Perf.Opens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Shade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic

/-!
# Padding riders
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P6 P6.Motion
open Log (Budget)

variable {C : Context} {T : Theme} {I J : Type}
variable {v : I → ℝ} {u : J → ℝ}
variable {o : Voice} {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}


open Dawn

namespace Perf
variable (X : Perf C T v u)

section
variable {M : Type} [AddCommGroup M] [PartialOrder M] [Module ℝ M]
    [IsOrderedModule ℝ M] [Controls M] [ControlsSMul M]

def swell (p : Cut M) : Cut (Ctrl (Budget.basic u).u M) :=
  ⟨X.S.sc (.const v p.val),map_nonneg _ (fun _ => p.2)⟩

end

lemma cost {g : Cut Seam} {p q : Cut Pole} (h : costPin g.val p.val q.val) :
    costPin (X.swell g).val (X.swell p).val (X.swell q).val := by
  intro i
  change costPin ((X.S.place i).len • g.val) ((X.S.place i).len • p.val)
    ((X.S.place i).len • q.val)
  have e := (X.S.place i).len_pos.le
  obtain ⟨_,k,t⟩ := (Seam.costPin_pole ..).mp h
  rw [Seam.costPin_pole,Seam.toProfile_smul,Rx.ofSeam_smul,Rx.ofX_smul]
  exact ⟨smul_nonneg e p.2,k.smul _,t.smul e⟩

lemma magnify_mark (hx : x ∈ s) (a) :
    X.magnify s (Shade.mark x a) = LegTwist.plainCut
      (unaryCut ⟨x,hx⟩ (X.swell (Shade.toe a))) :=
  Subtype.ext (X.amp_unary hx _)

lemma magnify_seam (hx : x ∈ s) (hy : y ∈ s) (g) :
    X.magnify s (seamCut x y g) = LegTwist.plainCut
      (seamCut ⟨x,hx⟩ ⟨y,hy⟩ (X.swell g)) :=
  Subtype.ext (X.amp_pair hx hy _)

lemma mark_gratuity (o : Voice) (l : Live (o.axes T) e) {a : Cut ℝ}
    (le : a.val ≤ X.song.bonus e.2) :
    X.amp (o.axes T) (Shade.mark e.2 a) ≤ X.gratuity o l := by
  let f := volume (X.swell a).val
  have m : X.S.sc (.const v (Shade.toe a).val) = f.uniform := by
    apply Ctrl.ext; funext i
    change (X.S.place i).len • (a.val • Pole.H) =
      Pole.uniform (Finsupp.single arch ((X.S.place i).len * a.val))
    rw [Pole.uniform_single,mul_smul]; rfl
  rw [Shade.mark_val,X.amp_unary l.head,m]
  have k : (X.swell a).val ≤ X.bonus e.2 := X.S.sc.monotone' (fun _ => le)
  exact (X.W o).pole l.dst |>.monotone' (volume.monotone' k)

end Perf

variable {A : Type*} [Category* A] [Abelian A] {X : Perf C T v u}

namespace Perf.Player.Record

section

variable {D : X.Player o} {O : A ⥤ D.View} [PreservesFiniteColimits O] [O.Faithful]
variable (R : D.Record O)
variable {σ τ : State T (o.axes T)}

private lemma zero_coat {N U E A H : Type*} [AddCommGroup N] [Preorder N] [IsOrderedAddMonoid N]
    [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    [Category* E] [Category* A] [Category* H] [Abelian E] [Abelian A] [Abelian H]
    {O : A ⥤ H} {M : E ⥤ H} [PreservesFiniteColimits O] [PreservesFiniteColimits M]
    {i} {Z : N ⥤ A} {Y : U ⥤ E}
    (c : Coat O M i Z Y) (p : Cut N) (d)
    {T : H} {B : E} (f : T ⟶ O.obj (Z.obj d)) (a : T ⟶ M.obj B) {b : B ⟶ Y.obj (i d)}
    (w : f ≫ (c.app d).hom = a ≫ M.map b)
    (z : b ≫ (QSlot.π Y [i.cut p]).app (i d) = 0) :
    f ≫ O.map ((QSlot.π Z [p]).app d) = 0 := by
  rw [← cancel_mono ((c.slot (ps := [p]) (qs := [i.cut p]) rfl).app d).hom,zero_comp,
    Category.assoc,c.slot_π,← Category.assoc,w,Category.assoc,← M.map_comp,z,M.map_zero,comp_zero]

private lemma van {N M : Type*} [AddCommGroup N] [Preorder N] [IsOrderedAddMonoid N]
    [Category* M] [Abelian M] {A B : N ⥤ M} {d x y : N}
    {p : Cut N} (f : Sat A B d) (k : x + d ≤ y - p.val) (h) :
    f.app x y h ≫ (QSlot.π B [p]).app y = 0 := by
  rw [← f.post k (homOfLE (sub_le_self y p.prop)), Category.assoc]
  change _ ≫ QSlot.inc B p y ≫ _ = _
  rw [(QSlot.exact_π_app ..).zero,comp_zero]

private lemma savings {N U E A H : Type*} [AddCommGroup N] [Preorder N] [IsOrderedAddMonoid N]
    [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    [Category* E] [Category* A] [Category* H] [Abelian E] [Abelian A] [Abelian H]
    {O : A ⥤ H} {M : E ⥤ H} [PreservesFiniteColimits O] [PreservesFiniteColimits M] [O.Faithful]
    {ι : Type*} {S : Scene ι N} {F : List (Edge ι)}
    {X Z : Bundle S A} {Y W : U ⥤ E} {i j : TMap N U}
    (f : On F X Z) (p)
    (c : Coat O M i (X.slot F) W) (k : Coat O M j (Z.slot F) Y)
    (r g : U) (t : Sat W Y r) (h : ∀ d, i d + r ≤ j d)
    (law : ∀ d, O.map ((f.ar F .refl).app d) ≫ (k.app d).hom =
      (c.app d).hom ≫ M.map (t.app _ _ (h d)))
    (a : 0 ≤ g) (b : (j.cut p).val ≤ g)
    (save : ∃ q : Sat W Y (r - g), q.relax (sub_le_self _ a) = t) :
    f.Savings p := by
  obtain ⟨q,rfl⟩ := save
  ext d
  change _ = 0
  apply O.map_injective
  rw [NatTrans.comp_app,O.map_zero,O.map_comp]
  refine zero_coat k p d _ _ (law d) ?_
  rw [Sat.relax_app]
  refine van q ?_ _
  rw [← add_sub_assoc]
  exact sub_le_sub (h d) b

set_option maxHeartbeats 30000

lemma saved (r : Run e σ τ) {a : Cut ℝ} (le : a.val ≤ X.song.bonus e.2) :
    (R.deck.play r).Savings (Shade.mark e.2 a) := by
  exact savings _ _ (R.sheet σ [e]) (R.sheet τ [e]) _ _ (D.play r)
    (fun d => (X.pitch_step o r d).le) (R.view_play_edge r)
    (X.gratuity_nonneg o r.live) (X.mark_gratuity o r.live le)
    (D.play_save r)

lemma reg (σ) (hx : x ∈ o.axes T) (a) {F} (f : Forest F) :
    QSlot.Reg ((R.deck.v σ).slot F) (Shade.mark x a) := by
  apply (R.sheet σ F).reg
  rw [pitch_cut,magnify_mark X hx]
  exact ((D.floor σ).regular_pinCut X o f _ _).head

lemma guarded (σ) (l : Live (o.axes T) (x,y)) {a b} (g : Cut Seam)
    (h : costPin g.val (Shade.toe a).val (Shade.toe b).val) :
    QSlot.Regular (R.deck.v σ).obj [seamCut x y g, Shade.mark x a] ∧
    QSlot.Killed (QSlot (R.deck.v σ).obj [seamCut x y g, Shade.mark x a]) (Shade.mark y b) := by
  have r := (D.floor σ).rules (.costPin (p := X.swell (Shade.toe a))
    (q := X.swell (Shade.toe b)) (s := X.swell g) l.lt'.ne (X.cost h))
  constructor
  · apply (R.lining σ).regular
    rw [List.map_cons,List.map_singleton,pitch_cut,magnify_mark X l.tail,
      magnify_seam X l.tail l.head]
    exact r.1
  · apply ((R.lining σ).slot rfl).killed
    rw [List.map_cons,List.map_singleton,pitch_cut,magnify_mark X l.tail,magnify_mark X l.head,
      magnify_seam X l.tail l.head]
    exact r.2

lemma guarded_pin (σ) (sub : s ⊆ o.axes T)
    {r} (h : Shade.Safe T s X.song.bonus r) (hx : x ∈ s) (hy : y ∈ s) (lt : x < y) :
    QSlot.Killed (QSlot ((R.deck.v σ).slot [(x,y)]) [Shade.mark x (r x)]) (Shade.mark y (r y)) := by
  have l : Live (o.axes T) (x,y) := ⟨sub hx,sub hy,lt⟩
  let g : Cut Seam := ⟨(T.clock (x,y)).seam,(T.clock _).seam_nonneg⟩
  have eq : T.scene.cut (x,y) = seamCut x y g := Subtype.ext (Theme.cut_live l.active)
  change QSlot.Killed (QSlot _ [_, T.scene.cut (x,y)]) _
  rw [eq]
  refine ((R.guarded σ l g (h.cost hx hy lt)).2).res (fun _ hp => QSlot.killed _ ?_)
  simpa [or_comm] using hp

end

section
variable {D : X.Player o} {O : A ⥤ Obj D.P}
  [O.Additive] [PreservesFiniteColimits O] [PreservesFiniteLimits O] [O.Faithful]
  (R : D.Record (cc O))

lemma table : Shade.Table (o.axes T) R.deck.vac where
  vanish l f h := R.single
    ⟨trivial,l.tail,l.head,h.outside,by rw [add_comm, ← add_assoc]; exact h.width⟩
    h.null f.forest (fun e he => ⟨(f.far e he).1.symm,(f.far e he).2.symm⟩)
  regular hx a _ f := R.reg .vac hx a f.forest
  guard l _ _ g h := R.guarded .vac l g h

end

section
variable {D : X.Player .al} {O : A ⥤ Obj D.P}
  [O.Additive] [PreservesFiniteColimits O] [PreservesFiniteLimits O] [O.Faithful]
  (R : D.Record (cc O))

lemma riderDown : Shade.RiderDown R.deck X.song.bonus where
  toTable := R.table
  final {i} hi a := by
    simp only [sub_eq_add_neg]
    rw [add_right_comm]
    refine R.left_star (σ := .vac) T.L_AL hi (T.A_AL hi) (fun x hx => ?_)
    have h : Mute (Shade.mark i a) x := .unary (T.trio.la hx hi).ne _
    exact ⟨trivial,
      (Mute.prev T (Finset.disjoint_left.mp T.trio.la.disjoint hx) hi).add h.neg⟩
  bill h := {
    regular := fun hi _ f => R.reg .vac (T.A_AL hi) _ f
    cell := fun hi _ _ _ f => R.reg _ (T.A_AL hi) _ f
    guard := R.guarded_pin .vac T.A_AL h
    saved := fun hi _ => R.saved _ (h.le _ hi)
  }

end

section
variable {D : X.Player .ba} {O : A ⥤ Obj D.P}
  [O.Additive] [PreservesFiniteColimits O] [PreservesFiniteLimits O] [O.Faithful]
  (R : D.Record (cc O))

lemma riderUp : Shade.RiderUp R.deck X.song.bonus where
  toTable := R.table
  final {i} hi a := by

    rw [add_right_comm]
    refine R.right_star (σ := .vac) T.A_BA hi (T.B_BA hi) (fun x hx => ?_)
    have h : Mute (Shade.mark i a) x := .unary (T.trio.ab hx hi).ne _
    exact ⟨trivial,
      (Mute.prev T (Finset.disjoint_left.mp T.trio.ab.disjoint hx) hi).neg.add h⟩
  bill h := {
    regular := fun hi _ f => R.reg .vac (T.B_BA hi) _ f
    cell := fun hi _ _ _ f => R.reg _ (T.B_BA hi) _ f
    guard := R.guarded_pin .vac T.B_BA h
    saved := fun hi _ => R.saved _ (h.le _ hi)
  }

end

end Perf.Player.Record
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
