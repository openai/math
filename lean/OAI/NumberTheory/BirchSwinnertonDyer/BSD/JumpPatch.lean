module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.WindowPort.Receives
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth

/-! # Finite patching of profiles

Window tests propagate from uniform tops to arbitrary finite-valued
tops. Common geometry for the ordinary and refined settings, and
application in the ordinary case.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Realization.WindowPort
open SharedCat QSlot P3 Jump
open scoped Cut NNReal

private lemma build {α : Type*} (Good : (α → ℝ) → Prop)
    (step : ∀ x y z : α → ℝ,
      x ≤ z → z ≤ y → (∀ i, x i = z i ∨ z i = y i) →
      Good x → Good y → Good z)
    (unif : ∀ t, Good (fun _ => t))
    (f : α → ℝ) (hf : (Set.range f).Finite) :
    Good f := by
  suffices ∀ s : Finset ℝ, ∀ g : α → ℝ, (∀ i, g i ∈ s) → Good g by
    exact this hf.toFinset f fun i => hf.mem_toFinset.mpr (Set.mem_range_self i)
  intro s
  induction s using Finset.induction_on_max with
  | empty =>
    intro g hg
    exact (show (fun _ => (0:ℝ)) = g from funext fun i => (Finset.notMem_empty _ (hg i)).elim) ▸ unif 0
  | insert t s ht ih =>
    intro g hg
    simp only [Finset.mem_insert] at hg
    rcases s.eq_empty_or_nonempty with rfl | ⟨u,hu⟩
    · simp only [Finset.notMem_empty, or_false] at hg
      rw [funext hg]
      exact unif t
    let x i := if g i = t then u else g i
    refine step x (fun _ => t) g ?_ ?_ ?_ (ih x ?_) (unif t)
    · intro i
      dsimp only [x]
      split
      · next h => exact (ht _ hu).le.trans h.ge
      · exact le_rfl
    · intro i
      exact (hg i).elim Eq.le fun h => (ht _ h).le
    · intro i; dsimp only [x]; split <;> simp_all
    · intro i; dsimp only [x]
      split
      · exact hu
      · next h => exact (hg i).resolve_left h


variable {R : Realization} [R.World] {p : Nat.Primes} {n : ℕ} {x : ℝ}
  {I : Type} [Finite I] [LinearOrder I] {i : I}
  {M : Type*} [Category* M] [Preadditive M]
  {C : Type*} [Category* C] [Abelian C] [LengthInf C]
  {P : Obj M ⥤ C} [P.Additive] [PreservesFiniteLimits P]
  {H : WindowHub p}
  {S : Type*} [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Apart S] [Nulls S] [Mass S ℝ]
  {lo hi : I → ℝ}

section

variable {L : Type}
  [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L] [HasOrdinary L]
  [Mass L ℝ] [Apart L]
  {r : RayData I ℝ (Twist I L S)}
  {G : Rules (Twist I L S)}
  {X : Sh I (Twist I L S) (Obj M)}
  {D : R.WindowPort p x X [window p i 1]}
  (hx : r.IsSheaf X)
  (fr : IsFrame lo hi G (RΓ X))
include hx fr

omit [Abelian C] [LengthInf C] [P.Additive] [HasOrdinary L] in
private lemma cart (w : Cut (Twist I L S)) (b c : Cut L) (h : apart b.val c.val) :
    CartSq (inspect X P w) (unaryCut i b) (unaryCut i c) :=
  (((fr.regular_single hx w).crt hx (fr.cr i h)).1.map (sections I _)).map P


/-- Propagation for finite-valued tops, via transverse patching. -/
theorem receives_shapes {α : Type*} (w : (α → ℝ) →+o L)
    (co : ∀ d : ℝ≥0, w (fun _ => d * Real.log p) = ordinary L (Pole.window p d))
    (sep : ∀ f g, (∀ j, f j = 0 ∨ g j = 0) → apart (w f) (w g))
    (base : Twist I L S)
    (unif : ∀ t : ℝ, D.Receives P H n (base + .unary i (w (fun _ => t)))) {f}
    (fin : (Set.range f).Finite) :
    D.Receives P H n (base + .unary i (w f)) := by
  apply build _ _ unif f fin
  intro g h k le le' pick a b
  let u : Cut L := ⟨w (k-g),_root_.map_nonneg _ (sub_nonneg.mpr le)⟩
  let v : Cut L := ⟨w (h-k),_root_.map_nonneg _ (sub_nonneg.mpr le')⟩
  refine Receives.patch (unaryCut i u) (unaryCut i v) ?_ ?_ ?_ a b
  · change _ + Twist.unary i (w (k-g)) = _
    rw [add_assoc, ← Twist.unary_add, map_sub, add_sub_cancel]
  · change _ + Twist.unary i (w (h-k)) = _
    rw [add_assoc, ← Twist.unary_add, map_sub, add_sub_cancel]
  · intro d q
    let r : ℝ := d * Real.log p
    have nr : 0 ≤ r := mul_nonneg d.2 (Phase.period_pos p).le
    let s j := if g j = k j then (0:ℝ) else r
    let t j := if g j = k j then r else 0
    let cs : Cut L := ⟨w s, _root_.map_nonneg _ (show 0 ≤ s by intro j; simp [s]; split <;> simp [nr])⟩
    let ct : Cut L := ⟨w t, _root_.map_nonneg _ (show 0 ≤ t by intro j; simp [t]; split <;> simp [nr])⟩
    refine ⟨unaryCut i cs,unaryCut i ct,?_,?_,?_⟩
    · change (window (P := L) (S := S) p i d).val ≤ Twist.unary i (w s) + Twist.unary i (w t)
      have e : s+t = fun _ => r := by funext j; simp [s,t]; split <;> simp
      rw [← Twist.unary_add,← map_add,e, co d, coe_window]
    · refine CartSq.add_left (cart hx fr _ _ _ (sep _ _ ?_)) (cart hx fr _ _ _ (sep _ _ ?_))
      · intro j; by_cases hh : g j = k j <;> simp [t,hh]
      · intro j; by_cases hh : g j = k j <;> simp [s,t,hh]
    · refine cart hx fr _ _ _ (sep _ _ fun j => ?_)
      rcases pick j with e|e
      · left; simp [s,e]
      · right; simp [e]

end

section
open scoped Classical

private def byHeightFn (p : Nat.Primes) (y : Pole) (f : ℝ → ℝ) : Pole :=
  Pole.map₂ (fun a b => if b = 1 then f a else 0) (by simp)
    y (Pole.atBase (.finite (ratPlace p)))

private lemma byHeightFn_apply (y : Pole) (f) (z : Label) :
    byHeightFn p y f z =
      if z ∈ Label.baseSet (.finite (ratPlace p)) then f (y z) else 0 := by
  rw [byHeightFn,Pole.map₂_apply,Pole.atBase_apply]
  split <;> simp

private def byHeight (p : Nat.Primes) (y : Pole) : (ℝ → ℝ) →+o Pole where
  toFun := byHeightFn p y
  map_zero' := by ext z; simp [byHeightFn_apply]
  map_add' f g := by ext z; simp [byHeightFn_apply]; split <;> simp
  monotone' := by
    intro f g le z
    rw [byHeightFn_apply,byHeightFn_apply]
    split
    · exact le _
    · exact le_rfl

private lemma byHeight_apply (y : Pole) (f) (z : Label) :
    byHeight p y f z =
      if z ∈ Label.baseSet (.finite (ratPlace p)) then f (y z) else 0 :=
  byHeightFn_apply ..

variable {r : RayData I ℝ (Twist I Pole S)}
  {G : Rules (Twist I Pole S)}
  {X : Sh I (Twist I Pole S) (Obj M)}
  {D : R.WindowPort p x X [window p i 1]}

/-- On ordinary frames it suffices to test uniform tops. -/
theorem receives_ordinary (hx : r.IsSheaf X) (fr : IsFrame lo hi G (RΓ X))
    (unif : ∀ (s : Twist I Pole S) (a : ℝ),
      (∀ u : PhasePlace p, s.pole i (.inl u.val) = a) → D.Receives P H n s)
    (t : Twist I Pole S) :
    D.Receives P H n t := by
  let y := t.pole i
  let f : ℝ → ℝ := fun v => if v ∈ Set.range y.toFun then v else 0
  let base := t - (.unary i (byHeight p y f))
  have e : t = base + (.unary i (byHeight p y f)) := (sub_add_cancel ..).symm
  rw [e]
  refine receives_shapes hx fr _ ?_ ?_ _ ?_ ?_
  · intro d
    change _ = Pole.window p d
    ext z
    rw [byHeight_apply, Pole.window_eq]
    simp [Pole.atBase_apply]
  · intro g h sep z
    rw [byHeight_apply, byHeight_apply]
    split
    · exact sep _
    · exact .inl rfl
  · intro a
    apply unif _ a
    intro u
    have hu : Sum.inl u.val ∈ Label.baseSet (.finite (ratPlace p)) := by simpa using u.property
    simp [base,y,byHeight_apply,hu,f]
  · apply (y.finite_range.insert 0).subset
    rintro _ ⟨v,rfl⟩
    dsimp only [f]
    split
    · exact .inr (by assumption)
    · exact .inl rfl

end


end BSD.P2.Realization.WindowPort

namespace BSD.SharedCat.QSlot

variable {C E : Type*} [Category* C] [Abelian C] [Category* E] [Abelian E]
  [LengthInf E] (P : C ⥤ E) [PreservesFiniteLimits P]

private lemma kernel_elen {A B X Y Z : C} {j : X ⟶ Y} {k : Y ⟶ Z}
    (h : ExactPair j k) [Mono j] {f : A ⟶ B} {g : B ⟶ Z} {i : A ⟶ Y} [Mono i]
    (hf : i ≫ k = f ≫ g) :
    elen (kernel (P.map f)) ≤ elen (P.obj X) := by
  have := Functor.additive_of_preserves_binary_products P
  have hx : ExactPair (P.map j) (P.map k) :=
    .of_isKernel (by rw [← P.map_comp,h.zero,P.map_zero])
      (KernelFork.mapIsLimit _ h.isKernel _)
  have hz : (kernel.ι (P.map f) ≫ P.map i) ≫ P.map k = 0 := by
    rw [Category.assoc, ← P.map_comp,hf,P.map_comp,kernel.condition_assoc,zero_comp]
  have : Mono (hx.lift _ hz ≫ P.map j) := by rw [hx.lift_f]; infer_instance
  have := mono_of_mono (hx.lift _ hz) (P.map j)
  exact elen_le_of_mono (hx.lift _ hz)


variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {X : T ⥤ C} {a b : Cut T} {s t : T}

/-- Length cost of increasing on a singleton slot, measured by any
left-exact probe. If the increase is bounded by b, its measured kernel
embeds in the measured slot at b. -/
lemma kernel_le_single (ha : Reg X a) (hb : Reg X b)
    (f : s ⟶ t) (h : t ≤ s + b.val) :
    elen (kernel (P.map ((QSlot X [a]).map f))) ≤
      elen (P.obj ((QSlot X [b]).obj (s + b.val - a.val))) := by
  have ses := ha.ses_tail_shrink_app b
      (sub_add_cancel (s + b.val) a.val).le (sub_add_cancel ..).ge
  have := ses.mono
  have := hb.mono_tailTo (add_comm a b).ge (add_comm a b).le
    (le_refl (s + b.val)) le_rfl
  apply kernel_elen P ses.toExactPair
    (i := (tailTo X a b _ (add_comm a b).ge).app s _ le_rfl)
    (g := (QSlot X [a]).map (homOfLE h))
  rw [← (QSlot X [a]).map_comp, ← cancel_epi ((π X [a]).app s),
    π_tailTo_assoc,π_res_app,NatTrans.naturality]
  rfl

end BSD.SharedCat.QSlot

end OAI.NumberTheory.BirchSwinnertonDyer
