module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.FanTest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Commute
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DaySlot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Coherence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Through.Broadcast

/-!
# Unary shifts broadcast to a finite level

Each unary wire shift has a canonical extension to the ordinary scalar
matrix system at a finite level. Extensions on distinct axes commute;
the extension is compatible with changing blocks and with external
products.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open _root_.CategoryTheory CategoryTheory Limits SharedCat P3 Log

section
attribute [local instance 2000] Preorder.smallCategory

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {I J K : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable [Finite K] [LinearOrder K]
variable {X : Sh I T C} {Y : Sh J U D} {Z : Sh K V E}
variable {μ : BiAdd C D E} {τ : TMap₂ T U V} (A : Stack μ τ X Y Z)
variable {d : T} {e : V} {f : Sat X X d} {g : Sat Z Z e}

set_option backward.isDefEq.respectTransparency false in
public lemma Stack.rel_right_of_ge
    (mono : ∀ {x x'} (j : x ⟶ x'), Mono ((Γ Z).map j))
    {y y' : U} (c : Concentrated Y y) (c' : Concentrated Y y')
    (le : y ≤ y')
    (h : (A.right c').Rel (A.right c') f g) :
    (A.right c).Rel (A.right c) f g := by
  have fee := Txn.fee_iff.mp h.fee
  refine ⟨Txn.fee_iff.mpr fee, fun x z d => ?_⟩
  have h' := h.comm x z d
  simp only [Stack.right_app,TMap₂.right_apply] at h' ⊢
  have nat (x) := A.naturality (le_refl x) le
  simp only [homOfLE_refl] at nat
  have natx := nat x
  have := mono (homOfLE (τ.monotone (le_refl z) le))
  rw [← cancel_mono ((Γ Z).map (homOfLE (τ.monotone (le_refl z) le))),
    Category.assoc, Category.assoc, ← nat z, g.Γ.post,
    ← g.Γ.pre (homOfLE (τ.monotone (le_refl x) le)) (show τ x y' + e ≤ τ z y' from h.fee d),
    ← Category.assoc (A.app x y).hom, ← natx, Category.assoc, ← h']
  simp [BiAdd.comp_map_assoc]

end

namespace Realization
open AxBlock Twist

variable (R : Realization) [R.World]
variable {I J K : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable [Finite K] [LinearOrder K]
variable {x y : ℝ} {d d' : Pole}
variable (f : R.OSat x d) (g : R.OSat y d') (m : ℕ) [NeZero m]

public theorem framem_singleTest (B : AxBlock ℝ I) :
    SingleTest (P2.Γ ((R.framem m).mat B)) (P2.Γ ((R.framem m).mat B)) :=
  R.framem_singleTest_post m B (𝟭 _) (𝟭 _)

/-- Broadcast a unary shift on the wire to the ordinary scalar system
at level `m`. Used when `B.k i = x`. -/
public noncomputable def fan (B : AxBlock ℝ I) (i : I) :
    Sat ((R.framem m).mat B) ((R.framem m).mat B) (.unary i d) :=
  if h : B.k i = x then (R.fan_exists m B f i h).choose else 0

variable {B : AxBlock ℝ I} {C : AxBlock ℝ J} {D : AxBlock ℝ K}
  {i : I} {j : J}

public theorem fan_wire (hi : B.k i = x) :
    (R.wireTxn m B i hi).Rel f (R.fan f m B i) := by
  rw [fan,_root_.dite_eq_left hi]
  exact (R.fan_exists m B f i hi).choose_spec

omit [R.World] in
include R in
public theorem exists_mass_beyond (d : Pole) :
    ∃ p : Pole, mass d < mass p ∧ 0 ≤ mass p ∧ 0 ≤ mass (p+d) := by
  let q := d ⊔ -d
  have h : mass d ≤ mass q := mass.monotone' le_sup_left
  have h' : mass (-d) ≤ mass q := mass.monotone' le_sup_right
  rw [map_neg] at h'
  refine ⟨q + R.ref, ?_⟩
  simp only [map_add]
  constructor
  · linarith [R.ref_pos]
  constructor <;> linarith [R.ref_pos]

public theorem fan_unique (hi : B.k i = x)
    (k : Sat ((R.framem m).mat B) ((R.framem m).mat B) (.unary i d))
    (h : (R.wireTxn m B i hi).Rel f k) :
    R.fan f m B i = k := by
  obtain ⟨p,hp,-⟩ := R.exists_mass_beyond d
  exact (R.fan_wire f m hi).unique h (by simp) (.spot R.ref_pos i hp)
    (R.framem_singleTest m B) (R.framem_sat_injective m B _)

public theorem fan_laws (hi : B.k i = x) :
    Sat.Transfer.Laws (τ := Twist.unary i) (fun {_} f => R.fan (x := x) f m B i) :=
  Through.transfer_laws (H := R.wireTxn m B i hi) _ (by simp) _
    (fun f => R.fan_wire f m hi) (fun f => R.fan_unique f m hi)

public theorem fan_via_txn {n : ℕ} [NeZero n]
    {τ : TMap (Twist I Pole Seam) (Twist J Pole Seam)}
    {F : RawOver (R.paletteMod m B.s) ⥤ RawOver (R.paletteMod n C.s)}
    [F.Additive] [Vec.Push F]
    (hi : B.k i = x) (hj : C.k j = x)
    (T : Txn (Obj.change F) τ ((R.framem m).mat B) ((R.framem n).mat C))
    (lin : τ.lin (.unary i d) = .unary j d)
    (eq : ∀ p v, T.pt ((R.wireTxn m B i hi).pt p v) = (R.wireTxn n C j hj).pt p v) :
    T.Rel T (R.fan f m B i) (R.fan f n C j) := by
  obtain ⟨p,hp,-⟩ := R.exists_mass_beyond d
  exact (R.fan_wire f m hi).txn (R.fan_wire f n hj) (fun _ => Vec.span_univ _) T eq
    (Txn.fee_iff.mpr lin.ge) (by rw [TMap.add, spotMap_lin]; rfl) (.spot R.ref_pos i hp)
    (R.framem_singleTest_post m B _ _)

public theorem grow_wireTxn (a : I ↪ J) (h : B.Sub a C) (hi : B.k i = x) (p v) :
    ((R.framem m).grow a h).pt ((R.wireTxn m B i hi).pt p v) =
      (R.wireTxn m C (a i) ((h.eq i).trans hi)).pt p v := by
  rw [wireTxn_pt, wireTxn_pt]
  exact (R.framem m).grow_trans _ _ _ _

public theorem fan_grow (a : I ↪ J) (h : B.Sub a C) (hi : B.k i = x) :
    ((R.framem m).grow a h).Rel ((R.framem m).grow a h)
      (R.fan f m B i) (R.fan f m C (a i)) :=
  R.fan_via_txn f m hi ((h.eq i).trans hi) _ (extend_unary ..) (R.grow_wireTxn m a h hi)

private lemma span_iso {P : Type*} [Category* P] [HasVectors P] [VectorSpan P]
    {X : P} (v : Vec X) [IsIso v.hom] : Vec.Span {v} := by
  refine (Vec.span_one.iso (asIso v.hom)).mono ?_
  rintro _ ⟨_,rfl,rfl⟩
  exact Set.mem_singleton_iff.mpr (Vec.ext (Category.id_comp _))

private theorem stack_aux
    {μ : BiAdd (Obj (RawOver (R.paletteMod m B.s))) (Obj (RawOver (R.paletteMod m C.s)))
      (Obj (RawOver (R.paletteMod m D.s)))}
    [Vec.Prod μ] [Vec.SpanProd μ]
    {τ : TMap₂ (Twist I Pole Seam) (Twist J Pole Seam) (Twist K Pole Seam)}
    (A : Stack μ τ ((R.framem m).mat B) ((R.framem m).mat C) ((R.framem m).mat D))
    {k : K} (hi : B.k i = x) (hk : D.k k = x)
    (left : ∀ a, (reps _).essImage a →
      PreservesFiniteLimits (μ.left a) ∧ PreservesFiniteColimits (μ.left a))
    (right : ∀ a, (reps _).essImage a →
      PreservesFiniteLimits (μ.right a) ∧ PreservesFiniteColimits (μ.right a))
    (lin : τ.lin₁ (.unary i d) = .unary k d)
    (coh : ∀ p v, A.pt ((R.wireTxn m B i hi).pt p v) ((R.framem m).unitPt C) =
      (R.wireTxn m D k hk).pt p v)
    {t} (c : Concentrated ((R.framem m).mat C) t) :
    (A.right c).Rel (A.right c) (R.fan f m B i) (R.fan f m D k) := by
  let W := R.framem m
  obtain ⟨z,hz,wz⟩ := t.exists_ge_wideWith 0
  apply A.rel_right_of_ge ((W.frame_min D).mono_Γ (W.isSheaf D)) c (W.conc C wz) hz
  obtain ⟨p,hp,a,b⟩ := R.exists_mass_beyond d
  have wa := spotMap_wide (S := Seam) R.ref i R.ref_nn a
  have wb := spotMap_wide (S := Seam) R.ref i R.ref_nn b
  obtain ⟨_,_⟩ := left _ ⟨_,⟨(W.wideIso B wa).symm⟩⟩
  obtain ⟨_,_⟩ := left _ ⟨_,⟨(W.wideIso B wb).symm⟩⟩
  obtain ⟨_,_⟩ := right _ ⟨_,⟨(W.wideIso C wz).symm⟩⟩
  refine (R.fan_wire f m hi).stack (R.fan_wire f m hk) (fun _ => Vec.span_univ _) A
    (W.unitPt C).val (span_iso _) coh (fun _ => Txn.fee_iff.mpr ?_)
    (by rw [TMap.add, spotMap_lin]; rfl) (.spot R.ref_pos i hp) (Tests.base R.ref_pos)
    (W.conc B wa) (W.conc B wb)
    (R.framem_singleTest_post m B _ _) (R.framem_singleTest_post m C _ _) _
  exact lin.ge

section
variable (a : I ↪ K) (b : J ↪ K) (h : B.Sub a D) (k : C.Sub b D) (hd : Disjoint B.s C.s)

/-- External product compatibility, freezing the right (spectator) factor. -/
public theorem fan_stack_right (hi : B.k i = x)
    {t} (c : Concentrated ((R.framem m).mat C) t) :
    (((R.framem m).stack a b h k hd).right c).Rel
      (((R.framem m).stack a b h k hd).right c)
      (R.fan f m B i) (R.fan f m D (a i)) := by
  refine R.stack_aux f m ((R.framem m).stack a b h k hd) hi ((h.eq i).trans hi)
    (fun _ => day_left_exact _) (fun _ _ => ⟨inferInstance, inferInstance⟩)
    (extend_unary ..) ?_ c
  exact fun p v => ((R.framem m).stack_unit h k hd _).trans (R.grow_wireTxn m a h hi p v)

/-- External product compatibility, freezing the left (spectator) factor. -/
public theorem fan_stack_left (hj : C.k j = x)
    {t} (c : Concentrated ((R.framem m).mat B) t) :
    (((R.framem m).stack a b h k hd).left c).Rel
      (((R.framem m).stack a b h k hd).left c)
      (R.fan f m C j) (R.fan f m D (b j)) := by
  refine R.stack_aux f m ((R.framem m).stack a b h k hd).flip hj ((k.eq j).trans hj)
    (fun _ _ => ⟨inferInstance, inferInstance⟩) (fun _ => day_left_exact _)
    (extend_unary ..) ?_ c
  exact fun p v => ((R.framem m).unit_stack h k hd _).trans (R.grow_wireTxn m b k hj p v)

end

public theorem fan_commute {j : I} (hi : B.k i = x) (hj : B.k j = y) (ne : i ≠ j) :
    (R.fan f m B i).Commutes (R.fan g m B j) := by
  let W := R.framem m
  obtain ⟨p,hp,a,b⟩ := R.exists_mass_beyond d
  obtain ⟨q,hq,c,e⟩ := R.exists_mass_beyond d'
  have conc (B : AxBlock ℝ Unit) (u : Pole) (hu : 0 ≤ mass u) :
      Concentrated (W.mat B) (.unary () u) :=
    W.conc B (by rw [← spotMap_unit R.ref]; exact spotMap_wide _ _ R.ref_nn hu)
  apply R.framem_sat_injective m B _
  apply R.framem_singleTest m B (.pair R.ref_pos ne hp hq)
  exact (W.stack (spot i) (spot j) (B.only_sub i) (B.only_sub j) (B.only_disjoint ne)).agree_comp
    (g := R.fan f m B i) (g' := R.fan g m B j)
    (extend_unary ..) (extend_unary ..)
    (conc _ _ a) (by rw [← unary_add]; exact conc _ _ b)
    (conc _ _ c) (by rw [← unary_add]; exact conc _ _ e)
    (R.fan_stack_right f m _ _ _ _ _ (i := ()) hi)
    (R.fan_stack_left g m _ _ _ _ _ (j := ()) hj)


section Reduction

variable {m} {n : ℕ} [NeZero n]

public theorem red_wireTxn (h : m ∣ n) (hi : B.k i = x) (p v) :
    (R.redTxn h B).pt ((R.wireTxn n B i hi).pt p v) = (R.wireTxn m B i hi).pt p v := by
  rw [wireTxn_pt, wireTxn_pt, singleTxnMod_pt, singleTxnMod_pt]
  exact ((R.redBase h).grow _ _).trans (congrArg _ (R.reduceTxn_trans _ h _))

public theorem fan_red (h : m ∣ n) (hi : B.k i = x) :
    (R.redTxn h B).Rel (R.redTxn h B) (R.fan f n B i) (R.fan f m B i) :=
  R.fan_via_txn f n hi hi _ rfl (R.red_wireTxn h hi)

end Reduction

end Realization
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
