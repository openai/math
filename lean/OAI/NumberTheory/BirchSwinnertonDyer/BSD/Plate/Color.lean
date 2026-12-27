module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.FormsSmooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene

/-! Bidegrees on differential forms. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Function Module
open scoped Topology ContDiff

namespace BSD.Plate

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {C : Scene X} {D : Scene Y}
    {x : X} {a b : C.Form} {f : X → Y} {c : D.Form}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {p q : ℤ}

namespace Scene

variable (C)

/-- Grading of forms by holomorphic degree. -/
def leftTint : Tint C.Form :=
  Tint.pi (fun x => (C.J x).leftTint) (by
    obtain ⟨n,h⟩ := C.cdim_bound
    exact ⟨_,fun x => (C.J x).left_bound (Int.ofNat_le.mpr (h x))⟩)

/-- Grading of forms by antiholomorphic degree. -/
def rightTint : Tint C.Form :=
  Tint.pi (fun x => (C.J x).rightTint) (by
    obtain ⟨n,h⟩ := C.cdim_bound
    exact ⟨_,fun x => (C.J x).right_bound (Int.ofNat_le.mpr (h x))⟩)

lemma bi : Tint.Bi C.total C.leftTint C.rightTint :=
  Tint.Bi.pi fun x => (C.J x).bi

abbrev left (p : ℤ) : C.Form →ₗ[ℂ] C.Form := C.leftTint.part p
abbrev right (p : ℤ) : C.Form →ₗ[ℂ] C.Form := C.rightTint.part p
abbrev Left (p : ℤ) (a : C.Form) := C.leftTint.Deg p a
abbrev Right (p : ℤ) (a : C.Form) := C.rightTint.Deg p a
abbrev Both (p q : ℤ) (a : C.Form) := C.bi.Both p q a
/-- Hodge filtration. -/
abbrev High (p : ℤ) (a : C.Form) := C.leftTint.High p a

lemma left_apply (p a x) : C.left p a x = (C.J x).left p (a x) := rfl
lemma right_apply (p a x) : C.right p a x = (C.J x).right p (a x) := rfl

lemma opp_leftTint : C.opp.leftTint = C.rightTint := rfl
lemma opp_rightTint : C.opp.rightTint = C.leftTint :=
  Tint.ext fun p a => funext fun x => DFunLike.congr_fun ((C.J x).right_neg_turn p) (a x)

lemma opp_left (p) : C.opp.left p = C.right p := rfl
lemma opp_right (p) : C.opp.right p = C.left p := by erw [right, opp_rightTint]

lemma left_iff : C.Left p a ↔ C.left p a = a := Iff.rfl
lemma left_iff_forall : C.Left p a ↔ ∀ x, (C.J x).Left p (a x) := Tint.pi_deg ..
lemma right_iff : C.Right p a ↔ C.right p a = a := Iff.rfl
lemma right_iff_forall : C.Right p a ↔ ∀ x, (C.J x).Right p (a x) := Tint.pi_deg ..
lemma high_iff_forall : C.High p a ↔ ∀ x, (C.J x).High p (a x) := Tint.pi_high ..
lemma both_iff : C.Both p q a ↔ C.Left p a ∧ C.Right q a :=
  ⟨fun h => ⟨h.left,h.right⟩,fun h => ⟨h.1,h.2⟩⟩
lemma both_iff_forall : C.Both p q a ↔ ∀ x, (C.J x).Both p q (a x) := by
  rw [both_iff,left_iff_forall,right_iff_forall]
  exact ⟨fun h x => ⟨h.1 x,h.2 x⟩, fun h => ⟨fun x => (h x).left,fun x => (h x).right⟩⟩

lemma left_right (p q a) : C.left p (C.right q a) = C.right q (C.left p a) := C.bi.comm ..
lemma left_part (p q a) : C.left p (C.part q a) = C.part q (C.left p a) := C.bi.left_total ..
lemma right_part (p q a) : C.right p (C.part q a) = C.part q (C.right p a) := C.bi.right_total ..

lemma left_ext (h : ∀ p, C.left p a = C.left p b) : a = b := C.leftTint.part_ext h
lemma left_apply_ext (h : ∀ p, C.left p a x = C.left p b x) : a x = b x :=
  (C.J x).leftTint.part_ext h

lemma left_left (p a) : C.Left p (C.left p a) := C.leftTint.deg_part ..
lemma odd_left (p a) : C.odd (C.left p a) = C.left p (C.odd a) :=
  funext fun x => (C.J x).odd_left ..
lemma bar_left (p a) : C.bar (C.left p a) = C.right p (C.bar a) :=
  funext fun x => (C.J x).bar_left ..

lemma left_fn (u) : C.Left 0 (C.fn u) :=
  C.left_iff_forall.mpr fun x => by rw [Stage.fn_apply]; exact (C.J x).leftTint.deg_one.smul _

lemma left_smul_fn (p) (u : X → ℂ) (a) : C.left p (u • a) = u • C.left p a :=
  funext fun x => map_smul ((C.J x).left p) (u x) (a x)

lemma left_mix_apply (g a x) :
    C.leftTint.mix g a x = (C.J x).leftTint.mix g (a x) :=
  Tint.pi_mix ..

lemma left_tail_apply (p a x) :
    C.leftTint.tail p a x = (C.J x).leftTint.tail p (a x) :=
  Tint.pi_tail ..

lemma left_bound {n : ℤ} (h : ∀ x, C.cdim x ≤ n) :
    C.leftTint.Bound (Finset.Icc 0 n) :=
  fun _ hi a => funext fun x => (C.J x).left_bound (h x) _ hi (a x)

lemma sum_left {n : ℤ} (h : ∀ x, C.cdim x ≤ n) (a) :
    ∑ p ∈ Finset.Icc 0 n, C.left p a = a :=
  C.leftTint.sum_part (fun _ hi => C.left_bound h _ hi _)
lemma right_ext (h : ∀ p, C.right p a = C.right p b) : a = b := C.rightTint.part_ext h
lemma right_apply_ext (h : ∀ p, C.right p a x = C.right p b x) : a x = b x :=
  (C.J x).rightTint.part_ext h

lemma right_right (p a) : C.Right p (C.right p a) := C.rightTint.deg_part ..
lemma odd_right (p a) : C.odd (C.right p a) = C.right p (C.odd a) :=
  funext fun x => (C.J x).odd_right ..
lemma bar_right (p a) : C.bar (C.right p a) = C.left p (C.bar a) :=
  funext fun x => (C.J x).bar_right ..

lemma right_fn (u) : C.Right 0 (C.fn u) :=
  C.right_iff_forall.mpr fun x => by rw [Stage.fn_apply]; exact (C.J x).rightTint.deg_one.smul _

lemma right_smul_fn (p) (u : X → ℂ) (a) : C.right p (u • a) = u • C.right p a :=
  funext fun x => map_smul ((C.J x).right p) (u x) (a x)

lemma right_mix_apply (g a x) :
    C.rightTint.mix g a x = (C.J x).rightTint.mix g (a x) :=
  Tint.pi_mix ..

lemma right_tail_apply (p a x) :
    C.rightTint.tail p a x = (C.J x).rightTint.tail p (a x) :=
  Tint.pi_tail ..

lemma right_bound {n : ℤ} (h : ∀ x, C.cdim x ≤ n) :
    C.rightTint.Bound (Finset.Icc 0 n) :=
  fun _ hi a => funext fun x => (C.J x).right_bound (h x) _ hi (a x)

lemma sum_right {n : ℤ} (h : ∀ x, C.cdim x ≤ n) (a) :
    ∑ p ∈ Finset.Icc 0 n, C.right p a = a :=
  C.rightTint.sum_part (fun _ hi => C.right_bound h _ hi _)

lemma both_fn (u) : C.Both 0 0 (C.fn u) := ⟨C.left_fn _,C.right_fn _⟩

variable {C}

lemma Left.apply (h : C.Left p a) (x) : (C.J x).Left p (a x) :=
  C.left_iff_forall.mp h x
lemma Left.smul_fn (h : C.Left p a) (u : X → ℂ) : C.Left p (u • a) :=
  C.left_iff_forall.mpr fun x => (h.apply x).smul (u x)
lemma Left.odd (h : C.Left p a) : C.Left p (C.odd a) := by
  rw [left_iff, ← odd_left,h.eq]
lemma Left.bar (h : C.Left p a) : C.Right p (C.bar a) := by
  rw [right_iff, ← bar_left,h.eq]

lemma HolAt.pull_left (hf : C.HolAt D f x) (p c) :
    C.pull D f (D.left p c) x = C.left p (C.pull D f c) x :=
  hf.respects.pull_left p (c (f x))

lemma HolAt.agree_pull_left (hf : C.HolAt D f x) (p c) :
    C.Agree x (C.pull D f (D.left p c)) (C.left p (C.pull D f c)) :=
  hf.eventually.mono fun _ hy => hy.pull_left ..

lemma Hol.pull_left (hf : C.Hol D f) (p c) :
    C.pull D f (D.left p c) = C.left p (C.pull D f c) :=
  funext fun x => (hf x).pull_left ..
lemma Right.apply (h : C.Right p a) (x) : (C.J x).Right p (a x) :=
  C.right_iff_forall.mp h x
lemma Right.smul_fn (h : C.Right p a) (u : X → ℂ) : C.Right p (u • a) :=
  C.right_iff_forall.mpr fun x => (h.apply x).smul (u x)
lemma Right.odd (h : C.Right p a) : C.Right p (C.odd a) := by
  rw [right_iff, ← odd_right,h.eq]
lemma Right.bar (h : C.Right p a) : C.Left p (C.bar a) := by
  rw [left_iff, ← bar_right,h.eq]

lemma HolAt.pull_right (hf : C.HolAt D f x) (p c) :
    C.pull D f (D.right p c) x = C.right p (C.pull D f c) x :=
  hf.respects.pull_right p (c (f x))

lemma HolAt.agree_pull_right (hf : C.HolAt D f x) (p c) :
    C.Agree x (C.pull D f (D.right p c)) (C.right p (C.pull D f c)) :=
  hf.eventually.mono fun _ hy => hy.pull_right ..

lemma Hol.pull_right (hf : C.Hol D f) (p c) :
    C.pull D f (D.right p c) = C.right p (C.pull D f c) :=
  funext fun x => (hf x).pull_right ..

lemma Left.pull (hc : D.Left p c) (hf : C.Hol D f) :
    C.Left p (C.pull D f c) := by rw [left_iff, ← hf.pull_left,hc.eq]

lemma HolAt.left_pull (hf : C.HolAt D f x) (hc : (D.J (f x)).Left p (c (f x))) :
    (C.J x).Left p (C.pull D f c x) := hf.respects.left hc

lemma LocalIso.left_pull_iff {g} (h : C.LocalIso D f g x) :
    (C.J x).Left p (C.pull D f c x) ↔ (D.J (f x)).Left p (c (f x)) := by
  change C.left p (C.pull D f c) x = C.pull D f c x ↔ D.left p c (f x) = c (f x)
  rw [← h.hol.pull_left,h.toLocalIso.pull_eq_iff]
lemma Right.pull (hc : D.Right p c) (hf : C.Hol D f) :
    C.Right p (C.pull D f c) := by rw [right_iff, ← hf.pull_right,hc.eq]

lemma HolAt.right_pull (hf : C.HolAt D f x) (hc : (D.J (f x)).Right p (c (f x))) :
    (C.J x).Right p (C.pull D f c x) := hf.respects.right hc

lemma LocalIso.right_pull_iff {g} (h : C.LocalIso D f g x) :
    (C.J x).Right p (C.pull D f c x) ↔ (D.J (f x)).Right p (c (f x)) := by
  change C.right p (C.pull D f c) x = C.pull D f c x ↔ D.right p c (f x) = c (f x)
  rw [← h.hol.pull_right,h.toLocalIso.pull_eq_iff]
lemma Both.apply (h : C.Both p q a) (x) : (C.J x).Both p q (a x) :=
  C.both_iff_forall.mp h x

lemma High.apply (h : C.High p a) (x) : (C.J x).High p (a x) :=
  C.high_iff_forall.mp h x

lemma High.pull (hc : D.High p c) (hf : C.Hol D f) :
    C.High p (C.pull D f c) :=
  C.high_iff_forall.mpr fun x => (hf x).respects.high (hc.apply _)

lemma HolAt.high_pull (hf : C.HolAt D f x) (hc : (D.J (f x)).High p (c (f x))) :
    (C.J x).High p (C.pull D f c x) := hf.respects.high hc

lemma LocalIso.high_pull_iff {g} (h : C.LocalIso D f g x) :
    (C.J x).High p (C.pull D f c x) ↔ (D.J (f x)).High p (c (f x)) := by
  apply forall₂_congr
  intro i hi
  change C.left i (C.pull D f c) x = 0 ↔ D.left i c (f x) = 0
  rw [← h.hol.pull_left]
  simpa using (h.toLocalIso.pull_eq_iff (c := D.left i c) (e := 0))

end Scene

namespace Stage

lemma Agree.left (e : C.Agree x a b) (p) :
    C.Agree x (C.left p a) (C.left p b) :=
  e.mono fun _ h => congrArg _ h

lemma Good.left_salon {a : E → Blade E} {x} (h : (Room E).Good a x) (p) :
    (Room E).Good ((Salon E).left p a) x :=
  good_room_iff.mpr (h.smooth.linear (((Turn.std E).left p).restrictScalars ℝ))

lemma Good.left (h : C.Good a x) (p) : C.Good (C.left p a) x := by
  obtain ⟨s,r,hs,-⟩ := C.exists_chart x
  have hc := hs.toLocalIso
  exact hc.good_inv_iff.mp
    (((hc.good_inv_iff.mpr h).left_salon p).congr (hs.symm.hol.agree_pull_left p a).symm)
lemma Agree.right (e : C.Agree x a b) (p) :
    C.Agree x (C.right p a) (C.right p b) :=
  e.mono fun _ h => congrArg _ h

lemma Good.right_salon {a : E → Blade E} {x} (h : (Room E).Good a x) (p) :
    (Room E).Good ((Salon E).right p a) x :=
  good_room_iff.mpr (h.smooth.linear (((Turn.std E).right p).restrictScalars ℝ))

lemma Good.right (h : C.Good a x) (p) : C.Good (C.right p a) x := by
  obtain ⟨s,r,hs,-⟩ := C.exists_chart x
  have hc := hs.toLocalIso
  exact hc.good_inv_iff.mp
    (((hc.good_inv_iff.mpr h).right_salon p).congr (hs.symm.hol.agree_pull_right p a).symm)

lemma Good.left_mix (h : C.Good a x) (g) : C.Good (C.leftTint.mix g a) x := by
  obtain ⟨_,e⟩ := C.leftTint.fin a
  rw [C.leftTint.mix_sum g e]
  exact good_sum _ fun _ _ => (h.left _).smul _

lemma Good.left_tail (h : C.Good a x) (p) : C.Good (C.leftTint.tail p a) x :=
  h.left_mix _
lemma Good.right_mix (h : C.Good a x) (g) : C.Good (C.rightTint.mix g a) x := by
  obtain ⟨_,e⟩ := C.rightTint.fin a
  rw [C.rightTint.mix_sum g e]
  exact good_sum _ fun _ _ => (h.right _).smul _

lemma Good.right_tail (h : C.Good a x) (p) : C.Good (C.rightTint.tail p a) x :=
  h.right_mix _

end Stage

namespace Scene

lemma supp_left (C : Scene X) (p a) : C.supp (C.left p a) ⊆ C.supp a := by
  refine Set.compl_subset_compl.mp fun x hx => C.notMem_supp.mpr ?_
  simpa using (C.notMem_supp.mp hx).left p

lemma good_iff_left : C.Good a x ↔ ∀ p, C.Good (C.left p a) x := by
  refine ⟨fun h => h.left,fun h => ?_⟩
  obtain ⟨s,e⟩ := C.leftTint.fin a
  rw [← e]
  exact Stage.good_sum _ fun i _ => h i
lemma supp_right (C : Scene X) (p a) : C.supp (C.right p a) ⊆ C.supp a := by
  refine Set.compl_subset_compl.mp fun x hx => C.notMem_supp.mpr ?_
  simpa using (C.notMem_supp.mp hx).right p

lemma good_iff_right : C.Good a x ↔ ∀ p, C.Good (C.right p a) x := by
  refine ⟨fun h => h.right,fun h => ?_⟩
  obtain ⟨s,e⟩ := C.rightTint.fin a
  rw [← e]
  exact Stage.good_sum _ fun i _ => h i

lemma left_induction {P : C.Form → Prop}
    (deg : ∀ i a, C.Left i a → C.Good a x → P a)
    (add : ∀ a b, C.Good a x → C.Good b x → P a → P b → P (a+b))
    (ha : C.Good a x) : P a := by
  obtain ⟨s,e⟩ := C.leftTint.fin a
  rw [← e]
  exact (Finset.sum_induction _ (fun a => C.Good a x ∧ P a)
    (fun a b h k => ⟨h.1.add k.1,add a b h.1 k.1 h.2 k.2⟩)
    ⟨C.good_zero, deg 0 _ (C.leftTint.deg_zero _) C.good_zero⟩
    (fun i _ => ⟨ha.left i,deg i _ (C.left_left i a) (ha.left i)⟩)).2
lemma right_induction {P : C.Form → Prop}
    (deg : ∀ i a, C.Right i a → C.Good a x → P a)
    (add : ∀ a b, C.Good a x → C.Good b x → P a → P b → P (a+b))
    (ha : C.Good a x) : P a := by
  obtain ⟨s,e⟩ := C.rightTint.fin a
  rw [← e]
  exact (Finset.sum_induction _ (fun a => C.Good a x ∧ P a)
    (fun a b h k => ⟨h.1.add k.1,add a b h.1 k.1 h.2 k.2⟩)
    ⟨C.good_zero, deg 0 _ (C.rightTint.deg_zero _) C.good_zero⟩
    (fun i _ => ⟨ha.right i,deg i _ (C.right_right i a) (ha.right i)⟩)).2

lemma both_induction {P : C.Form → Prop}
    (both : ∀ i j a, C.Both i j a → C.Good a x → P a)
    (add : ∀ a b, C.Good a x → C.Good b x → P a → P b → P (a+b))
    (ha : C.Good a x) : P a := by
  refine left_induction ?_ add ha
  intro i b hb gb
  rw [← hb.eq]
  refine right_induction (P := fun a => P (C.left i a)) ?_ ?_ gb
  · intro j c hc gc
    exact both i j _ (C.bi.of_right hc i) (gc.left i)
  · intro c d gc gd p q
    rw [map_add]
    exact add _ _ (gc.left i) (gd.left i) p q

end Scene
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
