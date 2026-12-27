module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Dispatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Gear


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Pocket

open SharedCat QSlot

namespace Joint

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* C] [HasZeroMorphisms C] (F : T ⥤ C)

/-- The paying cut p lands inside the image of q. Expressed by
annihilators. -/
private def Paid (p q : Cut T) : Prop :=
  ∀ {x Z} (g : F.obj x ⟶ Z), inc F q x ≫ g = 0 → inc F p x ≫ g = 0

private def Out (p : Cut T) {x : T} {Z : C} (g : F.obj x ⟶ Z) : Prop :=
  inc F p x ≫ g = 0

private lemma out {x y : T} {Z : C} (p : Cut T) (g : F.obj x ⟶ Z)
    (f : y ⟶ x) (hy : y = x - p) :
    Out F p g ↔ F.map f ≫ g = 0 := by
  subst y
  rfl

private lemma step {x : T} {Z : C} (p q : Cut T) (g : F.obj x ⟶ Z) :
    Out F (p+q) g ↔ Out F p (inc F q x ≫ g) := by
  unfold Out inc
  rw [← F.map_comp_assoc]
  exact out F _ _ _ (by simp; abel)

variable {F} {p q r s : Cut T}

private lemma free : Paid F p 0 := by
  intro x Z g h
  have z := (out F 0 g (𝟙 x) (by simp)).mp h
  simp at z
  simp [z]

private lemma plus (a : Paid F p q) (b : Paid F r s) : Paid F (p+r) (q+s) := by
  intro x Z g z
  change Out F _ g at *
  rw [step] at z
  rw [add_comm,step]
  apply b
  change Out F _ _
  rw [← step,add_comm,step]
  exact a _ z

private lemma gone (a : Paid F p q) (h : Killed F q) : Killed F p := by
  intro x
  simpa using a (𝟙 (F.obj x)) (by simp [h x])

private lemma sum {ι : Type*} {s : Finset ι} (p q : ι → Cut T)
    (h : ∀ i ∈ s, Paid F (p i) (q i)) :
    Paid F (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact free
  | @insert i s n ih =>
    simp only [Finset.sum_insert n]
    exact plus (h i (Finset.mem_insert_self ..))
      (ih fun j m => h j (Finset.mem_insert_of_mem m))

variable [HasCokernels C]

private lemma tighter {ps qs : List (Cut T)} (sub : qs ⊆ q :: ps)
    (k : Killed (QSlot F qs) p) :
    Paid (QSlot F ps) p q := by
  intro x Z g z
  rw [← cancel_epi ((π F ps).app _),comp_zero]
  unfold inc
  rw [← NatTrans.naturality_assoc]
  obtain ⟨f,e⟩ := (π_isProjection F qs x).factors ((π F ps).app x ≫ g) (by
    intro r hr
    rcases List.mem_cons.mp (sub hr) with rfl | m
    · unfold inc at *
      rw [NatTrans.naturality_assoc,z,comp_zero]
    · rw [← Category.assoc, π_kills _ _ _ _ m, zero_comp])
  rw [← e,NatTrans.naturality_assoc]
  change _ ≫ inc _ p x ≫ _ = 0
  rw [k x, zero_comp,comp_zero]

end Joint

open Raw Stars P4 P2

open scoped NNReal

namespace Shape

variable {T U : Shape} {o : ℝ → Window} {i : ℝ}

private abbrev portion (T U : Shape) (c : ℝ≥0) :=
  U.set T.root (c • U.w T.root)

/-- Path with proportionate connector even after dropping. -/
private lemma portion_path (p : T.Path U) (c : ℝ≥0) (le : c ≤ 1)
    (pay : ∀ t, U.Pos t → c * U.high t T.root + U.high t i ≤ (T.atW o).height t i) :
    (T.set i (o i)).Path (portion T U c) := by
  have l : U.Over (portion T U c).w :=
    over_set (smul_le_of_le_one_left (fun _ => Window.nonneg ..) le)
  refine ⟨p.sub, fun t pos j hj => ?_⟩
  have guard : U.Pos t := fun k e => lt_of_lt_of_le (pos k e) (l k e _)
  have n := leaf_ne (show j ∈ T.leaves from hj)
  have self : (portion T U c).high t T.root = c * U.high t T.root := by
    simp only [high,portion,height,set_root,set_lag,set_w,Function.update_self,Window.smul_apply]
    split
    · simp
    ring
  have other : (portion T U c).high t j = U.high t j := by
    simp [high,height,portion,n]
  rw [set_root,self,other]
  obtain rfl | ne := eq_or_ne j i
  · simpa only [height,set_w,set_lag,atW_w,atW_lag,Function.update_self] using pay t guard
  simpa only [height,set_w,set_lag,Function.update_of_ne ne] using
    (add_le_add (mul_le_of_le_one_left (U.high_nonneg ..) (NNReal.coe_le_coe.mpr le)) le_rfl).trans
      (p.pays _ guard _ hj)

variable {C : Context} {b : Cabin C} {D : Sheet C}

private abbrev ink (w : Window) : Spoke := fun _ => w

private theorem ink_val (w : Window) (z : TimeAxis) :
    (ink w).seam z = w z.t := by
  have v : (ink w).Valid := ⟨Classical.ofNonempty,fun _ _ _ => rfl⟩
  change (ink w).profile z = _
  rw [Spoke.profile,dite_eq_left v]

private abbrev stripe (b : Cabin C) (r i : ℝ) : Window →+ Cut b.T where
  toFun w := seamCut (b.axis i) (b.axis r) ⟨(ink w).seam, (ink w).seam_nonneg⟩
  map_zero' := by
    apply Subtype.ext
    change Twist.pair _ _ (ink 0).seam = 0
    rw [show (ink 0).seam = 0 from Seam.ext fun _ => ink_val .., Twist.pair_zero]
  map_add' x y := by
    apply Subtype.ext
    change Twist.pair _ _ (ink (x+y)).seam = Twist.pair _ _ (ink x).seam + Twist.pair _ _ (ink y).seam
    rw [← Twist.pair_add]
    congr 1
    exact Seam.ext fun z => by
      change (ink (x+y)).seam z = (ink x).seam z + (ink y).seam z
      rw [ink_val,ink_val,ink_val]
      rfl

variable {r : T.root ∈ T.face} {s : U.root ∈ U.face}

private theorem cover_set (h : b.Covers D (T.star r)) (w : Window) :
    b.Covers D ((T.set i w).star r) :=
  ⟨h.room,h.face,h.valid.live, fun _ => IsLocallyConstant.const _⟩

private theorem stripe_mem (hi : i ∈ T.leaves) :
    stripe b T.root i (T.w i) ∈ b.spokes (T.star r) :=
  b.seam_mem _ (star_leaf.mpr hi)

private theorem tighter {c : ℝ≥0} (p : Cut b.T)
    (hp : p ∈ b.spokes ((portion T U c).star s)) :
    p ∈ b.spokes (U.star s) ∨
    (T.root ≠ U.root ∧ p = stripe b U.root T.root (c • U.w T.root)) := by
  obtain ⟨j,m,rfl⟩ := (b.mem_spokes _).mp hp
  have leaf : j ∈ U.leaves := (star_leaf (r:=s)).mp m
  change stripe b U.root j ((portion T U c).w j) ∈ _ ∨ (_ ∧ stripe b U.root j ((portion T U c).w j) = _)
  obtain rfl|ne := eq_or_ne j T.root
  · exact .inr ⟨leaf_ne leaf,by simp [portion]⟩
  · left
    simpa only [portion,set_w,Function.update_of_ne ne] using stripe_mem (b:=b) (r:=s) leaf

/-- Path-sharing. This applies if roots agree too. -/
theorem Share.killed (h : b.Covers D (T.star r)) (k : b.Covers D (U.star s))
    (M : FAb) (p : T.Path U) (share : T.Share o U) :
    Killed (b.Y M (U.star s)) (∑ j ∈ T.leaves, b.seam ((T.atW o).star r) j) := by
  obtain ⟨a,n,sum,pay⟩ := share
  let c (j) := (a j).toNNReal
  have eq j (m : j ∈ T.leaves) : (c j : ℝ) = a j := Real.coe_toNNReal _ (n j m)
  have total : ∑ j ∈ T.leaves, c j = 1 := by
    ext
    rw [NNReal.coe_one,NNReal.coe_sum,Finset.sum_congr rfl eq,sum]
  let P (j) := stripe b T.root j (o j)
  have lands (j) (m : j ∈ T.leaves) (pos : 0 < a j) :
      Killed (b.Y M ((portion T U (c j)).star s)) (P j) := by
    have pc := portion_path (i:=j) (o:=o) p (c j)
      ((Finset.single_le_sum (f:=c) (fun _ _ => bot_le) m).trans_eq total)
      (by rw [eq j m]; exact pay j m pos)
    apply (cover_set h _).receives (cover_set k _) M pc.le (P j)
    simpa only [set_root,set_w,Function.update_self] using
      stripe_mem (b:=b) (T:=T.set j (o j)) (r:=r) m

  change Killed _ (∑ j ∈ T.leaves, P j)
  by_cases same : T.root = U.root
  · obtain ⟨j,m,pos⟩ : ∃ j ∈ T.leaves, 0 < a j := by
      by_contra! l
      exact not_le_of_gt zero_lt_one (sum ▸ Finset.sum_nonpos l)
    have z : Killed (b.Y M (U.star s)) (P j) :=
      (lands j m pos).res (fun q mq => QSlot.killed _
        ((tighter q mq).resolve_right fun e => e.1 same))
    exact z.mono (Finset.single_le_sum (f:=P) (fun j _ => (P j).property) m)
  refine Joint.gone (Joint.sum P (fun j => stripe b U.root T.root (c j • U.w T.root)) ?_) ?_
  · intro j m
    rcases lt_or_ge 0 (a j) with pos|z
    · refine Joint.tighter (fun q mq => List.mem_cons.mpr ?_) (lands j m pos)
      exact (tighter q mq).elim Or.inr (fun l => Or.inl l.2)
    · rw [show c j = 0 from Real.toNNReal_of_nonpos z,zero_smul,_root_.map_zero]
      exact Joint.free
  · rw [← map_sum, ← Finset.sum_smul,total,one_smul]
    exact QSlot.killed _ (stripe_mem (mem_leaves.mpr ⟨same,p.sub r⟩))

end Shape
end BSD.P3.Pocket

end OAI.NumberTheory.BirchSwinnertonDyer
