module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Chorus
public import OAI.NumberTheory.BSD.AG.Marks.API
import OAI.NumberTheory.BSD.C07.Pair.Plus.AxisInduction
import OAI.NumberTheory.BSD.Cat.Mat.Scalars

/-!
# Assembly of the action on diagonals from axial actions

Inductively insert axes. Each time we obtain action across a general
step by first acting on the new axis and then using the old action on
the remaining axes. Binary Künneth licenses the linear extension from
products of sections. To prove the composition law, maintain as an invariant
that the action commutes with the remaining axial actions.

Here we can initially restrict to nondecreasing steps: a section on
any other step is zero.
-/

noncomputable section

-- Speed synthesis
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)
open scoped ComplexOrder

namespace OAI.NumberTheory.BSD.C07.Chorus

variable {C : Stage} {J : Scope} {E : Geo}
variable {X : (J → ℚ) → C.Obj}
variable {a b c d : J → ℚ} {i : J} {I : Finset J}
variable {p : Set (J → ℚ)} {v : Chorus X} {K : C.Scalars Kalg}
variable {s t : MarkVal}

public section

abbrev M (E : Geo) (a b : J → ℚ) := marks E (diagW b - diagW a)
abbrev Act (X : (J → ℚ) → C.Obj) := ∀ a b, MarkVal → (X a ⟶ₒ X b)

structure Lin (K : C.Scalars Kalg) (m : Submodule Kalg MarkVal)
    {A B : C.Obj} (f : MarkVal → (A ⟶ₒ B)) : Prop where
  add {s t : _} : s ∈ m → t ∈ m → f (s+t) = f s + f t
  smul (r : Kalg) {s : _} : s ∈ m → f (r • s) = K.act r (f s)

theorem Lin.zero {m : _} {A B : C.Obj} {f : MarkVal → (A ⟶ₒ B)} (h : Lin K m f) :
    f 0 = 0 :=
  left_eq_add.mp (by simpa only [add_zero] using h.add m.zero_mem m.zero_mem)

/-- Assembled action. -/
structure Assembly (v : Chorus X) (E : Geo) (K : C.Scalars Kalg) (p : Set (J → ℚ))
    (f : Act X) : Prop where
  lin (a b : _) : Lin K (M E a b) (f a b)
  one {a : _} (ha : a ∈ p) : f a a 1 = (X a).id
  mul {a b c : _} (ha : a ∈ p) (hb : b ∈ p) (hc : c ∈ p)
    {t s : _} (ht : t ∈ M E b c) (hs : s ∈ M E a b) :
    f a c (t*s) = f b c t ∘ₒ f a b s
  axis {i : _} {a b : _} (ha : a ∈ p) (hb : b ∈ p) (hab : AxisStep i a b)
    {s : _} (hs : s ∈ M E a b) : f a b s = v.op i a b s

end

theorem M_shift (e : b-a = d-c) (hs : s ∈ M E a b) : s ∈ M E c d := by
  unfold M
  rwa [← diagW_sub, ← e, diagW_sub]

theorem M_one [MarkAPI] : (1 : MarkVal) ∈ M E a a := by
  rw [M, sub_self]
  exact one_mem_sections ..

theorem M_mul [MarkAPI] (ht : t ∈ M E b c) (hs : s ∈ M E a b) : t*s ∈ M E a c := by
  rw [M, ← sub_add_sub_cancel (diagW c) (diagW b) (diagW a)]
  exact mul_mem_sections ht hs

theorem M_le [MarkRR] (hs : s ∈ M E a b) (hne : s ≠ 0) : a ≤ b :=
  diagW_le.mp (sub_nonneg.mp (nonneg_of_mem_sections hs hne))

/-! ## Step arithmetic -/

structure St (p : Set (J → ℚ)) (I : Finset J) (a b : J → ℚ) : Prop where
  fst : a ∈ p
  snd : b ∈ p
  le : a ≤ b
  eq : ∀ j ∉ I, a j = b j

namespace St

theorem refl (ha : a ∈ p) : St p I a a :=
  ⟨ha, ha, le_rfl, fun _ _ => rfl⟩

theorem mono (h : St p I a b) {I'} (hi : I ⊆ I') : St p I' a b :=
  ⟨h.fst, h.snd, h.le, fun _ hj => h.eq _ (mt (fun g => hi g) hj)⟩

theorem empty (h : St p ∅ a b) : a = b :=
  funext (fun j => h.eq j (by simp))

theorem trans (h : St p I a b) (h' : St p I b c) : St p I a c :=
  ⟨h.fst, h'.snd, h.le.trans h'.le, fun _ hj => (h.eq _ hj).trans (h'.eq _ hj)⟩

theorem join (h : St p {i} a b) (h' : St p I b c) : St p (insert i I) a c :=
  (h.mono (by simp)).trans (h'.mono (Finset.subset_insert ..))

theorem axis (h : St p {i} a b) : AxisStep i a b :=
  fun j hj => h.eq j (by simpa)

theorem split {i : J} (h : St p (insert i I) a b) (up : IsUpperSet p) :
    ∃ x, St p {i} a x ∧ St p I x b := by
  let x := Function.update a i (b i)
  have e : AxisStep i a x := .update
  have g : x i = b i := Function.update_self ..
  have l := e.le_of_le (g.symm ▸ h.le i)
  have hx := up l h.fst
  refine ⟨x, ⟨h.fst, hx, l, fun j hj => e j (by simpa using hj)⟩, hx, h.snd, ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · exact hj ▸ g.le
    exact (e j hj).symm.trans_le (h.le j)
  · intro j hj
    by_cases f : j = i
    · exact f ▸ g
    exact (e j f).symm.trans (h.eq j (by simp [f,hj]))

theorem shift (h : St p I a b) (up : IsUpperSet p)
    (hc : c ∈ p) (e : b - a = d - c) :
    St p I c d := by
  have l : c ≤ d := sub_nonneg.mp (e ▸ sub_nonneg.mpr h.le)
  refine ⟨hc, up l hc, l, fun j hj => ?_⟩
  have g := congrFun e j
  rw [Pi.sub_apply, Pi.sub_apply, h.eq _ hj, sub_self] at g
  exact (sub_eq_zero.mp g.symm).symm

theorem mem (h : St p {i} a b) (hs : s ∈ M E a b) :
    s ∈ marks E (i.val.w (b i - a i)) := by
  rwa [← h.axis.diagW_sub]

end St

theorem Valid.lin (hv : v.Valid E K p) (h : St p {i} a b) :
    Lin K (M E a b) (v.op i a b) where
  add hs ht := hv.add h.fst h.snd h.axis (h.mem hs) (h.mem ht)
  smul r _ hs := hv.smul h.fst h.snd h.axis r (h.mem hs)

/-! ## Linear extension of composition -/

open scoped TensorProduct

/-- Two-block Künneth. -/
theorem split_M [MarkAPI] (hd : AllDiv J) (hi : i ∉ I)
    (hx : St p {i} a b) (hy : St p I b c) :
    ∃ e : (M E b c ⊗[Kalg] M E a b) ≃ₗ[Kalg] M E a c,
      ∀ t s, (e (t ⊗ₜ[Kalg] s)).val = t.val * s.val := by
  have x : GoodWidthIn {i.val} (diagW b - diagW a) := by
    rw [hx.axis.diagW_sub]
    exact .w (by simp) (hd i.property)
  have y : GoodWidthIn (J \ {i.val}) (diagW c - diagW b) := by
    rw [← diagW_sub]
    refine ⟨(GoodWidthIn.diagW hd).1, .diagW_of_zero fun j hj => ?_⟩
    have : j = i := Subtype.ext (by simpa [j.property] using hj)
    rw [this, Pi.sub_apply, hy.eq i hi, sub_self]
  unfold M
  rw [← sub_add_sub_cancel (diagW c) (diagW b) (diagW a)]
  exact sections_kunneth₂ E y.1.toRawWidth x.1.toRawWidth y.2 x.2
    (by simp)

theorem lin_extend {A B D : C.Obj} {x y z : Submodule Kalg MarkVal}
    {g : MarkVal → (B ⟶ₒ D)} {f : MarkVal → (A ⟶ₒ B)}
    (hg : Lin K y g) (hf : Lin K x f)
    (hz : ∃ e : (y ⊗[Kalg] x) ≃ₗ[Kalg] z,
      ∀ t s, (e (t ⊗ₜ[Kalg] s)).val = t.val * s.val) :
    ∃ u : MarkVal → (A ⟶ₒ D), Lin K z u ∧ ∀ t ∈ y, ∀ s ∈ x, u (t*s) = g t ∘ₒ f s := by
  classical
  obtain ⟨e, he⟩ := hz
  let := K.homModule A D
  let m : y →ₗ[Kalg] x →ₗ[Kalg] (A ⟶ₒ D) :=
    LinearMap.mk₂ Kalg (fun t s => g t ∘ₒ f s)
      (fun t t' s => by rw [Submodule.coe_add, hg.add t.property t'.property, Hom.add_comp])
      (fun r t s => by rw [Submodule.coe_smul_of_tower, hg.smul r t.property]; exact K.act_comp ..)
      (fun t s s' => by rw [Submodule.coe_add, hf.add s.property s'.property, Hom.comp_add])
      (fun r t s => by rw [Submodule.coe_smul_of_tower, hf.smul r s.property]; exact K.comp_act ..)
  let n := (TensorProduct.lift m).comp e.symm.toLinearMap
  let u (s : MarkVal) := if hs : s ∈ z then n ⟨s,hs⟩ else 0
  have hu {s} (hs : s ∈ z) : u s = n ⟨s,hs⟩ := dite_eq_left hs
  refine ⟨u, ⟨?_, ?_⟩, ?_⟩
  · intro s t hs ht
    rw [hu (z.add_mem hs ht), hu hs, hu ht]
    exact map_add n ⟨_,hs⟩ ⟨_,ht⟩
  · intro r s hs
    rw [hu (z.smul_mem r hs), hu hs]
    exact n.map_smul r ⟨_,hs⟩
  · intro t ht s hs
    have k := he ⟨_,ht⟩ ⟨_,hs⟩
    change _ = t*s at k
    rw [← k, hu (e _).property]
    change TensorProduct.lift m (e.symm (e _)) = _
    rw [LinearEquiv.symm_apply_apply, TensorProduct.lift.tmul]
    rfl

/-! ## Inductive invariant -/

/-- Action on increasing steps supported on I. -/
structure Part (v : Chorus X) (E : Geo) (K : C.Scalars Kalg) (p : Set (J → ℚ))
    (I : Finset J) (f : Act X) : Prop where
  lin (a b : _) : Lin K (M E a b) (f a b)
  one {a : _} (ha : a ∈ p) : f a a 1 = (X a).id
  axis {i : _} (hi : i ∈ I) {a b : _} (hab : St p {i} a b)
    {s : _} (hs : s ∈ M E a b) : f a b s = v.op i a b s
  mul {a b c : _} (hab : St p I a b) (hbc : St p I b c)
    {t s : _} (ht : t ∈ M E b c) (hs : s ∈ M E a b) :
    f a c (t*s) = f b c t ∘ₒ f a b s
  swap {j : _} (hj : j ∉ I) {a b d : _} (hab : St p I a b) (hbd : St p {j} b d)
    {c : _} (eq : d-b = c-a)
    {t s : _} (ht : t ∈ M E b d) (hs : s ∈ M E a b) :
    v.op j b d t ∘ₒ f a b s = f c d s ∘ₒ v.op j a c t

theorem lin_zero {m : Submodule Kalg MarkVal} {A B : C.Obj} :
    Lin K m (fun _ => (0 : A ⟶ₒ B)) where
  add _ _ := (add_zero 0).symm
  smul r _ _ := (K.act_zero r).symm

theorem part_empty : ∃ f, v.Part E K p ∅ f := by
  have aux (a b : J → ℚ) :
      ∃ f : MarkVal → (X a ⟶ₒ X b), Lin K (M E a b) f ∧
      ∀ (e : a=b) s, f s = (e ▸ K.map (X a) (s 0) : X a ⟶ₒ X b) := by
    by_cases h : a = b
    · subst b
      refine ⟨fun s => K.map (X a) (s 0), ⟨?_, ?_⟩, fun _ _ => rfl⟩
      · exact fun {s t} _ _ => map_add _ (s 0) (t 0)
      · exact fun r {s} _ => map_mul _ r (s 0)
    exact ⟨_, lin_zero, fun e => (h e).elim⟩
  choose f hf he using aux
  have eq (a s) : f a a s = K.map (X a) (s 0) := he a a rfl s
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · intro a _
    rw [eq]
    exact map_one _
  · intro i hi
    simp at hi
  · intro a b c hab hbc t s _ _
    cases hab.empty; cases hbc.empty
    rw [eq, eq, eq]
    exact map_mul _ (t 0) (s 0)
  · intro j _ a b d hab _ c e t s _ _
    cases hab.empty
    have : d = c := sub_left_inj.mp e
    subst c
    rw [eq, eq]
    exact K.comm _ _

/-! ## Inserting i -/

variable {f g : Act X}

/-- Extension of the composition. -/
structure Extends (v : Chorus X) (E : Geo) (K : C.Scalars Kalg) (p : Set (J → ℚ))
    (I : Finset J) (i : J) (f g : Act X) : Prop where
  lin (a b : _) : Lin K (M E a b) (g a b)
  eq {a b c : _} (hab : St p {i} a b) (hbc : St p I b c)
    {t s : _} (ht : t ∈ M E b c) (hs : s ∈ M E a b) :
    g a c (t*s) = f b c t ∘ₒ v.op i a b s

variable [MarkAPI] (hv : v.Valid E K p) (hi : i ∉ I) (hf : v.Part E K p I f)

include hv hi hf in
theorem exists_extends : ∃ g, v.Extends E K p I i f g := by
  have aux (a c : J → ℚ) :
      ∃ u : MarkVal → (X a ⟶ₒ X c), Lin K (M E a c) u ∧
      ∀ b, St p {i} a b → St p I b c →
        ∀ t ∈ M E b c, ∀ s ∈ M E a b, u (t*s) = f b c t ∘ₒ v.op i a b s := by
    by_cases h : St p (insert i I) a c
    · obtain ⟨b, hx, hy⟩ := h.split hv.upper
      obtain ⟨u,lin,eq⟩ := lin_extend (hf.lin ..) (hv.lin hx) (split_M hv.div hi hx hy)
      refine ⟨u, lin, fun b' hx' hy' => ?_⟩
      have : b' = b := (hx'.axis.symm.trans hx.axis).eq_of_eq
        ((hy'.eq i hi).trans (hy.eq i hi).symm)
      subst b'
      exact eq
    exact ⟨_, lin_zero, fun _ hx hy => (h (hx.join hy)).elim⟩
  choose g lin eq using aux
  exact ⟨g, lin, fun hx hy _ _ ht hs => eq _ _ _ hx hy _ ht _ hs⟩

variable (hg : v.Extends E K p I i f g)

include hi in
theorem St.ind (hd : AllDiv J) (hx : St p {i} a b) (hy : St p I b c)
    (hs : s ∈ M E a c)
    {P : MarkVal → Prop}
    (mul : ∀ t u, t ∈ M E b c → u ∈ M E a b → P (t*u))
    (add : ∀ t u, t ∈ M E a c → u ∈ M E a c → P t → P u → P (t+u)) :
    P s :=
  mark_axis_induction hd hx.axis (hy.eq i hi) hs mul add

omit [MarkAPI] in
theorem square (h : b-a = d-c) : c-a = d-b := by
  rw [sub_eq_sub_iff_add_eq_add] at *
  rwa [add_comm c b]

include hv hi hf hg

/-- Multiplication on products, interchanging the two middle steps. -/
theorem mul_products {x y : J → ℚ} (hax : St p {i} a x) (hxb : St p I x b)
    (hby : St p {i} b y) (hyc : St p I y c)
    {z w u r} (hz : z ∈ M E y c) (hw : w ∈ M E b y)
    (hu : u ∈ M E x b) (hr : r ∈ M E a x) :
    g a c ((z*w)*(u*r)) = g b c (z*w) ∘ₒ g a b (u*r) := by
  -- replace square x→b→y by x→d→y
  let d := (y-b)+x
  have e : y-b = d-x := (add_sub_cancel_right ..).symm
  have hxd := hby.shift hv.upper hax.snd e
  have hdy := hxb.shift hv.upper hxd.snd (square e.symm)
  have hw' := M_shift e hw
  have hu' := M_shift (square e.symm) hu
  rw [hg.eq hby hyc hz hw, hg.eq hax hxb hu hr, mul_mul_mul_comm z w u r,
    hg.eq (hax.trans hxd) (hdy.trans hyc) (M_mul hz hu') (M_mul hw' hr),
    hf.mul hdy hyc hz hu', hv.mul hax.fst hax.snd hxd.snd hax.axis hxd.axis
      (hxd.mem hw') (hax.mem hr)]
  rw [Hom.assoc (f y c z) (v.op i b y w),
    ← Hom.assoc (v.op i b y w), hf.swap hi hxb hby e hw hu,
    Hom.assoc, Hom.assoc]

theorem ext_mul (hab : St p (insert i I) a b) (hbc : St p (insert i I) b c)
    (ht : t ∈ M E b c) (hs : s ∈ M E a b) :
    g a c (t*s) = g b c t ∘ₒ g a b s := by
  obtain ⟨x,hx,hx'⟩ := hab.split hv.upper
  obtain ⟨y,hy,hy'⟩ := hbc.split hv.upper
  refine St.ind hi hv.div hy hy' ht
    (P := fun t => g a c (t*s) = g b c t ∘ₒ g a b s) ?_ ?_
  · intro z w hz hw
    refine St.ind hi hv.div hx hx' hs
      (P := fun s => g a c ((z*w)*s) = g b c (z*w) ∘ₒ g a b s) ?_ ?_
    · intro u r hu hr
      exact mul_products hv hi hf hg hx hx' hy hy' hz hw hu hr
    · intro s s' hs hs' eq eq'
      have hm := M_mul hz hw
      rw [mul_add, (hg.lin ..).add hs hs', Hom.comp_add,
        (hg.lin ..).add (M_mul hm hs) (M_mul hm hs'), eq, eq']
  · intro t t' ht ht' eq eq'
    rw [add_mul, (hg.lin ..).add ht ht', Hom.add_comp,
      (hg.lin ..).add (M_mul ht hs) (M_mul ht' hs), eq, eq']

/-- Maintaining commutation with remaining axes. -/
theorem ext_swap {j} (hj : j ∉ insert i I)
    (hab : St p (insert i I) a b) (hbd : St p {j} b d) (e : d-b = c-a)
    (ht : t ∈ M E b d) (hs : s ∈ M E a b) :
    v.op j b d t ∘ₒ g a b s = g c d s ∘ₒ v.op j a c t := by
  simp only [Finset.mem_insert, not_or] at hj
  obtain ⟨x,hax,hxb⟩ := hab.split hv.upper
  refine St.ind hi hv.div hax hxb hs
    (P := fun s => v.op j b d t ∘ₒ g a b s = g c d s ∘ₒ v.op j a c t) ?_ ?_
  · intro u r hu hr
    -- complete rectangle a→x→b over c→y→d
    let y := (d-b)+x
    have g' : d-b = y-x := (add_sub_cancel_right ..).symm
    have hac := hbd.shift hv.upper hab.fst e
    have hxy := hbd.shift hv.upper hax.snd g'
    have e₁ := square (e.symm.trans g')
    have e₂ := square g'.symm
    have hcy := hax.shift hv.upper hac.snd e₁
    have hyd := hxb.shift hv.upper hxy.snd e₂
    have comm := hv.comm hj.1 hac.fst hac.snd hax.snd hxy.snd hac.axis hax.axis hcy.axis
      hxy.axis (hac.mem (M_shift e ht)) (hax.mem hr)
    rw [hg.eq hax hxb hu hr, hg.eq hcy hyd (M_shift e₂ hu) (M_shift e₁ hr),
      ← Hom.assoc, hf.swap hj.2 hxb hbd g' ht hu, Hom.assoc, comm, Hom.assoc]
  · intro s s' hs hs' eq eq'
    have e' := square e.symm
    rw [(hg.lin ..).add hs hs', (hg.lin ..).add (M_shift e' hs) (M_shift e' hs'),
      Hom.comp_add, Hom.add_comp, eq, eq']

theorem ext_part : v.Part E K p (insert i I) g where
  lin := hg.lin
  one ha := by
    have h := hg.eq (.refl ha) (.refl ha) M_one M_one
    rw [hf.one ha, hv.one i ha, one_mul] at h
    exact h
  axis {j} hj _ _ hab _ hs := by
    rcases Finset.mem_insert.mp hj with rfl | hj
    · have h := hg.eq hab (.refl hab.snd) M_one hs
      rw [one_mul, hf.one hab.snd] at h
      exact h
    · have h := hg.eq (.refl hab.fst) (hab.mono (by simpa)) hs M_one
      rw [mul_one, hf.axis hj hab hs, hv.one i hab.fst] at h
      exact h
  mul hx hy _ _ ht hs := ext_mul hv hi hf hg hx hy ht hs
  swap hj _ _ _ hx hy _ e _ _ ht hs := ext_swap hv hi hf hg hj hx hy e ht hs

omit hi hf hg

theorem exists_part (I : Finset J) : ∃ f, v.Part E K p I f := by
  induction I using Finset.induction_on with
  | empty => exact part_empty
  | @insert _ _ hi ih =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨g,hg⟩ := exists_extends hv hi hf
    exact ⟨g, ext_part hv hi hf hg⟩

public theorem Valid.assembly [MarkRR] : ∃ f, v.Assembly E K p f := by
  obtain ⟨f,hf⟩ := exists_part hv Finset.univ
  refine ⟨f, hf.lin, hf.one, ?_, ?_⟩
  · intro a b c ha hb hc t s ht hs
    by_cases et : t = 0
    · rw [et, zero_mul, (hf.lin ..).zero, (hf.lin ..).zero]
      rfl
    by_cases es : s = 0
    · rw [es, mul_zero, (hf.lin ..).zero, (hf.lin ..).zero, Hom.comp_zero]
    exact hf.mul ⟨ha,hb,M_le hs es,by simp⟩ ⟨hb,hc,M_le ht et,by simp⟩ ht hs
  · intro i a b ha hb hab s hs
    by_cases h : s = 0
    · rw [h, (hf.lin ..).zero, hv.zero ha hb hab]
    exact hf.axis (Finset.mem_univ i) ⟨ha,hb,M_le hs h,fun j hj => hab j (by simpa using hj)⟩ hs

end OAI.NumberTheory.BSD.C07.Chorus
