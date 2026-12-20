module

public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Scaling.Cech

/-!
# Low degrees of finite Čech complexes

We compute differentials for the seed cube convention (negative of the
usual alternating sum), for additive diagrams.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.ChartGAGA

open CategoryTheory Opposite Cx Scaling

structure AddCube (ι : Type) where
  M : Finset ι → Type
  [add (s) : AddCommGroup (M s)]
  res {s t : Finset ι} (h : s ⊆ t) : M s →+ M t
  id {s : Finset ι} (x) : res (le_refl s) x = x
  comp {s t u : Finset ι} (h : s ⊆ t) (g : t ⊆ u) (x) : res g (res h x) = res (h.trans g) x

attribute [instance] AddCube.add

namespace AddCube

variable {ι : Type} (A : AddCube ι)

structure Hom (B : AddCube ι) where
  app (s) : A.M s →+ B.M s
  nat {s t : Finset ι} (h : s ⊆ t) (x) : B.res h (app s x) = app t (A.res h x)

@[implicit_reducible]
def diag : (Cube ι)ᵒᵖ ⥤ Cx where
  obj s := single 0 (A.M s.unop.unop)
  map f := single.map 0 (A.res (Cube.subset f.unop))
  map_id _ := single.desc_ext (fun x => single.ext (A.id x))
  map_comp _ _ := single.desc_ext (fun x => single.ext (A.comp _ _ x).symm)

variable {A} {B : AddCube ι}

def Hom.diag (f : A.Hom B) : NatX A.diag B.diag where
  app _ := single.map 0 (f.app _)
  naturality _ := single.desc_ext (fun x => single.ext (f.nat _ x))

def punct (D : (Cube ι)ᵒᵖ ⥤ Cx.{0}) : Box ι where
  obj s := D.obj (Box.node s.val)
  map {s t} h := D.map (Box.arrow (s := s.val) (t := t.val) h)
  id _ := D.map_id _
  comp _ _ := (D.map_comp _ _).symm

/-- Two-term diagram on nonempty faces. -/
def Hom.box (f : A.Hom B) := punct f.diag.fiberPs

variable [LinearOrder ι] [Fintype ι]

abbrev cx (A : AddCube ι) := (Box.cell ι).coh A.diag
abbrev Hom.map (f : A.Hom B) := (Box.cell ι).cohNat f.diag

private lemma acyclic_lift (X : Box ι) (D : (Cube ι)ᵒᵖ ⥤ Cx.{0})
    (f : ∀ s, X.obj s ⟶ₖ D.obj (Box.node s.val))
    (nat : ∀ {s t : Face ι} (e : s ≤ t),
      Cx.Hom.comp (D.map (Box.arrow (s := s.val) (t := t.val) e)) (f s) =
        (f t).comp (X.map e))
    (q : ∀ s, (f s).Qiso)
    (h : X.ce.Acyclic) : ((Box.cell ι).coh D).Acyclic := by
  refine ((Box.cell ι).qiso_cohNat (f := Box.lift f nat) ?_).acyclic_iff.mp h
  intro a
  suffices v : ∀ (s : (Cube ι)ᵒᵖ), s.unop.unop.Nonempty →
      ((Box.lift f nat).app s).Qiso from v _ a.property
  rintro ⟨⟨s⟩⟩ hs
  apply (Box.ins_qiso hs).cancel_right
  have e : ((Box.lift f nat).app (op (op s))).comp (X.ins hs) = f ⟨_,hs⟩ :=
    X.ofPad_ins _ hs
  rw [e]
  exact q _

lemma punct_acyclic (D : (Cube ι)ᵒᵖ ⥤ Cx.{0}) (h : (punct D).ce.Acyclic) :
    ((Box.cell ι).coh D).Acyclic :=
  acyclic_lift (punct D) D (fun _ => .id _) (fun _ => rfl) (fun _ => Cx.Hom.qiso_id) h

lemma Hom.qiso_of_acyclic (f : A.Hom B) (h : f.box.ce.Acyclic) : f.map.Qiso :=
  fiber.acyclic_iff.mp ((iso_qiso ((Box.cell ι).cohFiberIso f.diag)).acyclic_iff.mp
    (punct_acyclic _ h))

/-! Coordinates as in OAI.NumberTheory.Transcendence.Geo.QC.Cech. -/

variable (A) {m n : ℤ} {s t : Finset ι}

def coord (s : Finset ι) : A.cx.E n →+ A.M s :=
  if hs : s.Nonempty then single.val.comp ((Box.cell ι).ev A.diag n ⟨op s,hs⟩ 0)
  else 0

lemma coord_apply (x : A.cx.E n) (hs : s.Nonempty) :
    A.coord s x = single.val (x.val ⟨op s,hs⟩ 0) := by rw [coord,dite_eq_left hs]; rfl

lemma coord_ext {x y : A.cx.E n}
    (h : ∀ s : Finset ι, s.Nonempty → (s.card : ℤ) - 1 = n →
      A.coord s x = A.coord s y) : x = y := by
  apply Cell.Cochain.ext
  rintro ⟨⟨s⟩,hs⟩ q
  by_cases he : q = 0
  · subst q
    by_cases hn : (s.card : ℤ) - 1 = n
    · apply single.ext
      rw [← coord_apply, ← coord_apply]
      exact h s hs hn
    rw [x.supp, y.supp] <;> simpa [Box.cell] using hn
  · exact (single.subsingleton he).elim ..

lemma coords (n : ℤ)
    (z : ∀ s : Finset ι, (s.card : ℤ) - 1 = n → A.M s) :
    ∃ x : A.cx.E n, ∀ s : Finset ι, s.Nonempty → ∀ h, A.coord s x = z s h := by
  refine ⟨⟨fun t q => if h : (t.1.unop.card : ℤ)-1 = n ∧ q = 0 then ?_ else 0, ?_⟩, ?_⟩
  · obtain ⟨h,rfl⟩ := h
    exact single.mk 0 (z _ h)
  · intro t q hne
    rw [dite_eq_right]
    rintro ⟨h,rfl⟩
    exact hne (by simpa [Box.cell] using h)
  intro s hs h
  rw [coord_apply _ _ hs]
  dsimp only
  rw [dite_eq_left ⟨h,rfl⟩]
  rfl

lemma Hom.coord_map {A} (f : Hom A B) (s : Finset ι) (x : A.cx.E n) :
    B.coord s (f.map.f n x) = f.app s (A.coord s x) := by
  by_cases hs : s.Nonempty
  · rw [coord_apply _ _ hs, coord_apply _ _ hs]; rfl
  simp [coord,hs]

def term (t : Finset ι) (x : A.cx.E m) (s : Finset ι) : A.M t :=
  if h : s ⊆ t then A.res h (A.coord s x) else 0

lemma coord_d_sum (h : m+1 = n) (x : A.cx.E m) (ht : t.Nonempty) :
    A.coord t (A.cx.d h x) =
      - ∑ s : Cube ι, Cube.δ (op t) s • A.term t x s.unop := by
  rw [Cube.sum_punct]
  have emp : A.term t x Cube.empty.unop = 0 := by simp [term,Cube.empty,coord]
  rw [emp,smul_zero,add_zero,coord_apply _ _ ht,Cell.val_d]
  -- remove internal differential

  rw [show (A.diag.obj _).d (sub_add_cancel (0:ℤ) 1) = 0 from rfl,
    AddMonoidHom.zero_apply,smul_zero,add_zero]
  erw [map_sum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  change single.val (((ZArrow.act A.diag) (-Cube.d (op t) a.val)).f 0 (x.val a 0)) = _
  unfold Cube.d term
  by_cases e : a.val.unop ⊆ t
  · rw [dite_eq_left e,dite_eq_left e]
    rw [map_neg,map_zsmul,ZArrow.act_of,coord_apply _ _ a.property]
    rfl
  · rw [dite_eq_right e,dite_eq_right e,neg_zero,map_zero,smul_zero,neg_zero]
    rfl

lemma coord_d (h : m+1 = n) (x : A.cx.E m) (ht : t.Nonempty) :
    A.coord t (A.cx.d h x) =
      - ∑ i ∈ t, Cube.sign (op t) i • A.term t x (t.erase i) := by
  -- as in Cube.sum_δ_mul
  rw [coord_d_sum _ h x ht]
  unfold Cube.δ
  simp_rw [Finset.sum_smul,ite_smul,zero_smul]
  rw [Finset.sum_comm]
  simp
  rfl

variable {i j k : ι}

lemma boundary (x : A.cx.E 0) (h : i < j) :
    A.coord {i,j} (A.cx.d (show (0:ℤ)+1 = 1 from rfl) x) =
      A.res (by simp) (A.coord {i} x) - A.res (by simp) (A.coord {j} x) := by
  rw [coord_d _ _ x (by simp)]
  simp [h, h.ne, h.not_gt, Cube.sign, Finset.filter_insert, Finset.filter_singleton,
    Finset.erase_insert_of_ne]
  simp [term,sub_eq_add_neg]

lemma boundary1 (x : A.cx.E 1) (h : i < j) (g : j < k) :
    A.coord {i,j,k} (A.cx.d (show (1:ℤ)+1 = 2 from rfl) x) =
      A.res (by simp) (A.coord {i,k} x) -
        (A.res (by simp) (A.coord {i,j} x) + A.res (by simp) (A.coord {j,k} x)) := by
  have e := h.trans g
  rw [coord_d _ _ x (by simp)]
  simp [h, g, e, h.ne, g.ne, e.ne, h.not_gt, g.not_gt, e.not_gt, Cube.sign,
    Finset.filter_insert, Finset.filter_singleton, Finset.erase_insert_of_ne]
  simp [term]
  abel

omit [Fintype ι] in
private lemma split_min {r : ℕ} (h : s.card = r + 1) :
    ∃ (i : ι) (t : Finset ι), t.card = r ∧ (∀ j ∈ t, i < j) ∧ s = insert i t := by
  have hs : s.Nonempty := Finset.card_pos.mp (by omega)
  have a := s.min'_mem hs
  exact ⟨_, _, by rw [Finset.card_erase_of_mem a, h, Nat.add_sub_cancel],
    fun j hj => lt_of_le_of_ne (s.min'_le _ (Finset.mem_erase.mp hj).2)
      (Ne.symm (Finset.mem_erase.mp hj).1), (Finset.insert_erase a).symm⟩

omit [Fintype ι] in
private lemma pair (h : s.card = 2) : ∃ i j, i < j ∧ s = {i,j} := by
  obtain ⟨i,t,e,g,rfl⟩ := split_min h
  obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp e
  exact ⟨i,j,g _ (by simp),rfl⟩

omit [Fintype ι] in
private lemma triple (h : s.card = 3) : ∃ i j k, i < j ∧ j < k ∧ s = {i,j,k} := by
  obtain ⟨i,t,e,g,rfl⟩ := split_min h
  obtain ⟨j,k,a,rfl⟩ := pair e
  exact ⟨i,j,k,g _ (by simp),a,rfl⟩

lemma cycle_zero (x : A.cx.E 0) :
    A.cx.Cycle x ↔ ∀ i j : ι, i < j →
      A.res (t := {i,j}) (by simp) (A.coord {i} x) =
        A.res (by simp) (A.coord {j} x) := by
  change A.cx.d (show (0:ℤ)+1 = 1 from rfl) x = 0 ↔ _
  constructor
  · intro h i j e
    rw [← sub_eq_zero, ← boundary _ _ e,h,map_zero]
  · intro h
    apply coord_ext
    intro s _ e
    obtain ⟨i,j,a,rfl⟩ := pair (s := s) (by omega)
    rw [boundary _ _ a,map_zero,sub_eq_zero]
    exact h _ _ a

lemma cycle_one (x : A.cx.E 1) :
    A.cx.Cycle x ↔ ∀ i j k : ι, i < j → j < k →
      A.res (t := {i,j,k}) (by simp) (A.coord {i,k} x) =
        A.res (by simp) (A.coord {i,j} x) + A.res (by simp) (A.coord {j,k} x) := by
  change A.cx.d (show (1:ℤ)+1 = 2 from rfl) x = 0 ↔ _
  constructor
  · intro h i j k e g
    rw [← sub_eq_zero, ← boundary1 _ _ e g,h,map_zero]
  · intro h
    apply coord_ext
    intro s _ e
    obtain ⟨i,j,k,a,b,rfl⟩ := triple (s := s) (by omega)
    rw [boundary1 _ _ a b,map_zero,sub_eq_zero]
    exact h _ _ _ a b

lemma exists_zero (f : ∀ i : ι, A.M {i}) :
    ∃ x : A.cx.E 0, ∀ i, A.coord {i} x = f i := by
  have mk (s : Finset ι) (h : (s.card : ℤ)-1 = 0) :
      ∃ y : A.M s, ∀ i, ∀ e : s = {i}, A.res e.le y = f i := by
    obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
    refine ⟨f j, fun i e => ?_⟩
    obtain rfl : j = i := by simpa using e
    exact A.id _
  choose z g using mk
  obtain ⟨x,h⟩ := A.coords 0 z
  refine ⟨x,fun i => ?_⟩
  rw [h _ (by simp) (by simp), ← g {i} (by simp) i rfl,A.id]

omit [Fintype ι] in
private lemma uniq {k l : ι} (h : i < j) (g : k < l) (e : ({i,j}:Finset ι) = {k,l}) :
    i = k ∧ j = l := by
  have a : i = k ∨ i = l := by
    simpa using (show i ∈ ({k,l}:Finset ι) by rw [← e]; simp)
  have b : j = k ∨ j = l := by
    simpa using (show j ∈ ({k,l}:Finset ι) by rw [← e]; simp)
  rcases a with rfl|rfl <;> rcases b with rfl|rfl
  · exact (lt_irrefl _ h).elim
  · exact ⟨rfl,rfl⟩
  · exact (lt_asymm h g).elim
  · exact (lt_irrefl _ h).elim

lemma exists_one (f : ∀ i j : ι, i < j → A.M {i,j}) :
    ∃ x : A.cx.E 1, ∀ i j h, A.coord {i,j} x = f i j h := by
  have mk (s : Finset ι) (h : (s.card : ℤ)-1 = 1) :
      ∃ y : A.M s, ∀ i j a, ∀ e : s = {i,j}, A.res e.le y = f i j a := by
    obtain ⟨k,l,b,rfl⟩ := pair (show s.card = 2 by omega)
    refine ⟨f k l b, fun i j a e => ?_⟩
    obtain ⟨rfl,rfl⟩ := uniq b a e
    exact A.id _
  choose z g using mk
  obtain ⟨x,h⟩ := A.coords 1 z
  refine ⟨x,fun i j a => ?_⟩
  have n : (({i,j}:Finset ι).card : ℤ)-1 = 1 := by simp [a.ne]
  rw [h _ (by simp) n, ← g _ n i j a rfl,A.id]

lemma no_neg : Subsingleton (A.cx.E (-1)) :=
  ⟨fun _ _ => A.coord_ext (by intro s hs h; have := Finset.card_pos.mpr hs; omega)⟩

end AddCube

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.ChartGAGA
