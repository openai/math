module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Local

/-!
# Cubes with face bounds; implicit filling lemma

`Faces P s x` says that a cube `x` on axes `s` satisfies the bound `P t` for
each mixed difference in directions `t ⊆ s`, taken on *any* parallel face.

“Bound” `P t` is any additive subgroup of the ultrapower, e.g. a weighted
bound in a norm that may get weaker as the face dimension goes up. It may
impose additional linear side conditions such as support or smoothness.
We assume `FaceLevels k s P`, including locality (automatic for formulas
in the language of level-`k` standardness with any parameters; see
`show_local`), and work with dimensions standard at level `k`.

`Faces.of_fill` is useful when `x` solves an implicit equation and can
be estimated in terms of the residual at a “filled” cube (its last vertex
adjusted so the top mixed difference vanishes). The residual there has
the bound of a whole mixed difference since it is zero everywhere else.
Only stability at a single vertex is needed to convert this into the
required bound. The lemma handles all the induction on faces.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped LocalTactic

open Finset

/-! ## Filling the last vertex -/

/-- Holds on all vertices except possibly the last. -/
def ExceptTop (s : Finset ℕ) (p : Cu Prop) : Prop :=
  ∀ ⦃_ : CIdx⦄, bits ⊂ s → p

section ExceptTop

variable {s t : Finset ℕ} {α : Sort*} {p q : Cu Prop}

theorem OnCube.exceptTop (h : OnCube s p) : ExceptTop s p :=
  fun _ hs => h hs.1

theorem exceptTop_iff : ExceptTop s p ↔ ∀ t, t ⊂ s → vertex t p :=
  ⟨fun h t => @h ⟨t⟩, fun h _ => h bits⟩

theorem ExceptTop.mono (h : ExceptTop s p) (hpq : ExceptTop s (p → q)) :
    ExceptTop s q :=
  fun _ hs => hpq hs (h hs)

theorem ExceptTop.subset (h : ExceptTop s p) (ht : t ⊂ s) : OnCube t p :=
  fun _ hu => h (Finset.ssubset_of_subset_of_ssubset hu ht)

theorem ExceptTop.vertex_eq {x y : Cu α} (h : ExceptTop s (x = y)) (ht : t ⊂ s) :
    vertex t x = vertex t y :=
  @h ⟨t⟩ ht

theorem ExceptTop.at_vertex (h : ExceptTop s p) (ht : t ⊂ s) :
    @p ⟨t⟩ :=
  @h ⟨t⟩ ht

variable {E : Type*} [AddCommGroup E]

theorem ExceptTop.cdif_eq {x : Cu E} (h : ExceptTop s (x = 0)) :
    cdif s x = vertex s x := by
  unfold cdif
  rw [sum_eq_single s]
  · simp
  · intro t ht hne
    have he : vertex t x = 0 :=
      h.vertex_eq (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp ht, hne⟩)
    rw [he, smul_zero]
  · simp

theorem ExceptTop.cdif_sub {x y : Cu E} (h : ExceptTop s (x = y)) :
    cdif s x - cdif s y = vertex s x - vertex s y := by
  rw [← SmoothBranching.Ultra.cdif_sub]
  exact ExceptTop.cdif_eq (fun _ ht => sub_eq_zero.mpr (h ht))

theorem ExceptTop.cdif_residual {X : Type*} {f : Cu (X → E)} {x z : Cu X}
    (h : ExceptTop s (x = z)) (hf : OnCube s (f x = 0)) :
    cdif s (f z) = vertex s f (vertex s z) :=
  ExceptTop.cdif_eq (fun _ ht => (congrArg f (h ht)).symm.trans (hf ht.1))

/-- Adjust the last vertex so that the top mixed difference vanishes. -/
def cfill (s : Finset ℕ) (x : Cu E) [CIdx] : E :=
  if bits = s then x - cdif s x else x

theorem exceptTop_cfill (s : Finset ℕ) (x : Cu E) :
    ExceptTop s (x = cfill s x) :=
  fun _ hs => (ite_eq_right (Finset.ssubset_iff_subset_ne.mp hs).2).symm

theorem vertex_cfill (s : Finset ℕ) (x : Cu E) :
    vertex s (cfill s x) = vertex s x - cdif s x :=
  ite_eq_left rfl

@[simp] theorem cdif_cfill (s : Finset ℕ) (x : Cu E) :
    cdif s (cfill s x) = 0 := by
  have h := (exceptTop_cfill s x).cdif_sub
  rw [vertex_cfill, sub_sub_cancel] at h
  exact sub_eq_self.mp h

end ExceptTop

/-! ## External additive subgroups -/

/-- Local induction over subsets of a set of level-standard cardinality. -/
theorem Local.finite_subset_induction {ι : Hy (Type*)} [∀ [UIdx], Nonempty ι]
    {k : ℕ} {P : Family (Finset ι) → Prop} {s : Family (Finset ι)}
    (hP : Local k P) (hs : Std k s.card) (h0 : P ∅)
    (hstep : ∀ (t : Family (Finset ι)) (i : Family ι),
      Ev (t ⊆ s) → Ev (i ∈ t) →
      (∀ u : Family (Finset ι), Ev (u ⊂ t) → P u) → P t) :
    ∀ t : Family (Finset ι), Ev (t ⊆ s) → P t := by
  let R (n : Hy ℕ) := ∀ t : Family (Finset ι), Ev (t ⊆ s) → Ev (t.card ≤ n) → P t
  have hR : Local k R := by show_local [hP]
  intro t ht
  refine hR.induction ?_ ?_ _ hs t ht (ht.mono card_le_card)
  · intro u _ hu
    exact (hP.congr (hu.mono fun h => card_eq_zero.mp (Nat.eq_zero_of_le_zero h))).mpr h0
  · intro n _ ih u hu hn
    by_cases he : Ev (u = ∅)
    · exact (hP.congr he).mpr h0
    obtain ⟨i, hi⟩ := ev_exists'.mp (show Ev (∃ i, i ∈ u) from
      (ev_not.mpr he).mono nonempty_iff_ne_empty.mpr)
    refine hstep u i hu hi (fun v hv => ih v ?_ ?_)
    · filter_upwards [hv, hu] with _ hv hu using hv.1.trans hu
    · filter_upwards [hv, hn] with _ hv hn
      exact Nat.le_of_lt_succ (lt_of_lt_of_le (card_lt_card hv) hn)

theorem Local.finite_insert_induction {ι : Hy (Type*)} [∀ [UIdx], Nonempty ι]
    [∀ [UIdx], DecidableEq ι]
    {k : ℕ} {P : Family (Finset ι) → Prop} {s : Family (Finset ι)}
    (hP : Local k P) (hs : Std k s.card) (h0 : P ∅)
    (hstep : ∀ (i : Family ι) (t : Family (Finset ι)),
      Ev (i ∈ s) → Ev (t ⊆ s) → Ev (i ∉ t) → P t → P (insert i t)) :
    ∀ t : Family (Finset ι), Ev (t ⊆ s) → P t := by
  refine hP.finite_subset_induction hs h0 ?_
  intro t i ht hi ih
  have he := ih (t.erase i) (hi.mono erase_ssubset)
  have hte : Ev (t.erase i ⊆ s) := by
    filter_upwards [ht] with _ ht using (erase_subset ..).trans ht
  exact (hP.congr (hi.mono insert_erase)).mp (hstep i _ ((ht.and hi).mono fun h => h.1 h.2)
    hte (.of_forall (notMem_erase _ _)) he)

/-- A local external additive subgroup. -/
structure AddDisk (k : ℕ) {E : Hy (Type*)} [∀ [UIdx], AddCommGroup E]
    (P : Family E → Prop) : Prop where
  loc : Local k P
  zero : P 0
  sub {x y : Family E} : P x → P y → P (x - y)

variable {k l : ℕ} {E F : Hy (Type*)}
  [∀ [UIdx], AddCommGroup E] [∀ [UIdx], AddCommGroup F]

namespace AddDisk

variable {P Q : Family E → Prop} {x y : Family E}

theorem mono (h : AddDisk k P) (hle : l ≤ k) : AddDisk l P where
  loc := h.loc.mono hle
  zero := h.zero
  sub := h.sub

theorem congr (h : AddDisk k P) (hx : P x) (he : Ev (x = y)) : P y :=
  (h.loc.congr he).mp hx

theorem of_zero (h : AddDisk k P) (he : Ev (x = 0)) : P x :=
  h.congr h.zero (he.mono Eq.symm)

theorem neg (h : AddDisk k P) (hx : P x) : P (-x) :=
  h.congr (h.sub h.zero hx) (.of_forall (zero_sub x))

theorem add (h : AddDisk k P) (hx : P x) (hy : P y) : P (x + y) :=
  h.congr (h.sub hx (h.neg hy)) (.of_forall (sub_neg_eq_add x y))

theorem and (h : AddDisk k P) (h' : AddDisk k Q) :
    AddDisk k (fun x => P x ∧ Q x) where
  loc := by show_local [h.loc, h'.loc]
  zero := ⟨h.zero, h'.zero⟩
  sub hx hy := ⟨h.sub hx.1 hy.1, h'.sub hx.2 hy.2⟩

theorem comap (h : AddDisk k P) (f : Family (F →+ E)) :
    AddDisk k (fun x => P (f x)) where
  loc := by show_local [h.loc]
  zero := h.of_zero (.of_forall (map_zero f))
  sub hx hy := h.congr (h.sub hx hy) (.of_forall (map_sub f _ _).symm)

variable {ι : Hy (Type*)} [∀ [UIdx], Nonempty ι]

/-- Closed under sums with a level-`k` standard number of terms. As usual
for dependent types, require every fiber inhabited so family quantifiers
are meaningful. -/
theorem sum {f : Family (ι → E)} {s : Family (Finset ι)}
    (h : AddDisk k P) (hs : Std k s.card)
    (hf : ∀ i : Family ι, Ev (i ∈ s) → P (f i)) :
    P (∑ i ∈ s, f i) := by
  classical
  have hl : Local k (fun t : Family (Finset ι) => P (∑ i ∈ t, f i)) := by
    show_local [h.loc]
  refine hl.finite_insert_induction hs ?_ ?_ s (.of_forall fun h => h)
  · simpa using h.zero
  · intro i t hi _ hnot ih
    exact h.congr (h.add (hf i hi) ih) (hnot.mono fun h => (sum_insert h).symm)

theorem nsmul {n : Hy ℕ} (h : AddDisk k P) (hn : Std k n) (hx : P x) :
    P (n • x) :=
  h.congr (h.sum (s := range n) (f := fun _ => x)
    (hn.map fun n => (range n).card) (fun _ _ => hx)) (.of_forall (by simp))

theorem zsmul {n : Hy ℤ} (h : AddDisk k P) (hn : Std k n) (hx : P x) :
    P (n • x) := by
  refine h.congr (h.sub (h.nsmul (hn.map Int.toNat) hx)
    (h.nsmul (hn.map fun i => (-i).toNat) hx)) ?_
  apply Ev.of_forall
  intro _
  rw [← natCast_zsmul, ← natCast_zsmul, sub_eq_add_neg, ← sub_zsmul]
  congr 1
  omega

theorem cdif {s : Hy (Finset ℕ)} {x : Family (Cu E)}
    (h : AddDisk k P) (hs : Std k s.card)
    (hx : ∀ t : Hy (Finset ℕ), Ev (t ⊆ s) → P (vertex t x)) :
    P (cdif s x) := by
  unfold SmoothBranching.Ultra.cdif
  refine h.sum ((hs.map (2 ^ ·)).congr (.of_forall (card_powerset s).symm)) ?_
  intro t ht
  exact h.zsmul ((hs.of_le (.of_forall <| card_le_card (sdiff_subset (t := t)))).map
    ((-1 : ℤ) ^ ·)) (hx t (ht.mono mem_powerset.mp))

end AddDisk

/-! ## Face bounds -/

/-- Bounds indexed by sets of axes. -/
abbrev LevelFamily (E : Hy (Type*)) :=
  Hy (Finset ℕ) → Family E → Prop

/-- Admissible family of bounds for faces of the cube on `s`: local and additive. -/
structure FaceLevels (k : ℕ) (s : Hy (Finset ℕ)) (P : LevelFamily E) : Prop where
  loc : Local₂ k P
  zero {t : Hy (Finset ℕ)} : Ev (t ⊆ s) → P t 0
  sub {t : Hy (Finset ℕ)} {x y : Family E} :
    Ev (t ⊆ s) → P t x → P t y → P t (x - y)

/-- All face bounds, including vertices (dimension zero). -/
def Faces (P : LevelFamily E) (s : Hy (Finset ℕ)) (x : Family (Cu E)) : Prop :=
  ∀ f : Hy Face, Ev (f.In s) → P f.axes (cdif f.axes (f.pull x))

variable {P Q : LevelFamily E} {r s t : Hy (Finset ℕ)}
  {x y : Family (Cu E)} {f : Hy Face}

section

variable {ι : Hy (Type*)} {a b c : Family (Finset ι)}

theorem Ev.subset_fin_rfl : Ev (a ⊆ a) :=
  .of_forall fun h => h

theorem Ev.subset_fin (ha : Ev (a ⊆ b)) (hb : Ev (b ⊆ c)) : Ev (a ⊆ c) :=
  (ha.and hb).mono fun h => h.1.trans h.2

theorem Std.subset_card (hb : Std k b.card) (ha : Ev (a ⊆ b)) :
    Std k a.card :=
  hb.of_le (ha.mono card_le_card)

theorem Std.powerset_card (ha : Std k a.card) : Std k a.powerset.card :=
  (ha.map (2 ^ ·)).congr (.of_forall (card_powerset a).symm)

theorem Ev.axes (hf : Ev (f.In s)) : Ev (f.axes ⊆ s) :=
  hf.mono (·.axes)

theorem Ev.anchor (hf : Ev (f.In s)) : Ev (f.anchor ⊆ s) :=
  hf.mono (·.anchor)

theorem Ev.disjoint_face (hf : Ev (f.In s)) : Ev (Disjoint f.axes f.anchor) :=
  hf.mono (·.disjoint)

theorem Ev.faceComp (hf : Ev (f.In s)) {g : Hy Face} (hg : Ev (g.In t)) :
    Ev ((f.comp g).In s) :=
  (hf.and hg).mono fun h => h.1.comp h.2

theorem Ev.faceFull (ht : Ev (t ⊆ s)) : Ev ((Face.full t).In s) :=
  ht.mono Face.full_in

end

namespace FaceLevels

theorem disk (h : FaceLevels k s P) (ht : Ev (t ⊆ s)) : AddDisk k (P t) where
  loc := by show_local [h.loc]
  zero := h.zero ht
  sub := h.sub ht

theorem mono (h : FaceLevels k s P) (hle : l ≤ k) : FaceLevels l s P where
  loc := h.loc.mono hle
  zero := h.zero
  sub := h.sub

theorem subset (h : FaceLevels k s P) (ht : Ev (t ⊆ s)) :
    FaceLevels k t P where
  loc := h.loc
  zero hr := h.zero (hr.subset_fin ht)
  sub hr := h.sub (hr.subset_fin ht)

theorem congr (h : FaceLevels k s P) {x y : Family E} (hx : P r x)
    (he : Ev (r = t)) (hxy : Ev (x = y)) : P t y :=
  (h.loc.congr (x := (r, x)) (y := (t, y))
    ((he.and hxy).mono fun h => Prod.ext h.1 h.2)).mp hx

theorem eq (h : FaceLevels k s P) {x y : Family E} (hx : P t x) (he : Ev (x = y)) :
    P t y :=
  h.congr hx (.of_forall rfl) he

theorem of_zero (h : FaceLevels k s P) {x : Family E} (ht : Ev (t ⊆ s)) (he : Ev (x = 0)) :
    P t x :=
  (h.disk ht).of_zero he

theorem and (h : FaceLevels k s P) (h' : FaceLevels k s Q) :
    FaceLevels k s (fun t x => P t x ∧ Q t x) where
  loc := by show_local [h.loc, h'.loc]
  zero ht := ⟨h.zero ht, h'.zero ht⟩
  sub ht hx hy := ⟨h.sub ht hx.1 hy.1, h'.sub ht hx.2 hy.2⟩

theorem comap (h : FaceLevels k s P) (f : Family (F →+ E)) :
    FaceLevels k s (fun t x => P t (f x)) where
  loc := by show_local [h.loc]
  zero ht := ((h.disk ht).comap f).zero
  sub ht := ((h.disk ht).comap f).sub

end FaceLevels

namespace Faces

theorem subset (hx : Faces P s x) (ht : Ev (t ⊆ s)) :
    Faces P t x :=
  fun f hf => hx f ((hf.and ht).mono fun h =>
    ⟨h.1.axes.trans h.2, h.1.anchor.trans h.2, h.1.disjoint⟩)

theorem mono (hx : Faces P s x)
    (h : ∀ t : Hy (Finset ℕ), Ev (t ⊆ s) → ∀ z : Family E, P t z → Q t z) :
    Faces Q s x :=
  fun f hf => h f.axes hf.axes _ (hx f hf)

theorem and (hx : Faces P s x) (hx' : Faces Q s x) :
    Faces (fun t z => P t z ∧ Q t z) s x :=
  fun f hf => ⟨hx f hf, hx' f hf⟩

theorem congr (hx : Faces P s x) (h : FaceLevels k s P)
    (he : Ev (OnCube s (x = y))) :
    Faces P s y := by
  intro f hf
  apply h.eq (hx f hf)
  filter_upwards [he, hf] with _ he hf using cdif_congr (fun _ _ => hf.pull he)

/-- Pull back through a face, possibly adding dummy axes or again
restricting axes. Only require level inclusion on the retained axes. -/
theorem pull (hx : Faces P s x) (h : FaceLevels k t Q) (hf : Ev (f.In s))
    (hm : ∀ u : Hy (Finset ℕ), Ev (u ⊆ f.axes) → Ev (u ⊆ t) →
      ∀ z : Family E, P u z → Q u z) :
    Faces Q t (f.pull x) := by
  intro g hg
  by_cases hs : Ev (g.axes ⊆ f.axes)
  · have he : Ev ((f.comp g).axes = g.axes) := hs.mono fun h => inter_eq_left.mpr h
    have hm' := hm (f.comp g).axes (.of_forall (by
      intro _ i hi
      exact inter_subset_right hi)) ((he.and hg.axes).mono fun h => h.1.symm ▸ h.2)
    apply h.congr (hm' _ (hx (f.comp g) (hf.faceComp hg))) he
    filter_upwards [he] with _ he
    rw [he]
    exact cdif_congr (fun _ _ => f.pull_comp g x)
  · apply h.of_zero hg.axes
    filter_upwards [ev_not.mpr hs] with _ hs
    have eq : cdif g.axes ((f.comp g).pull x) = 0 :=
      Face.cdif_pull_zero (fun h => hs (h.trans inter_subset_right)) x
    exact (cdif_congr (fun _ _ => (f.pull_comp g x).symm)).trans eq

theorem restrict (hx : Faces P s x) (h : FaceLevels k s P)
    (hf : Ev (f.In s)) :
    Faces P f.axes (f.pull x) :=
  hx.pull (h.subset hf.axes) hf (fun _ _ _ _ => id)

theorem coeff (hx : Faces P s x) (h : FaceLevels k s P)
    (ht : Ev (t ⊆ s)) :
    P t (cdif t x) := by
  apply h.eq (hx (.full t) (ht.mono Face.full_in))
  exact .of_forall (cdif_congr (fun _ ht => Face.pull_full x ht))

theorem vertex_mem (hx : Faces P s x) (h : FaceLevels k s P)
    (ht : Ev (t ⊆ s)) :
    P ∅ (vertex t x) := by
  apply h.eq (hx ⟨∅, t⟩ (ht.mono fun ht => ⟨empty_subset _, ht, disjoint_empty_left _⟩))
  apply Ev.of_forall
  intro _
  rw [cdif_empty, Face.vertex_pull, Face.map_empty]

theorem zero (h : FaceLevels k s P) :
    Faces P s 0 :=
  fun _ hf => h.of_zero hf.axes (.of_forall (cdif_zero _))

theorem sub (hx : Faces P s x) (hy : Faces P s y) (h : FaceLevels k s P) :
    Faces P s (x - y) :=
  fun f hf => h.eq (h.sub hf.axes (hx f hf) (hy f hf))
    (.of_forall (cdif_sub _ _ _).symm)

end Faces

theorem FaceLevels.facesDisk (h : FaceLevels k s P) :
    AddDisk k (Faces P s) where
  loc := by
    unfold Faces
    show_local [h.loc]
  zero := Faces.zero h
  sub hx hy := hx.sub hy h

namespace Faces

theorem neg (hx : Faces P s x) (h : FaceLevels k s P) :
    Faces P s (-x) :=
  h.facesDisk.neg hx

theorem add (hx : Faces P s x) (hy : Faces P s y) (h : FaceLevels k s P) :
    Faces P s (x + y) :=
  h.facesDisk.add hx hy

theorem sum {ι : Hy (Type*)} [∀ [UIdx], Nonempty ι] {a : Family (Finset ι)}
    {x : Family (Cu (ι → E))} (h : FaceLevels k s P) (ha : Std k a.card)
    (hx : ∀ i : Family ι, Ev (i ∈ a) → Faces P s (x i)) :
    Faces P s (∑ i ∈ a, x i) := by
  intro f hf
  apply h.eq ((h.disk hf.axes).sum (f := fun i =>
    cdif f.axes (f.pull x i)) ha (fun i hi => hx i hi f hf))
  exact .of_forall (cdif_sum _ _ _).symm

theorem map (hx : Faces P s x) {Q : LevelFamily F} (h : FaceLevels k s Q)
    (f : Family (E →+ F))
    (hf : ∀ t : Hy (Finset ℕ), Ev (t ⊆ s) → ∀ z : Family E, P t z → Q t (f z)) :
    Faces Q s (f x) :=
  fun g hg => h.eq (hf _ hg.axes _ (hx g hg)) (.of_forall (map_cdif f _ _))

theorem comap_iff (h : FaceLevels k s P) (f : Family (F →+ E)) (x : Family (Cu F)) :
    Faces (fun t z => P t (f z)) s x ↔ Faces P s (f x) :=
  ⟨fun hx => hx.map h f (fun _ _ _ => id),
    fun hx g hg => h.eq (hx g hg) (.of_forall (map_cdif f _ _).symm)⟩

/-- A shift by any vertex forces some bits on; the result still obeys
all bounds. -/
theorem shift (hx : Faces P s x) (h : FaceLevels k s P) (ht : Ev (t ⊆ s)) :
    Faces P s (cshift t x) := by
  let f : Hy Face := ⟨s \ t, t⟩
  have hf : Ev (f.In s) := ht.mono fun h => ⟨sdiff_subset, h, disjoint_sdiff.symm⟩
  apply (hx.pull h hf (fun _ _ _ _ => id)).congr h
  apply Ev.of_forall
  intro _ _ hb
  have he : f.map bits = bits ∪ t := by
    change bits ∩ (s \ t) ∪ t = _
    rw [← inter_sdiff_assoc, inter_eq_left.mpr hb, sdiff_union_self_eq_union]
  exact congrArg (fun u => vertex u x) he

theorem shift_coeff (hx : Faces P s x) (h : FaceLevels k s P)
    (hr : Ev (r ⊆ s)) (ht : Ev (t ⊆ s)) :
    P t (cdif t (cshift r x)) :=
  (hx.shift h hr).coeff h ht

theorem of_shift_coeff (h : FaceLevels k s P)
    (hx : ∀ (r t : Hy (Finset ℕ)), Ev (r ⊆ s) → Ev (t ⊆ s) → Ev (Disjoint t r) →
      P t (cdif t (cshift r x))) :
    Faces P s x :=
  fun _ hf => h.eq (hx _ _ hf.anchor hf.axes hf.disjoint_face)
    (.of_forall (Face.cdif_pull Subset.rfl x).symm)

end Faces

/-! ## Promotion and coefficient characterization -/

/-- The strengthened family: satisfies the level for *all subsets*. -/
def LowerLevel {G : Hy (Type*)} (P : LevelFamily G) : LevelFamily G :=
  fun t z => ∀ r : Hy (Finset ℕ), Ev (r ⊆ t) → P r z

theorem FaceLevels.lower (h : FaceLevels k s P) : FaceLevels k s (LowerLevel P) where
  loc := by show_local [h.loc]
  zero ht := fun _ hr => h.zero (hr.subset_fin ht)
  sub ht hx hy := fun r hr => h.sub (hr.subset_fin ht) (hx r hr) (hy r hr)

namespace Faces

/-- A higher mixed difference can be “promoted” to satisfy the level
for any smaller set of axes, since it is a signed sum of parallel
differences in just those axes. -/
theorem promote (hx : Faces P s x) (h : FaceLevels k s P) (hs : Std k s.card)
    (ht : Ev (t ⊆ s)) (hr : Ev (r ⊆ t)) :
    P r (cdif t x) := by
  have hr' := hr.subset_fin ht
  have hd : Ev (t \ r ⊆ s) := ht.mono (by
    intro _ ht
    exact sdiff_subset.trans ht)
  have h1 : P r (cdif (t \ r) (cder r x)) :=
    (h.disk hr').cdif (hs.subset_card hd)
      (fun _ hu => hx.shift_coeff h (hu.subset_fin hd) hr')
  apply h.eq h1
  filter_upwards [hr] with _ hr
  rw [cdif_cder disjoint_sdiff.symm, sdiff_union_of_subset hr]

theorem lower (hx : Faces P s x) (h : FaceLevels k s P) (hs : Std k s.card) :
    Faces (LowerLevel P) s x :=
  fun _ hf _ hr => (hx.restrict h hf).promote (h.subset hf.axes)
    (hs.subset_card hf.axes) .subset_fin_rfl hr

theorem coeff_iff (h : FaceLevels k s P) (hs : Std k s.card) :
    Faces P s x ↔ ∀ t : Hy (Finset ℕ), Ev (t ⊆ s) → LowerLevel P t (cdif t x) := by
  refine ⟨fun hx _ ht _ hr => hx.promote h hs ht hr, fun hx => of_shift_coeff h ?_⟩
  intro r t hr ht hd
  have h1 : P t (∑ u ∈ r.powerset, cdif (t ∪ u) x) := by
    apply (h.disk ht).sum (hs.subset_card hr).powerset_card
    intro u hu
    have le : Ev (t ∪ u ⊆ s) := by
      filter_upwards [ht, hu, hr] with _ ht hu hr
      exact union_subset ht ((mem_powerset.mp hu).trans hr)
    apply hx _ le t
    exact .of_forall (by
      intro _
      exact subset_union_left)
  exact h.eq h1 (hd.mono fun hd => (cdif_cshift hd x).symm)

theorem of_coeff (h : FaceLevels k s P) (hs : Std k s.card)
    (hanti : ∀ r t : Hy (Finset ℕ), Ev (r ⊆ t) → Ev (t ⊆ s) →
      ∀ z : Family E, P t z → P r z)
    (hx : ∀ t : Hy (Finset ℕ), Ev (t ⊆ s) → P t (cdif t x)) :
    Faces P s x :=
  (coeff_iff h hs).mpr fun t ht r hr => hanti r t hr ht _ (hx t ht)

theorem csum_iff (h : FaceLevels k s P) (hs : Std k s.card)
    {a : Family (Finset ℕ → E)} :
    Faces P s (csum a) ↔ ∀ t : Hy (Finset ℕ), Ev (t ⊆ s) → LowerLevel P t (a t) := by
  rw [coeff_iff h hs]
  simp only [cdif_csum]

/-- Promotion to a stronger family gives a more flexible monotonicity rule. -/
theorem mono_lower (hx : Faces P s x) (h : FaceLevels k s P) (hs : Std k s.card)
    (hle : ∀ t : Hy (Finset ℕ), Ev (t ⊆ s) →
      ∀ z : Family E, LowerLevel P t z → Q t z) :
    Faces Q s x :=
  (hx.lower h hs).mono hle

theorem const (h : FaceLevels k s P) {z : Family E} (hz : P ∅ z) :
    Faces P s z := by
  intro f hf
  by_cases h0 : Ev (f.axes = ∅)
  · apply h.congr hz (h0.mono Eq.symm)
    filter_upwards [h0] with _ h0
    rw [h0, cdif_empty]
    rfl
  · apply h.of_zero hf.axes
    filter_upwards [ev_not.mpr h0] with _ hf
    exact cdif_const (nonempty_iff_ne_empty.mpr hf) z

end Faces

theorem FaceLevels.union (h : FaceLevels k s P) (hr : Ev (r ⊆ s)) :
    FaceLevels k s (fun t => P (t ∪ r)) where
  loc := by show_local [h.loc]
  zero ht := h.zero (by
    filter_upwards [ht, hr] with _ ht hr using union_subset ht hr)
  sub ht := h.sub (by
    filter_upwards [ht, hr] with _ ht hr using union_subset ht hr)

theorem Faces.cder_sdiff (hx : Faces P s x) (h : FaceLevels k s P) (hr : Ev (r ⊆ s)) :
    Faces (fun t => P (t ∪ r)) (s \ r) (cder r x) := by
  have hsub : Ev (s \ r ⊆ s) := .of_forall (by
    intro _
    exact sdiff_subset)
  apply of_shift_coeff ((h.union hr).subset hsub)
  intro u t hu ht _
  have htr : Ev (t ∪ r ⊆ s) := by
    filter_upwards [ht.subset_fin hsub, hr] with _ ht hr
    exact union_subset ht hr
  apply h.eq (hx.shift_coeff h (hu.subset_fin hsub) htr)
  filter_upwards [ht] with _ ht
  simp only [cshift_cder, cdif_cder (disjoint_sdiff.symm.mono_left ht)]

/-! ## Bounds in low dimensions -/

/-- Keep only bounds strictly below dimension `n`. -/
def TruncLevel {G : Hy (Type*)} (P : LevelFamily G) (n : Hy ℕ) : LevelFamily G :=
  fun t z => Ev (t.card < n) → P t z

theorem FaceLevels.trunc (h : FaceLevels k s P) (n : Hy ℕ) :
    FaceLevels k s (TruncLevel P n) where
  loc := by show_local [h.loc]
  zero ht := fun _ => h.zero ht
  sub ht hx hy := fun hn => h.sub ht (hx hn) (hy hn)

namespace Faces

variable {m n : Hy ℕ}

theorem trunc (hx : Faces P s x) (n : Hy ℕ) :
    Faces (TruncLevel P n) s x :=
  fun f hf _ => hx f hf

theorem trunc_mono (hx : Faces (TruncLevel P n) s x) (hm : Ev (m ≤ n)) :
    Faces (TruncLevel P m) s x :=
  fun f hf hd => hx f hf ((hd.and hm).mono fun h => lt_of_lt_of_le h.1 h.2)

theorem of_trunc (hx : Faces (TruncLevel P n) s x) (hn : Ev (s.card < n)) :
    Faces P s x :=
  fun f hf => hx f hf ((hf.axes.and hn).mono fun h =>
    lt_of_le_of_lt (card_le_card h.1) h.2)

theorem induct_trunc (h : Local₂ k P) (hn : Std k n)
    (hstep : ∀ f : Hy Face, Ev (f.In s) → Ev (f.axes.card < n) →
      Faces (TruncLevel P f.axes.card) s x →
      P f.axes (cdif f.axes (f.pull x))) :
    Faces (TruncLevel P n) s x := by
  let R (m : Hy ℕ) := Ev (m ≤ n) → Faces (TruncLevel P m) s x
  have hR : Local k R := by
    unfold R
    show_local [h]
  refine hR.induction ?_ ?_ n hn (.of_forall le_rfl)
  · intro _ f _ h0
    obtain ⟨_, h0⟩ := h0.exists_point
    exact (Nat.not_lt_zero _ h0).elim
  · intro m _ ih hm f hf hl
    exact hstep f hf ((hl.and hm).mono fun h => lt_of_lt_of_le h.1 h.2)
      ((ih (hm.mono Nat.le_of_succ_le)).trunc_mono (hl.mono Nat.le_of_lt_succ))

/-- A level-`k` standard-dimensional cube satisfies all the bounds
if we can show each bound assuming all lower-dimensional bounds. -/
theorem induct (h : Local₂ k P) (hs : Std k s.card)
    (hstep : ∀ f : Hy Face, Ev (f.In s) →
      Faces (TruncLevel P f.axes.card) s x →
      P f.axes (cdif f.axes (f.pull x))) :
    Faces P s x :=
  (induct_trunc h (hs.map Nat.succ) (fun f hf _ => hstep f hf)).of_trunc
    (.of_forall (Nat.lt_succ_self _))

end Faces

/-! ## The filling lemma -/

/-- Data available when testing a face at a filled cube.

Here `x` is the original cube restricted to the face. The filled
cube `y` obeys all face bounds, its top mixed difference vanishes,
and all vertices except possibly the last agree. Moreover the
error (difference at that last vertex) obeys all proper lower levels;
the goal in the test is for it to obey the top level too.
-/
structure Fills (P : LevelFamily E) (s : Hy (Finset ℕ)) (x y : Family (Cu E)) :
    Prop where
  faces : Faces P s y
  top : Ev (cdif s y = 0)
  agree : Ev (ExceptTop s (x = y))
  error : ∀ t : Hy (Finset ℕ), Ev (t ⊂ s) → P t (vertex s x - vertex s y)

theorem Fills.cdif (hy : Fills P s x y) :
    Ev (SmoothBranching.Ultra.cdif s x = vertex s x - vertex s y) := by
  filter_upwards [hy.agree, hy.top] with _ ha ht
  have h := ha.cdif_sub
  rwa [ht, sub_zero] at h

theorem Fills.error_empty (hy : Fills P s x y) (hs : Ev (s.Nonempty)) :
    P ∅ (vertex s x - vertex s y) :=
  hy.error ∅ (hs.mono (by
    intro _ hs
    exact Finset.ssubset_iff_subset_ne.mpr ⟨empty_subset _, hs.ne_empty.symm⟩))

theorem Fills.residual_here (hy : Fills P s x y) {g : Family (Cu (E → F))}
    (hg : Ev (OnCube s (g x = 0))) :
    Ev (SmoothBranching.Ultra.cdif s (g y) = vertex s g (vertex s y)) :=
  (hy.agree.and hg).mono fun h => h.1.cdif_residual h.2

/-- The residual at the filled last vertex equals the top mixed
difference of the residual evaluated on the filled cube. -/
theorem Fills.residual (hy : Fills P f.axes (f.pull x) y)
    (hf : Ev (f.In s)) {g : Family (Cu (E → F))}
    (hg : Ev (OnCube s (g x = 0))) :
    Ev (SmoothBranching.Ultra.cdif f.axes (f.pull g y) =
      vertex (f.map f.axes) g (vertex f.axes y)) :=
  hy.residual_here (g := f.pull g) ((hf.and hg).mono (by
    intro _ h _ _
    exact h.1.pull h.2))

/-- If we have bounds on all proper faces, filling succeeds. -/
theorem Faces.fills (hx : Faces (TruncLevel P s.card) s x)
    (h : FaceLevels k s P) (hs : Std k s.card) :
    Fills P s x (cfill s x) where
  faces := by
    rw [coeff_iff h hs]
    intro t ht r hr
    by_cases he : Ev (t = s)
    · apply h.of_zero (hr.subset_fin ht)
      filter_upwards [he] with _ he
      rw [he, cdif_cfill]
    · have hlt : Ev (t ⊂ s) := by
        filter_upwards [ht, ev_not.mpr he] with _ ht he
        exact Finset.ssubset_iff_subset_ne.mpr ⟨ht, he⟩
      have hl : Ev (r.card < s.card) := by
        filter_upwards [hr, hlt] with _ hr hlt
        exact lt_of_le_of_lt (card_le_card hr) (card_lt_card hlt)
      apply h.eq (hx.promote (h.trunc _) hs ht hr hl)
      filter_upwards [hlt] with _ hlt
      exact cdif_congr ((exceptTop_cfill s x).subset hlt)
  top := .of_forall (cdif_cfill _ _)
  agree := .of_forall (by intro _; exact exceptTop_cfill _ _)
  error t ht := by
    apply h.eq (hx.promote (h.trunc _) hs .subset_fin_rfl
      (ht.mono (by intro _ ht; exact ht.1)) (ht.mono card_lt_card))
    apply Ev.of_forall
    intro _
    rw [vertex_cfill, sub_sub_cancel]

namespace Faces

/-- A version of `Faces.of_fill` for low dimensions. Also provides as an extra
hypothesis all lower-dimensional bounds on the original cube. -/
theorem trunc_of_fill (h : FaceLevels k s P) {n : Hy ℕ} (hn : Std k n)
    (hv : ∀ t : Hy (Finset ℕ), Ev (t ⊆ s) → P ∅ (vertex t x))
    (htest : ∀ f : Hy Face, Ev (f.In s) → Ev (f.axes.card < n) →
      Ev (f.axes.Nonempty) → Faces (TruncLevel P f.axes.card) s x →
      ∀ y : Family (Cu E), Fills P f.axes (f.pull x) y →
        P f.axes (vertex (f.map f.axes) x - vertex f.axes y)) :
    Faces (TruncLevel P n) s x := by
  apply induct_trunc h.loc hn
  intro f hf hfn hlow
  by_cases he : Ev (f.axes = ∅)
  · apply h.congr (hv _ hf.anchor) (he.mono Eq.symm)
    filter_upwards [he] with _ he
    rw [he, cdif_empty, Face.vertex_pull, Face.map_empty]
  · have fill := (hlow.restrict (h.trunc _) hf).fills (h.subset hf.axes)
      (hn.of_le (hfn.mono le_of_lt))
    exact h.eq (htest f hf hfn ((ev_not.mpr he).mono nonempty_iff_ne_empty.mpr)
      hlow _ fill) (fill.cdif.mono Eq.symm)

/-- **Implicit filling lemma**. To prove all face bounds, check the vertices and
the following test for any positive-dimensional face:

Given another cube `y` filling that face, show that the error (difference at its
last vertex) has the level of the face.

See `Fills`, `Fills.residual` and `Faces.of_residual`.
-/
theorem of_fill (h : FaceLevels k s P) (hs : Std k s.card)
    (hv : ∀ t : Hy (Finset ℕ), Ev (t ⊆ s) → P ∅ (vertex t x))
    (htest : ∀ f : Hy Face, Ev (f.In s) → Ev (f.axes.Nonempty) →
      ∀ y : Family (Cu E), Fills P f.axes (f.pull x) y →
        P f.axes (vertex (f.map f.axes) x - vertex f.axes y)) :
    Faces P s x :=
  (trunc_of_fill h (hs.map Nat.succ) hv (fun f hf _ hd _ => htest f hf hd)).of_trunc
    (.of_forall (Nat.lt_succ_self _))

/-- A typical usage of `Faces.of_fill`: solving equations with good
residual bounds, plus stability against errors satisfying all the
proper lower levels. If a domain restriction also has to be checked in
order to apply stability, prefer using `of_fill` directly, so that
the whole filled cube is available. -/
theorem of_residual {Q : LevelFamily F} {g : Family (Cu (E → F))}
    (h : FaceLevels k s P) (hQ : FaceLevels k s Q) (hs : Std k s.card)
    (hg : Ev (OnCube s (g x = 0)))
    (hv : ∀ t : Hy (Finset ℕ), Ev (t ⊆ s) → P ∅ (vertex t x))
    (hres : ∀ f : Hy Face, Ev (f.In s) → Ev (f.axes.Nonempty) →
      ∀ y : Family (Cu E), Fills P f.axes (f.pull x) y →
        Q f.axes (cdif f.axes (f.pull g y)))
    (hstab : ∀ t u : Hy (Finset ℕ), Ev (t ⊆ u) → Ev (u ⊆ s) → Ev (t.Nonempty) →
      ∀ z : Family E, (∀ r : Hy (Finset ℕ), Ev (r ⊂ t) → P r (vertex u x - z)) →
        Q t (vertex u g z) → P t (vertex u x - z)) :
    Faces P s x := by
  apply of_fill h hs hv
  intro f hf hd y hy
  have le : Ev (f.axes ⊆ f.map f.axes) := .of_forall (by
    intro _
    rw [f.map_eq Subset.rfl]
    exact subset_union_left)
  apply hstab _ _ le _ hd _ hy.error (hQ.eq (hres f hf hd y hy) (hy.residual hf hg))
  filter_upwards [hf] with _ hf using hf.map _

end Faces

/-! ## Vertices and edges -/

theorem AddDisk.levels {D : Family E → Prop} (h : AddDisk k D) :
    FaceLevels k s (fun _ => D) where
  loc := by show_local [h.loc]
  zero _ := h.zero
  sub _ := h.sub

theorem AddDisk.faces_iff {D : Family E → Prop} (h : AddDisk k D)
    (hs : Std k s.card) :
    Faces (fun _ => D) s x ↔ ∀ t : Hy (Finset ℕ), Ev (t ⊆ s) → D (vertex t x) := by
  refine ⟨fun hx _ ht => hx.vertex_mem h.levels ht, fun hx => ?_⟩
  intro f hf
  apply h.cdif (hs.subset_card hf.axes)
  intro t _
  apply hx (f.map t)
  filter_upwards [hf] with _ hf using hf.map _

theorem Faces.edge (hx : Faces P s x) (h : FaceLevels k s P)
    (ht : Ev (t ⊆ s)) {i : Hy ℕ} (hi : Ev (i ∈ s)) :
    P {i} (vertex (insert i t) x - vertex t x) := by
  have hs : Ev ({i} ⊆ s) := by
    filter_upwards [hi] with _ hi using singleton_subset_iff.mpr hi
  apply h.eq (hx.shift_coeff h ht hs)
  apply Ev.of_forall
  intro _
  rw [cdif_singleton, vertex_cshift, vertex_cshift, empty_union, singleton_union]

theorem AddDisk.vertex_sub {D : Family E → Prop} (h : AddDisk k D) (hs : Std k s.card)
    (hx : ∀ (i : Hy ℕ) (u : Hy (Finset ℕ)), Ev (i ∈ s) → Ev (u ⊆ s) →
      D (vertex (insert i u) x - vertex u x))
    (hr : Ev (r ⊆ s)) (ht : Ev (t ⊆ s)) :
    D (vertex r x - vertex t x) := by
  have hl : Local k (fun u : Hy (Finset ℕ) => D (vertex u x - vertex ∅ x)) := by
    show_local [h.loc]
  have aux : ∀ u : Hy (Finset ℕ), Ev (u ⊆ s) → D (vertex u x - vertex ∅ x) := by
    refine hl.finite_insert_induction hs ?_ ?_
    · simpa using h.zero
    · intro i u hi hu _ ih
      exact h.congr (h.add (hx i u hi hu) ih) (.of_forall (sub_add_sub_cancel ..))
  exact h.congr (h.sub (aux _ hr) (aux _ ht)) (.of_forall (sub_sub_sub_cancel_right ..))

theorem Faces.vertex_sub {D : Family E → Prop} (hx : Faces P s x)
    (h : FaceLevels k s P) (hs : Std k s.card) (hD : AddDisk k D)
    (hP : ∀ i : Hy ℕ, Ev (i ∈ s) → ∀ z : Family E, P {i} z → D z)
    (hr : Ev (r ⊆ s)) (ht : Ev (t ⊆ s)) :
    D (vertex r x - vertex t x) :=
  hD.vertex_sub hs (fun i _ hi hu => hP i hi _ (hx.edge h hu hi)) hr ht

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
