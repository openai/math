module
public import OAI.NumberTheory.BSD.RADCOM.Cat.FactorIso
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Foundations
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Transport
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Subdom
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-!
# Transporting grids

For `IsGrid`, `IsAllGrid` and `StableGrid`. Freezing,
tensoring, stacks, isomorphisms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Grid

open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} {W Z : Grid T C}
variable {k : Kinds} {s t : Shape k} {rw : Bool} {m : ℝ} {F : Face} {A : HMat ℕ}
variable {U V : Face → HMat ℕ → C.Cut} {f : Face → HMat ℕ → C.Arr}

/-! ## Freezing -/

theorem sub_freeze [C.Reg] (W : Grid T C) (U) (F A) :
    (W.sub U).freeze F A =
      (W.freeze F A).sub (fun G B => U (F ∪ G) (A + B)) := by
  apply Grid.ext
  · rfl
  funext e
  cases e <;> simp [add_assoc]

theorem quot_freeze [C.Coker] (W : Grid T C) (U) (F A) :
    (W.quot U).freeze F A =
      (W.freeze F A).quot (fun G B => U (F ∪ G) (A + B)) := by
  apply Grid.ext
  · rfl
  funext e
  cases e <;> simp [add_assoc]

variable [C.Length] [C.Linear KB]

section Freeze
variable [HMat.RegionTheory]

theorem IsGrid.freeze (g : W.IsGrid (s+t) rw m)
    (h : s.Apart t) (hf : s.Point F) (ha : s.Valid rw A) :
    (W.freeze F A).IsGrid t rw (m * s.cap F A) := by
  have r := h.dom_freeze hf (ha.mono (s.fits_add_left t))
  refine ⟨g.toRegular.freeze r, g.cuts.freeze r (fun _ hn => h.disjoint hf.face hn.face), ?_⟩
  intro G B hn hb
  rw [freeze_X, g.rk (r.node hn) (r.valid hb), h.cap_union hf.face hn.face ha hb, mul_assoc]

theorem StableGrid.freeze [C.Reg] (u : W.StableGrid (s+t) rw m U)
    (h : s.Apart t) (hf : s.Point F) (ha : s.Valid rw A) :
    (W.freeze F A).StableGrid t rw (m * s.cap F A)
      (fun G B => U (F ∪ G) (A+B)) where
  toStable := u.toStable.freeze (h.dom_freeze hf (ha.mono (s.fits_add_left t)))
  sub := by rw [← sub_freeze]; exact u.sub.freeze h hf ha

theorem IsAllGrid.freeze (g : W.IsAllGrid (s+t) rw m)
    (h : s.Apart t) (hf : s.IsFace F) (ha : s.Valid rw A) :
    (W.freeze F A).IsAllGrid t rw (m * s.cap F A) := by
  have r := h.all_freeze hf (ha.mono (s.fits_add_left t))
  refine ⟨g.toRegular.freeze r, g.cuts.freeze r (fun _ hn => h.disjoint hf hn), ?_⟩
  intro G B hn hb
  rw [freeze_X, g.rk (r.node hn) (r.valid hb), h.cap_union hf hn ha hb, mul_assoc]

end Freeze

/-! ## Isomorphisms -/

variable [T.BasicLaws]

theorem Iso.isGrid (i : W.Iso (s.dom rw) Z f) (g : W.IsGrid s rw m) (w : Z.Typed (s.dom rw)) :
    Z.IsGrid s rw m where
  toRegular := i.regular (s.dom_closed rw) g.toRegular w
  cuts := i.cuts (s.dom_closed rw) g.typed w g.cuts
  rk hf ha := by
    have r := (i.iso hf ha).rk_eq
    rw [(i.on hf ha).src, (i.on hf ha).tgt] at r
    exact r.symm.trans (g.rk hf ha)

theorem Iso.isAllGrid (i : W.Iso (s.all rw) Z f) (g : W.IsAllGrid s rw m)
    (w : Z.Typed (s.all rw)) : Z.IsAllGrid s rw m where
  toRegular := i.regular (s.all_closed rw) g.toRegular w
  cuts := i.cuts (s.all_closed rw) g.typed w g.cuts
  rk hf ha := by
    have r := (i.iso hf ha).rk_eq
    rw [(i.on hf ha).src, (i.on hf ha).tgt] at r
    exact r.symm.trans (g.rk hf ha)

section Sub
variable [C.Reg]

/-- Stable subgrid criterion via realizing monomorphism. -/
theorem Hom.stableGrid (h : W.Hom (s.dom rw) Z f)
    (g : W.IsGrid s rw m) (t : Z.Typed (s.dom rw))
    (mono : ∀ ⦃F A⦄, s.Node F → s.Valid rw A → (f F A).Mono)
    (im : ∀ ⦃F A⦄, s.Node F → s.Valid rw A → (f F A).im = U F A) :
    Z.StableGrid s rw m U := by
  have d := s.dom_closed rw
  have u := h.im.congr d im
  refine ⟨u, ?_⟩
  have ie : ∀ ⦃F A⦄, s.Node F → s.Valid rw A → (f F A).im = (Z.incl U F A).im :=
    fun _ _ hf ha => (im hf ha).trans (Ob.im_incl (u.le hf ha)).symm
  have i := h.into (u.incl t) d (t.sub U) (fun _ _ _ _ => incl_mono ..)
    (fun _ _ hf ha => (ie hf ha).le)
  refine Iso.isGrid ⟨i, ?_⟩ g (t.sub U)
  intro F A hf ha
  exact Arr.iso_into (mono hf ha) (incl_mono ..)
    ((h.on hf ha).tgt.trans ((u.incl t).on hf ha).tgt.symm) (ie hf ha)

theorem StableGrid.congr (u : W.StableGrid s rw m U) (t : W.Typed (s.dom rw))
    (e : ∀ ⦃F A⦄, s.Node F → s.Valid rw A → U F A = V F A) :
    W.StableGrid s rw m V :=
  (u.incl t).stableGrid u.sub t (fun _ _ _ _ => incl_mono ..)
    (fun _ _ hf ha => (Ob.im_incl (u.le hf ha)).trans (e hf ha))

theorem Iso.stableGrid (i : W.Iso (s.dom rw) Z f) (u : W.StableGrid s rw m U)
    (t : W.Typed (s.dom rw)) (tz : Z.Typed (s.dom rw)) :
    Z.StableGrid s rw m (fun F A => (f F A).map (U F A)) := by
  apply (i.toHom.comp (u.incl t)).stableGrid u.sub tz
  · intro F A hf ha
    exact (i.iso hf ha).mono.comp (incl_mono ..)
      (((u.incl t).on hf ha).tgt.trans (i.on hf ha).src.symm)
  · intro F A hf ha
    rw [Arr.im_comp, incl, Ob.im_incl (u.le hf ha)]

end Sub

section Tensor
variable [C.Tensor] [C.Rectangle] [C.Biexact] [C.ProductLength] [C.Compatible KB]

theorem IsGrid.tensorLeft (g : W.IsGrid s rw m) (X : C.Ob) :
    (W.tensorLeft X).IsGrid s rw (X.rk * m) where
  toRegular := g.toRegular.tensorLeft (s.dom_closed rw) X
  cuts := g.cuts.tensorLeft X
  rk hf ha := by rw [tensorLeft_X, Ob.rk_mul, g.rk hf ha, mul_assoc]

theorem IsAllGrid.tensorLeft (g : W.IsAllGrid s rw m) (X : C.Ob) :
    (W.tensorLeft X).IsAllGrid s rw (X.rk * m) where
  toRegular := g.toRegular.tensorLeft (s.all_closed rw) X
  cuts := g.cuts.tensorLeft X
  rk hf ha := by rw [tensorLeft_X, Ob.rk_mul, g.rk hf ha, mul_assoc]

theorem StableGrid.tensorLeft [C.Reg] (u : W.StableGrid s rw m U) (t : W.Typed (s.dom rw))
    (X : C.Ob) :
    (W.tensorLeft X).StableGrid s rw (X.rk * m) (fun F A => X.full * U F A) := by
  have h := (u.incl t).tensorLeft (s.dom_closed rw) u.sub.typed t (show X.id :ₒ X ⟶ X from by wt)
  apply h.stableGrid (u.sub.tensorLeft X) (t.tensorLeft X)
  · exact fun _ _ _ _ => Arr.Mono.mul (Ob.mono_id _) (incl_mono ..)
  · intro F A hf ha
    rw [Arr.im_mul, incl, Ob.im_incl (u.le hf ha), Ob.im_id]

theorem IsGrid.tensorRight (g : W.IsGrid s rw m) (X : C.Ob) :
    (W.tensorRight X).IsGrid s rw (m * X.rk) where
  toRegular := g.toRegular.tensorRight (s.dom_closed rw) X
  cuts := g.cuts.tensorRight X
  rk hf ha := by rw [tensorRight_X, Ob.rk_mul, g.rk hf ha]; ring

theorem IsAllGrid.tensorRight (g : W.IsAllGrid s rw m) (X : C.Ob) :
    (W.tensorRight X).IsAllGrid s rw (m * X.rk) where
  toRegular := g.toRegular.tensorRight (s.all_closed rw) X
  cuts := g.cuts.tensorRight X
  rk hf ha := by rw [tensorRight_X, Ob.rk_mul, g.rk hf ha]; ring

theorem StableGrid.tensorRight [C.Reg] (u : W.StableGrid s rw m U) (t : W.Typed (s.dom rw))
    (X : C.Ob) :
    (W.tensorRight X).StableGrid s rw (m * X.rk) (fun F A => U F A * X.full) := by
  have h := (u.incl t).tensorRight (s.dom_closed rw) u.sub.typed t (show X.id :ₒ X ⟶ X from by wt)
  apply h.stableGrid (u.sub.tensorRight X) (t.tensorRight X)
  · exact fun _ _ _ _ => Arr.Mono.mul (incl_mono ..) (Ob.mono_id _)
  · intro F A hf ha
    rw [Arr.im_mul, incl, Ob.im_incl (u.le hf ha), Ob.im_id]

theorem IsGrid.stableGrid_tensorLeft [C.Reg] (g : W.IsGrid s rw m) {X : C.Ob} {U : C.Cut}
    (hu : U ≤ X.full) :
    (W.tensorLeft X).StableGrid s rw (OAI.NumberTheory.HeckeWeil.AR.len U * m)
      (fun F A => U * (W.X F A).full) := by
  have h := (Hom.id g.typed).tensorLeft (s.dom_closed rw) g.typed g.typed (X.incl_on U)
  rw [← Ob.rk_sub hu]
  apply h.stableGrid (g.tensorLeft _) (g.tensorLeft _).typed
  · exact fun _ _ _ _ => Arr.Mono.mul (Ob.mono_incl ..) (Ob.mono_id _)
  · exact fun _ _ _ _ => by rw [Arr.im_mul, Ob.im_incl hu, Ob.im_id]

end Tensor

section Stack

variable {ι : Type*} [Fintype ι] {Y : ι → Grid T C}
  {n : ι → ℝ} {S : Face → HMat ℕ → C.Stack ι}

theorem Stacked.isGrid (h : W.Stacked (s.dom rw) Y S)
    (g : ∀ i, (Y i).IsGrid s rw (n i)) :
    W.IsGrid s rw (∑ i, n i) where
  toRegular := h.regular (s.dom_closed rw) (fun i => (g i).toRegular)
  cuts := h.cuts (s.dom_closed rw) (fun i => (g i).cuts)
  rk hf ha := by
    rw [← h.total, Sheet.Stack.rk_total, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [h.part, (g i).rk hf ha]

theorem IsGrid.stack (σ : C.StackShape ι) (g : ∀ i, (Y i).IsGrid s rw (n i)) :
    (stack σ Y).IsGrid s rw (∑ i, n i) :=
  (stack_stacked σ (fun i => (g i).typed)).isGrid g

theorem Stacked.isAllGrid (h : W.Stacked (s.all rw) Y S)
    (g : ∀ i, (Y i).IsAllGrid s rw (n i)) :
    W.IsAllGrid s rw (∑ i, n i) where
  toRegular := h.regular (s.all_closed rw) (fun i => (g i).toRegular)
  cuts := h.cuts (s.all_closed rw) (fun i => (g i).cuts)
  rk hf ha := by
    rw [← h.total, Sheet.Stack.rk_total, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [h.part, (g i).rk hf ha]

theorem IsAllGrid.stack (σ : C.StackShape ι) (g : ∀ i, (Y i).IsAllGrid s rw (n i)) :
    (stack σ Y).IsAllGrid s rw (∑ i, n i) :=
  (stack_stacked σ (fun i => (g i).typed)).isAllGrid g

end Stack

omit [T.BasicLaws] in
/-- Criterion for zero-mass grids; cuts automatic. -/
theorem Regular.isGrid_zero [C.Ranked] (g : W.Regular (s.dom rw))
    (h : ∀ ⦃F A⦄, s.Node F → s.Valid rw A → (W.X F A).rk = 0) :
    W.IsGrid s rw 0 where
  toRegular := g
  cuts F A w hf hg ha hs _ := by
    change s.Step rw w at hs
    change s.Valid rw A at ha
    have hb := ha.sub hs.valid_wt
    have d : W.d F w (A-w.wt) :ₒ W.X F (A-w.wt) ⟶ W.X F A := by
      simpa using (g.wall hf).on hb hs
    have r := g.res_on hf hg (.of_subset (Finset.subset_insert ..)) ha
    have z := Ob.rk_eq_zero.mp (h hf ha)
    refine ⟨Arr.mono_of_le ?_, d.tgt.trans r.src.symm, ?_⟩
    · rw [d.src, h hf hb]
      exact Arr.len_nonneg _
    · have hl := (W.d F w (A-w.wt)).im_le_full
      rw [d.tgt, z] at hl
      have hr := (W.res F (insert w F) A).ker_le_full
      rw [r.src, z] at hr
      exact (le_bot_iff.mp hl).trans (le_bot_iff.mp hr).symm
  rk hf ha := by rw [zero_mul, h hf ha]

end OAI.NumberTheory.BSD.RADCOM.C05.Grid
