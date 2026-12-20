module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Service
import OAI.NumberTheory.BSD.RADCOM.C02.Window.Scale
import OAI.NumberTheory.BSD.RADCOM.C02.Window.Corner
import OAI.NumberTheory.BSD.RADCOM.C02.Window.Transfer

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G.Web

open AR Dup Filter OAI.NumberTheory.BSD.RADCOM.C02

variable {F : Frame} [Copies F] {A T : F}
  {W : Web F} [Lat W] [Blocks W]

private lemma split_stack (K I : Slots)
    {x : K → W (F.copy I ▣ A ▣ T)} {a : K → web W (F.copy I ▣ A)}
    (h : ∀ i, SplitRep (x i) (a i)) :
    SplitRep ((W.cell (A ▣ T)).stack K I x) (((web W).cell A).stack K I a) := by
  constructor
  simp only [cell]
  convert ((st K fun i => (h i).rep).rep.act (F.rowsFuse A K I)) using 1
  unfold Frame.rowsFuse
  rw [← payload]
  route_via

private theorem windows_dup [Rich F] (h : W.Windows) : (web W).Windows := by
  intro A a b hab
  let z (T : F) := view b T ⊔ view a T
  refine Cell.Win.of_sim (fun T => h (view a T) (z T) le_sup_right) ?_
  refine {
    rel := fun x y => ∀ᶠ T in atTop, SplitRep (y T) x
    total := fun x _ _ => ⟨_, (ev x).mono fun T h => h.split⟩
    uniq := ?_
    bot := fun I => (ev a).mono fun _ e => st I fun _ => e
    top := ?_
    inf := fun hx hy => (hx.and hy).mono fun _ e => e.1.inf e.2
    sup := fun hx hy => (hx.and hy).mono fun _ e => e.1.sup e.2
    stack := ?_
    perm := ?_
    mix := fun I g {_ _} hx => hx.mono fun _ e => e.mix I g
  }
  · intro I x y _ hx hy
    obtain ⟨_, ex, ey⟩ := (hx.and hy).exists
    exact ex.eq ey rfl
  · intro I
    filter_upwards [ev a, ev b] with T ea eb
    have t := eb.sup ea
    rw [sup_eq_left.mpr hab] at t
    exact st I fun _ => t
  · intro K I x y hx
    exact (eventually_all.mpr hx).mono fun _ e => split_stack K I e
  · intro I J p x y hx
    refine hx.mono fun T e => ?_
    have t := e.act (F.perm I J p) (F.id A)
    rw [Frame.par_id] at t
    exact t

private theorem Windows.sub (h : W.Windows) (s : ∀ A, Set (W A))
    [∀ A, Region.Pointed (s A)] [Subweb s] [∀ A, Region.Lat (s A)]
    [∀ A, Region.Geo (s A)] [∀ A, Region.ShiftClosed (s A)] [Subweb.ArrayClosed s] :
    (W.sub s).Windows := by
  intro A a b hab
  exact Cell.Win.of_injective (e := W.cell A) (fun _ x => x.val) (h a.val b.val hab)
    (fun _ _ _ => Region.ext)
    (fun _ => Subweb.val_inf)
    (fun _ => Subweb.val_sup)
    (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl)
    Subweb.val_mix

private lemma lt_unstack (I : Slots) {ε : ℝ} (hε : 0 < ε)
    {x y : I → W A}
    (h : dist (stack I x) (stack I y) < ε / Real.sqrt (Fintype.card I))
    (i : I) : dist (x i) (y i) < ε := by
  have card : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [← sq_lt_sq₀ dist_nonneg hε.le]
  rw [← sq_lt_sq₀ dist_nonneg (by positivity), Blocks.dist_stack,
    div_pow, Real.sq_sqrt (by positivity), div_lt_div_iff_of_pos_right (by positivity)] at h
  exact lt_of_le_of_lt (Finset.single_le_sum
    (f := fun i => dist (x i) (y i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) h

end OAI.NumberTheory.HeckeWeil.G.Web

namespace OAI.NumberTheory.HeckeWeil.G.Stage

open AR

variable {P : Type} {ν : P → ℝ} (S : Stage ν) {A : S.F}

private lemma stack_finite (I : Slots) (x : I → S.X A) :
    S.h (stack I x) ≠ ⊤ ↔ ∀ i, S.h (x i) ≠ ⊤ := by
  have card : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [S.h_stack]
  refine ⟨fun h i => (WithTop.sum_ne_top (f := fun i => S.h (x i))).mp ?_ i (Finset.mem_univ i),
    fun h => WithTop.mul_ne_top WithTop.coe_ne_top (WithTop.sum_ne_top.mpr fun i _ => h i)⟩
  intro e
  apply h
  rw [e, WithTop.mul_top (WithTop.coe_pos.mpr (inv_pos.mpr card)).ne']

private lemma denser {l u x : S.X A} (lh : S.h l ≠ ⊤) (uh : S.h u ≠ ⊤)
    (lx : l ≤ x) (ux : x ≤ u) (hx : x ∈ S.trimSet A) :
    x ∈ closure {y | S.h y ≠ ⊤ ∧ l ≤ y ∧ y ≤ u} := by
  have map : Set.MapsTo (fun z => l ⊔ z ⊓ u) {z | S.h z ≠ ⊤}
      {y | S.h y ≠ ⊤ ∧ l ≤ y ∧ y ≤ u} := fun z hz =>
    ⟨ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨lh,
      ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨hz, uh⟩) (S.h_inf_le ..)⟩)
        (S.h_sup_le ..),
      le_sup_left, sup_le (lx.trans ux) inf_le_right⟩
  simpa [inf_eq_left.mpr ux, sup_eq_right.mpr lx] using map.closure (by fun_prop) hx

private lemma val_only (I : Slots) (i : I) (x u : S.trim.X A) :
    (stack I (I.only i x u)).val = stack I (I.only i x.val u.val) := by
  change (stack (W := S.X.sub S.trimSet) I _).val = _
  rw [Subweb.val_stack]
  congr 1
  funext
  unfold Slots.only
  split <;> rfl

private lemma corner_trim (h : S.X.Corner) : S.trim.X.Corner := by
  intro A a b hab I i x hl hu
  change x.val ≤ (stack (W := S.trim.X) I (I.only i _ _)).val at hu
  erw [S.val_only] at hu
  obtain ⟨p, lo, hi, e⟩ := h hab I i x.val hl hu
  suffices p ∈ S.trimSet A from
    ⟨⟨p, this⟩, lo, hi, Region.ext (by erw [S.val_only]; exact e)⟩
  have close := S.denser (l := anchor a) (u := stack I (I.only i (anchor b) (anchor a)))
    (by simp [S.h_anchor]) (by
      rw [stack_finite]; intro j; unfold Slots.only; split <;> simp [S.h_anchor]) hl hu x.mem
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  have card : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨y, ⟨hy, ly, uy⟩, d⟩ :=
    Metric.mem_closure_iff.mp close (ε / Real.sqrt (Fintype.card I)) (by positivity)
  obtain ⟨q, _, _, rfl⟩ := h hab I i y ly uy
  rw [stack_finite] at hy
  rw [e] at d
  exact ⟨q, by simpa [Slots.only] using hy i,
    by simpa [Slots.only] using Web.lt_unstack I hε d i⟩

private lemma robust_trim (h : Robust S) : Robust S.trim := by
  intro A x a ha
  obtain ⟨C, hC⟩ := h x.val a ha
  refine ⟨C, fun n y => ?_⟩
  change (↑(_ - _ * dist y.val (powPt (W := S.X.sub S.trimSet) x n).val : ℝ) :
    WithTop ℝ) ≤ _
  rw [Subweb.val_powPt]
  exact hC n y.val

private theorem windows_trim (w : S.Windows) : S.trim.Windows where
  gen := Web.Windows.sub w.gen S.trimSet
  loc := w.loc

private theorem windows_scaled (w : S.Windows) [RescaleAPI.{1}] (c : ℝ) :
    (S.scaled c).Windows :=
  w.scaled c

private theorem windows_dup (w : S.Windows) [Dup.Rich S.F] : (Dup.stage S).Windows where
  gen := Web.windows_dup w.gen
  loc v := Web.windows_dup (w.loc v)

private theorem refined_after [ResetAPI] [Dup.Rich S.F] (w : S.Windows) :
    (Dup.stage S).reset.trim.Refined := by
  have h := S.windows_dup w
  refine {
    windows := windows_trim _ h
    corner := (Dup.stage S).reset.corner_trim ?_
    corner_loc := ?_
    robust := robust_trim _ (reset_robust _)
    trimmed := trim_trimmed _
  }
  · exact Web.Windows.corner (W := Dup.web S.X) h.gen
  · exact fun v => Web.Windows.corner (W := Dup.web (S.Y v)) (h.loc v)

end OAI.NumberTheory.HeckeWeil.G.Stage

namespace OAI.NumberTheory.HeckeWeil.G.Ultra

open OAI.NumberTheory.Transcendence.Schanuel.CAT UL
open OAI.NumberTheory.BSD.RADCOM.C02

variable {ι : Type 1} (U : Ultrafilter ι) [Free U]
variable {Fs : ι → Frame} [∀ i, Copies (Fs i)] {W : ∀ i, Web (Fs i)}
variable [∀ i, Lat (W i)] [∀ i, Blocks (W i)]

private theorem windows (h : ∀ i, (W i).Windows) : (web U W).Windows := by
  intro A a b hab
  refine Cell.Win.of_sim (fun i => h i (a.rep i) (a.rep i ⊔ b.rep i) le_sup_left) ?_
  refine {
    rel := fun x y => Lim y x
    total := fun x _ _ => ⟨_, x.lim_rep⟩
    uniq := fun hx hy => hx.unique hy
    bot := fun I => lim_stack I fun _ => a.lim_rep
    top := fun I => lim_stack I fun _ => by
      simpa only [sup_eq_right.mpr hab] using a.lim_rep.sup b.lim_rep
    inf := fun hx hy => hx.inf hy
    sup := fun hx hy => hx.sup hy
    stack := ?_
    perm := ?_
    mix := fun I g {_ _} hx => hx.gmix I g
  }
  · intro K I x z hx
    simp only [Web.cell, Frame.rowsFuse]
    rw [assoc_total, inv_total, fuse_total, id_total, par_total, seq_total]
    exact (lim_stack K hx).gact _
  · intro I J p x z hx
    simp only [Web.cell, Frame.rowsPerm]
    rw [perm_total, id_total, par_total]
    exact hx.gact _

private theorem windows_stage {P : Type} {ν : P → ℝ} [ResetAPI]
    (S : ι → Stage ν) (h : ∀ i, (S i).Windows) : (stage U S).Windows where
  gen := Web.Windows.sub (windows U (fun i => (h i).gen)) _
  loc v := windows U (fun i => (h i).loc v)

end OAI.NumberTheory.HeckeWeil.G.Ultra

namespace OAI.NumberTheory.HeckeWeil.G.Horizon

open AR Tra OAI.NumberTheory.BSD.RADCOM.C02

variable {F : Frame} [Copies F] {W : Web F} [Lat W] [Blocks W]

private theorem windows (H : Horizon W) [CopyZero H] (h : W.Windows) : H.web.Windows := by
  intro A a b hab
  refine Cell.Win.of_sim (fun i => h (a.rep i) (a.rep i ⊔ b.rep i) le_sup_left) ?_
  refine {
    rel := fun x y => Lim y x
    total := fun x _ _ => ⟨_, x.lim_rep⟩
    uniq := fun hx hy => hx.unique hy
    bot := fun I => H.lim_stack I fun _ => a.lim_rep
    top := fun I => H.lim_stack I fun _ => by
      simpa only [sup_eq_right.mpr hab] using a.lim_rep.sup b.lim_rep
    inf := fun hx hy => hx.inf hy
    sup := fun hx hy => hx.sup hy
    stack := fun K I {_ _} hx => (H.lim_stack K hx).gact H (F.rowsFuse A K I)
    perm := fun I J p {_ _} hx => hx.gact H (F.rowsPerm A I J p)
    mix := fun I g {_ _} hx => hx.gmix H I g
  }

end OAI.NumberTheory.HeckeWeil.G.Horizon

namespace OAI.NumberTheory.HeckeWeil.G.Stage

open AR

variable {P : Type} {ν : P → ℝ} (S : Stage ν)

private theorem windows_pinned (w : S.Windows) : S.pinned.Windows where
  gen {A} := w.gen (A := A.1)
  loc v {A} := w.loc v (A := A.1)

private theorem windows_focus [ResetAPI] [TransverseAPI.{1}] (w : S.Windows)
    (ht : S.Trimmed) : (S.universal.stage ht.pinned).Windows where
  gen := S.universal.gx.windows (windows_pinned S w).gen
  loc v := (S.universal.ly v).windows ((windows_pinned S w).loc v)

end OAI.NumberTheory.HeckeWeil.G.Stage

namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil.G

public theorem provideWindows : WindowsService where
  stable := {
    trim := Stage.windows_trim _
    focus := Stage.windows_focus _
    scaled := fun w c _ => Stage.windows_scaled _ w c
    ultra u _ T := Ultra.windows_stage u T
    dup := Stage.windows_dup _
    reset := id
  }
  finishable w _ := Stage.refined_after _ w

end OAI.NumberTheory.BSD.RADCOM.C02
