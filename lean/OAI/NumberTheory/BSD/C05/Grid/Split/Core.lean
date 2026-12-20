module

public import OAI.NumberTheory.BSD.C05.Grid.Split.Criterion
public import OAI.NumberTheory.BSD.C05.Grid.Split.Spec
public import OAI.NumberTheory.BSD.C05.Grid.Sect.API
public import OAI.NumberTheory.BSD.C05.Grid.Pair.OrthoLift

/-!
# The bigrid of a split

The two conditions are orthogonal fullness and asymptotic fullness.
Here we only need orthogonal fullness.

Given such a grid and an orthogonal split, i.e., a rational split
such that the pairing also splits, form its bigrid (`bi`).
Its cells are compatible sections on joined faces. This file establishes
both grid properties of this bigrid (left and right) and calculates
the masses after taking sections in one block (row).

Also deficits and inheritance by factors in short exact sequences.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.C05

set_option maxSynthPendingDepth 2

variable {M : MarkAlg}
variable {ι κ σ : Bool → Type} [∀ j, Finite (ι j)] [∀ j, Finite (κ j)] [∀ j, Finite (σ j)]
variable {C : Stage} {k : C.Scalars Kalg} {m : ℝ}

/-! ## Freezing -/

variable (s : DSplit ι κ σ)

namespace DIso

theorem factor_positive (q : DFace κ) : 0 < s.factor q :=
  mul_pos s.scale_pos q.b_pos

theorem cap_factor (m : ℝ) (f : DFace ι) (U)
    {q : DFace κ} (hq : q.Point) (V) :
    m * (s.joinFace f q).cap (s.joinWidth U V) =
      m * s.factor q * f.cap U := by
  rw [s.cap_joinFace, hq.cap, factor, mul_comm (f.cap _)]
  simp only [mul_assoc]

end DIso

namespace Rep.Grid

variable {d : GDiag M σ C} {q : DFace κ}

theorem freeze (hd : d.Grid k m) (hq : q.Point) (V) :
    (d.freeze s hq V).Grid k (m * s.factor q) where
  toReg := hd.toReg.freeze s hq V
  nonneg := mul_nonneg hd.nonneg (s.factor_positive q).le
  vol f U := (hd.vol ⟨_,s.joinFace_tiny f.2 hq⟩ _).trans (s.cap_factor _ _ U hq V)

variable [C.Full] [SectionAPI] (hd : d.Grid k m) (hq : q.Point) (V : DWidth κ)
include hd

theorem freeze_ge (f : DFace ι) (U : DWidth ι) :
    d.vol (s.joinFace f q) (s.joinWidth U V) ≤
      (d.freeze s hq V).vol f U := by
  let t (p : PCFace ι) (h : f ≤ p.val) :
      d.sect (s.joinFace f q) (s.joinWidth U V) ⟶ₒ (d.freeze s hq V).cell p U :=
    d.seval ⟨_,s.joinFace_tiny p.2 hq⟩ (s.joinFace_mono h le_rfl) _
  have ht : (d.freeze s hq V).Compatible t := by
    intro p p' h h'
    rw [d.res_freeze]
    exact d.res_eval ..
  obtain ⟨φ,hφ⟩ := (hd.freeze s hq V).hasSections.exists_assemble t ht
  apply Obj.Hom.vol_le_of_injective (f := φ)
  obtain ⟨p,hp⟩ := f.exists_large U
  let p' : PCFace ι := ⟨_,hp.point.tiny⟩
  have h : Function.Injective (t p' hp.le) :=
    hd.eval_injective (hp.join (.refl hq V) s)
  rw [← hφ p' hp.le] at h
  exact fun _ _ e => h (congrArg ((d.freeze s hq V).seval p' hp.le U) e)

theorem full_freeze {f} (h : d.FullAt m (s.joinFace f q)) :
    (d.freeze s hq V).FullAt (m * s.factor q) f := by
  intro U
  refine ((hd.freeze s hq V).vol_le _ _).antisymm ?_
  rw [← s.cap_factor _ _ _ hq V, ← h]
  exact hd.freeze_ge s hq V f U

theorem freezeProps : d.FreezeProps k m s hq V where
  grid := hd.freeze s hq V
  vol_le := hd.freeze_ge s hq V
  full := hd.full_freeze s hq V
  ortho h _ hf := hd.full_freeze s hq V
    (h _ ((s.ortho_joinFace_iff ..).mpr ⟨hf,hq.ortho _⟩))

end Rep.Grid

variable [C.Full] [SectionAPI]

/-! ## Orthogonal splits -/

namespace Rep

/-- Orthogonally full grid; pairing respects the split.

No growth condition in this predicate. -/
structure OnSplit (d : GDiag M σ C) (k : C.Scalars Kalg) (m : ℝ)
    (s : DSplit ι κ σ) : Prop extends Grid d k m where
  ortho : ∃ P Q, d.OrthoFull m (s.joinPair P Q)

omit [C.Full] [SectionAPI] in
theorem Good.onSplit {d : GDiag M σ C} {P Q}
    (h : d.Good k m (s.joinPair P Q)) :
    d.OnSplit k m s := ⟨h.toGrid, ⟨P,Q,h.ortho⟩⟩

namespace OnSplit

variable {d : GDiag M σ C} {s} (h : d.OnSplit k m s)

omit [SectionAPI] in
private theorem grid_zero {d : GDiag M ι C} (hz : ∀ x, (d.obj x).vol = 0) :
    d.Grid k 0 := by
  have hg : (pi fun _ : Empty => d).Grid k 0 := by
    simpa using Grid.pi (m := fun _ : Empty => 0) (D := fun _ => d)
      (k := k) (fun j => j.elim)
  refine hg.of_iso ((0 : (pi fun _ : Empty => d) ⟶ᵣ d).iso (fun i => ?_))
  have h0 := hg.vol i.face i.width
  rw [zero_mul] at h0
  rw [Hom.zero_app]
  exact ⟨Obj.Hom.rk_eq_src.mp ((Obj.Hom.rk_zero).trans h0.symm),
    Obj.Hom.rk_eq_tgt.mp ((Obj.Hom.rk_zero).trans (hz i).symm)⟩

include h

omit [C.Full] [SectionAPI] in
theorem swap : d.OnSplit k m s.swap where
  toGrid := h.toGrid
  ortho := by
    obtain ⟨P,Q,h⟩ := h.ortho
    exact ⟨Q,P,by rw [s.swap_joinPair]; exact h⟩

omit [C.Full] [SectionAPI] in
theorem full (p : PCFace ι) (q : PCFace κ) :
    d.FullAt m (s.joinFace p.val q.val) := by
  obtain ⟨P,Q,h⟩ := h.ortho
  exact h _ ((s.ortho_joinFace_iff ..).mpr ⟨p.2.ortho _,q.2.ortho _⟩)

omit [C.Full] [SectionAPI] in
theorem vol_left (q : PCFace κ) (V) (p : PCFace ι) (U) :
    (((d.bi s).left ⟨q,V⟩).cell p U).vol =
      m * s.scale * q.val.cap V * p.val.cap U := by
  refine (h.full p q (s.joinWidth U V)).trans ?_
  rw [s.cap_joinFace, mul_comm (p.val.cap _)]
  simp only [mul_assoc]

private theorem res_mono {q q' : PCFace κ} {V} (e : q.val.Large V q'.val) :
    ((d.bi s).resR (show q ≤ q' from e.le) V).Injective := by
  rintro ⟨p,U⟩
  rw [BiRep.resR_app, d.res_bi_right]
  obtain ⟨p',hp'⟩ := p.val.exists_large U
  have hj := hp'.join e s
  have hj₁ := s.joinFace_mono hp'.le (le_refl q'.val)
  exact h.toGrid.sections_res_injective
    (f := ⟨_, trivial⟩) (g := ⟨_, trivial⟩)
    (s.joinFace_mono (le_refl p.val) e.le) hj hj₁

private theorem res_iso {q q' : PCFace κ} {V}
    (e : q.val.Large V q'.val) (hc : q.val.cap V = q'.val.cap V) :
    Nonempty (((d.bi s).left ⟨q,V⟩) ≅ᵣ ((d.bi s).left ⟨q',V⟩)) := by
  let f := (d.bi s).resR (show q ≤ q' from e.le) V
  have hi : f.Injective := h.res_mono e
  refine ⟨f.iso (fun i => ⟨hi i, Obj.Hom.rk_eq_tgt.mp ?_⟩)⟩
  refine (Obj.Hom.rk_of_injective (hi i)).trans
    ((h.vol_left q V i.face i.width).trans
      (Eq.trans ?_ (h.vol_left q' V i.face i.width).symm))
  rw [hc]

theorem splitLeft (q : PCFace κ) (V) :
    (d.splitLeft s q.val V).Grid k (m * s.scale * q.val.cap V) := by
  rw [← d.left_bi s q V]
  rcases (q.val.cap_nonneg V).eq_or_lt with h0|hp
  · rw [← h0, mul_zero]
    refine grid_zero (fun i => (h.vol_left q V i.face i.width).trans ?_)
    rw [← h0, mul_zero, zero_mul]
  · obtain ⟨q',hq'⟩ := q.2.exists_critical (DFace.cap_pos_iff.mp hp)
    have hc := hq'.cap_eq
    have hp' := hq'.point
    rw [hc, hp'.cap, mul_assoc]
    obtain ⟨i⟩ := h.res_iso (q := q) (q' := ⟨q',hp'.tiny⟩) hq'.large hc
    rw [d.left_bi s ⟨q',hp'.tiny⟩ V] at i
    exact ((h.toGrid.freeze s hp' V).of_iso
      (h.toGrid.hasSections.splitLeftIso s hp' V).symm).of_iso i.symm

theorem splitRight (p : PCFace ι) (U) :
    (d.splitRight s p.val U).Grid k (m * s.scale * p.val.cap U) := by
  rw [← d.splitLeft_swap, ← s.swap_scale]
  exact h.swap.splitLeft p U

/-- Bigrid theorem. -/
theorem bi : (d.bi s).Grid k (m * s.scale) where
  nonneg := mul_nonneg h.nonneg s.scale_pos.le
  left q V := by rw [left_bi]; exact h.splitLeft q V
  right p U := by rw [right_bi]; exact h.splitRight p U

end OnSplit
end Rep

/-! ## Bigrid consequences -/

namespace BiRep.Grid

variable {B : BiG M ι κ C} (h : B.Grid k m)

include h

theorem ready : B.Ready :=
  fun i => (h.right i.face i.width).hasSections

theorem eval_injective {V : DWidth κ} {q : DFace κ} (hq : (⊥ : DFace κ).Large V q) :
    (h.ready.eval ⟨q,hq.point.tiny⟩ V).Injective :=
  fun i => (h.right i.face i.width).eval_injective hq

variable [GridMassAPI]

theorem row (V) : ∃ r, (h.ready.row V).Grid k r := by
  obtain ⟨q,hq⟩ := (⊥ : DFace κ).exists_large V
  exact h.ready.exists_mass h (h.eval_injective hq)

theorem again : h.ready.Again := fun V =>
  let ⟨_, hg⟩ := h.row V
  hg.hasSections

theorem ieval_injective {U : DWidth ι} {V : DWidth κ}
    {p : DFace ι} {q : DFace κ}
    (hp : (⊥ : DFace ι).Large U p) (hq : (⊥ : DFace κ).Large V q) :
    Function.Injective (h.ready.ieval ⟨p,hp.point.tiny⟩ ⟨q,hq.point.tiny⟩ U V) := by
  obtain ⟨_, hg⟩ := h.row V
  intro x y e
  exact hg.eval_injective hp (h.eval_injective hq _ e)

end BiRep.Grid

variable [GridMassAPI]

namespace Rep.OnSplit

variable {d : GDiag M σ C} {s} (h : d.OnSplit k m s)
include h

theorem test (t : DTest ι) (U)
    {p p' : DFace κ} (hp : p.Point) (V) (hp' : p'.Point) (V') :
    t.vol (d.freeze s hp V) U / s.factor p =
      t.vol (d.freeze s hp' V') U / s.factor p' := by
  obtain ⟨r,hr⟩ := h.bi.flip.test t U
  have e {q : DFace κ} (hq : q.Point) (W) :
      t.vol (d.freeze s hq W) U / s.factor q = r / s.scale := by
    have h' := hr ⟨q,hq.tiny⟩ W
    rw [BiRep.right_flip, left_bi] at h'
    rw [← t.vol_iso (h.toGrid.hasSections.splitLeftIso s hq W), h', hq.cap,
      DIso.factor, mul_div_mul_right _ _ q.b_pos.ne']
  exact (e hp V).trans (e hp' V').symm

theorem frozen_eq (U) {p : DFace κ} (hp : p.Point) (V) :
    d.frozen s U = (d.freeze s hp V).rvol ⊥ U / s.factor p := by
  obtain ⟨r,hr⟩ := h.bi.flip.row U
  have e {q : DFace κ} (hq : q.Point) (W) :
      (d.freeze s hq W).rvol ⊥ U / s.factor q =
        r / s.scale / (⊥ : DFace ι).cap U := by
    have h' : ((d.bi s).flip.right ⟨⟨q,hq.tiny⟩,W⟩).vol ⊥ U =
        r * q.cap W :=
      hr.vol ⟨q,hq.tiny⟩ W
    rw [BiRep.right_flip, left_bi] at h'
    rw [rvol, div_right_comm, ← (h.toGrid.hasSections.splitLeftIso s hq W).vol_eq,
      h', hq.cap, DIso.factor, mul_div_mul_right _ _ q.b_pos.ne']
  rw [e hp V]
  exact e (DFace.point_coord.mpr (fun _ _ => zero_lt_one)) _

theorem vol_frozen (U) {p : DFace κ} (hp : p.Point) (V) :
    (d.freeze s hp V).vol ⊥ U =
      d.frozen s U * U.delta * s.factor p := by
  have e := h.frozen_eq U hp V
  rw [e, mul_right_comm, div_mul_cancel₀ _ (s.factor_positive p).ne']
  rw [← DFace.cap_bot]
  exact ((h.toGrid.freeze s hp V).rvol_mul_cap _ U).symm

theorem row (V) :
    (h.bi.ready.row V).Grid k (d.frozen s.swap V * V.delta * s.scale) := by
  obtain ⟨r,hr⟩ := h.bi.row V
  obtain ⟨p,hp⟩ := DFace.exists_point (ι := ι)
  have h' : ((d.bi s).right ⟨⟨p,hp.tiny⟩,0⟩).vol ⊥ V =
      r * p.cap 0 :=
    hr.vol ⟨p,hp.tiny⟩ 0
  rw [right_bi, ← splitLeft_swap,
    (h.toGrid.hasSections.splitLeftIso s.swap hp 0).vol_eq,
    h.swap.vol_frozen, DIso.factor, s.swap_scale, ← mul_assoc, hp.cap] at h'
  rw [mul_right_cancel₀ p.b_pos.ne' h']
  exact hr

/-- Comparison from sections to iterated sections is injective. -/
theorem split_injective (U V) : Function.Injective (h.bi.again.split U V) := by
  obtain ⟨p,hp⟩ := (⊥ : DFace ι).exists_large U
  obtain ⟨q,hq⟩ := (⊥ : DFace κ).exists_large V
  have hj := hp.join hq s
  rw [s.joinFace_bot, DFace.lift_bot] at hj
  intro x y e
  have e₁ := congrArg (h.bi.ready.ieval ⟨p,hp.point.tiny⟩ ⟨q,hq.point.tiny⟩ U V) e
  rw [h.bi.again.ieval_split_apply, h.bi.again.ieval_split_apply] at e₁
  apply h.toGrid.eval_injective hj
  have hx := d.eval_sres_apply hj.le ⟨_,hj.point.tiny⟩ le_rfl (s.joinWidth U V)
  rw [← hx, ← hx, e₁]

theorem upper_swap (U V) :
    d.vol ⊥ (s.joinWidth U V) ≤
      d.frozen s.swap V * (s.joinWidth U V).delta := by
  refine (Obj.Hom.vol_le_of_injective (h.split_injective U V)).trans
    (((h.row V).vol_le ⊥ U).trans_eq ?_)
  rw [DFace.cap_bot, s.delta_joinWidth, mul_assoc _ V.delta,
    mul_comm V.delta s.scale, mul_assoc, mul_assoc s.scale, mul_comm V.delta]

theorem upper {U : DWidth ι} {V : DWidth κ} (hU : U.PD) (hV : V.PD) :
    d.rvol ⊥ (s.joinWidth U V) ≤ d.frozen s U := by
  rw [rvol, DFace.cap_bot, div_le_iff₀ (s.pd_joinWidth.mpr ⟨hU,hV⟩).delta_pos,
    ← s.swap_joinWidth]
  simpa only [s.swap_swap] using h.swap.upper_swap V U

end Rep.OnSplit

/-! ## Deficits -/

namespace Rep

variable {d D e : GDiag M ι C} {n : ℝ}

/-- Combined deficits cannot increase on passing to the outer terms. -/
theorem Grid.deficits (hd : d.Grid k n) (hD : D.Grid k m)
    {i : d ⟶ᵣ D} {π : D ⟶ᵣ e} (h : i.Short π) (f W) :
    d.deficit n f W + e.deficit (m-n) f W ≤ D.deficit m f W := by
  have he := Grid.of_short hd hD h
  rw [deficit, deficit, deficit, sub_add_sub_comm, ← add_mul, add_sub_cancel]
  exact sub_le_sub_left (hd.hasSections.vol_le_add hD.hasSections he.hasSections h.lexact f W) _

theorem Grid.deficit_sub (hd : d.Grid k n) (hD : D.Grid k m)
    {i : d ⟶ᵣ D} (hi : i.Injective) (f W) :
    d.deficit n f W ≤ D.deficit m f W :=
  le_trans (le_add_of_nonneg_right
      ((Grid.of_short hd hD hi.short_range).deficit_nonneg f W))
    (hd.deficits hD hi.short_range f W)

variable {P : DPairing ι}

omit [GridMassAPI] in
theorem Good.of_deficit (hD : D.Good k m P) (hd : d.Grid k n)
    (h : ∀ f W, d.deficit n f W ≤ D.deficit m f W) :
    d.Good k n P where
  toGrid := hd
  ortho f hf := fullAt_iff_deficit.mpr fun W =>
    (hd.deficit_nonneg f W).antisymm' ((h _ _).trans_eq
      (fullAt_iff_deficit.mp (hD.ortho f hf) W))
  grows W hW b ε hε := by
    obtain ⟨U,hU,e,r⟩ := hD.grows W hW b ε hε
    refine ⟨U,hU,e,?_⟩
    rw [rvol, DFace.cap_bot, lt_div_iff₀ hU.delta_pos,
      sub_mul, sub_lt_comm] at r ⊢
    have z := h ⊥ U
    rw [deficit, deficit, DFace.cap_bot] at z
    exact z.trans_lt r

theorem Good.both (hD : D.Good k m P) (hd : d.Grid k n)
    {i : d ⟶ᵣ D} {π : D ⟶ᵣ e} (h : i.Short π) :
    d.Good k n P ∧ e.Good k (m-n) P := by
  have he := Grid.of_short hd hD.toGrid h
  exact ⟨hD.of_deficit hd (hd.deficit_sub hD.toGrid h.lexact.left),
    hD.of_deficit he fun f W =>
      (le_add_of_nonneg_left (hd.deficit_nonneg f W)).trans
        (hd.deficits hD.toGrid h f W)⟩

end Rep
end OAI.NumberTheory.BSD.C05
