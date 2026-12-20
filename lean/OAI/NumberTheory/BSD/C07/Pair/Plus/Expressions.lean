module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.CoupledWindow
public import OAI.NumberTheory.BSD.C07.Pair.BoardAPI
import OAI.NumberTheory.BSD.C07.Payload.BoardRates
import OAI.NumberTheory.BSD.C07.Pair.Plus.Frame
import OAI.NumberTheory.BSD.C07.Pair.Plus.Cap
import OAI.NumberTheory.BSD.C14.Dual.Tensor

/-!
# Expressions for coupled cones

Assume liftability of seed families (slots, single packets).
The frame on all coupled axes gives displays for rectangle
expressions (including the box-slot restriction). Then

* Γ via primal meet over simultaneous corners;
* single Δ as a one-pair Γ;
* simultaneous Δ via primal finite join.

The length criteria are applied on the full fitted tail above
a given fitted width, using separate affinity by the rate laws.
Specialization for pointwise expressions is the Board theorem,
under harmonic caps that hold on that whole tail.
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07.Coupled.Valid.Seeds

variable [RFClosed] [AmbientAPI]
variable {S : ArithSys} {E G : Geo} {cv ch : Color}
variable {κ η : Type} [Finite κ] [Finite η] {Y Z J : Scope}
variable {C : Coupled S E G cv ch κ η Y Z J} {h : C.Valid}
variable {m : PktMode} {r K : ℝ}
variable {a : κ → ℚ} {c : η → ℚ}

private theorem above {b d} (hx : h.window.Above (a,c) (b,d)) : C.Fit b d :=
  hx.fit

private theorem affine {R : (κ → ℚ) → (η → ℚ) → ℝ}
    (hr : RateAffine R) :
    h.window.Affine (a,c) (fun x => R x.1 x.2) := by
  apply h.affine
  constructor
  · intro b d hx y
    obtain ⟨u,v,e⟩ := hr.left (above hx).vert.pos (above hx).horiz (C.view.e y)
    exact ⟨u,v,fun _ hy s => e _ s ((above hy).vert.pos _)⟩
  · intro b d hx j
    obtain ⟨u,v,e⟩ := hr.right (above hx).vert.pos (above hx).horiz j
    exact ⟨u,v,fun _ hy s => e _ s ((above hy).horiz _)⟩

omit [RFClosed] [AmbientAPI] in
private theorem width_sum (a : κ → ℚ) (c : η → ℚ) :
    widthProd (Sum.elim a c) = widthProd a * widthProd c := by
  let := Fintype.ofFinite κ
  let := Fintype.ofFinite η
  rw [widthProd_eq, widthProd_eq, widthProd_eq, Fintype.prod_sum_type]
  rfl

omit [AmbientAPI] in
private theorem axis_frame (hf : C.Fit a c) {ι : Type} {i : ι → κ}
    (hi : Function.Injective i) :
    m.Frame (C.board a c).a (fun t => .axis (i t)) :=
  .axes m (Herm.isDiag_diag _) hf.herm_pd ⟨i,hi⟩

omit [AmbientAPI] in
private theorem slot_out {b : Box} (hb : ¬ b ≤ C.B) :
    (C.board a c).slot b = ⊥ := by
  rw [Board.slot, BDiag.slotCut, dite_eq_right hb, DCut.bot_tens]

variable [BoardAPI] [LexRedAPI] (seed : h.Seeds) (hp : C.pkt.Valid m r K)

private def frame : h.window.Frame (κ ⊕ η) where
  width x := Sum.elim x.1 x.2
  mono ha hx := by
    obtain ⟨hl,hr⟩ := h.above_le ha hx
    rintro (i|j)
    · exact hl i
    · exact hr j
  axis t := by
    obtain ⟨y,rfl⟩ | ⟨j,rfl⟩ := h.axes t
    · refine ⟨.inl (C.view.e y), fun _ _ => (h.join_yin y).symm, ?_⟩
      rintro ⟨_,_⟩ ⟨_,_⟩ hx hy s
      obtain ⟨p,rfl⟩ := h.unstep_y hx hy s
      rintro (i|_) ne
      · exact p i (ne_of_apply_ne _ ne)
      · rfl
    · refine ⟨.inr j, fun _ _ => (h.join_jin j).symm, ?_⟩
      rintro ⟨_,_⟩ ⟨_,_⟩ hx hy s
      obtain ⟨p,rfl⟩ := h.unstep_z hx hy s
      rintro (_|k) ne
      · rfl
      · exact p k (ne_of_apply_ne _ ne)
  pkt i g d x := Sum.elim
    (fun j => (C.board x.1 x.2).v (.axis j) g d)
    (fun j => (C.board x.1 x.2).h j g d) i
  cut := Sum.elim C.v C.h
  lifts := by
    rintro (i|j)
    · exact seed.v i
    · exact seed.h' j
  reads := by
    rintro (i|j) g d
    · exact h.reads_ofBoard (fun b d' => (C.board b d').v (.axis i) g d) (seed.v i g d)
    · exact h.reads_ofBoard (fun b d' => (C.board b d').h j g d) (seed.h' j g d)
  rank := by
    refine ⟨r * C.B.m, fun x (hx : C.Fit x.1 x.2) => ?_⟩
    refine (hp.rank_board C.B C.w hx.vert.pos hx.horiz).trans ?_
    rw [width_sum, mul_right_comm]
  primes := goodPrimes G
  env := S.goodEnv G
  good _ := id
  span x := Sum.elim (fun i => (C.board x.1 x.2).span (.axis i)) (fun j => x.2 j)
  span_eq hx := by
    rintro (i|j)
    · exact Fit.span_axis hx i
    · rfl
  law hx := by
    rintro (i|j)
    · exact (Fit.board hx hp).vLocal (m.column_axis i)
    · exact (Fit.board hx hp).hLocal j
  comm hx := by
    have b := (Fit.board hx hp).laws
    rintro (i|i) (j|j) ne
    · exact b.vv (axis_frame hx Function.injective_id) (ne_of_apply_ne _ ne)
    · exact b.vh (m.column_axis i) j
    · exact (b.vh (m.column_axis j) i).symm
    · exact b.hh (ne_of_apply_ne _ ne)

private theorem fresh_slot (b : Box) :
    (seed.frame hp).Fresh (a,c) (fun x => (C.board x.1 x.2).slot b) Set.univ := by
  by_cases hb : b ≤ C.B
  · obtain ⟨t,rank⟩ := (seed.frame hp).rank
    apply (seed.frame hp).fresh (t * (b.m / C.B.m))
    · intro x hx
      refine (((above hx).board hp).len_slot (S.A.genPoint_good _) hb).trans ?_
      exact (congrArg (· * (b.m / C.B.m)) (rank x hx.fit)).trans (mul_right_comm ..)
    · intro x hx
      have law := ((above hx).board hp).laws
      rintro (i|j)
      · exact law.slot_v (m.column_axis i) hb
      · exact law.slot_h j hb
  · simp_rw [slot_out hb]
    exact (seed.frame hp).fresh 0 (fun _ _ => by rw [zero_mul]; exact len_bot)
      (fun _ _ _ => Panel.stable_bot _)

variable [LexLength]

include seed hp

private theorem shows_slot (b : Box) :
    h.window.Shows (a,c) (C.slot b) (fun x => (C.board x.1 x.2).slot b) :=
  (seed.slot b).shows (h.reads_ofBoard _ (seed.slot b)) (seed.fresh_slot hp b).rate

variable [LexJoin] (hf : C.Fit a c)
include hf

section
variable {ι : Type} [Fintype ι] {i : ι → κ} {j : ι → η}
variable (hi : Function.Injective i) (hj : Function.Injective j)
variable (τ : ι → Dyad) {l e : ℝ} (hl : C.B.band.upper ≤ l)
variable (he : ∀ t, e ≤ C.cap a c (i t) (j t))

include hi hj hl he

private theorem shows_corner (p : ConeIdx ι Dyad C.B l e) :
    h.window.Shows (a,c) (C.corner i j τ p)
      (fun x => (C.board x.1 x.2).slot p.b ⊓ ⨅ t,
        (C.board x.1 x.2).rect (.axis (i t)) (j t) (τ t) (p.g t) (p.d t) (p.k t)) := by
  have hd t := hf.cone_lt (C.B.band.upper_pos.le.trans hl) (he t) p t
  have k := (seed.frame hp).rectangle (a := (a,c)) hf
    (seed.fresh_slot hp p.b) (seed.shows_slot hp p.b)
    (Sum.map_injective.mpr ⟨hi,hj⟩) (Sum.elim p.g (fun t => p.g t + τ t))
    (d := Sum.elim p.d p.k)
    (by rintro (t|t); exact (hd t).1.le; exact (hd t).2.le)
  simp only [iSup_sum, iInf_sum, ← iSup_sup_eq, ← iInf_inf_eq] at k
  exact k

private theorem shows_cone :
    h.window.Shows (a,c) (C.cone i j τ l e)
      (fun x => (C.board x.1 x.2).cone (fun t => .axis (i t)) j τ l e) := by
  have cap x (hx : h.window.Above (a,c) x) t :
      e ≤ C.cap x.1 x.2 (i t) (j t) :=
    (he t).trans (hf.cap_mono (h.above_le hf hx).1 (h.above_le hf hx).2 _ _)
  have hr := affine (a := a) (c := c) (h := h)
    ((RateAffine.cone C.B l e hi hj).const_mul r)
  have k := seed.shows_corner hp hf hi hj τ hl he
  have rate : h.window.Rate (a,c)
      (fun x => (C.board x.1 x.2).cone (fun t => .axis (i t)) j τ l e) := by
    refine hr.congr fun x hx => ?_
    exact (hp.rate_cone C.B C.w (above hx).vert.pos (above hx).horiz hi hj τ hl (cap x hx)).length.symm
  refine Window.Shows.iInf (w := h.window) (a := (a,c))
    (T := fun (p : ConeIdx ι Dyad C.B l e) x =>
      (C.board x.1 x.2).slot p.b ⊓ ⨅ t,
        (C.board x.1 x.2).rect (.axis (i t)) (j t) (τ t) (p.g t) (p.d t) (p.k t))
    (Z := C.corner i j τ) k rate ?_
  intro x hx P hP
  have ht := (above hx).board hp
  have hu := axis_frame (m := m) (above hx) hi
  refine (ht.dspec_cone hP hu hj τ hl (fun t => (cap x hx t).trans_eq
    ((above hx).crit _ _).symm)).trans ?_
  unfold Board.coneAt coneCut
  refine iSup_congr fun p => ?_
  exact (ht.dspec_slot_rects hP hu hj p.sub τ p.g p.d p.k).symm

end

private theorem shows_diag (i : κ) (j : η) (τ : Dyad)
    {l e : ℝ} (hl : C.B.band.upper ≤ l) (he : e ≤ C.cap a c i j) :
    h.window.Shows (a,c) (C.diag i j τ l e)
      (fun x => (C.board x.1 x.2).diag (.axis i) j τ l e) := by
  have q := seed.shows_cone hp hf (ι := Unit) (i := fun _ => i) (j := fun _ => j)
    (fun _ _ _ => Subsingleton.elim ..) (fun _ _ _ => Subsingleton.elim ..)
    (fun _ => τ) hl (fun _ => he)
  rw [C.cone_single _ _ _ _ _ ()] at q
  simp only [Board.cone_def, coneCut_eq_diagCut ()] at q
  exact q

private theorem shows_diags {ι : Type} [Finite ι] {i : ι → κ} {j : ι → η}
    (hi : Function.Injective i) (hj : Function.Injective j) (τ : ι → Dyad)
    {l e : ι → ℝ} (hl : ∀ t, C.B.band.upper ≤ l t)
    (he : ∀ t, e t ≤ C.cap a c (i t) (j t)) :
    h.window.Shows (a,c) (C.diags i j τ l e)
      (fun x => (C.board x.1 x.2).diags (fun t => .axis (i t)) j τ l e) := by
  have cap x (hx : h.window.Above (a,c) x) t :
      e t ≤ C.cap x.1 x.2 (i t) (j t) :=
    (he t).trans (hf.cap_mono (h.above_le hf hx).1 (h.above_le hf hx).2 _ _)
  let := Fintype.ofFinite ι
  have hr := affine (a := a) (c := c) (h := h)
    ((RateAffine.diags C.B l e hi hj).const_mul r)
  have rate : h.window.Rate (a,c)
      (fun x => (C.board x.1 x.2).diags (fun t => .axis (i t)) j τ l e) := by
    refine hr.congr fun x hx => ?_
    exact (hp.rate_diags C.B C.w (above hx).vert.pos (above hx).horiz hi hj τ hl (cap x hx)).length.symm
  refine Window.Shows.iSup (w := h.window) (a := (a,c))
    (T := fun t x => (C.board x.1 x.2).diag (.axis (i t)) (j t) (τ t) (l t) (e t))
    (Z := fun t => C.diag (i t) (j t) (τ t) (l t) (e t))
    (fun t => seed.shows_diag hp hf _ _ _ (hl t) (he t)) rate ?_
  intro x hx P hP
  have ht := (above hx).board hp
  have hu := axis_frame (m := m) (above hx) hi
  have crit t := (cap x hx t).trans_eq ((above hx).crit _ _).symm
  refine (ht.dspec_diags hP hu hj τ hl crit).trans ?_
  unfold Board.diagsAt
  refine iInf_congr fun t => ?_
  exact (ht.dspec_diag hP (hu.column t) _ _ (hl t) (crit t)).symm

omit hp in
public theorem cutLaw : C.CutLaw a c := by
  obtain ⟨_,_,_,hv⟩ := h.packet
  have hx : h.window.fit (a,c) := hf
  let f := seed.frame hv
  exact {
    slot := fun b => (seed.shows_slot hv (a := a) (c := c) b).here hx
    v := fun i g _ hd => (f.single hx (.inl i) g hd).here hx
    h := fun j g _ hk => (f.single hx (.inr j) g hk).here hx
    rect := fun i j τ g _ _ hd hk =>
      (f.double hx (i := .inl i) (j := .inr j) (by simp) g (g+τ) hd hk).here hx
    diag := fun i j τ _ _ hl he => (seed.shows_diag hv hf i j τ hl he).here hx
    diags := fun hi hj τ _ _ hl he => (seed.shows_diags hv hf hi hj τ hl he).here hx
    corner := fun hi hj τ _ _ hl he p => (seed.shows_corner hv hf hi hj τ hl he p).here hx
    cone := fun hi hj τ _ _ hl he => (seed.shows_cone hv hf hi hj τ hl he).here hx
  }

end OAI.NumberTheory.BSD.C07.Coupled.Valid.Seeds
