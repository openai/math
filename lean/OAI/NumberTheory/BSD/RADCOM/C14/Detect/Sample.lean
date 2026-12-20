module
public import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Readout
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Register
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

/-!
# Sampling interference

A small set of test cells suffices for successful detection, uniformly
over reference labels. Uses the shift symmetry of motion. And support
after projection by interpolation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Detect
open Sheet OAI.NumberTheory.HeckeWeil.AR

/-- Input to readout, before specifying sector data and small prices. -/
structure Setup (W : Coh) {I : Type} [Fintype I] (ray : I → ℤ)
    (G : Type) [AddCommGroup G] (η w : ℝ) where
  L : Lens W G
  M : Motion W G
  F : W.G.Back.Cut
  lens : L.Good ray w
  motion : M.Good
  contrast : Contrast L M η F
  u : G
  gain : η * W.r (M.B * L.V) + len F ≤
    len (F ⊔ M.X u * (W.H L.V).full)

namespace Setup

variable {W : Coh} {I : Type} [Fintype I] {ray : I → ℤ}
variable {G : Type} [AddCommGroup G] {η w : ℝ}
variable (d : Setup W ray G η w)

abbrev pair := d.M.B * d.L.V
abbrev whole := d.pair * d.L.Y
abbrev mass := W.r d.whole

abbrev line (b : G) := d.M.X b * (W.H d.L.V).full

def cell (t g : G) (i : I) :=
  d.line (d.u + ray i • (t+g)) * d.L.jet g

def beam (S : Finset G) (t : G) (i : I) :=
  S.sup fun g => d.cell t g i

abbrev shade := d.F * (W.H d.L.Y).full

variable (S : Finset G) (t : G)

def focus [Nonempty I] := Finset.univ.inf' Finset.univ_nonempty (d.beam S t)

def hit [Nonempty I] := d.focus S t ⊔ d.shade

theorem focus_le [Nonempty I] (i) : d.focus S t ≤ d.beam S t i :=
  Finset.inf'_le _ (Finset.mem_univ i)

section
variable [W.Metric] [W.TensorCompat]

theorem pair_ok : W.Register d.pair :=
  d.motion.register.mul d.lens.fst
theorem whole_ok : W.Register d.whole :=
  d.pair_ok.mul d.lens.snd

theorem pos : 0 < d.mass := d.whole_ok.pos
end

variable [BackAPI] [W.Strict]

theorem line_ok (b) : W.Regular d.pair (d.line b) :=
  (d.motion.regular b).mul d.lens.fst.bundle.regular_full

theorem cell_ok (g i) : W.Regular d.whole (d.cell t g i) :=
  (d.line_ok _).mul (d.lens.jet _)

theorem shade_ok : W.Regular d.whole d.shade :=
  d.contrast.regular.mul d.lens.snd.bundle.regular_full

theorem beam_le (i) : d.beam S t i ≤ (W.H d.whole).full :=
  Finset.sup_le fun _ _ => (d.cell_ok _ _ _).le

theorem focus_full [Nonempty I] : d.focus S t ≤ (W.H d.whole).full :=
  (d.focus_le S t (Classical.ofNonempty)).trans (d.beam_le ..)

theorem hit_full [Nonempty I] : d.hit S t ≤ (W.H d.whole).full :=
  sup_le (d.focus_full S t) d.shade_ok.le

theorem len_beam (i) : len (d.beam S t i) = len (d.beam S 0 i) := by
  obtain ⟨f,hf,iso,orbit⟩ := d.motion.orbit (ray i • t)
  have hf' := W.Harr_on hf
  let f' := W.Harr f * (W.H d.L.V).id
  let F := f' * (W.H d.L.Y).id
  have src' : f'.src = W.H d.pair := by
    rw [pair, W.H_mul]
    unfold f'; rw [Arr.src_mul, Ob.src_id, hf'.src]
  have src : F.src = W.H d.whole := by
    rw [whole, W.H_mul]
    unfold F; rw [Arr.src_mul, Ob.src_id, src']
  have e : F.map (d.beam S 0 i) = d.beam S t i := by
    rw [beam, beam, Arr.map_finset_sup]
    refine Finset.sup_congr rfl fun g _ => ?_
    rw [cell, cell, Arr.map_mul_id (by rw [src']; exact (d.line_ok _).le) (d.lens.jet _).le]
    unfold line f'
    rw [Arr.map_mul_id (by rw [hf'.src]; exact (d.motion.regular _).le) le_rfl, orbit,
      zero_add, smul_add, add_left_comm (ray i • t)]
  rw [← e]
  have mono : F.Mono := by unfold F f'; wt
  exact mono.len_map (by rw [src]; exact d.beam_le ..)

def total (d : Setup W ray G η w) (S : Finset G) :=
  ∑ i, len (d.beam S 0 i)

theorem total_le : d.total S ≤ Fintype.card I * d.mass := by
  have h i : len (d.beam S 0 i) ≤ d.mass := by
    simpa using len_mono (d.beam_le S 0 i)
  unfold total
  simpa using Finset.sum_le_card_nsmul _ _ _ (fun i (_ : i ∈ Finset.univ) => h i)

omit [BackAPI] in
private theorem gap_core {J : Type} {L : Type*} [ValLat L] {s : Finset J} (hs : s.Nonempty)
    (u v : J → L) :
    gap (s.inf' hs u) (s.inf' hs v) ≤ ∑ i ∈ s, gap (u i) (v i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons a s _ h ih =>
    rw [Finset.inf'_cons h, Finset.inf'_cons h, Finset.sum_cons]
    exact (gap_inf_le ..).trans (add_le_add le_rfl ih)

variable [Nonempty I]

theorem movement {D : Finset G} (h : S ⊆ D) :
    len (d.hit D t) - len (d.hit S t) ≤ d.total D - d.total S := by
  refine (sub_le_gap ..).trans ((gap_sup_right_le (d.focus D t) _ _).trans ?_)
  refine (gap_core ..).trans_eq ?_
  rw [total, total, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have le : d.beam S t i ≤ d.beam D t i :=
    Finset.sup_le fun _ h' => Finset.le_sup (f := fun g => d.cell t g i) (h h')
  rw [gap_of_ge le, len_beam, len_beam d S]

theorem gain_hit (mem : -t ∈ S) (hw : 0 < w) :
    η*w * d.mass + len d.F * W.r d.L.Y ≤ len (d.hit S t) := by
  have h : d.line d.u * d.L.jet (-t) ≤ d.focus S t := by
    refine Finset.le_inf' _ _ fun i _ => ?_
    have e : d.cell t (-t) i ≤ d.beam S t i := Finset.le_sup (f := fun g => d.cell t g i) mem
    simpa [cell] using e
  have g : η * W.r d.pair ≤ gap (d.line d.u) d.F := by
    rw [gap_eq_sup, sup_comm, le_sub_iff_add_le]
    exact d.gain
  have u := (d.line_ok d.u).le
  have j := (d.lens.jet (-t)).le
  have f := d.contrast.regular.le
  have z : gap (d.line d.u) d.F * len (d.L.jet (-t)) ≤
      gap (d.focus S t) d.shade := by
    apply le_trans _ (gap_mono_left h _)
    rw [← Cut.gap_mul_right u f j, gap_eq, gap_eq, shade,
      Cut.mul_inf_mul_cut u f j j, Cut.mul_inf_mul_cut u f j le_rfl,
      inf_idem, inf_of_le_left j]
  have b := (mul_le_mul g (d.lens.rank (-t)) (mul_pos hw d.lens.snd.pos).le
      (gap_nonneg ..)).trans z
  rw [gap_eq_sup, ← hit, shade, Cut.len_mul f le_rfl, Ob.len_full,
    W.rk_H, le_sub_iff_add_le] at b
  rw [mass, whole, W.r_mul d.pair, mul_mul_mul_comm η w]; exact b

/-- A small sample gives sufficient gain uniformly. -/
theorem sample [W.Metric] [W.TensorCompat] [Finite G] (he : 0 < η) (hw : 0 < w) :
    ∃ S : Finset G, (S.card : ℝ) ≤ Fintype.card I / (η*w/2) ∧
      ∀ t, len d.F * W.r d.L.Y + η*w/2 * d.mass ≤ len (d.hit S t) := by
  classical
  let := Fintype.ofFinite G
  let tax := η*w/2 * d.mass
  have hp : 0 < η*w/2 := by positivity
  obtain ⟨S,_,best⟩ := Finset.exists_max_image Finset.univ
    (fun S => d.total S - S.card * tax) Finset.univ_nonempty
  refine ⟨S,?_,?_⟩
  · have b := best ∅ (Finset.mem_univ _)
    rw [show d.total ∅ = 0 by simp [total, beam], Finset.card_empty,
      Nat.cast_zero, zero_mul, sub_zero, sub_nonneg] at b
    rw [le_div_iff₀ hp]
    exact le_of_mul_le_mul_right (by rw [mul_assoc]; exact b.trans (d.total_le _)) d.pos
  · intro t
    let D := insert (-t) S
    have g := d.gain_hit D t (Finset.mem_insert_self ..) hw
    have m := d.movement S t (D := D) (Finset.subset_insert ..)
    have c : (D.card : ℝ) ≤ S.card + 1 := by exact_mod_cast Finset.card_insert_le _ _
    have fee := mul_le_mul_of_nonneg_right c (mul_pos hp d.pos).le
    have b := best D (Finset.mem_univ _)
    unfold tax at b
    linarith only [g,m,b,fee]

/-! Support by interpolation. -/

omit [BackAPI] in
private theorem square
    {C : Sheet} [C.Tensor] [C.Rectangle] [C.FlatRects]
    {A B D Q : C.Ob} {p s} {H}
    (hp : p :ₒ A ⟶ Q) (hs : s :ₒ B ⟶ D)
    (k : (A.id * s).map H ≤ p.ker * D.full) :
    (p * B.id).map H ≤ Q.full * s.ker := by
  have flip : (Q.id * s) ⊚ (p * B.id) = (p * D.id) ⊚ (A.id * s) := by
    rwₒ [← Arr.comp_mul_comp, ← Arr.comp_mul_comp, Arr.id_comp, Arr.comp_id,
      Arr.comp_id, Arr.id_comp]
  rw [← Arr.ker_mul_id] at k
  rwₒ [← Arr.ker_id_mul, Arr.map_le_iff_inf_le_comap, ← Arr.ker_comp, flip, Arr.ker_comp]
  simpa [hp.src, hs.src] using (Arr.map_le_iff_inf_le_comap.mp k)

theorem support :
    ((W.H d.pair).proj d.F * (W.H d.L.Y).id).map (d.hit S t) ≤
      ((W.H d.pair).quot d.F).full * d.L.pocket t := by
  obtain ⟨D,s,P,hs,le,hp,sum,bind⟩ := d.lens.resolve d.u t
  refine le_trans (square (A := W.H d.pair) (by wt) hs ?_) (mul_le_mul' le_rfl le)
  rw [Ob.ker_proj d.contrast.regular.le, hit, Arr.map_sup]
  apply sup_le
  · have id : (W.H d.M.B).id :ₒ W.H d.M.B ⟶ W.H d.M.B := by wt
    rw [pair, W.H_mul, Ob.id_mul, mul_assoc, ← sum, Ob.mul_sumAll id hp]
    refine Ob.sumAll_map_le _ _ fun i => (Arr.map_mono _ (d.focus_le S t i)).trans ?_
    rw [beam, Arr.map_finset_sup]
    refine Finset.sup_le fun g _ => ?_
    rw [cell, line, mul_assoc, Arr.map_id_mul (d.motion.regular _).le
      (by rw [(hp i).src, Ob.full_mul]; exact mul_le_mul' le_rfl (d.lens.jet _).le)]
    refine (mul_le_mul' le_rfl (bind i g)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul' (d.contrast.trace _) le_rfl
  · rw [shade, Arr.map_id_mul d.contrast.regular.le (by rw [hs.src])]
    exact mul_le_mul' le_rfl (hs.tgt ▸ s.map_le_full _)

end Setup
end OAI.NumberTheory.BSD.RADCOM.C14.Detect
