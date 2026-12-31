module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scene
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Div
public import OAI.NumberTheory.Langlands.BlochKato.TP.RadPulse

/-! # Width and price transfer -/

@[expose] public section

noncomputable section

/-! ## Sampling Div -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable (D : Desk) (p : Needle)

theorem div_scene : Scene (D.div p) where
  reg := D.div_regular p
  compact I c s := by
    change D.E.Compact ((D.B.wire I c : Set D.R) ∩
      ((⨅ (J : Band) (_ : J.Pos), ((D.divRaw p).level J c s).comap (D.B.slice J)
        : AddSubgroup D.R) : Set D.R))
    apply D.stone.inter (D.B.wire_compact ..)
    exact D.stone.compact_iInf_add fun _ => D.stone.compact_iInf_add fun hj =>
      (D.stone.preimage D.stone (D.B.equiv_slice D.E _) (D.divRaw_compact p hj c s) :)

variable {D p} {c a : D.U} {s : ℝ}

theorem lower_ray_upper (hx : D.lo p.x c ≤ 0) (J : Band) :
    ∃ d, D.lo p.x d = J.lo * D.lo p.x c ∧ ∀ r ∈ J.range, r • c ≤ d := by
  refine ⟨J.lo • c + (J.hi-J.lo) • (c ⊔ 0), by simp [max_eq_right hx], fun r hr => ?_⟩
  rw [← sub_le_iff_le_add', ← sub_smul r J.lo c]
  exact (smul_le_smul_of_nonneg_left le_sup_left (sub_nonneg.mpr hr.1)).trans
    (smul_le_smul_of_nonneg_right (sub_le_sub hr.2 le_rfl) le_sup_right)

theorem trail_div (hx : D.lo p.x c ≤ 0) (hs : 0 ≤ s) (ha : D.lo p.x a = 0) :
    D.Trail (fun I => (D.div p).cone I c s)
      (fun J => panel (D.div p) J a (shot a c J) (J.lo • s)) := by
  intro I hi
  have k := D.trail_ray a c hi
  apply ((D.div_scene p).shadows hi hs a c).tracks_pull k ((D.div_regular p).family_le ..)
  refine Filter.Eventually.of_forall fun t x h => ?_
  rw [← D.B.mem_part.mp h.1.1]
  refine Band.Tree.gather_mem_of_every
    ((Band.Tree.gather_every (t.every k.part) h.2).mono fun J hj hr => ?_)
  have hs' := smul_nonneg J.lo_nonneg hs
  rw [panel_div (hi.mono hj) ha hs']
  obtain ⟨d,hd,hd'⟩ := lower_ray_upper hx J
  have hz := h.1.2 J hj d (J.lo • s) hd'
    (fun _ hr => (smul_le_smul_of_nonneg_right hr.1 hs).trans (le_posPart _))
  rw [D.mem_div p (hi.mono hj) hs',hd] at hz
  exact ⟨hr, by simpa [shot,ha] using hz.2⟩

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local

/-! ## Positive slice criterion -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
  [IsOrderedAddMonoid U] [PosSMulMono ℝ U] {B : Budget R U}
variable {S : Type} [AddCommGroup S] [Lattice S] [Module ℝ S]
  [IsOrderedAddMonoid S] [PosSMulMono ℝ S]
variable {F : Shape B S} {c d : U} {s : S}

theorem Shape.Regular.pass (h : F.Regular)
    {v : R} (hv : v ∈ B.family .unit (fun r => r • c))
    (hs : ∀ I : Band, I.Pos → B.slice I v ∈ F.cone I d s) :
    v ∈ F.cone .unit d s := by
  let e := (c-d)⁺
  have he : 0 ≤ e := posPart_nonneg _
  have ht : 0 ≤ s⁺ := posPart_nonneg _
  refine h.family_closed he ht (fun ε hε => ?_)
  obtain ⟨L,H,hsplit,hL⟩ := Band.split_at .unit ⟨le_min zero_le_one hε.le,min_le_left ..⟩
    (lt_min one_pos hε)
  have hp : H.Pos := by rw [Band.Pos,← hsplit.mid,hL]; exact lt_min one_pos hε
  rw [h.family_split hsplit,← B.mem_part.mp hv.1,B.slice_split hsplit]
  refine AddSubgroup.add_mem_sup ?_
    (h.family_mono le_rfl (fun _ _ => le_add_of_nonneg_right (smul_nonneg hε.le he))
      (fun _ _ => sub_le_self _ (smul_nonneg hε.le ht)) (hs H hp))
  have up : ∀ r ∈ L.range, 0 ≤ r ∧ r ≤ ε :=
    fun _ hr => ⟨L.lo_nonneg.trans hr.1,hr.2.trans (hL.trans_le (min_le_right ..))⟩
  rw [h.family_nonpos (fun r hr => sub_nonpos.mpr
    ((smul_le_smul_of_nonneg_left (le_posPart s) (up r hr).1).trans
      (smul_le_smul_of_nonneg_right (up r hr).2 ht)))]
  refine B.layer.family_mono le_rfl (fun r hr => ?_) (B.layer.slice_mem_family _ hv)
  rw [← sub_le_iff_le_add', ← smul_sub]
  exact (smul_le_smul_of_nonneg_left (le_posPart _) (up r hr).1).trans
    (smul_le_smul_of_nonneg_right (up r hr).2 he)

theorem Budget.pass_quiet (hc : B.Closed) {v : B.Trunc}
    (hv : v.val ∈ B.family .unit (fun r => r • c))
    (hs : ∀ I : Band, I.Pos → B.slice I v.val = 0) :
    v ∈ B.quiet := by
  have h := (Shape.flat_regular (S := ℝ) hc).pass (d := 0) (s := 0) hv
    (fun I hi => by rw [hs I hi]; exact AddSubgroup.zero_mem _)
  rw [Shape.cone,Shape.flat_family] at h
  simp only [smul_zero] at h
  refine ⟨(B.layer.family_le_level (fun _ _ => le_rfl) h).2,?_⟩
  intro a ha
  obtain ⟨L,H,hsplit,hL⟩ := Band.split_at .unit ⟨le_min zero_le_one ha.le,min_le_left ..⟩
    (lt_min one_pos ha)
  have hp : H.Pos := by rw [Band.Pos,← hsplit.mid,hL]; exact lt_min one_pos ha
  rw [← B.mem_part.mp hv.1,B.slice_split hsplit,hs H hp,add_zero]
  exact (B.below_slice L _).mono (hL.trans_le (min_le_right ..))

end OAI.NumberTheory.Langlands.BlochKato.TP

/-! ## Transfer sample inclusions to pulses -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable {G : Type*} [AddCommGroup G] {D : Desk}

/-- Pulse z passes tests described by samples Y(J).

This means:
* at least one ray bound,
* positive slices of the cells are in some groups tracked by Y.

Use this to transfer inclusions involving any finite number of tests
at different costs. -/
def Feed (z : Pulse D.B G) (Y : D.Pics) : Prop :=
  (∃ c, z ∈ D.B.pulse G c) ∧ ∃ X, D.Trail X Y ∧
    ∀ w : Label D.B.Trunc G, Color.of D.B.quiet w = z →
      ∀ i (I : Band), I.Pos → D.B.slice I (Label.cell w i).val ∈ X I

variable {z : Pulse D.B G} {Y Y' : D.Pics}

theorem Feed.meet (h : Feed z Y) (k : Feed z Y') :
    Feed z (fun I => Y I ⊓ Y' I) := by
  obtain ⟨hc,X,h,h'⟩ := h
  obtain ⟨-,X',k,k'⟩ := k
  exact ⟨hc,_,h.meet k, fun _ e _ _ hi => ⟨h' _ e _ _ hi,k' _ e _ _ hi⟩⟩

theorem Feed.fin {ι : Type*} (h : Feed z Y) {Y' : ι → D.Pics} (S : Finset ι)
    (k : ∀ i ∈ S, Feed z (Y' i)) :
    Feed z (fun J => Y J ⊓ ⨅ i ∈ S, Y' i J) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa
  | @insert i S hi ih =>
    rw [Finset.forall_mem_insert] at k
    simp_rw [Finset.iInf_insert, inf_left_comm (Y _) (Y' i _)]
    exact k.1.meet (ih k.2)

theorem Feed.vanish (h : Feed z Y) (kill : ∀ J : Band, J.Pos → Y J ≤ ⊥) : z = 0 := by
  obtain ⟨⟨c,hc⟩,X,h,h'⟩ := h
  obtain ⟨w,rfl⟩ := Color.of_surjective _ z
  exact Color.of_eq_zero.mpr (fun i => Budget.pass_quiet D.closed
    ((Budget.of_mem_pulse D.closed).mp hc i)
    (fun _ hi => h.le D.trail_bot hi kill (h' w rfl i _ hi)))

variable {S : Type} [AddCommGroup S] [Lattice S] [Module ℝ S]
  [IsOrderedAddMonoid S] [PosSMulMono ℝ S] {F : Shape D.B S}
variable {c : D.U} {s : S}

theorem feed_ray (hz : z ∈ D.B.pulse G c) (a : D.U) :
    Feed z (fun J => D.B.ribbon J a (shot a c J)) :=
  ⟨⟨c,hz⟩,_,D.trail_ray a c,by
    rintro w rfl i I _
    exact D.B.layer.slice_mem_family _ ((Budget.of_mem_pulse D.closed).mp hz i)⟩

theorem feed_shape (hf : F.Regular) (hz : z ∈ F.pulse G c s)
    (ht : D.Trail (fun I => F.cone I c s) Y) : Feed z Y :=
  ⟨⟨c,hf.pulse_le_budget _ _ _ hz⟩,_,ht,by
    rintro w rfl i I _
    exact hf.slice_mem_family _ (hf.of_mem_pulse.mp hz i)⟩

theorem Feed.into (h : Feed z Y) (hf : Scene F) (a : D.U) (hs : 0 ≤ s)
    (p : ∀ J : Band, J.Pos → Y J ≤ panel F J a (shot a c J) (J.lo • s)) :
    z ∈ F.pulse G c s := by
  obtain ⟨⟨d,hd⟩,X,h,h'⟩ := h
  obtain ⟨w,rfl⟩ := Color.of_surjective _ z
  exact hf.reg.of_mem_pulse.mpr (fun i => hf.reg.pass
    ((Budget.of_mem_pulse D.closed).mp hd i)
    (fun _ hi => h.scene hf hi hs p (h' w rfl i _ hi)))

theorem Feed.ray (h : Feed z Y) (a : D.U)
    (p : ∀ J : Band, J.Pos → Y J ≤ D.B.ribbon J a (shot a c J)) :
    z ∈ D.B.pulse G c := by
  have hf : Scene (D := D) (.flat D.B ℝ) :=
    ⟨Shape.flat_regular D.closed, fun _ _ _ => D.B.wire_compact ..⟩
  apply h.into hf a le_rfl
  intro J hj
  rw [smul_zero,panel_zero hf.reg]
  exact p J hj

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local

/-! ## Width and price transfer -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable (D : Desk) (x : Q)

/-- Absolute upper frequency on a cone, and actual width. -/
def roofline (c : D.U) := D.ref x + D.hi x c

def span (c : D.U) := D.ref x + D.wid x c

theorem span_eq (c) : D.span x c = D.roofline x c + D.lo x c := (add_assoc ..).symm

theorem span_add (c d) : D.span x (c+d) = D.span x c + D.wid x d := by
  simp [span,add_assoc]

theorem span_sub (c d) : D.span x (c-d) = D.span x c - D.wid x d := by
  rw [sub_eq_add_neg,span_add,map_neg,sub_eq_add_neg]

theorem roofline_add (c d) : D.roofline x (c+d) = D.roofline x c + D.hi x d := by
  simp [roofline,add_assoc]

variable {D x} {a c : D.U} {w : ℝ}

theorem Plate.shot_hi (h : D.Plate x a) (c J) :
    D.hi x (shot a c J) = J.lo * D.roofline x c := by
  simp [shot,h.hi,roofline,add_comm]

theorem Plate.shot_lo (h : D.Plate x a) (c J) :
    D.lo x (shot a c J) = J.lo * D.lo x c := by
  simp [shot,h.lo]

theorem Plate.shot_wid (h : D.Plate x a) (hw : D.span x c = w) (J) :
    D.wid x (shot a c J) = J.lo * w := by
  rw [wid_eq,h.shot_hi,h.shot_lo,← hw,span_eq,mul_add]

theorem shot_mono (a : D.U) {c d} (hc : c ≤ d) (J) :
    shot a c J ≤ shot a d J :=
  smul_le_smul_of_nonneg_left (sub_le_sub hc le_rfl) J.lo_nonneg

theorem shot_add (a c d : D.U) (J) :
    shot a (c+d) J = shot a c J + J.lo • d := by
  rw [shot,shot,add_sub_right_comm,smul_add]

theorem shot_sub (a c d : D.U) (J) :
    shot a (c-d) J = shot a c J - J.lo • d := by
  rw [sub_eq_add_neg,shot_add,smul_neg,sub_eq_add_neg]

theorem shot_fee (a c d : D.U) (w : ℝ) (J) :
    shot a (c + w • d) J = shot a c J + (J.lo*w) • d := by
  rw [shot_add,smul_smul]

variable (D)

/-- Inclusion of all positive rays at c in the given cone. -/
def Beam (c : D.U) {S : Type} [AddCommGroup S] [Lattice S] [Module ℝ S]
    (F : Shape D.B S) (d : D.U) (s : S) : Prop :=
  ∀ ⦃I : Band⦄, I.Pos → D.B.ray I c ≤ F.cone I d s

variable {D} {S : Type} [AddCommGroup S] [Lattice S] [Module ℝ S]
  [IsOrderedAddMonoid S] [PosSMulMono ℝ S]
variable {F : Shape D.B S} {d : D.U} {s : S}

theorem beam (hf : Scene F) (hs : 0 ≤ s) (a : D.U)
    (h : ∀ J : Band, J.Pos →
      D.B.ribbon J a (shot a c J) ≤ panel F J a (shot a d J) (J.lo • s)) :
    D.Beam c F d s :=
  fun _ hi => (D.trail_ray a c).scene hf hi hs h

theorem Beam.pass (h : D.Beam c F d s) (hf : F.Regular) :
    D.B.ray .unit c ≤ F.cone .unit d s :=
  fun _ hv => hf.pass hv fun _ hi => h hi (D.B.layer.slice_mem_family _ hv)

theorem Beam.pulse (h : D.Beam c F d s) (hf : F.Regular) {G : Type*} [AddCommGroup G] :
    D.B.pulse G c ≤ F.pulse G d s := by
  apply Shape.pulse_le
  rw [Shape.cone,Shape.flat_family]
  exact h.pass hf

theorem beam_exhaust (hf : Scene F) (hw : D.span x c = w) (h0 : 0 ≤ w) (hs : 0 ≤ s)
    {f : D.U}
    (h : Tariff F x.1 1 (D.top x + f) s) (k : Tariff F x.1 (X x.2) (D.top x + f) s) :
    D.Beam c F (c + w • f) (w • s) := by
  obtain ⟨a,hp⟩ := D.exists_plate x
  apply beam hf (smul_nonneg h0 hs) a
  intro J hj
  rw [shot_fee,smul_smul]
  have := exhaust hf.reg hj (hp.cuts hj) h k (mul_nonneg J.lo_nonneg h0) (hp.shot_wid hw J)
  rwa [smul_add,← add_assoc,sub_add_cancel] at this

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
