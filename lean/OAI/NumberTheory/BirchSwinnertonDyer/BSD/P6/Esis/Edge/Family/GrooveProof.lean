module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Family.Stave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CrossChart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene

/-!
# Grooves via incidences on the edges
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge

open CategoryTheory BSD.Common BSD.Plate
open scoped BSD.Common.Analytic Real

namespace Family

variable {D t : ℕ} [NeZero D]
variable {X : QP ℚ} {b : Book D t (X.scene here)}
variable (fam : Family X b)

variable {fam} (h : fam.Grooved)
open Filter _root_.Topology Topology

namespace Grooved

/-! ### Tangency and transversality -/

/-- Directions not moving a flat torus coordinate are tangent to its cut. -/
lemma tangent (v P M) {x : Plane t} (hx : 0 < x.1.im)
    (hz : (h.cut v P).Zero (a := here) (b.ch M x))
    (d : Plane t) (hd : join v d = 0) :
    hz.diff ((flat t).D (X.scene here).toStage (b.ch M) x d) = 0 := by
  let C := h.cut v P
  obtain ⟨A,ha,_,⟨f⟩⟩ := C.L.exists_frame_chart_le
    (V := ⊤) (p := X.space.support (b.ch M x)) trivial
  rw [← A.contains_iff] at ha
  have hf := b.smoothAt M hx
  have hg := (A.holAt_coord ha (C.equation f)).smooth
  apply (C.evalFrame f ha).coord.injective
  rw [hz.diff_dcoord, map_zero, ←A.dv_coord_apply,
    ←LinearMap.comp_apply, ←hf.dv_trans hg]
  let p (s : ℝ) := x + s • d
  have hp : HasDerivAt p d 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x
  have hp0 : p 0 = x := by simp [p]
  have hp' : Tendsto p (𝓝 0) (𝓝 x) := hp0 ▸ hp.continuousAt
  refine ((hf.trans hg).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hp hp0.symm).unique ?_
  refine (hasDerivAt_const _ (0 : ℂ)).congr_of_eventuallyEq ?_
  filter_upwards [hp'.eventually (near_high hx),
    hp'.eventually (hf.continuousAt.eventually (A.eventually_contains ha))]
    with s hs has
  refine (C.zero_coord f has).mp ((h.zeros _ _ _ _ hs).mpr ?_)
  simp [p, tracePt_add, (h.zeros _ _ _ _ hx).mp hz, hd]

lemma crossAt (ht : 0 < t) (P : Fin (t+1) → Polar.Tile D) (M) {x : Plane t}
    (hx : 0 < x.1.im) (j : Fin (t+1))
    (hj : tracePt (arc t j) (P j) M x ≠ 0) :
    CrossAt (a := here) (fun i => h.cut (arc t i) (P i)) (b.ch M x) := by
  let C (i) := h.cut (arc t i) (P i)
  let F := (flat t).D (X.scene here).toStage (b.ch M) x
  have hF : Function.Surjective F :=
    (b.local_ch M x hx).choose_spec.bijective.2
  intro w
  have lift (i) : ∃ d : Plane t, ∀ hz : (C i).Zero (a := here) (b.ch M x),
      hz.diff (F d) = w i := by
    by_cases hz : (C i).Zero (a := here) (b.ch M x)
    · obtain ⟨v,hv⟩ := (h.regular _ _ (arc_ne_zero ht i)).diff_surjective hz (w i)
      obtain ⟨d,rfl⟩ := hF v
      exact ⟨d, fun _ => hv⟩
    · exact ⟨0,fun hz' => False.elim (hz hz')⟩
  choose d hd using lift
  obtain ⟨r,hr⟩ := arc_prescribe j (fun i => join (arc t i) (d i))
  refine ⟨F (0,mkF r), fun i hz => ?_⟩
  have hij : i ≠ j := by
    rintro rfl
    exact hj ((h.zeros _ _ _ _ hx).mp hz)
  rw [← hd i hz, ← sub_eq_zero, ← map_sub]
  erw [← map_sub F]
  apply h.tangent _ _ _ hx hz
  rw [map_sub, sub_eq_zero, join_apply]
  simp only [row_mkF]
  exact hr i hij

/-! ### The chosen cuts -/

variable (a : Token D t)

/-- Shifts along the axis for the positive and negative sides. First pair:
W at wire-h, second pair: inverse W at wire. Slots in this order. -/
def slot (j : Fin (t+1)) (s : Seat) : Polar.Tile D :=
  let p := a.offset j
  let q := p - a.h
  if s.1 then ![q, q, p - a.h, p + a.h] s.2 else ![q - a.h, q + a.h, p, p] s.2

omit [NeZero D] in
lemma slot_offset (j s) :
    ∃ n : ZMod D, slot a j s = a.offset j - n • a.h := by
  obtain ⟨b,i⟩ := s
  cases b
  · use ![2,0,0,0] i
    fin_cases i <;> simp [slot, two_smul, sub_sub]
  · use ![1,1,1,-1] i
    fin_cases i <;> simp [slot]

def leg (j) (s) := h.cut (arc t j) (slot a j s)

lemma cross (ht : 0 < t) (s : Fin (t+1) → Seat) : Cross (fun j => h.leg a j (s j)) := by
  rw [Cross.iff_ac here]
  intro y
  obtain ⟨M,x,hx,rfl⟩ := b.onto y
  choose n hn using (fun j => slot_offset a j (s j))
  obtain ⟨j,hj⟩ := not_forall.mp (a.not_all M (positions x.2) n)
  refine h.crossAt ht (fun i => slot a i (s i)) M hx j ?_
  rw [hn, tracePt, map_sub, ←add_sub_assoc]
  exact sub_ne_zero.mpr hj

lemma reflect (ht : 0 < t) (j s) :
    ∃ g, g*g=1 ∧ Swirl.sign g = -1 ∧
        ∀ x, (h.leg a j s).Zero x → (fam.spin g).pt here x = x := by
  obtain ⟨g,hg,sg,hr⟩ := arc_reflect ht j (-(slot a j s))
  refine ⟨g,hg,sg, fun y => ?_⟩
  obtain ⟨M,⟨z,x⟩,hz,rfl⟩ := b.onto y
  intro h0
  refine fam.spin_ch g M hz (hr M (positions x) ?_).symm
  rw [map_neg, ←add_eq_zero_iff_eq_neg]
  exact (h.zeros _ _ M (z,x) hz).mp h0

lemma away (ht : 0 < t) (j s y) :
    ¬(h.leg a j s).Zero (fam.enter.pt here y) := by
  obtain ⟨g,_,sg,hg⟩ := h.reflect a ht j s
  exact fun he => (fam.enter_range _).mp ⟨y,rfl⟩ g sg (hg _ he)

lemma persist (j s g M) (τ σ : ℂ) (x) (hτ : 0 < τ.im) (hσ : 0 < σ.im) :
    (h.leg a j s).Zero ((fam.spin g).pt here (b.ch M (τ,x))) →
    (h.leg a j s).Zero ((fam.spin g).pt here (b.ch M (σ,x))) := by
  obtain ⟨y,hy⟩ := positions_surjective (g.apply M (positions x))
  rw [fam.spin_ch g M hτ hy, fam.spin_ch g M hσ hy, leg,
      h.zeros _ _ M _ hτ, h.zeros _ _ M _ hσ]
  exact id

/-! ### Identifying the two sides -/

def chord (j) (k) :
    (duet (h.leg a j) k false).L.Iso (duet (h.leg a j) k true).L := by
  cases k
  · exact h.iso (arc t j) (a.offset j - a.h) a.k
  · exact (h.iso (arc t j) (a.offset j) a.k).symm

private lemma invertChord {X : Sch ℚ} {C D : Cut X} {f : C.L.Iso D.L}
    {x : X.pt here} {w : ℂ}
    (h : f.app x (C.s.app x) = w • D.s.app x) (hw : w ≠ 0) :
    f.symm.app x (D.s.app x) = w⁻¹ • C.s.app x := by
  apply (f.app x).injective
  rw [map_smul, h, inv_smul_smul₀ hw, f.symm_app, LinearEquiv.apply_symm_apply]

lemma chord_spec (j y) :
    ∃ f : Bool → ℂ,
      ufn (fam.unit a j) y = f false * f true ∧
      ∀ k, let x := fam.enter.pt here y
        (h.chord a j k).app x ((duet (h.leg a j) k false).s.app x) =
          f k • (duet (h.leg a j) k true).s.app x := by
  obtain ⟨M,x,hx,he⟩ := b.onto (fam.enter.pt here y)
  have bright := fam.enter_bright a.big hx he.symm
  have hf := a.wire_ord bright j
  have e : tracePt (arc t j) (a.offset j - a.h) M x =
      a.wire M (positions x.2) j - spot M a.h := by
    simp [tracePt, Token.wire, add_sub_assoc]
  have hp := h.iso_spec (arc t j) (a.offset j - a.h) a.k M x hx
    (by rw [e]; exact a.wire_ord' bright j)
  rw [fam.unit_ch a j hx he.symm, ← e, ← he]
  let w (p) := fam.W a.k M x.1 (tracePt (arc t j) p M x)
  refine ⟨fun k => if k then (w (a.offset j))⁻¹ else w (a.offset j - a.h),
    div_eq_mul_inv _ _, ?_⟩
  intro k
  cases k
  · exact hp
  · exact invertChord (h.iso_spec (arc t j) (a.offset j) a.k M x hx hf)
      ((fam.frame _ _).ne_zero hx hf)

end Grooved

theorem grooveTheorem (fam : Family X b) (ht : 0 < t) (h : fam.Grooved) (a : Token D t) :
    Nonempty (fam.Groove a) :=
  ⟨⟨h.leg a, h.away a ht, h.cross a ht, h.reflect a ht, h.persist a, h.chord a, h.chord_spec a⟩⟩

end Family

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge
