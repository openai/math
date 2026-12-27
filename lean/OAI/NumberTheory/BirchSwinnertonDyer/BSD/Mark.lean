module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Chamber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Crossings
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

/-! Marker scaling and cofinality. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Motion.Scale
open P4 Time P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable (S : Scale u v)

/-- Scale a marker. -/
def marker (a : Marker u) : Marker v :=
  (a.reindex S.idx S.lin).scale S.len.expLin S.len_nonneg

@[simp] lemma marker_pole (a : Marker u) :
    (S.marker a).pole = S.sc a.pole := rfl

lemma marker_apply (a : Marker u) (j : J) :
    S.marker a j = (S.place j).len • a (S.idx j) := rfl

lemma depth_marker (a : Marker u) :
    (S.marker a).depth = S.sc a.depth := (S.sc_mass_pole a.pole).symm

lemma marker_cut (a : Marker u) (U : I → Zone) :
    S.marker (a.cut U) = (S.marker a).cut (U ∘ S.idx) := by
  ext j (p|z)
  · simp [marker_apply,Marker.cut]
  · simp [marker_apply,Marker.cut,Zone.cut_inr]

variable {S}

lemma Proper.marker_far (h : S.Proper) :
    Filter.Tendsto S.marker (Marker.far u) (Marker.far v) := by
  refine Filter.tendsto_iff_forall_eventually_mem.mpr fun s hs => ?_
  obtain ⟨d,hd⟩ := Marker.eventually_far (p := fun x => x ∈ s) |>.mp hs
  obtain ⟨d',hle⟩ := h.cofinal d
  exact Marker.eventually_far.mpr ⟨d', fun a ha => hd _ (by
    rw [depth_marker]
    exact hle.trans (OrderHomClass.mono S.sc ha))⟩

lemma Proper.cofinal_lin (h : S.Proper) {A : J → ℝ} (ha : Lin v A) :
    ∃ L, Lin u L ∧ A ≤ L ∘ S.idx := by
  obtain ⟨C,_,hk⟩ := ha.mono h
  exact ⟨_, ((Lin.const u 1).add (Lin.refl u).abs).const_mul C, fun j =>
    le_of_abs_le (hk j)⟩


lemma Proper.cofinal_marker (h : S.Proper) (b : Marker v) :
    ∃ a : Marker u, b.pole ≤ (S.marker a).pole := by
  obtain ⟨_,hr,hb⟩ := b.radius
  obtain ⟨L,hl,he⟩ := h.cofinal_lin hr
  obtain ⟨_,hd,hB⟩ := b.ctrl.pole_bound
  obtain ⟨c,hc⟩ := h.cofinal ⟨_,hd⟩
  let a := (Marker.band hl.neg (hl.add (.const _ 1))).scale
    c.expLin.abs (fun _ => abs_nonneg _)
  refine ⟨a,fun j t => ?_⟩
  change b j t ≤ S.marker a j t
  rcases le_or_gt (b j t) 0 with h0 | h0
  · exact h0.trans ((S.marker a).nonneg _ _)
  cases t with
  | inl p => simp [b.anchor j p] at h0
  | inr z =>
    have hz : |z.t| ≤ L (S.idx j) :=
      (hb j z.t ⟨_,h0⟩).trans (he j)
    rw [marker_apply,Pole.smul_apply]
    unfold a
    simp only [Marker.scale,Marker.band,Pole.smul_apply,Pole.band_inr,Set.mem_Ico,
      ite_eq_left (And.intro (abs_le.mp hz).1 (lt_add_of_le_of_pos (le_of_abs_le hz) one_pos)),
      mul_one]
    exact ((le_of_abs_le ((hB j).depth _)).trans (hc j)).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (S.place j).len_pos.le)

end BSD.P6.Motion.Scale

namespace BSD.P4.Context.Covers
open Time P2 P6 Motion

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s : Finset ℝ} {I : Type} {u : I → ℝ}
variable (h : C.Covers G s)

abbrev mark (a : Marker u) : Marker (h.wx u).b.u :=
  (Scale.cab u k).marker a

lemma markOK (a : Marker u) (x : ↥s) :
    h.CutOK ((h.mark a).atCut x) := by
  refine ⟨unaryCut x ⟨a.pole,a.pole_nonneg⟩, Subtype.ext ?_⟩
  change (h.tm u).lin (.unary x a.pole) = _
  rw [h.tm_lin,Scale.lin_unary]
  rfl

lemma mark_far :
    Filter.Tendsto (h.mark (u := u)) (Marker.far u) (Marker.far _) :=
  (Scale.proper_cab u k).marker_far

lemma cofinal_mark (b : Marker (h.wx u).b.u) :
    ∃ a : Marker u, b.pole ≤ (h.mark a).pole :=
  (Scale.proper_cab u k).cofinal_marker b

end BSD.P4.Context.Covers

end OAI.NumberTheory.BirchSwinnertonDyer
