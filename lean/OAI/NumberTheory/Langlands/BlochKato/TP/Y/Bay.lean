module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Eddy
public import OAI.NumberTheory.Langlands.BlochKato.TP.Measured
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Force
public import OAI.NumberTheory.Langlands.BlochKato.TP.Band.Mass
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum.Algebra
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone

/-!
# Releasing the glued cap on a band
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Cap Shape Projector ED

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {B : Budget R U}

variable (E : Point) [Module E.R R] [B.toSpectrum.Resonates E] [B.FiniteLength E]

/-- Geometry for a band charge. Reach for wall-sector interpolation,
tax to drop the wall conditions at shorter depth than C's. -/
structure Bay {ι : Type} (X : Shape B ℝ) (C : ι → Shape B ℝ) (d f : U) (S V : ℝ) : Prop where
  reach (c : Rim) :
    let w := d + (1/S) • f
    ∀ v, (∀ i, v i ∈ B.ray c.band w) →
      Projector.Clock.Interpolates (B.ray c.band w) (fun i => (C i).cone c.band w 1) v
  tax (I : Band) (hi : I.Pos) :
    let w := d + (2/S) • f
    ∀ y, (∀ i, y ∈ (C i).cone I w (1-1/S)) →
      E.Force (V * (40 * I.mass 0 / S)) (fun m => m • y ∈ X.cone I w 2)

namespace Bay

variable {X : Shape B ℝ} {d e f : U} {x : B.Trunc}

private theorem river (hx : x.val ∈ B.ribbon .unit d f) (m : E.M) :
    (m • x).val ∈ B.ribbon .unit d f := by
  refine ⟨(m • x).property,fun I i q l => ?_⟩
  rw [B.val_smul, B.equiv_slice E]
  exact (B.wire_compact E I q).stable m (hx.2 I i q l)

variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
  (h : X.Regular) {a b : ℝ}
include h

private theorem low (r : Rim) (ha : 0 ≤ a) (le : 2*r.r ≤ b)
    (hx : x.val ∈ B.ribbon .unit (d+a • f) (b • f)) :
    x ∈ thru r (eddy X d f a b) := by
  change B.cut r.r x.val ∈ X.strip _ _ _ _ _
  apply h.family_mono (show Band.upto r.r r.pos ≤ .unit from ⟨le_rfl,r.le⟩)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  rw [h.family_nonpos, ← B.slice_upto r.r r.pos]
  · exact B.layer.slice_mem_family _ hx
  · intro v hv
    rw [smul_eq_mul]
    nlinarith [show 0 ≤ v from hv.1, show v ≤ r.r from hv.2]

private theorem lift (r : Rim) (hf : 0 ≤ f) (ha : 0 ≤ a)
    (hx : x.val ∈ B.ribbon .unit (d+a • f) (b • f))
    (I : Band) (pos : I.Pos) (le : 2*I.lo ≤ b) (hi : I.hi = r.r)
    (he : e ≤ d+a • f) (good : B.slice I x.val ∈ X.cone I e 2) :
    x ∈ thru r (eddy X d f a b) := by
  have sub : I ≤ .unit := ⟨I.lo_nonneg,hi.trans_le r.le⟩
  have hb : 0 ≤ b := by linarith [I.lo_nonneg]
  change B.clock.cut r.r x ∈ eddy X d f a b
  rw [← sub_add_cancel (B.clock.cut r.r x) (B.clock.cut I.lo x)]
  refine add_mem ?_ (low h ⟨I.lo,pos,?_⟩ ha le hx)
  · change B.cut r.r x.val - B.cut I.lo x.val ∈ X.strip _ _ _ _ _
    rw [← hi, ← B.slice_apply]
    refine h.family_mono sub ?_ ?_ good
    · exact fun _ hv => (smul_le_smul_of_nonneg_left he (I.lo_nonneg.trans hv.1)).trans
        (le_add_of_nonneg_right (smul_nonneg hb hf))
    · exact fun _ hv => (add_le_of_nonpos_right (neg_nonpos.mpr hb)).trans
        (smul_le_smul_of_nonneg_left (sub_le_self _ ha) (I.lo_nonneg.trans hv.1))
  · exact I.lo_le_hi.trans (hi.trans_le r.le)

private theorem high (I : Band) (de : d ≤ e)
    (hf : f ≤ I.lo • (e-d)) {l s : ℝ} (hs : 0 ≤ s) (hl : l ≤ I.lo * s)
    (hx : x ∈ pipe X d f l) :
    B.slice I x.val ∈ X.cone I e (1-s) :=
  h.family_mono le_rfl
    (fun _ hu => le_sub_iff_add_le'.mp (by
      rw [← smul_sub]
      exact hf.trans (smul_le_smul_of_nonneg_right hu.1 (sub_nonneg.mpr de))))
    (fun _ hu => by
      simp only [smul_eq_mul, mul_one, mul_sub]
      exact sub_le_sub_left (hl.trans (mul_le_mul_of_nonneg_right hu.1 hs)) _)
    (h.slice_mem_family _ hx)

variable [Algebra K0 R] [Quartic] [Package] [SMulCommClass K0 E.R R]

theorem charge {ι : Type} [Nonempty ι] {C : ι → Shape B ℝ} {A : Line B.Trunc}
    {S V δ span : ℝ} (hc : ∀ i, (C i).Regular)
    (hS : 2 ≤ S) (hV : 0 ≤ V) (hδ : 0 < δ) (hf : 0 ≤ f)
    (ha : 2/S ≤ a)
    (pass : ∀ i, Under (pipe (C i) d (δ • f) 0) A)
    (shape : Bay E X C d f S V) (r : Rim)
    (hs : 0 ≤ span) (width : Real.log r.r - Real.log (12*S^2*δ) ≤ span) :
    E.Force (V * (640*span/S)) (fun m =>
      Under (thru r (eddy X d f a (24*S^2*δ))) (map (B.onTrunc.actAlg E m) A)) := by
  have s : 0 < S := by linarith
  have f₀ : 0 ≤ δ • f := smul_nonneg hδ.le hf
  let e₁ := d + (1/S) • f
  let e₂ := d + (2/S) • f
  have d₁ : d ≤ e₁ := le_add_of_nonneg_right (smul_nonneg (by positivity) hf)
  have gap : e₂ - e₁ = (1/S) • f := by
    dsimp only [e₂,e₁]
    rw [show (2/S) = 1/S+1/S by ring, add_smul]
    abel
  have d₂ : e₁ ≤ e₂ := sub_nonneg.mp (gap ▸ smul_nonneg (by positivity) hf)
  let u := Classical.arbitrary ι
  have d₃ : e₂ ≤ d+a • f := add_le_add le_rfl (smul_le_smul_of_nonneg_right ha hf)
  have ha' : 0 ≤ a := le_trans (by positivity) ha
  have fine : 6*δ ≤ 24*S^2*δ := mul_le_mul_of_nonneg_right (by nlinarith) hδ.le
  rcases le_total r.r (12*S^2*δ) with big|small
  · obtain ⟨p,c,g⟩ := pass u
    refine (Point.Force.zero (fun m => ⟨_,c.map _,fun i j =>
      low h r ha' (by linarith) (river E (B.ribbon_mono le_rfl (d₁.trans (d₂.trans d₃))
        (smul_le_smul_of_nonneg_right (by linarith) hf) (pipe_ribbon (hc u) (g i j))) m)⟩)
      ).mono (by positivity)
  have pos : 0 < 12*S^2*δ := by positivity
  let I : Band := ⟨_,_,pos.le,small,r.pos⟩
  have cost : 6*S*δ ≤ I.lo := mul_le_mul_of_nonneg_right (by nlinarith) hδ.le
  let c : Rim := ⟨_,by positivity,cost.trans (small.trans r.le)⟩
  have eq : (6*δ) • f = c.r • (1/S) • f := by
    change _ = (6*S*δ) • _
    rw [smul_smul]
    congr 1
    field_simp
  have money : (6:ℝ) • δ • f ≤ c.r • (e₁-d) := by
    simpa only [smul_smul (6:ℝ),e₁,add_sub_cancel_left] using eq.le
  obtain ⟨p,cap,budget⟩ := ferry c hc d₁ f₀ money pass (shape.reach c)
  rw [smul_smul] at budget
  have cash : (6*δ) • f ≤ I.lo • (e₂-e₁) := by
    rw [gap,eq]
    exact smul_le_smul_of_nonneg_right cost (smul_nonneg (by positivity) hf)
  have dilute : 2*c.r ≤ I.lo*(1/S) := by
    change 2*(6*S*δ) ≤ 12*S^2*δ*(1/S)
    apply le_of_eq
    field_simp
    ring
  have force := Point.Force.pi fun i => Point.Force.pi fun j =>
    shape.tax I pos _ (fun k => high (hc k) I d₂ cash (by positivity) dilute (budget k i j))
  norm_num [Vec] at force
  have mass : I.mass 0 ≤ span := by
    rw [Band.mass_zero (I := I) pos]
    exact width
  refine (force.mono (show _ ≤ V * (640*span/S) by
    calc
      _ = V * (640 * I.mass 0 / S) := by ring
      _ ≤ _ := by gcongr)).imp (fun m hm => ⟨_,cap.map _,fun i j =>
        lift h r hf ha' (river E (B.ribbon_mono le_rfl (d₂.trans d₃)
          (smul_le_smul_of_nonneg_right fine hf) (pipe_ribbon (hc u) (budget u i j))) m)
          I pos (by dsimp [I]; linarith) rfl d₃ ?_⟩)
  change B.slice I (m • p i j).val ∈ X.cone I e₂ 2
  rw [B.val_smul,B.equiv_slice E]
  exact hm i j

end Bay

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
