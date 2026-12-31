module

public import OAI.NumberTheory.Langlands.BlochKato.Shape
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic

/-! # Reversing the ray axis in temperature tilts -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Mesh

variable (M : Mesh)

def rev : Mesh where
  rays := M.rays.image (·⁻¹)
  pos _ h := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
    exact inv_pos.mpr (M.pos _ hr)

def revIdx : M.Index ≃ M.rev.Index where
  toFun j := ⟨j.val⁻¹, Finset.mem_image_of_mem _ j.property⟩
  invFun j := ⟨j.val⁻¹, by
    obtain ⟨r,hr,he⟩ := Finset.mem_image.mp j.property
    rwa [← he, inv_inv]⟩
  left_inv _ := Subtype.ext (inv_inv _)
  right_inv _ := Subtype.ext (inv_inv _)

@[simp] lemma rev_val (j) : (M.revIdx j).val = j.val⁻¹ := rfl

lemma rev_le_iff (i j) : M.revIdx i ≤ M.revIdx j ↔ j ≤ i :=
  inv_le_inv₀ (M.pos _ i.property) (M.pos _ j.property)

end Mesh

variable {M : Mesh}

namespace Curve

def rev (x : Curve M) : Curve M.rev :=
  ⟨fun j => j.val⁻¹ * x.curv (M.revIdx.symm j)⟩

@[simp] lemma rev_curv (x : Curve M) (j) :
    x.rev.curv (M.revIdx j) = j.val * x.curv j := by simp [rev]

lemma rev_eval (x : Curve M) {r : ℝ} (hr : 0 < r) :
    x.rev.eval r⁻¹ = r⁻¹ * x.eval r := by
  rw [eval, ← M.revIdx.sum_comp, eval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rev_curv, Mesh.rev_val]
  have hj := M.pos _ j.property
  rcases le_total j.val r with h|h
  · rw [min_eq_right ((inv_le_inv₀ hr hj).mpr h), min_eq_left h]; ring
  · rw [min_eq_left ((inv_le_inv₀ hj hr).mpr h), min_eq_right h]; field_simp

lemma rev_at (x : Curve M) (j) :
    x.rev.eval (M.revIdx j) = j.val⁻¹ * x.eval j.val :=
  rev_eval x (M.pos _ j.property)

lemma rev_pair (x y : Curve M) : x.rev.pair y.rev = x.pair y := by
  rw [pair, ← M.revIdx.sum_comp, pair]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rev_curv, rev_at]; have := M.pos _ j.property; field_simp

end Curve

namespace Tilt

namespace Range

variable (r : Range M)

def rev : Range M.rev := ⟨M.revIdx r.stop, !r.backward⟩

lemma rev_thru (j) : r.rev.thru (M.revIdx j) ↔ r.thru j := by
  cases h : r.backward <;> simp [thru, rev, h, Mesh.rev_le_iff]

lemma Linear.rev {r : Range M} {f f'} (h : r.Linear f) (c : ℝ)
    (he : ∀ j, f' (M.revIdx j) = j.val⁻¹ * f j * c) : r.rev.Linear f' := by
  obtain ⟨a,h⟩ := h
  refine ⟨a*c, M.revIdx.forall_congr_right.mp ?_⟩
  intro j hj
  rw [he, h _ ((r.rev_thru j).mp hj), Mesh.rev_val]
  have := M.pos _ j.property
  cases b : r.backward <;> simp [Range.rev, b] <;> field_simp
  simp

end Range

/-- Instructions for reversing beams. -/
structure Reverse (m : Factors M) (m' : Factors M.rev) where
  beam : Beam ≃ Beam
  u : Beam → ℝ
  pos b : 0 < u b
  factors b j : m' (beam b) (M.revIdx j) * u b = j.val⁻¹ * m b j

namespace Reverse

open Lab

variable {A : Lab finiteKit} {m : Factors M} {m' : Factors M.rev} (R : Reverse m m')

def turn (o : Origin) : Origin where
  beam := o.beam.map R.beam
  temp := (o.beam.map R.u).getD 0 * o.temp

lemma turn_some (o : Origin) (b) :
    (R.turn o).beam = some (R.beam b) ↔ o.beam = some b := by simp [turn]

lemma coeff (o : Origin) (b) :
    (R.turn o).coeff (R.beam b) = R.u b * o.coeff b := by
  simp only [Origin.coeff, R.turn_some]
  split
  · rename_i h; simp [turn,h]
  · simp

lemma depth (o : Origin) (j) :
    (R.turn o).depth m' (M.revIdx j) = j.val⁻¹ * o.depth m j := by
  cases h : o.beam with
  | none => simp [Origin.depth, turn, h]
  | some b =>
    simp only [Origin.depth, turn, h, Option.map_some, Option.getD_some, ← mul_assoc, R.factors]

@[instance_reducible] def plan (p : Plan A M) : Plan A M.rev where
  I := p.I
  L := p.L
  p := p.p
  origin i := R.turn (p.origin i)
  diag i := (p.diag i).rev


lemma base (p : Plan A M) (b) :
    (R.plan p).base (R.beam b) = R.u b • p.base b := by
  simp only [Plan.base, Tone.smul_ofParts _ _ (R.pos b).le, plan, R.coeff]

lemma post (p : Plan A M) (j i) :
    (R.plan p).post m' (M.revIdx j) i = j.val⁻¹ * p.post m j i := by
  simp only [Plan.post, plan, R.depth, Curve.rev_at, mul_add]

lemma tone (p : Plan A M) (j) :
    (R.plan p).tone m' (M.revIdx j) = j.val⁻¹ • p.tone m j := by
  rw [Plan.tone, Plan.tone, funext (R.post p j),
    Tone.smul_ofParts _ _ (inv_pos.mpr (M.pos _ j.property)).le]
  rfl

lemma cost (p : Plan A M) (rate) :
    (R.plan p).normSq rate = p.normSq rate := by
  simp only [Plan.normSq, plan, Curve.rev_pair]

variable {p : Plan A M}

@[instance_reducible] def relay (t : Relay p) : Relay (R.plan p) :=
  ⟨t.i₁, t.i₂, t.r.rev, t.h.rev, t.after⟩

lemma relay_valid {t : Relay p} (h : t.Valid m) : (R.relay t).Valid m' := by
  obtain ⟨a,b,c,e,lp,lm,o,s,h⟩ := h
  have nn (j : M.Index) := (inv_pos.mpr (M.pos _ j.property)).le
  simp only [Relay.Valid, relay]
  refine ⟨a,b,c,M.revIdx.forall_congr_right.mp ?_, lp.rev 1 ?_, R.beam.forall_congr_right.mp ?_,
    M.revIdx.forall_congr_right.mp ?_, ?_, ?_⟩
  · intro j hj; rw [R.post, R.post, e _ ((t.r.rev_thru _).mp hj)]
  · intro j; rw [R.post, mul_one]
  · intro x hx
    simp only [plan, R.turn_some] at hx
    refine (lm x hx).rev (R.u x)⁻¹ (fun j => ?_)
    rw [← R.factors, mul_assoc, mul_inv_cancel₀ (R.pos x).ne', mul_one]
  · intro j hj; rw [t.r.rev_thru] at hj; rw [Curve.rev_at, o j hj, mul_zero]
  · simp only [Range.rev, Curve.rev_at, s, mul_zero]
  · rcases h with h | h
    · refine .inl (M.revIdx.forall_congr_right.mp fun j => ?_)
      rw [Curve.rev_at]; exact mul_nonneg (nn j) (h j)
    · refine .inr (M.revIdx.forall_congr_right.mp fun j => ?_)
      rw [Curve.rev_at]; exact mul_nonpos_of_nonneg_of_nonpos (nn j) (h j)

lemma relay_tone (t : Relay p) (j) :
    (R.relay t).tone m' (M.revIdx j) = j.val⁻¹ • t.tone m j := by
  simp only [Relay.tone, relay, R.post, Curve.rev_at]
  split
  · rename_i h
    rw [ite_eq_left ((t.r.rev_thru _).mp h), Tone.smul_ofParts _ _ (inv_pos.mpr (M.pos _ j.property)).le]
    refine congrArg (Tone.ofParts _) (funext fun i => ?_)
    by_cases he : i = t.i₁ <;> simp [he, mul_add]
  · rename_i h
    rw [ite_eq_right (mt (t.r.rev_thru _).mpr h)]; exact R.tone p j

lemma relay_cost (t : Relay p) (rate) :
    (R.relay t).normSq rate = t.normSq rate := by
  simp only [Relay.normSq, relay, plan, Curve.rev_pair]

end Reverse
end Tilt

lemma CanTilt.rev {A : Lab finiteKit} {m : Tilt.Factors M} {m' : Tilt.Factors M.rev}
    {base base' : Beam → Tone A} {f f' cost rate}
    (h : CanTilt rate base m f cost) (R : Tilt.Reverse m m')
    (hb : ∀ b, base' (R.beam b) = R.u b • base b)
    (hf : ∀ j, f' (M.revIdx j) = j.val⁻¹ • f j) :
    CanTilt rate base' m' f' cost := by
  obtain ⟨p,rfl,h⟩ := h
  refine ⟨R.plan p, funext (R.beam.forall_congr_right.mp fun b =>
    (R.base p b).trans (hb b).symm), ?_⟩
  rw [R.cost]
  rcases h with ⟨rfl,h⟩|⟨t,v,rfl,h⟩
  · exact .inl ⟨funext (M.revIdx.forall_congr_right.mp fun j =>
      (hf j).trans (R.tone p j).symm), h⟩
  · exact .inr ⟨R.relay t, R.relay_valid v, funext (M.revIdx.forall_congr_right.mp fun j =>
      (hf j).trans (R.relay_tone t j).symm), by rw [R.relay_cost]; exact h⟩

end OAI.NumberTheory.Langlands.BlochKato
