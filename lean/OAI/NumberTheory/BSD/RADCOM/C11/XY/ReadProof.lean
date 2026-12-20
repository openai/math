module

public import OAI.NumberTheory.BSD.RADCOM.C11.XY.Observe
public import OAI.NumberTheory.BSD.RADCOM.C11.XY.Direct
public import OAI.NumberTheory.BSD.RADCOM.C11.XY.Exchange

/-! Finish Reading by applying algebraic path results. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.XY

open CategoryTheory AG AG.Space C11EC

variable {C : Sheet} [C.Linear KB] {W : C.Ob} {I : Type} [Fintype I]
variable (P : GaugeOp W I) (a : I → Γ) (w : I → ℤ)

local notation "c" => Spec.coord KB P.A

lemma leg_frame (hz : Avoids (walk P w)) (b : I → Γ) (r : Γ) :
    P.LFrame (leg b w r) (P.base b) := by
  unfold Spot.LFrame leg
  rw [Line.pull_sub, ← Line.pull_comp, ← walk_add, (hz r).pull_theta, sub_zero]
  exact P.base_spec _

lemma read_link (hz : Avoids (walk P w)) {b r} {f}
    (h : (leg b w r - leg a w 0).Frame f) :
    ∃ u : P.Aˣ, P.val (P.base a) (P.base b) f = P.act u ∧
      P.y.comap f * P.base a = P.base b * c u := by
  have g := (leg_frame P w hz b r).inv.mul (h.pull P.y)
  have k := g.mul (leg_frame P w hz a 0)
  rw [Line.pull_sub, add_assoc, sub_add_cancel, neg_add_cancel] at k
  have ce := Spec.coord_coeff (Line.mem_zero.mp k.mem)
  have u := (Spec.isUnit_coord_iff KB _).mp (ce.symm ▸ k.unit)
  refine ⟨u.unit,rfl,?_⟩
  rw [IsUnit.unit_spec,ce,← mul_assoc,← mul_assoc,
    Ring.mul_inverse_cancel _ (P.base_spec b).unit, one_mul]

lemma readPath [PathFacts] [CubeLaw] [CodeFacts] (S : Subalgebra KB W.End) {d : ℕ} (hd : 4 ≤ d)
    (obs : Observes P a w d S) (hz : Avoids (walk P w)) :
    Reading P a w S := by
  obtain ⟨root,hx,hy⟩ := canon_root hz (fun _ => gen_walk P w)
  obtain ⟨g,hg,h0⟩ := exists_link a w
  have step (r) := hg.pull (restriction r)
  simp only [increment_at] at step
  choose u eu vu using (fun r => read_link P a w hz (step r))
  let H := Units.map P.act.toMonoidHom
  let p r := P.gauge (pathT a w r) * H (u r)
  have p0 : p 0 = P.gauge a := by
    have e := vu 0
    rw [h0,map_one,path_zero,one_mul] at e
    have h : u 0 = 1 := Units.ext (Spec.coord_injective KB P.A
      ((P.base_spec a).unit.mul_left_cancel (by rw [← e,Units.val_one,map_one,mul_one])))
    simp [p,h]
  let U := canonCode (walk P w) d
  have read (D : Finset Γ) (hD : D.card = d) (r) (hr : r ∈ D) (t) :
      ↑(p t) * P.act (coeff U D r t) * ↑((p r)⁻¹) ∈ S := by
    have code := root.normal.code (d := d) (by omega)
    obtain ⟨f,hf,ef⟩ := code.coeff_mem hD r
    have m := Line.mul_mem
      (liftLink_frame P a w hg (leg_frame P w hz a 0) d).mem hf
    rw [sub_add_cancel] at m
    have hv : Actual P a w d (fun i => (u i : P.A) * coeff U D r i) := by
      refine ⟨_,m,fun i => ?_⟩
      rw [map_mul,liftLink_at,vu i,ef,mul_assoc,map_mul]
    obtain ⟨l,hl,e⟩ := obs.single hD hr hv (fun i hi hne => by
      rw [(code.coeff_spec hD r).2 i hi, ite_eq_right hne, mul_zero]) t
    rw [gauged,gauged,map_mul,code.coeff_self hD hr,mul_one,←mul_assoc] at e
    change ↑(p t) * P.act (coeff U D r t) = l * ↑(p r) at e
    rwa [e,mul_assoc,Units.mul_inv,mul_one]
  obtain ⟨hs,hx',hy'⟩ := root.read_subalgebra P.act p S hd read
  refine ⟨fun r => by rw [← walk_add]; exact hz r, ?_, ?_⟩
  · rintro rfl h
    simpa only [p0,h.gauge,inv_one,Units.val_one,one_mul,mul_one,hx,hy,map_neg,neg_mem_iff]
      using And.intro hx' hy'
  · intro r
    refine ⟨_, step r, H (u r), eu r, ?_⟩
    change (↑(p r * _) : W.End) ∈ S ∧ _
    constructor
    · simpa [p0] using hs 0 r
    · change (↑((p r * (P.gauge a)⁻¹)⁻¹) : W.End) ∈ S
      simpa [p0] using hs r 0

theorem readingService [PathFacts] [CubeLaw] [CodeFacts] :
    ReadingService where
  read {C} _ _ _ {W I} _ P a w S hp d hd h := by
    have := direct W
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, d = n := ⟨_,(Int.toNat_of_nonneg (by omega)).symm⟩
    have obs : Observes P a w n S := observes_of (by omega) (fun D hD => by
      simpa only [natCast_zsmul] using h D (by omega))
    exact readPath P a w S (by omega) obs (obs.avoids hp (by omega))

end OAI.NumberTheory.BSD.RADCOM.C11.XY
