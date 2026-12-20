module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.PatchLabel

/-!
# Restricting an almost-cocycle on the good summand

Suppose we have a pair label and a Bool flag on the vertex. If on
three copies the placements admit a joint label, and on the all-three-good
event the cocycle relation holds a.e., we can restrict the pair label to
a cocycle on the good summand. Testing the relation can happen after
cylinder inclusion too.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet Ob Arr Venue Label MeasureTheory

attribute [local instance] ProductLength.flatRects

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Complete]
  {K : Type*} [MeasurableSpace K] [Group K] [MeasurableMul₂ K] [StandardBorelSpace K]
  {Ω : Type*} [MeasurableSpace Ω]

/-- Sufficient criterion for a product relation on a summand. -/
theorem good_prod {D B U : C.Ob} {f : C.Arr} (m : f.Mono)
    {L M N : Label D.End K} {L' M' N' : Label B.End K}
    (hL : L.Intertwines L' f) (hM : M.Intertwines M' f) (hN : N.Intertwines N' f)
    (s : Slot B U) (pos : 0 < U.rk)
    (J : Label U.End Ω) {P : Set Ω} (hp : MeasurableSet P) (hi : s.cut f.im = J.cut P)
    {a b c : Ω → K} (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (ea : s.lab L' = J.map a) (eb : s.lab M' = J.map b) (ec : s.lab N' = J.map c)
    (eqn : ∀ᵐ x ∂J.law, x ∈ P → a x * b x = c x) :
    L.IsProd M N := by
  have h' : L'.Commutes M' := by
    rw [← s.lab_commutes_iff pos, ea, eb]
    exact J.commutes_map _ _
  have h := commutes_of_mono hL hM m h'
  have g : (L.pair M).Intertwines (L'.pair M') f := by
    apply intertwines_prod
    · rw [fst_pair h, fst_pair h']; exact hL
    · rw [snd_pair h, snd_pair h']; exact hM
  have k := g.map measurable_mul
  have e : s.lab ((L'.pair M').map (fun x => x.1 * x.2)) =
      J.map (a * b) := by
    rw [s.lab_map _ measurable_mul, s.lab_pair h', ea, eb, J.pair_map_map ha hb]
    exact J.map_map measurable_mul (ha.prodMk hb)
  refine ⟨_, fst_pair h, snd_pair h, ext_cut fun t ht => ?_⟩
  have := hL.on
  apply (m.map_inj (by wt) (by wt)).mp
  apply (s.cut_inj pos (by wt) (by wt)).mp
  rw [k.map_cut, hN.map_cut, s.cut_inf, s.cut_inf, hi, ← Slot.cut_lab, ← Slot.cut_lab,
    e, ec, J.cut_map (ha.mul hb) ht, J.cut_map hc ht, ← J.cut_inter hp (ht.preimage (ha.mul hb)),
    ← J.cut_inter hp (ht.preimage hc)]
  rw [J.cut_eq_iff (hp.inter (ht.preimage (ha.mul hb))) (hp.inter (ht.preimage hc))]
  filter_upwards [eqn] with x h
  change (x ∈ P ∧ a x * b x ∈ t) = (x ∈ P ∧ c x ∈ t)
  by_cases hx : x ∈ P
  · rw [h hx]
  · simp [hx]

variable {ι : Type} {V : Venue C ι} {B X Y : C.Ob}

omit [C.Length] [C.ProductLength] [C.Complete] in
theorem cut_product [C.PureRects] {U W : C.Cut} (hu : U ≤ X.full) (hw : W ≤ Y.full) :
    U * W = (Slot.right X Y).cut U ⊓ (Slot.left X Y).cut W := by
  rw [Slot.right_cut _ hu, Slot.left_cut _ hw, Cut.exchange hu hw]

theorem Venue.Patch.cut_product [C.PureRects] {x : V.Patch X} {y : V.Patch Y} (d : x ♢ y)
    {U W : C.Cut} (hu : U ≤ X.full) (hw : W ≤ Y.full) :
    (x ⋈ y).incl.cut (U * W) = x.incl.cut U ⊓ y.incl.cut W := by
  rw [Split.cut_product hu hw, Slot.cut_inf, ← Slot.comp_cut, ← Slot.comp_cut,
    Patch.right, Patch.left]

/-- Restrict to the good vertices. -/
theorem good_cocycle [C.Ab] (r : ℕ → V.Patch B) (d : ∀ i j, i ≠ j → r i ♢ r j)
    (Z : Label (B * B).End K) (G : Label B.End Bool)
    (J : Label V.obj.End Ω) (z : ℕ → ℕ → Ω → K) (g : ℕ → Ω → Bool)
    (hz : ∀ i j, Measurable (z i j)) (hg : ∀ i, Measurable (g i))
    (ez : ∀ i j (_ : i ≠ j), (r i ⋈ r j).incl.lab Z = J.map (z i j))
    (eg : ∀ i, (r i).incl.lab G = J.map (g i))
    (eqn : ∀ᵐ x ∂J.prob, g 0 x → g 1 x → g 2 x → z 0 1 x * z 1 2 x = z 0 2 x) :
    ∃ (D : C.Ob) (f : C.Arr) (Y : Label (D * D).End K),
      (f :ₒ D ⟶ B) ∧ f.Mono ∧ D.rk = J.prob.real {x | g 0 x} * B.rk ∧
      Y.Intertwines Z (f * f) ∧ Y.IsCocycle := by
  have := ProductLength.biexact (C := C)
  let u := G.cut {true}
  have hu : u ≤ B.full := G.cut_le_full _
  let D := B.sub u
  let f := B.incl u
  have hf : f :ₒ D ⟶ B := by unfold f D; wt
  have mf : f.Mono := B.mono_incl u
  have im : f.im = u := Ob.im_incl hu

  have h01 : (0 : ℕ) ≠ 1 := by decide
  have h02 : (0 : ℕ) ≠ 2 := by decide
  have h12 : (1 : ℕ) ≠ 2 := by decide
  have c₁ : Z.Commutes ((Slot.right B B).lab G) := by
    rw [← (r 0 ⋈ r 1).incl.lab_commutes_iff V.pos, ez _ _ h01,
      ← Slot.comp_lab, Patch.right, eg]
    exact J.commutes_map _ _
  have c₂ : Z.Commutes ((Slot.left B B).lab G) := by
    rw [← (r 0 ⋈ r 1).incl.lab_commutes_iff V.pos, ez _ _ h01,
      ← Slot.comp_lab, Patch.left, eg]
    exact J.commutes_map _ _
  obtain ⟨Y, hY⟩ := Z.exists_pull (hf.mul hf) (by wt) (by
    rw [im_mul, im, cut_product hu hu]
    unfold u
    rw [← Slot.cut_lab, ← Slot.cut_lab]
    exact (c₁.stable_cut _).inf (c₂.stable_cut _))
  have ht := measurableSet_singleton true
  refine ⟨D, f, Y, hf, mf, ?_, hY, ?_⟩
  · change _ = J.prob.real ((g 0) ⁻¹' {true}) * B.rk
    rw [Measure.real, ← Measure.map_apply (hg 0) ht, ← Measure.real, ← J.prob_map (hg 0), ← eg, Slot.prob_lab _ _ V.pos,
      G.prob_real, Hom.rr_one, div_mul_cancel₀ _ ((r 0).incl.pos V.pos).ne']
    exact (Ob.rk_sub hu).trans (G.len_proj ht)
  have h12' : ((Slot.right (D * D) D).lab Y).Intertwines
      ((Slot.right (B * B) B).lab Z) (f * f * f) := by
    rw [Slot.right_lab, Slot.right_lab]
    exact hY.tensorRight hf
  have h23' : ((Slot.last D D D).lab Y).Intertwines
      ((Slot.last B B B).lab Z) (f * f * f) := by
    rw [Slot.last_lab, Slot.last_lab, mul_assoc f]
    exact (hY.tensorLeft hf).of_same (rehost_same _ (mul_assoc ..).symm)
      (rehost_same _ (mul_assoc ..).symm)
  have h13' : ((Slot.mid D D D).lab Y).Intertwines
      ((Slot.mid B B B).lab Z) (f * f * f) := by
    rw [Slot.mid_lab, Slot.mid_lab]
    exact hY.insertFactor hf hf hf
  rw [IsCocycle, Slot.triangle]
  have hp := ((ht.preimage (hg 0)).inter (ht.preimage (hg 1))).inter (ht.preimage (hg 2))
  apply good_prod (by wt) h12' h23' h13' (r 0 ⋈ r 1 ⋈ r 2).incl V.pos J hp _
    (hz 0 1) (hz 1 2) (hz 0 2)
  · rwₒ [← Slot.comp_lab, Patch.right, ez]
  · rwₒ [← Slot.comp_lab, Patch.last, ez]
  · rwₒ [← Slot.comp_lab, Patch.mid, ez]
  · rw [J.ae_prob] at eqn
    exact eqn.mono (fun x e hx => e hx.1.1 hx.1.2 hx.2)
  · have e (i) : (r i).incl.cut u = J.cut (g i ⁻¹' {true}) := by
      rw [← J.cut_map (hg i) ht, ← eg, Slot.cut_lab]
    rwₒ [im_mul, im_mul, im, Patch.cut_product, Patch.cut_product, e, e, e,
      ← J.cut_inter (ht.preimage (hg 0)) (ht.preimage (hg 1)),
      ← J.cut_inter ((ht.preimage (hg 0)).inter (ht.preimage (hg 1))) (ht.preimage (hg 2))]

end OAI.NumberTheory.BSD.RADCOM.Split
