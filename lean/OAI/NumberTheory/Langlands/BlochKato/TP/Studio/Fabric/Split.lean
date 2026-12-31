module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.SplitCore
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op

/-!
# Splitting operators

Partitions of cuts, detectors, ink (`Op` version of projecting onto one piece)
and flash (from a piece-slot to the whole slot). For the bare split slot, restriction to
the pieces strictly jointly detects. With arbitrary extra cuts, no regularity assumptions,
we get the weaker paid detector -- crucially without multiplying the cost by the number
of pieces. Same for sum gluing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Studio.Fabric

open DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {K L : Set D} {a b c d e g t : D}

theorem covers_shorten_insert (F : Fabric R D) (ha : 0 ≤ a) (hc : a ≤ c) (K) :
    F.Covers (insert c K) (insert a K) := by
  intro d
  rw [F.den_insert (ha.trans hc), F.den_insert ha]
  exact sup_le_sup (F.mono (by gcongr)) le_rfl

theorem covers_shorten (F : Fabric R D) (ha : 0 ≤ a) (hc : a ≤ c) :
    F.Covers {c} {a} := by
  intro d
  rw [F.den_singleton (ha.trans hc), F.den_singleton ha]
  exact F.mono (by gcongr)

omit [IsOrderedAddMonoid D] in
theorem covers_single_insert (F : Fabric R D) (c : D) (K) :
    F.Covers {c} (insert c K) :=
  F.covers_subset (Set.singleton_subset_iff.mpr (Set.mem_insert ..))

private theorem liftPair {X Y A B : DC R} (i : Y ⟶d A) (j : Y ⟶d B)
    (inj : ∀ {x y}, i.f x = i.f y → j.f x = j.f y → x = y)
    (f : X ⟶d A)
    (lift : ∀ x, ∃ y, i.f y = f.f x ∧ j.f y = 0) :
    ∃ l : X ⟶d Y, ∀ x, i.f (l.f x) = f.f x ∧ j.f (l.f x) = 0 := by
  choose g hi hj using lift
  let u : X →ₗ[R] Y := {
    toFun := g
    map_add' x y := inj (by rw [map_add, hi, hi, hi, map_add])
      (by rw [map_add, hj, hj, hj, add_zero])
    map_smul' r x := inj (by simp only [map_smul, hi, RingHom.id_apply])
      (by rw [hj, map_smul, hj, smul_zero])
  }
  refine ⟨⟨u,fun x => ?_,fun n x => ?_⟩,fun x => ⟨hi x,hj x⟩⟩
  · change Y.d (g x) = g (X.d x)
    exact inj (by rw [← i.d_f, hi, hi, f.d_f]) (by rw [← j.d_f, hj, hj, map_zero])
  · change Y.p n (g x) = g (X.p n x)
    exact inj (by rw [← i.p_f, hi, hi, f.p_f]) (by rw [← j.p_f, hj, hj, map_zero])

namespace OneSplit

variable (h : F.OneSplit c a g)
include h

theorem funded (k : d+g ≤ e) : d ≤ e := (le_add_of_nonneg_right h.nonneg_fee).trans k

theorem out : F.Covers {c} {a} :=
  F.covers_shorten h.nonneg h.le

theorem outCut (K) : F.Covers (insert c K) (insert a K) :=
  F.covers_shorten_insert h.nonneg h.le K

theorem detect {x y : F.slot {c} d}
    (hl : (h.out.map d).f x = (h.out.map d).f y)
    (hr : (h.complement.out.map d).f x = (h.complement.out.map d).f y) : x = y := by
  obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
  obtain ⟨y,rfl⟩ := F.rf_surj _ _ y
  rw [← sub_eq_zero, ← map_sub, ← map_sub, Covers.map_rf, rf_zero,
    F.den_singleton h.nonneg] at hl
  rw [← sub_eq_zero, ← map_sub, ← map_sub, Covers.map_rf, rf_zero,
    F.den_singleton h.nonneg_sub] at hr
  rw [← sub_eq_zero, ← map_sub, rf_zero, F.den_singleton h.nonneg_all]
  exact h.meet d ⟨hr,hl⟩

private theorem lifted (k : d+g ≤ e) :
    ∃ f : F.slot {c} d ⟶d F.slot {c} e, ∀ x,
      (h.out.map e).f (f.f x) = (F.up {a} (h.funded k)).f ((h.out.map d).f x) ∧
      (h.complement.out.map e).f (f.f x) = 0 := by
  apply liftPair _ _ h.detect ((F.up {a} (h.funded k)).comp (h.out.map d))
  intro x
  obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
  obtain ⟨y,hy,hy'⟩ := h.divide k x
  refine ⟨(F.rf _ _).f y, ?_, ?_⟩
  · rw [Covers.map_rf, Hom.comp_f, LinearMap.comp_apply, Covers.map_rf, up_rf, eq_comm,
      ← sub_eq_zero, ← map_sub, rf_zero, F.den_singleton h.nonneg]
    exact hy
  · rw [Covers.map_rf, rf_zero, F.den_singleton h.nonneg_sub]
    exact hy'

private theorem exists_ink :
    ∃ f : F.Op F {c} g, ∀ {d e} (k : d+g ≤ e) x,
      (h.out.map e).f ((f.map k).f x) =
        (F.up {a} (h.funded k)).f ((h.out.map d).f x) ∧
      (h.complement.out.map e).f ((f.map k).f x) = 0 := by
  choose f hf using fun d e (k : d+g ≤ e) => h.lifted k
  exact ⟨{
    map k := f _ _ k
    pre i j := by
      ext x
      rw [Hom.comp_f, LinearMap.comp_apply]
      exact h.detect (by rw [(hf _ _ _ _).1, Covers.map_up, up_up, (hf _ _ _ _).1])
        (by rw [(hf _ _ _ _).2, (hf _ _ _ _).2])
    post i j := by
      ext x
      rw [Hom.comp_f, LinearMap.comp_apply]
      exact h.detect (by rw [Covers.map_up, (hf _ _ _ _).1, up_up, (hf _ _ _ _).1])
        (by rw [Covers.map_up, (hf _ _ _ _).2, map_zero, (hf _ _ _ _).2])
  }, fun {d e} => hf d e⟩

/-- Project onto one piece, at cost. -/
@[no_expose] def ink : F.Op F {c} g := h.exists_ink.choose

theorem out_ink (k : d+g ≤ e) (x : F.slot {c} d) :
    (h.out.map e).f ((h.ink.map k).f x) =
      (F.up {a} (h.funded k)).f ((h.out.map d).f x) :=
  (h.exists_ink.choose_spec k x).1

theorem out_ink_complement (k : d+g ≤ e) (x : F.slot {c} d) :
    (h.complement.out.map e).f ((h.ink.map k).f x) = 0 :=
  (h.exists_ink.choose_spec k x).2

theorem restrict_ink :
    h.ink.restrict h.out = (Op.id _ _).pay h.nonneg_fee := by
  ext d e k x
  obtain ⟨x,rfl⟩ := h.out.surj d x
  rw [Op.restrict_map_apply, out_ink]
  rfl

theorem restrict_ink_complement : h.ink.restrict h.complement.out = 0 := by
  ext d e k x
  obtain ⟨x,rfl⟩ := h.complement.out.surj d x
  rw [Op.restrict_map_apply, out_ink_complement]
  rfl

theorem ink_kill (k : d+g ≤ e) {x : F.slot {c} d} (hx : (h.out.map d).f x = 0) :
    (h.ink.map k).f x = 0 :=
  h.detect (by rw [map_zero, out_ink, hx, map_zero]) (by rw [map_zero, out_ink_complement])

abbrev inkCut (K) : F.Op F (insert c K) g :=
  h.ink.restrict (F.covers_single_insert c K)

/-- The composite via ink kills the enlarged denominator. -/
private theorem flash_ker (K) (k : d+g ≤ e) :
    ((F.den (insert a K) d).inside (F.w d)).space ≤
      LinearMap.ker ((((h.inkCut K).map k).comp (F.rf _ d)).f) := by
  intro x hx
  rw [LinearMap.mem_ker, Hom.comp_f, LinearMap.comp_apply]
  change (x : F.A) ∈ (F.den (insert a K) d).space at hx
  rw [F.den_insert h.nonneg, DC.Sub.sup_space, Submodule.mem_sup] at hx
  obtain ⟨y,hy,z,hz,hx⟩ := hx
  let y' : (F.w d).space := ⟨y,F.mono (sub_le_self d h.nonneg) hy⟩
  let z' : (F.w d).space := ⟨z,F.den_le_w K d hz⟩
  have hxy : x = y' + z' := Subtype.ext hx.symm
  have hz' : (F.rf (insert c K) d).f z' = 0 :=
    (F.rf_zero ..).mpr (F.den_subset (Set.subset_insert ..) d hz)
  rw [hxy, map_add, hz', add_zero, inkCut, Op.restrict_rf_apply]
  have hy' : (h.out.map d).f ((F.rf {c} d).f y') = 0 := by
    rw [Covers.map_rf, rf_zero, F.den_singleton h.nonneg]
    exact hy
  rw [h.ink_kill k hy', map_zero]

/-- Flash a piece into the whole slot, with zero restriction on its complement. -/
@[no_expose] def flash (K) (k : d+g ≤ e) :
    F.slot (insert a K) d ⟶d F.slot (insert c K) e :=
  DC.Sub.liftQ _ (((h.inkCut K).map k).comp (F.rf _ d)) (h.flash_ker K k)

theorem flash_out (K) (k : d+g ≤ e) (x : F.slot (insert c K) d) :
    (h.flash K k).f (((h.outCut K).map d).f x) = ((h.inkCut K).map k).f x := by
  -- Compute with the operator abstract to keep definitional equalities cheap.
  have aux (f : F.slot (insert c K) d ⟶d F.slot (insert c K) e)
      (l : F.slot (insert a K) d ⟶d F.slot (insert c K) e)
      (ker) (eq : l = DC.Sub.liftQ _ (f.comp (F.rf _ d)) ker) :
      l.f (((h.outCut K).map d).f x) = f.f x := by
    subst l
    obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
    rfl
  exact aux _ _ (h.flash_ker K k) rfl

theorem out_flash (K) (k : d+g ≤ e) (x : F.slot (insert a K) d) :
    ((h.outCut K).map e).f ((h.flash K k).f x) =
      (F.up _ (h.funded k)).f x := by
  obtain ⟨x,rfl⟩ := (h.outCut K).surj d x
  have rest : (h.inkCut K).restrict (h.outCut K) = (Op.id _ _).pay h.nonneg_fee := by
    rw [inkCut, Op.restrict_restrict,
      ← Op.restrict_restrict _ h.out (F.covers_single_insert a K),
      h.restrict_ink, Op.restrict_pay, Op.restrict_id]
  rw [flash_out, ← Op.restrict_map_apply _ _ (h.outCut K), rest]
  rfl

theorem out_flash_complement (K) (k : d+g ≤ e) (x : F.slot (insert a K) d) :
    ((h.complement.outCut K).map e).f ((h.flash K k).f x) = 0 := by
  obtain ⟨x,rfl⟩ := (h.outCut K).surj d x
  have rest : (h.inkCut K).restrict (h.complement.outCut K) = 0 := by
    rw [inkCut, Op.restrict_restrict,
      ← Op.restrict_restrict _ h.complement.out (F.covers_single_insert (c-a) K),
      h.restrict_ink_complement, Op.restrict_zero]
  rw [flash_out, ← Op.restrict_map_apply _ _ (h.complement.outCut K), rest]
  rfl

theorem flash_pre (i : d ≤ e) (k : e+g ≤ t) (x : F.slot (insert a K) d) :
    (h.flash K k).f ((F.up _ i).f x) = (h.flash K ((add_le_add_left i _).trans k)).f x := by
  obtain ⟨x,rfl⟩ := (h.outCut K).surj d x
  rw [← Covers.map_up, flash_out, Op.pre_apply, flash_out]

theorem flash_post (k : d+g ≤ e) (i : e ≤ t) (x : F.slot (insert a K) d) :
    (F.up _ i).f ((h.flash K k).f x) = (h.flash K (k.trans i)).f x := by
  obtain ⟨x,rfl⟩ := (h.outCut K).surj d x
  rw [flash_out, Op.post_apply, flash_out]

theorem map_flash (i : F.Covers (insert c K) (insert c L))
    (j : F.Covers (insert a K) (insert a L)) (k : d+g ≤ e) (x : F.slot (insert a K) d) :
    (i.map e).f ((h.flash K k).f x) = (h.flash L k).f ((j.map d).f x) := by
  obtain ⟨x,rfl⟩ := (h.outCut K).surj d x
  rw [Covers.map_trans, ← i.map_trans (h.outCut L), flash_out, flash_out,
    ← Op.restrict_map_apply _ i i, inkCut, Op.restrict_restrict]

end OneSplit

namespace Split

variable {ι : Type} [Fintype ι] {v : ι → D} (h : F.Split c v g)
include h

theorem detect {x y : F.slot {c} d}
    (eq : ∀ i, ((h.one i).out.map d).f x = ((h.one i).out.map d).f y) : x = y := by
  obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
  obtain ⟨y,rfl⟩ := F.rf_surj _ _ y
  rw [← sub_eq_zero, ← map_sub, rf_zero, F.den_singleton h.nonneg_all]
  apply h.meet_all (x-y).prop
  intro i
  specialize eq i
  rwa [← sub_eq_zero, ← map_sub, ← map_sub, Covers.map_rf, rf_zero,
    F.den_singleton (h.nonneg i)] at eq

theorem detect_op {G : Fabric R D} {f f' : G.Op F {c} t}
    (eq : ∀ i, f.restrict (h.one i).out = f'.restrict (h.one i).out) : f = f' := by
  apply Op.ext_rf
  intro d e k x
  apply h.detect
  intro i
  rw [← Op.restrict_rf_apply, ← Op.restrict_rf_apply, eq]

theorem restrict_ink_of_ne {i j : ι} (hne : i ≠ j) :
    (h.one i).ink.restrict (h.one j).out = 0 := by
  rw [← Op.restrict_restrict _ (h.one i).complement.out
      (F.covers_shorten (h.nonneg j) (h.le_sub hne.symm)),
    OneSplit.restrict_ink_complement, Op.restrict_zero]

theorem sum_ink : ∑ i, (h.one i).ink = (Op.id _ _).pay h.nonneg_fee := by
  apply h.detect_op
  intro i
  rw [Op.restrict_pay, Op.restrict_id, Op.restrict_sum, Finset.sum_eq_single i]
  · exact (h.one i).restrict_ink
  · exact fun _ _ ne => h.restrict_ink_of_ne ne
  · simp

theorem out_flash_of_ne {i j : ι} (hne : i ≠ j) (k : d+g ≤ e)
    (x : F.slot (insert (v i) K) d) :
    (((h.one j).outCut K).map e).f (((h.one i).flash K k).f x) = 0 := by
  rw [← ((h.one i).complement.outCut K).map_trans
      (F.covers_shorten_insert (h.nonneg j) (h.le_sub hne.symm) K),
    OneSplit.out_flash_complement, map_zero]

theorem funded (k : d+g ≤ e) : d ≤ e := (le_add_of_nonneg_right h.nonneg_fee).trans k

theorem sum_inkCut (K) : ∑ i, (h.one i).inkCut K = (Op.id _ _).pay h.nonneg_fee := by
  unfold OneSplit.inkCut
  rw [← Op.restrict_sum, h.sum_ink, Op.restrict_pay, Op.restrict_id]

theorem sum_flash_out (K) (k : d+g ≤ e) (x : F.slot (insert c K) d) :
    ∑ i, ((h.one i).flash K k).f ((((h.one i).outCut K).map d).f x) =
      (F.up _ (h.funded k)).f x := by
  simp only [OneSplit.flash_out]
  rw [← LinearMap.sum_apply, ← Hom.sum_f, ← Op.sum_map, h.sum_inkCut]
  rfl

/-- Paid detection with extra cuts, no hypotheses on them. -/
theorem detect_cut (k : d+g ≤ e) {x y : F.slot (insert c K) d}
    (eq : ∀ i, (((h.one i).outCut K).map d).f x = (((h.one i).outCut K).map d).f y) :
    (F.up _ (h.funded k)).f x = (F.up _ (h.funded k)).f y := by
  simp only [← h.sum_flash_out K k, eq]

theorem detect_op_cut {G : Fabric R D} {f f' : G.Op F (insert c K) t}
    (eq : ∀ i, f.restrict ((h.one i).outCut K) = f'.restrict ((h.one i).outCut K)) :
    f.pay (le_add_of_nonneg_right h.nonneg_fee) = f'.pay (le_add_of_nonneg_right h.nonneg_fee) := by
  apply Op.ext_rf
  intro d e k x
  have l : d+t+g ≤ e := (add_assoc ..).le.trans k
  rw [Op.pay_map, Op.pay_map, ← f.post_apply le_rfl (h.funded l),
    ← f'.post_apply le_rfl (h.funded l)]
  apply h.detect_cut l
  intro i
  rw [← Op.restrict_rf_apply, ← Op.restrict_rf_apply, eq]

/-- Simultaneously lift after paying. -/
theorem patch (K) (k : d+g ≤ e) (f : ∀ i, F.slot (insert (v i) K) d) :
    ∃ x, ∀ i, (((h.one i).outCut K).map e).f x = (F.up _ (h.funded k)).f (f i) := by
  refine ⟨∑ i, ((h.one i).flash K k).f (f i),fun i => ?_⟩
  rw [map_sum, Finset.sum_eq_single i]
  · exact (h.one i).out_flash K k _
  · exact fun _ _ ne => h.out_flash_of_ne ne k _
  · simp

end Split

namespace OneSplit

variable (h : F.OneSplit c a g)
include h

theorem detect_op {G : Fabric R D} {f f' : G.Op F {c} t}
    (hl : f.restrict h.out = f'.restrict h.out)
    (hr : f.restrict h.complement.out = f'.restrict h.complement.out) : f = f' := by
  apply Op.ext_rf
  intro d e k x
  apply h.detect
  · rw [← Op.restrict_rf_apply, ← Op.restrict_rf_apply, hl]
  · rw [← Op.restrict_rf_apply, ← Op.restrict_rf_apply, hr]

theorem ink_pay {t} (hg : g ≤ t) : (h.pay hg).ink = h.ink.pay hg := by
  apply (h.pay hg).detect_op
  · rw [restrict_ink, Op.restrict_pay, h.restrict_ink]
    rfl
  · rw [restrict_ink_complement, Op.restrict_pay, h.restrict_ink_complement]
    rfl

/-- Shrinking both pieces. -/
theorem restrict_parts {a' b' : D} (ha : 0 ≤ a') (ha' : a' ≤ a)
    (hb : 0 ≤ b') (hb' : b' ≤ c-a) (u : F.Covers {c} {a'+b'}) :
    h.ink.restrict u = (h.parts ha ha' hb hb').ink := by
  apply (h.parts ha ha' hb hb').detect_op
  · rw [restrict_ink, Op.restrict_restrict,
      ← Op.restrict_restrict _ h.out (F.covers_shorten ha ha'), restrict_ink,
      Op.restrict_pay, Op.restrict_id]
  · have s : F.Covers {c-a} {a'+b'-a'} := by
      simpa only [add_sub_cancel_left] using F.covers_shorten hb hb'
    rw [restrict_ink_complement, Op.restrict_restrict,
      ← Op.restrict_restrict _ h.complement.out s, restrict_ink_complement, Op.restrict_zero]

/-- Ink is natural even for positive costs. -/
theorem ink_natural {G : Fabric R D} (h' : G.OneSplit c a g) (f : F.Op G {c} t) :
    h'.ink.comp f = (f.comp h.ink).pay (add_comm g t).le := by
  apply h'.detect_op
  · rw [Op.restrict_pay, Op.restrict_comp _ _ _ h'.out,
      Op.restrict_comp _ _ _ h.out, restrict_ink, restrict_ink]
    rw [Op.pay_comp, Op.comp_pay, Op.id_comp, Op.comp_id]
    rfl
  · rw [Op.restrict_pay, Op.restrict_comp _ _ _ h'.complement.out,
      Op.restrict_comp _ _ _ h.complement.out, restrict_ink_complement, restrict_ink_complement]
    simp

theorem detect_cut (k : d+g ≤ e) {x y : F.slot (insert c K) d}
    (hl : ((h.outCut K).map d).f x = ((h.outCut K).map d).f y)
    (hr : ((h.complement.outCut K).map d).f x = ((h.complement.outCut K).map d).f y) :
    (F.up _ (h.funded k)).f x = (F.up _ (h.funded k)).f y := by
  apply h.split.detect_cut k
  rintro (_|_)
  · exact hr
  · exact hl

end OneSplit

end Studio.Fabric
end OAI.NumberTheory.Langlands.BlochKato.TP
