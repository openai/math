module

public import OAI.NumberTheory.BSD.MRP.Recording
public import OAI.NumberTheory.BSD.MRP.Small.Defs
public import OAI.NumberTheory.BSD.MRP.TollCost.Spec
import OAI.NumberTheory.BSD.MRP.Match.Cut
import OAI.NumberTheory.BSD.MRP.Ledger.Stability
import OAI.NumberTheory.BSD.Cat.DiagTensor
import OAI.NumberTheory.BSD.Cat.DiagEstimate
import OAI.NumberTheory.BSD.C08.Slot.CoreProof
import OAI.NumberTheory.BSD.Cat.Grid.Cyl
import OAI.NumberTheory.BSD.Cat.NExact
import OAI.NumberTheory.BSD.Cat.NVol
import OAI.NumberTheory.BSD.C08.Slot.Action

open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj

namespace OAI.NumberTheory.BSD.MRP

variable {C : Stage} [C.Full] {Ω : Type} [Fintype Ω] [LinearOrder Ω]

lemma exists_surj_incl {X : C.Obj} {d : SpanFil X Ω}
    (h : d.Valid) (hc : d.Chain) (hpos : 0 < X.vol) :
    ∃ k, Function.Surjective (d.incl k) := by
  cases isEmpty_or_nonempty Ω
  · have z := h.mass
    rw [finsum_eq_sum_of_fintype, Finset.univ_eq_empty, Finset.sum_empty] at z
    exact (hpos.ne z).elim
  · obtain ⟨k, -, ge⟩ := Finset.exists_max_image Finset.univ (id : Ω → Ω) Finset.univ_nonempty
    refine ⟨k, Hom.range_eq_top.mp (top_unique ?_)⟩
    rw [← h.cover]
    exact iSup_le fun i => hc (ge i (Finset.mem_univ i))

lemma relation_cases {X : C.Obj} {d : SpanFil X Ω}
    (h : d.Valid) (hc : d.Chain) (k : Ω) :
    (d.incl k).map (d.proj k).ker = ⊥ ∨
    ∃ j, j < k ∧ (d.incl k).map (d.proj k).ker ≤ (d.incl j).range := by
  have hk := h.kernel k
  let s := Finset.univ.filter fun j => j < k
  have hs (j) : j ∈ s ↔ j < k := by simp [s]
  by_cases hne : s.Nonempty
  · obtain ⟨j, hj, ge⟩ := Finset.exists_max_image s id hne
    exact Or.inr ⟨j, (hs _).mp hj, hk.trans
      (iSup₂_le fun i hi => hc (ge i ((hs _).mpr hi)))⟩
  · exact Or.inl (bot_unique (hk.trans
      (iSup₂_le fun i hi => (hne ⟨i, (hs _).mpr hi⟩).elim)))

namespace Bank.Spans

variable [C.Tensor] {ι : Type} [Fintype ι]
    {B : Bank C ι} {D : B.Spans Ω}
    (h : D.Valid) (π : Equiv.Perm ι)

def asRecord (x : ι → Ω) : {r : Record ι Ω // r.Compat π} :=
  ⟨Record.ofLeft π x, Record.compat_ofLeft _ _⟩

include h

omit [Fintype Ω] in
lemma matched_surj (r) : Function.Surjective ((D.matched π).proj r) :=
  Hom.tensor_surjective (fun i => (h.valid i (π i)).surj _)

lemma matched_cover [C.TensorVol] :
    (⨆ r, ((D.matched π).incl r).range) = ⊤ := by
  choose x hx using (fun i =>
    exists_surj_incl (h.valid i (π i)) (h.chain i (π i)) (B.pair_pos i (π i)))
  refine top_unique (le_iSup_of_le (asRecord π x) ?_)
  have e : Function.Surjective ((D.matched π).incl (asRecord π x)) :=
    (B.join π).surjective.comp (Hom.tensor_surjective hx)
  exact (Hom.range_eq_top.mpr e).ge

lemma matched_mass [C.TensorVol] :
    ∑ᶠ r, ((D.matched π).layer r).vol = B.obj.vol := by
  classical
  let e : (ι → Ω) ≃ {r : Record ι Ω // r.Compat π} :=
    { toFun := asRecord π, invFun := fun r => r.val.left,
      left_inv := fun _ => rfl, right_inv := fun r => Subtype.ext r.property.ofLeft_eq }
  -- Avoid dependent rewriting of the total object
  refine Eq.trans ?_ (B.join π).vol_eq
  rw [finsum_eq_sum_of_fintype, ← e.sum_comp, vol_tensor]
  change ∑ x : ι → Ω, (tensor (fun i => (D i (π i)).layer (x i))).vol = _
  simp_rw [vol_tensor]
  rw [← Fintype.prod_sum (fun i k => ((D i (π i)).layer k).vol)]
  exact Finset.prod_congr rfl fun i _ => by
    rw [← finsum_eq_sum_of_fintype, (h.valid i (π i)).mass]

omit [Fintype ι] [Fintype Ω] h in
lemma earlier [DecidableEq ι] (r : {r : Record ι Ω // r.Compat π})
    {i k} (hk : k < r.val.left i) :
    asRecord π (Function.update r.val.left i k) < r := by
  change Record.ofLeft _ _ < r.val
  refine lt_of_lt_of_eq (Record.ofLeft_strictMono π ?_) r.property.ofLeft_eq
  rw [Pi.lt_def]
  refine ⟨fun j => ?_, i, by simpa⟩
  by_cases hj : j = i
  · simpa [hj] using hk.le
  simp [hj]

lemma matched_kernel (r) :
    ((D.matched π).incl r).map ((D.matched π).proj r).ker ≤ (D.matched π).prior r := by
  classical
  let f (x : ι → Ω) (i : ι) := (D i (π i)).incl (x i)
  let g (i : ι) := (D i (π i)).proj (r.val.left i)
  change ((B.join π).hom ∘ₒ Hom.tensor (f r.val.left)).map (Hom.tensor g).ker ≤ _
  have hg (i) : Function.Surjective (g i) := (h.valid i (π i)).surj _
  rw [Hom.ker_tensor_of_surjective hg, Cut.crossMany_eq_iSup_cyl, Hom.map_iSup]
  refine iSup_le fun i => ?_
  rw [cyl_def, Hom.comp_map, Hom.map_tensor]
  rcases relation_cases (h.valid i (π i)) (h.chain i (π i)) (r.val.left i)
      with hz | ⟨k, hk, he⟩
  · rw [Cut.tensor_of_bot i, Hom.map_bot]
    · exact bot_le
    · rw [Function.update_self]; exact hz
  · let x := Function.update r.val.left i k
    refine le_trans ?_ ((D.matched π).range_le_prior (earlier π r hk))
    change _ ≤ ((B.join π).hom ∘ₒ Hom.tensor (f x)).range
    rw [Hom.range_comp, Hom.range_tensor]
    refine (B.join π).hom.map_mono (Cut.tensor_mono fun j => ?_)
    unfold f x
    by_cases hj : j = i
    · subst j
      rw [Function.update_self, Function.update_self]; exact he
    · rw [Function.update_of_ne hj, Function.update_of_ne hj, Hom.map_top]

theorem Valid.matched [C.TensorVol] :
    (D.matched π).Valid where
  surj := matched_surj h π
  cover := matched_cover h π
  kernel := matched_kernel h π
  mass := matched_mass h π

theorem Valid.stencil [C.TensorVol]
    {S : Type} (π : S → Equiv.Perm ι) :
    (D.stencil π).Valid :=
  fun s => h.matched (π s)

omit [Fintype ι] [Fintype Ω] in
theorem Valid.monotone : Monotone D.prefixCut :=
  fun _ _ hk i j => h.chain i j hk

omit [Fintype ι] [Fintype Ω] in
theorem Valid.cover : (⨆ k, D.prefixCut k) = ⊤ := by
  funext i j
  simp only [iSup_apply]
  exact (h.valid i j).cover

end Bank.Spans
end OAI.NumberTheory.BSD.MRP

/-!
## The split record grading

Starting with a splitting of every pair filtration by idempotents
in an enlarged bank, assemble compatible projections onto records.
These split the grading stencil, and parity signs on records are
exactly matched products of local signs on pairs. We can therefore
apply stability to the record grading if those matched actions have
small displacement.
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj

namespace OAI.NumberTheory.BSD.MRP

variable {ι Ω : Type} [Fintype ι] [Fintype Ω]

namespace Split

section Parities

abbrev Parity (ι Ω : Type) := (Ω → ι → ℤˣ) × (Ω → ι → ℤˣ)

def tone (w : Parity ι Ω) (r : Record ι Ω) : ℤˣ :=
  (∏ i, w.1 (r.left i) i) * ∏ i, w.2 (r.right i) i

omit [Fintype Ω] in
lemma tone_mul (w z : Parity ι Ω) : tone (w * z) = tone w * tone z := by
  funext r
  simp [tone, Finset.prod_mul_distrib, mul_mul_mul_comm]

omit [Fintype Ω] in
lemma tone_ofLeft (π : Equiv.Perm ι) (w : Parity ι Ω) (x : ι → Ω) :
    tone w (Record.ofLeft π x) = ∏ i, (w.1 (x i) i * w.2 (x i) (π i)) := by
  rw [tone, Finset.prod_mul_distrib]
  simp only [Record.left_ofLeft, Record.right_ofLeft]
  refine congrArg _ ?_
  exact Fintype.prod_equiv π.symm _ _ (fun i => by rw [Equiv.apply_symm_apply])

omit [Fintype Ω] in
lemma separate_list (x y : ι → Ω)
    (h : ∀ w : Ω → ι → ℤˣ, ∏ i, w (x i) i = ∏ i, w (y i) i) : x = y := by
  classical
  funext i
  by_contra hn
  specialize h (fun a j => if i = j ∧ x i = a then -1 else 1)
  rw [Fintype.prod_eq_single i (fun j hj => by simp [Ne.symm hj]),
      Fintype.prod_eq_single i (fun j hj => by simp [Ne.symm hj])] at h
  simp only [hn, and_self, ↓reduceIte, and_false] at h
  exact (by decide : (-1 : ℤˣ) ≠ 1) h

omit [Fintype Ω] in
lemma separates (r s : Record ι Ω) (h : ∀ w, tone w r = tone w s) : r = s :=
  Record.ext
    (separate_list _ _ (fun z => by simpa [tone] using h (z,1)))
    (separate_list _ _ (fun z => by simpa [tone] using h (1,z)))

end Parities

variable {C : Stage} [C.Tensor]

section
variable {B : Bank C ι} {p : Ω → B.End} (hp : Diag p)
    (π : Equiv.Perm ι)

def raw (p : Ω → B.End) (π : Equiv.Perm ι) (x : ι → Ω) : B.obj.End :=
  (B.join π).conj (Hom.tensor fun i => p (x i) i (π i))

include hp in
lemma diag_raw : Diag (raw p π) :=
  (Diag.tensor (fun i => hp.map (B.eval i (π i)))).map (B.join π).conj.toRingHom

def proj : Record ι Ω → B.obj.End :=
  (diag_raw hp π).cluster (Record.ofLeft π)

lemma diag_proj : Diag (proj hp π) :=
  (diag_raw hp π).coarsen _

lemma sign_proj (w : Parity ι Ω) :
    (diag_proj hp π).sign (tone w) =
      (B.join π).conj (Hom.tensor fun i => B.signed hp w.1 w.2 i (π i)) := by
  unfold proj
  rw [Diag.coarsen_sign]
  symm
  change (B.join π).conj.toRingHom _ = _
  unfold Bank.signed
  rw [Diag.tensor_sign, Diag.map_sign]
  simp_rw [Function.comp_def, tone_ofLeft]
  rfl

lemma mask_raw (s : ι → Set Ω) :
    (diag_raw hp π).mask {x | ∀ i, x i ∈ s i} =
      (B.join π).conj
        (Hom.tensor fun i => (hp.map (B.eval i (π i))).mask (s i)) := by
  change _ = (B.join π).conj.toRingHom _
  rw [Diag.tensor_mask, Diag.map_mask]
  rfl

variable [C.Full] [DecidableEq ι]

lemma mask_proj (J : Set (Record ι Ω)) :
    (⨆ r : J, (proj hp π r).range) =
      (diag_raw hp π).blocks.mask (Record.ofLeft π ⁻¹' J) := by
  classical
  have e : (⨆ r : J, (proj hp π r).range) = (diag_proj hp π).blocks.mask J :=
    iSup_subtype
  rw [e, Diag.blocks_mask, Diag.blocks_mask]
  unfold proj
  rw [Diag.coarsen_mask]

variable [LinearOrder Ω]

lemma partition (J : Set (Record ι Ω)) (hJ : IsLowerSet J) :
    (⨆ r : {r : {r : Record ι Ω // r.Compat π} // r.val ∈ J},
        (diag_raw hp π).blocks.mask {x | ∀ i, x i ≤ r.val.val.left i}) =
      ⨆ r : J, (proj hp π r).range := by
  rw [mask_proj]
  apply le_antisymm
  · refine iSup_le fun r => iSup₂_le fun x hx => Blocks.block_le_mask _ ?_
    have hle : Record.ofLeft π x ≤ r.val.val := by
      rw [← r.val.property.ofLeft_eq]
      exact (Record.ofLeft_strictMono π).monotone hx
    exact hJ hle r.property
  · refine iSup₂_le fun x hx => ?_
    exact le_iSup_of_le ⟨⟨Record.ofLeft π x, Record.compat_ofLeft _ _⟩, hx⟩
      (Blocks.block_le_mask _ (fun _ => le_rfl))

end

section
variable {B : Bank C ι} {p : Ω → B.End} (hp : Diag p)
    {S : Type} (π : S → Equiv.Perm ι)

def family (r : Record ι Ω) (s : S) : B.obj.End :=
  proj hp (π s) r

lemma diag_family : Diag (family hp π) :=
  Diag.pi_iff.mpr fun s => diag_proj hp (π s)

variable [Fintype S] (X : S → C.Obj)

lemma sign_family (w : Parity ι Ω) :
    ((diag_family hp π).map (mux X _)).sign (tone w) =
      B.actAll X π (B.signed hp w.1 w.2) := by
  rw [← (diag_family hp π).map_sign, Bank.actAll_apply]
  congr 1
  funext s
  rw [Bank.act_apply, ← sign_proj]
  exact (diag_family hp π).map_sign (Pi.evalRingHom _ s) _

end

variable [C.Full] [C.TensorFlat] [C.TensorVol] [LinearOrder Ω]
    {B B' : Bank C ι} {D : B.Spans Ω}
    {p : Ω → B'.End} (hp : Diag p)
    {S : Type} [Fintype S] {π : S → Equiv.Perm ι}

theorem bounds [C.Rational]
    (hd : (D.stencil π).Valid) (d : Slot B.obj B'.obj)
    (hs : (D.stencil π).SplitOn d (family hp π))
    {X : S → C.Obj} (hX : 0 < (C.pi X).vol)
    (F : (C.pi X).Flt) {e : ℝ} (he : 0 ≤ e)
    (hmove : ∀ α β,
      move (pushF B'.obj.tensRight.cut F) (B'.actAll X π (B'.signed hp α β)) ≤
        e / 4 * Real.sqrt (C.pi X ⊗ₒ B'.obj).vol) :
    (D.stencil π).Bounds F e := by
  have hpos : 0 < (C.pi X ⊗ₒ B'.obj).vol := by
    rw [TensorVol.vol_tens]
    exact mul_pos hX B'.obj_pos
  apply Stencil.bounds_mux X hd hs (diag_family hp π) hpos he
  intro G
  rw [show e / 2 = 2 * (e / 4) by ring, mul_assoc]
  apply Diag.dist_grF_le _ tone tone_mul separates
  intro w
  rw [sign_family]
  exact hmove _ _

omit [Fintype S] in
theorem splitOn
    (d : Slot B.obj B'.obj)
    (hbox : ∀ (π : Equiv.Perm ι) (r),
      d.cut ((D.matched π).incl r).range =
      (B'.join π).hom.map
        ((Hom.tensor fun i => (hp.map (B'.eval i (π i))).mask
          (Set.Iic (r.val.left i))).range)) :
    (D.stencil π).SplitOn d (family hp π) := by
  classical
  intro s J hJ
  rw [Slot.cut_iSup]
  refine Eq.trans ?_ (partition hp (π s) J hJ)
  refine iSup_congr fun r => ?_
  rw [Diag.blocks_mask]
  refine (hbox _ _).trans ?_
  rw [← Iso.conj_range, ← mask_raw hp]
  rfl

omit [C.TensorFlat] [C.TensorVol] [Fintype ι] in
theorem prefix_mask
    (t : Enlarge B B')
    (h : ∀ k, (⨆ u ≤ k, (p u).range) = t.cut (D.prefixCut k))
    (i j : ι) (k : Ω) :
    ((hp.map (B'.eval i j)).mask (Set.Iic k)).range =
      (t.pair i j).cut ((D i j).incl k).range := by
  change _ = t.cut (D.prefixCut k) i j
  rw [← h k, ← Diag.blocks_mask]
  simp only [iSup_apply]
  rfl

omit [Fintype S] in
theorem splitOn_total
    (t : Enlarge B B')
    (h : ∀ k, (⨆ u ≤ k, (p u).range) = t.cut (D.prefixCut k)) :
    (D.stencil π).SplitOn t.total (family hp π) := by
  apply splitOn
  intro σ r
  change t.total.cut ((B.join σ).hom ∘ₒ
    Hom.tensor (fun i => (D i (σ i)).incl (r.val.left i))).range = _
  rw [Hom.range_comp, Hom.range_tensor, Hom.range_tensor]
  simp_rw [prefix_mask hp t h]
  exact t.total_cut σ _

end Split
end OAI.NumberTheory.BSD.MRP

namespace OAI.NumberTheory.BSD.MRP

/-! ## The estimates -/

lemma scale_bit {x y b w : ℝ} (hy : 0 < y) (hb : 0 < b) (hw : 0 < w)
    (h : x ≤ (b / 2)^2 * w^2 * y) :
    2 * Real.sqrt x / Real.sqrt y / w ≤ b := by
  rw [div_le_iff₀ hw, div_le_iff₀ (Real.sqrt_pos.2 hy)]
  have h' := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity), Real.sqrt_sq hw.le] at h'
  linarith

public theorem recording [Small.Lemma] [ConcreteToll] : Recording where
  valid hD π := hD.stencil π
  estimate Ω _ _ ε hε := by
    obtain ⟨δ, hδ, h⟩ := Small.Lemma.produce Ω (ε / 4) (by positivity)
    refine ⟨δ, hδ, fun m => ?_⟩
    obtain ⟨b, hb, make⟩ := h m
    refine ⟨b / 2, by positivity, ?_⟩
    intro C _ _ _ _ _ _ ι S _ _ B D X π F L w hD happrox hx hL hw hscale hlag hbit
    obtain ⟨T, bit, move_eq⟩ := ConcreteToll.produce π F hx hL hw hscale hlag
    have lt : T.bit ≤ b := bit.trans_le (scale_bit hx hb hw hbit)
    obtain ⟨B', t, p, hp, cover, cheap⟩ :=
      make T B D.prefixCut lt hD.monotone hD.cover happrox
    refine Split.bounds hp (hD.stencil π) t.total (Split.splitOn_total hp t cover)
      hx F (mul_nonneg hε.le hw.le) ?_
    intro α β
    rw [move_eq, TensorVol.vol_tens, show ε * w / 4 = ε / 4 * w by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (cheap α β) hw.le) (Real.sqrt_nonneg _)

end OAI.NumberTheory.BSD.MRP
