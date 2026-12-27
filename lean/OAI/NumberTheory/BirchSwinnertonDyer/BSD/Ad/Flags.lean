module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Bands
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Flag

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
# Flags and digit masks

Flags associated with a band split, or a wire split.
Compatibility with linear maps.
Stride and toggle on splits.
-/

variable {α β : Type*}

namespace Labels
variable {b c d : α → Band}

namespace Split
variable (h : Split b c d)

def flag : Flag (Labels b) (Labels c) (Labels d) where
  incl :=
    { toFun := extract b d
      map_zero' := extract_zero ..
      map_add' := extract_add (fun i => (h.right i).1) (fun i => (h i).hi.le) }
  proj :=
    { toFun := extract c b
      map_zero' := extract_zero ..
      map_add' := extract_add (fun i => (h i).lo.ge) (fun i => (h.left i).2) }
  e := h.equiv
  fst _ := rfl
  step x y := by
    refine Prod.ext ?_ (h.add_high x y)
    change extract c b (x + extract b d y) = extract c b x
    rw [extract_add (fun i => (h i).lo.ge) (fun i => (h.left i).2),
      extract_comp h.left, extract_below (fun i => (h i).seam.le), add_zero]

@[simp] lemma flag_incl (x : Labels d) : h.flag.incl x = extract b d x := rfl
@[simp] lemma flag_proj (x : Labels b) : h.flag.proj x = extract c b x := rfl
@[simp] lemma flag_e : h.flag.e = h.equiv := rfl

lemma equiv_add (x : Labels c) (y z : Labels d) :
    h.equiv.symm (x,y+z) = h.equiv.symm (x,y) + extract b d z :=
  h.flag.symm_add _ _ _

lemma maps [Fintype α] {b' c' d' : β → Band} (h' : Split b' c' d')
    {g : Matrix β α ℝ} (hb : PassBands g b b') (hc : PassBands g c c')
    (hd : PassBands g d d') :
    h.flag.Maps h'.flag hb.map hc.map hd.map where
  proj x := by
    rw [flag_proj, flag_proj, hb.map_apply, hc.map_apply,
      run_extract hc.high h.bottom.ge, extract_run (fun i => (h'.left i).2) hb.low]
  incl x := by
    rw [flag_incl, flag_incl, hb.map_apply, hd.map_apply,
      run_extract hb.high (fun i => (h.right i).1), extract_run h'.top.le hd.low]

lemma fits_respects [Fintype α] [DecidableEq α] {b' c' d' : α → Band} (h' : Split b' c' d')
    {g : Matrix α α ℝ} (hb : FitsBands g b b') (hc : FitsBands g c c')
    (hd : FitsBands g d d') :
    h.flag.Respects h'.flag hb.map hc.map hd.map :=
  (h.maps h' hb.pass hc.pass hd.pass).respects

include h
lemma fits_left [Fintype α] [DecidableEq α] {b' c' d' : α → Band} (h' : Split b' c' d')
    {g : Matrix α α ℝ} (hb : FitsBands g b b') (hd : FitsBands g d d') :
    FitsBands g c c' := by
  constructor
  · rw [← h.bottom, ← h'.bottom]; exact hb.low
  · rw [h.seam, h'.seam]; exact hd.low

lemma fits_right [Fintype α] [DecidableEq α] {b' c' d' : α → Band} (h' : Split b' c' d')
    {g : Matrix α α ℝ} (hb : FitsBands g b b') (hc : FitsBands g c c') :
    FitsBands g d d' := by
  constructor
  · rw [← h.seam, ← h'.seam]; exact hc.high
  · rw [← h.top, ← h'.top]; exact hb.high

end Split

lemma fits_inner [Fintype α] [DecidableEq α]
    {a m a' b' c' d' m' : α → Band}
    (h : Split b a m) (g : Split m c d) (h' : Split b' a' m') (g' : Split m' c' d')
    {p : Matrix α α ℝ} (hb : FitsBands p b b') (hc : FitsBands p c c') :
    FitsBands p m m' := by
  constructor
  · rw [g.bottom, g'.bottom]; exact hc.low
  · rw [← h.top, ← h'.top]; exact hb.high

lemma Split.equiv_relabel (h : Split b c d) (e : β ≃ α) (x) :
    h.equiv (relabel e b x) =
      Prod.map (relabel e c) (relabel e d) ((h.comp e).equiv x) :=
  Prod.ext (extract_relabel ..) (extract_relabel ..)

section Bundle
variable (b : α ⊕ β → Band)

/-- Split along two bundles of wires. -/
def bundleFlag : Flag (Labels b) (Labels (b ∘ Sum.inl)) (Labels (b ∘ Sum.inr)) where
  proj := (AddMonoidHom.fst ..).comp (bundle b).symm.toAddMonoidHom
  incl := (bundle b).toAddMonoidHom.comp (AddMonoidHom.inr ..)
  e := (bundle b).symm.toEquiv
  fst _ := rfl
  step x y := by simp; exact Prod.ext (add_zero _) rfl

@[simp] lemma bundleFlag_incl (x) : (bundleFlag b).incl x = bundle b (0,x) := rfl
@[simp] lemma bundleFlag_proj (x) : (bundleFlag b).proj x = ((bundle b).symm x).1 := rfl
@[simp] lemma bundleFlag_e : (bundleFlag b).e = (bundle b).symm.toEquiv := rfl

lemma bundle_shear_respects [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (g : Matrix β α ℝ) :
    (bundleFlag b).Respects (bundleFlag b) (run b b (shearMatrix g)) id id where
  proj x := by
    obtain ⟨x,rfl⟩ := (bundle b).surjective x
    simp [run_shear]
  step x a := by
    obtain ⟨⟨x,y⟩,rfl⟩ := (bundle b).surjective x
    simp only [bundleFlag_incl, id_eq, ← map_add, run_shear]
    congr 1
    apply Prod.ext <;> simp
    abel

variable {b}

lemma Split.equiv_bundle {c d} (h : Split b c d) (x) (y) :
    h.equiv (bundle b (x,y)) =
      (bundle c (((h.comp Sum.inl).equiv x).1, ((h.comp Sum.inr).equiv y).1),
       bundle d (((h.comp Sum.inl).equiv x).2, ((h.comp Sum.inr).equiv y).2)) :=
  Prod.ext (extract_bundle ..) (extract_bundle ..)

end Bundle

/-- Label masks also tensor. -/
def maskBundle : ((α → ZMod 2) × (β → ZMod 2)) ≃+ (α ⊕ β → ZMod 2) where
  toEquiv := (Equiv.sumArrowEquivProdArrow ..).symm
  map_add' _ _ := funext fun | .inl _ => rfl | .inr _ => rfl

lemma maskBundle_apply (x : (α → ZMod 2) × (β → ZMod 2)) :
    maskBundle x = Sum.elim x.1 x.2 := by
  funext i; cases i <;> rfl

def maskPerm (e : α ≃ β) : (α → ZMod 2) ≃+ (β → ZMod 2) where
  toEquiv := e.arrowCongr (.refl _)
  map_add' _ _ := rfl

@[simp] lemma maskPerm_apply (e : α ≃ β) (x) (i) : maskPerm e x i = x (e.symm i) := rfl

lemma toggle_bundle (b : α ⊕ β → Band) (j m x) :
    toggle b j m (bundle b x) = maskBundle
      (toggle (b ∘ Sum.inl) j (m ∘ Sum.inl) x.1,
        toggle (b ∘ Sum.inr) j (m ∘ Sum.inr) x.2) := by
  funext i; cases i <;> rfl

lemma stride_bundle (b : α ⊕ β → Band) (j m r) :
    stride b j m (maskBundle r) = bundle b
      (stride (b ∘ Sum.inl) j (m ∘ Sum.inl) r.1,
        stride (b ∘ Sum.inr) j (m ∘ Sum.inr) r.2) := by
  funext i; cases i <;> rfl

lemma toggle_relabel (e : α ≃ β) (b : β → Band) (j m x) :
    toggle b j m (relabel e b x) = maskPerm e (toggle (b ∘ e) j (m ∘ e) x) := by
  funext i
  obtain ⟨i,rfl⟩ := e.surjective i
  rw [maskPerm_apply, e.symm_apply_apply]
  simp [toggle]

lemma stride_relabel (e : α ≃ β) (b : β → Band) (j m r) :
    stride b j m (maskPerm e r) = relabel e b (stride (b ∘ e) j (m ∘ e) r) := by
  funext i
  obtain ⟨i,rfl⟩ := e.surjective i
  simp [stride]

end Labels

open Labels Matrix
variable [Fintype α] [DecidableEq α]

lemma shift_scalar_labels (c : α → Band) (k : ℤ) :
    ∃ b, ∃ h : FitsBands (((2:ℝ)^k) • (1 : Matrix α α ℝ)) b c,
      (∀ j m x, toggle c (j+k) m (h.map x) = toggle b j m x) ∧
      (∀ j m r, stride c (j+k) m r = h.map (stride b j m r)) := by
  obtain ⟨b,rfl⟩ : ∃ b : α → Band, c = fun i => (b i).shift k :=
    ⟨fun i => (c i).shift (-k), by ext <;> simp⟩
  have dm : ((2:ℝ)^k) • (1 : Matrix α α ℝ) =
      Matrix.diagonal (fun _ => (2:ℝ)^k) := by
    ext
    simp [one_apply, diagonal_apply]
  rw [dm]
  let c := fun i => (b i).shift k
  have h := FitsBands.diagonal b (fun _ => k)
  have hdecode (x : Labels b) i :
      decode c (h.map x) i = decode b x i * 2^k := by
    rw [mul_comm]
    exact decode_run_shift _ _ _ _
  refine ⟨b,h,?_,?_⟩
  · intro j m x
    funext i
    change m i * dyBit (j+k) (decode c (h.map x) i) =
      m i * dyBit j (decode b x i)
    rw [hdecode,dyBit_shift]
  · intro j m r
    funext i
    have ht : trim c (j+k) m i = trim b j m i := by
      simp [trim, c, Band.single_le_iff]
    refine (c i).decode_injective ?_
    change decode c (stride c (j+k) m r) i = decode c (h.map (stride b j m r)) i
    rw [hdecode, stride_decode, stride_decode, ht, zpow_add₀ (by norm_num), mul_assoc]

lemma GridIso.sum_eq {g : Matrix α α ℝ} {r s} (h : GridIso g r s) :
    (∑ i, (s i : ℝ)) * Real.log 2 =
      (∑ i, (r i : ℝ)) * Real.log 2 + Real.log |g.det| := by
  rw [h.abs_det, Real.log_zpow, Finset.sum_sub_distrib]
  push_cast
  ring

lemma FitsBands.baseLen {g : Matrix α α ℝ} {b c} (h : FitsBands g b c) (I : Span) :
    I.baseLen c = I.baseLen b + I.width * Real.log |g.det| := by
  have e d : I.baseLen d =
      I.hi * ((∑ i : α, (hi d i : ℝ)) * Real.log 2) -
      I.lo * ((∑ i : α, (lo d i : ℝ)) * Real.log 2) := by
    simp [Span.baseLen, finsum_eq_sum_of_fintype, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hi, lo, sub_mul, mul_assoc]
  rw [e, e, h.low.sum_eq, h.high.sum_eq, Span.width]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
