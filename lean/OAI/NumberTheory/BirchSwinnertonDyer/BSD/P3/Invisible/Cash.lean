module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.Inset
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.Receipt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Red
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Index


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

attribute [-simp] End.one_def End.mul_def

namespace BSD.P3.Invisible

open Vol SharedCat

private lemma shift_cokernel
    {C : Type*} [Category* C] [Abelian C] {A B : C} {n : ℕ} [NeZero n]
    (p : Parts (fun _ : Fin n => B) A) (a : ℕ) (f : A ⟶ A)
    (h : ∀ i : Fin n, p.ι i ≫ f =
      a • p.ι i - if hi : i.val + 1 < n then p.ι ⟨_,hi⟩ else 0) :
    Nonempty (cokernel f ≅ cokernel (a ^ n • 𝟙 B)) := by
  let y := p.ι 0 ≫ cokernel.π f
  have span (k : ℕ) (hk : k < n) : p.ι ⟨k,hk⟩ ≫ cokernel.π f = a ^ k • y := by
    induction k with
    | zero => rw [pow_zero, one_smul]; rfl
    | succ k ih =>
      have eq : (p.ι ⟨k,by omega⟩ ≫ f) ≫ cokernel.π f = 0 := by simp
      rw [h, _root_.dite_eq_left hk, Preadditive.sub_comp, Preadditive.nsmul_comp,
        ih, ← mul_smul, ← pow_succ'] at eq
      exact (sub_eq_zero.mp eq).symm
  have pos : n ≠ 0 := NeZero.ne _
  have kills : (a ^ n • 𝟙 B) ≫ y = 0 := by
    have eq : (p.ι ⟨n-1,by omega⟩ ≫ f) ≫ cokernel.π f = 0 := by simp
    rw [h, _root_.dite_eq_right (by simp; omega), sub_zero, Preadditive.nsmul_comp,
      span, ← mul_smul, ← pow_succ', Nat.sub_add_cancel (by omega)] at eq
    simpa using eq
  let π := cokernel.π (a ^ n • 𝟙 B)
  let z := p.desc (fun i => a ^ i.val • π)
  have j : f ≫ z = 0 := by
    apply p.ι_ext
    intro i
    unfold z
    rw [← Category.assoc, h, Preadditive.sub_comp, Preadditive.nsmul_comp, p.ι_desc,
      ← mul_smul, ← pow_succ', comp_zero]
    split
    · rw [p.ι_desc]; exact sub_self _
    · rw [zero_comp, sub_zero, show i.val + 1 = n by omega]
      rw [← Category.id_comp π, ← Preadditive.nsmul_comp]
      exact cokernel.condition _
  refine ⟨⟨cokernel.desc _ z j, cokernel.desc _ y kills, ?_, ?_⟩⟩
  · rw [← cancel_epi (cokernel.π f), cokernel.π_desc_assoc, Category.comp_id]
    apply p.ι_ext
    rintro ⟨i,hi⟩
    unfold z π
    rw [span, ← Category.assoc, p.ι_desc, Preadditive.nsmul_comp, cokernel.π_desc]
  · rw [← cancel_epi (cokernel.π _), cokernel.π_desc_assoc, Category.comp_id]
    unfold y
    rw [Category.assoc, cokernel.π_desc]
    simp [z,π]

variable {T : Probe} [T.Saturated] {W : Lat T}

namespace Wheel

variable (s : Wheel W)

def moneyParts (j) : Parts (fun _ : Cog j => (s.tooth j).form) W.form where
  ι i := ((s.p j).ι i).form (s.incl j i)
  π i := ((s.p j).π i).form (s.proj j i)
  ι_π i := by
    apply Lat.form_ext
    simp
    simpa [-Parts.ι_π] using congrArg (fun f => f.arch.hom) ((s.p j).ι_π i)
  ι_π_ne h := by
    apply Lat.form_ext
    simp
    simpa using congrArg (fun f => f.arch.hom) ((s.p j).ι_π_ne h)
  sum_id := by
    refine ⟨Finset.univ, Lat.form_ext ?_⟩
    simpa using congrArg (fun f => f.arch.hom)
      ((s.p j).total (s := Finset.univ) (by simp))

lemma cash (a : ℕ) (j) :
    Nonempty (cokernel (arrow ((a : W.A) - s.shift 1 j)) ≅
      cokernel (a ^ (2 ^ j) • 𝟙 (s.tooth j).form)) := by
  refine shift_cokernel (s.moneyParts j) a _ (fun i => ?_)
  have k : (s.p j).ι i ≫ run (s.shift 1 j) =
      if h : i.val + 1 < 2 ^ j then (s.p j).ι ⟨_,h⟩ else 0 := by
    split
    · exact s.ι_nudge i _ (by simp)
    · rw [ι_shift]
      exact Finset.sum_eq_zero (fun _ _ => _root_.ite_eq_right (by omega))
  rw [show arrow ((a : W.A) - s.shift 1 j) = a • 𝟙 _ - arrow (s.shift 1 j) by simp [arrow],
    Preadditive.comp_sub]
  rw [Preadditive.comp_nsmul, Category.comp_id]
  congr 1
  apply Lat.form_ext
  split_ifs at k ⊢ <;> simpa [moneyParts, arrow_eq, run]
    using congrArg (fun f => f.arch.hom) k

end Wheel

lemma profile_scalar (W : Lat T) {n : ℕ} (hn : 0 < n) :
    Profile (cokernel (n • 𝟙 W.form)) (W.dim * Real.log n)
      (fun p => W.dim * tax n p) := by
  have := scalar_mono (X := W) hn
  refine ⟨size_cokernel_zero _, ?_, fun p => ?_⟩
  · rw [← log_tgt]
    simpa using W.finite.logDet_nat n hn
  · rw [← neg_inj, ← log_fin, scalar_log_fin _ hn, sizeT_form]

open Probe Probe.RAb

/-- Denominator of a scaled inverse is length of the corresponding
multiple of the cokernel. -/
lemma cash_in (x : W.A) [IsIso (run x)] (m : ℕ) :
    (m • inv (run x)).denom = erk (m • 𝟙 (cokernel (arrow x)).src) := by
  let π : W.disc ⟶ (cokernel (arrow x)).src := Form.srcMap (cokernel.π (arrow x))
  let f : W.disc ⟶ W.disc := Form.srcMap (arrow x)
  have ex : ExactPair f π := (ExactPair.cokernel (arrow x)).map (Form.srcFunctor T)
  have : Epi π := (Form.srcFunctor T).map_epi _
  have ker : Part.preimage 0 π = Part.image ⊤ f := by
    have h : imageSubobject f = kernelSubobject π :=
      (ShortComplex.exact_iff_image_eq_kernel _).mp ex.exact
    rw [← Part.bot_eq_zero, ← Subobject.part_kernel, ← Subobject.part_image, h]
  let i := W.incl ≫ (inv (run x)).arch.hom
  have eq : (run x).arch.hom ≫ (inv (run x)).arch.hom = 𝟙 _ := by
    simp
  have : Mono i := by
    have : Mono (inv (run x)).arch.hom :=
      mono_of_mono_fac (show (inv (run x)).arch.hom ≫ (run x).arch.hom = 𝟙 _ by
        simp)
    unfold i; infer_instance
  have e₁ : f ≫ i = W.incl := by
    unfold i
    have d : f ≫ W.incl = W.incl ≫ (run x).arch.hom := (Form.comm (arrow x)).symm
    rw [← Category.assoc, d, Category.assoc, eq, Category.comp_id]
  have e₂ : (m • 𝟙 _) ≫ i = W.incl ≫ (m • inv (run x)).arch.hom := by simp [i]
  have e₃ : π ≫ (m • 𝟙 _) = (m • 𝟙 _) ≫ π := by simp
  rw [erk_eq, ← Part.image_top π, ← Part.image_comp, e₃,
    Part.image_comp, h_image, ker, ← h_image_of_mono _ _ i,
    ← Part.image_comp, ← Part.image_comp, e₁, e₂, Lat.denom_eq_h]
  rfl

abbrev modN {C : Type*} [Category* C] [Abelian C] (n : ℕ) (X : C) :=
  cokernel (n • 𝟙 X)

private lemma action {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (L : Len D ENNReal) (M : C) (m : ℕ) :
    L.rk (m • 𝟙 (F.obj M)) + L (F.obj (modN m M)) = L (F.obj M) := by
  let g := F.map (cokernel.π (m • 𝟙 M))
  have : Epi g := F.map_epi _
  have h : ExactPair (m • 𝟙 _) g := by
    have e : m • 𝟙 _ = F.map (m • 𝟙 M) := by simp
    rw [e]
    exact (ExactPair.cokernel _).map F
  have k : L.rk (m • 𝟙 (F.obj M)) + L.rk g = L (F.obj M) := L.rk_add_rk h.exact
  rw [L.rk_of_epi g] at k
  exact k

lemma withdrawal (M : Form T) (m : ℕ) :
    erk (m • 𝟙 M.src) + total (modN m M) = total M :=
  action (Form.srcFunctor T) (LengthInf.std T.RAb) M m

namespace modN

variable {C : Type*} [Category* C] [Abelian C] {X Y : C}

def map (m : ℕ) (e : X ≅ Y) : modN m X ≅ modN m Y :=
  cokernel.mapIso _ _ e e (by simp)

abbrev π (m : ℕ) (X : C) : X ⟶ modN m X := cokernel.π _

lemma kill (m) (X : C) : m • π m X = 0 := by
  rw [← Category.id_comp (π ..), ← Preadditive.nsmul_comp]
  exact cokernel.condition _

lemma kill_mul {m k} (h : m ∣ k) : k • π m X = 0 := by
  obtain ⟨r,rfl⟩ := h
  rw [mul_comm, mul_smul, kill, smul_zero]

lemma descend (m : ℕ) (f : X ⟶ Y) (h : m • f = 0) :
    ∃ g, π m X ≫ g = f :=
  ⟨cokernel.desc _ _ (by simpa using h), cokernel.π_desc ..⟩

lemma nested (m n) (X : C) :
    Nonempty (modN m (modN n X) ≅ modN (m.gcd n) X) := by
  obtain ⟨f,hf⟩ := descend n (π _ X) (kill_mul (m.gcd_dvd_right n))
  have k : m • f = 0 := by
    rw [← cancel_epi (π n X), Preadditive.comp_nsmul, hf, comp_zero]
    exact kill_mul (m.gcd_dvd_left n)
  obtain ⟨g,hg⟩ := descend m f k
  have l : m.gcd n • (π n X ≫ π m _) = 0 := by
    rw [← natCast_zsmul, Nat.gcd_eq_gcd_ab, add_smul, mul_comm (m:ℤ), mul_comm (n:ℤ),
      mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, ← Preadditive.comp_nsmul, kill,
      ← Preadditive.nsmul_comp, kill, comp_zero, zero_comp, smul_zero, smul_zero, zero_add]
  obtain ⟨e,he⟩ := descend _ _ l
  refine ⟨⟨g,e,?_,?_⟩⟩
  · rw [← cancel_epi (π m _), ← Category.assoc, hg, Category.comp_id, ← cancel_epi (π n _),
      ← Category.assoc, hf, he]
  · rw [← cancel_epi (π _ _), ← Category.assoc, he, Category.assoc, hg, hf, Category.comp_id]

end modN

lemma cash_amount {n : ℕ} (hn : 0 < n) (x : W.A) [IsIso (run x)] (Z : Lat T)
    (e : cokernel (arrow x) ≅ modN n Z.form) (m : ℕ) :
    (m • inv (run x)).denom.toReal =
      Z.dim * Real.log n - Z.dim * Real.log (m.gcd n) := by
  have h := (profile_scalar Z hn).iso e.symm
  have k := (profile_scalar Z (Nat.gcd_pos_of_pos_right m hn)).iso
    ((modN.map m e) ≪≫ (modN.nested m n Z.form).some).symm
  apply eq_sub_of_add_eq
  rw [← h.val_total, ← k.val_total, ← ENNReal.toReal_add (Lat.Hom.denom_ne_top _)
    (total_ne_top.mpr k.zero), cash_in, withdrawal]

end BSD.P3.Invisible

end OAI.NumberTheory.BirchSwinnertonDyer
