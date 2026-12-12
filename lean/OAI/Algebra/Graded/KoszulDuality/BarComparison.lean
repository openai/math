import OAI.Algebra.Graded.KoszulDuality.HomologyBasis

/-!
Explicit inverse maps identify the tensor description of the two-sided bar construction with its
basis of words.
-/

namespace OAI.Algebra.Graded.KoszulDuality

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

/-! Comparison of the bars, when the left module has h-degree zero. -/

open BigradedComplex OAI.CategoryTheory.BigradedDG

theorem map_extend {X V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (a : Coefficients X) (g : X → V) :
    f (extend a g) = ⨍ₘ x ← a, f (g x) := by induction a using coefficients_ind' <;> simp [*]

namespace BarComparisonData

variable {I : Type} {C : PositiveCategory I} {i j k l : I} {M : KoszulDuality.RightModule C}
  {N : KoszulDuality.LeftModule C}

abbrev L (N : KoszulDuality.LeftModule C) := N.dgModule.underlying.left ()

abbrev dgBar (M : KoszulDuality.RightModule C) (N : KoszulDuality.LeftModule C) : BarData :=
  ⟨C.dg.semicategory, M.dgModule.underlying.right (), L N⟩

open Path

def toLeftTensor {i j : I} : (p : Path C i j) → N.G j → (L N).T p.len i
  | nil, y => ⌜y⌝
  | cons a p, y => ((L N).cons p.len ..).e ⌜a⌝ (toLeftTensor p y)

def toBar : Word M N → (dgBar M N).bar
  | barWord x p y => (dgBar M N).inc p.len (((dgBar M N).pairLayer p.len _).e ⌜x⌝ (toLeftTensor p y))

theorem toLeftTensor_ind (p : ∀ (n : ℕ) (i : I), (L N).T n i → Prop)
    (zero : ∀ n i, p n i 0)
    (add : ∀ n i x y, p n i x → p n i y → p n i (x+y))
    (smul : ∀ n i x, p n i x → ∀ c : ℂ, p n i (c • x))
    (gen : ∀ i j (r : Path C i j) (y : N.G j), p r.len i (toLeftTensor r y))
    (n : ℕ) (i : I) (x) : p n i x := by
  induction n generalizing p i with
  | zero =>
    change Coefficients (N.G i) at x
    induction x using coefficients_ind' with
    | zero => exact zero ..
    | add _ _ h k => exact add _ _ _ _ h k
    | ket y c => exact smul _ _ _ (gen i i nil y) c
  | succ n ih =>
    induction x using (L N).cons_induction with
    | _zero => exact zero ..
    | _add _ _ h k => exact add _ _ _ _ h k
    | _cons j a x =>
      refine ih (fun m j z => ∀ b, p (m+1) i (((L N).cons m j i).e b z))
        ?_ ?_ ?_ ?_ j x a
      · intros; rw [map_zero]; apply zero
      · intro _ _ _ _ h k b; rw [map_add]; exact add _ _ _ _ (h b) (k b)
      · intro _ _ _ h _ b; rw [map_smul]; exact smul _ _ _ (h b) _
      · intro j k r y b
        change Coefficients (C.A i j) at b
        induction b using coefficients_ind' with
        | zero => erw [map_zero,LinearMap.zero_apply]; apply zero
        | add _ _ h k => erw [map_add,LinearMap.add_apply]; exact add _ _ _ _ h k
        | ket a c =>
          erw [map_smul, LinearMap.smul_apply]
          apply smul
          exact gen i k (cons a r) y

theorem toBar_surj : Function.Surjective (extendL (@toBar I C M N)) := by
  let W := dgBar M N
  let R := LinearMap.range (extendL (@toBar I C M N))
  change ∀ z : W.lengthComplex.tot, z ∈ R
  apply W.lengthComplex.induction
  · exact R.zero_mem
  · intro n
    change ∀ x, W.inc n x ∈ R
    apply W.layer_induction
    · rw [map_zero]; exact R.zero_mem
    · intro i a x
      refine toLeftTensor_ind (fun n i z => ∀ b, W.inc n ((W.pairLayer n i).e b z) ∈ R)
        ?_ ?_ ?_ ?_ n i x a
      · intros; rw [map_zero, map_zero]; exact R.zero_mem
      · intro _ _ _ _ h k b; rw [map_add, map_add]; exact R.add_mem (h b) (k b)
      · intro _ _ _ h _ b; rw [map_smul, map_smul]; exact R.smul_mem _ (h b)
      · intro i j p y b
        change Coefficients (M.G i) at b
        induction b using coefficients_ind' with
        | zero => erw [map_zero,LinearMap.zero_apply,map_zero]; exact R.zero_mem
        | add _ _ h k => erw [map_add,LinearMap.add_apply,map_add]; exact R.add_mem h k
        | ket x c =>
          erw [map_smul, LinearMap.smul_apply, map_smul]
          exact R.smul_mem _ ⟨⌜barWord x p y⌝, extend_basisVec ..⟩
    · intro _ _ h k; rw [map_add]; exact R.add_mem h k
  · exact fun _ _ => R.add_mem

variable {A B : I → Cochain} {V : Type} [AddCommGroup V] [Module ℂ V]

def pack (f : ∀ i, A i →ₗ[ℂ] B i →ₗ[ℂ] V) : tensorSum A B →ₗ[ℂ] V :=
  Coprod.casesL fun i => Tensor.linear (f i)

theorem pack_wrap (f : ∀ i, A i →ₗ[ℂ] B i →ₗ[ℂ] V) (i x y) :
    pack f ((TensorSum.wrap A B i).e x y) = f i x y := by
  unfold pack TensorSum.wrap
  rw [Pairing.e_post, Coprod.casesL_put]
  rfl

inductive LeftWord (N : KoszulDuality.LeftModule C) (i : I)
  | w {j : I} : Path C i j → N.G j → LeftWord N i

open LeftWord

def put (a : C.A i j) : LeftWord N j → LeftWord N i
  | w p y => w (cons a p) y

def close (x : M.G i) : LeftWord N i → Word M N
  | w p y => barWord x p y

def toBarTail : ∀ n (i : I), (L N).T n i →ₗ[ℂ] Coefficients (LeftWord N i)
  | 0, _ => extendL fun y => ⌜w nil y⌝
  | n+1, _ => pack fun j =>
      (extend₂ (fun a t => ⌜put a t⌝)).compl₂ (toBarTail n j)

theorem unwrap_start (b : Coefficients (N.G i)) :
    toBarTail 0 i b = ⨍ₘ y ← b, ⌜w nil y⌝ := by rw [toBarTail]; rfl

theorem unwrap_cons {n} (a : Coefficients (C.A i j)) (z : (L N).T n j) :
    toBarTail (n+1) i (((L N).cons n j i).e a z) =
    ⨍ₘ b ← a, ⨍ₘ t ← toBarTail n j z, ⌜put b t⌝ := by
  rw [toBarTail, LeftModule.cons]
  erw [pack_wrap]
  rfl

theorem unwrap_toLeftTensor (p : Path C i j) (y : N.G j) :
    toBarTail p.len i (toLeftTensor p y) = ⌜w p y⌝ := by
  induction p with
  | nil => exact (unwrap_start ⌜y⌝).trans (extend_basisVec ..)
  | cons a p h =>
    change toBarTail (p.len+1) _ (((L N).cons _ _ _).e ⌜a⌝ (toLeftTensor p y)) = _
    rw [unwrap_cons, extend_basisVec, h, extend_basisVec]
    rfl

def toBarWord (n : ℕ) : (dgBar M N).layer n →ₗ[ℂ] Coefficients (Word M N) :=
  pack fun i => (extend₂ (fun x t => ⌜close x t⌝)).compl₂ (toBarTail n i)

theorem unbox_box {n} (x : Coefficients (M.G i)) (z : (L N).T n i) :
    toBarWord n (((dgBar M N).pairLayer n i).e x z) =
    ⨍ₘ u ← x, ⨍ₘ t ← toBarTail n i z, ⌜close u t⌝ := by
  unfold toBarWord BarData.pairLayer
  erw [pack_wrap]
  rfl

def decodeBar : (dgBar M N).bar →ₗ[ℂ] Coefficients (Word M N) :=
  (dgBar M N).lengthComplex.caseL toBarWord

theorem undo_inc {n} (z : (dgBar M N).layer n) :
    decodeBar ((dgBar M N).inc n z) = toBarWord n z :=
  (dgBar M N).lengthComplex.caseL_inc ..

theorem undo_toBar (w : Word M N) : decodeBar (toBar w) = ⌜w⌝ := by
  induction w using barWord_cases with
  | word x p y =>
    rw [toBar, undo_inc, unbox_box, extend_basisVec, unwrap_toLeftTensor, extend_basisVec]
    rfl

theorem left (a : Coefficients (Word M N)) : decodeBar (extend a toBar) = a := by
  simp [map_extend, undo_toBar]

/-- Terminal face in minus-differential convention. -/
def last (p : Path C i j) (y : N.G j) : Coefficients (LeftWord N i) :=
  match p.tail with
  | .nil => 0
  | .mk r b => r.sign • (⨍ₘ v ← N.act b y, ⌜w r v⌝)

theorem last_one (a : C.A i j) (y : N.G j) :
    last (cons a nil) y = ⨍ₘ v ← N.act a y, ⌜w nil v⌝ := by
  change (nil : Path C i i).sign • _ = _
  rw [sign_nil, one_smul]

theorem last_snoc (p : Path C i j) (a : C.A j k) (y : N.G k) :
    last (p.snoc a) y = p.sign • (⨍ₘ v ← N.act a y, ⌜w p v⌝) := by simp [last]

theorem last_cons (a : C.A i j) (b : C.A j k) (p : Path C k l) (y : N.G l) :
    last (cons a (cons b p)) y = -(⨍ₘ t ← last (cons b p) y, ⌜put a t⌝) := by
  induction p using casesSnoc with
  | nil =>
    rw [last_one]
    change last ((cons a nil).snoc b) y = _
    simp [last_snoc, put]
  | snoc => simp [← cons_snoc,last_snoc,put]

theorem tau (a : C.A i j) (p : Path C j k) (y : N.G k) :
    toBarTail p.len i ((L N).τ p.len i (toLeftTensor (cons a p) y)) =
      last (cons a p) y - (⨍ₘ r ← (cons a p).μ, ⌜w r y⌝) := by
  induction p generalizing i with
  | nil =>
    erw [toLeftTensor, LeftModule.τ_zero]
    change toBarTail 0 _ (extend₂ N.act ⌜a⌝ ⌜y⌝) = _
    simp [unwrap_start, last_one, μ, extend₂_apply]
  | cons b p ih =>
    change toBarTail (p.len+1) _ ((L N).τ (p.len+1) _
      (((L N).cons (p.len+1) _ _).e ⌜a⌝
        (toLeftTensor (cons b p) y))) = _
    erw [LeftModule.τ_cons (L N) p.len ⌜a⌝ (toLeftTensor (cons b p) y), map_sub, unwrap_cons,
        extend_basisVec]
    erw [ih b y]
    rw [toLeftTensor]
    erw [LeftModule.act_cons (n := p.len)]

    have e : (C.dg.semicategory.comp _ _ _).e ⌜a⌝ ⌜b⌝ = C.comp a b :=
      show extend₂ C.comp ⌜a⌝ ⌜b⌝ = _ by simp [extend₂_apply]
    erw [e, unwrap_cons]
    rw [last_cons]
    simp only [μ]
    simp [unwrap_toLeftTensor, put]
    abel

theorem last_close (x : M.G i) (p : Path C i j) (y : N.G j) :
    (⨍ₘ t ← last p y, ⌜close x t⌝) = -Hochschild.right (barWord x p y) := by
  induction p using casesSnoc with
  | nil => rw [BarProduct.nil_right,neg_zero]; exact extend_zero _
  | snoc => simp [last_snoc,BarProduct.snoc_right,close]

theorem face (x : M.G i) (a : C.A i j) (p : Path C j k) (y : N.G k) :
    toBarWord p.len ((dgBar M N).faceSum p.len
      (((dgBar M N).pairLayer (p.len+1) i).e ⌜x⌝ (toLeftTensor (cons a p) y))) =
    (⨍ₘ r ← (cons a p).μ, ⌜barWord x r y⌝) +
      Hochschild.left (barWord x (cons a p) y) + Hochschild.right (barWord x (cons a p) y) := by
  erw [BarData.face_pairLayer (dgBar M N) p.len i ⌜x⌝ (toLeftTensor (cons a p) y), map_sub,
      unbox_box, extend_basisVec]
  erw [tau]
  erw [toLeftTensor, BarData.first_cons]
  have e : ((dgBar M N).R.act _ _).e ⌜x⌝ ⌜a⌝ = M.act x a :=
    show extend₂ M.act ⌜x⌝ ⌜a⌝ = _ by simp [extend₂_apply]
  rw [e, unbox_box, unwrap_toLeftTensor]
  simp only [extend_basisVec, extend_sub, extend_extend, last_close, BarProduct.cons_left]
  simp only [close]
  abel

theorem toLeftTensor_gr (p : Path C i j) (y : N.G j) :
    toLeftTensor p y ∈ ((L N).T p.len i).G (intShift p.intDegree + (N.G _).degree y) := by
  induction p with
  | nil =>
    rw [intDegree, intShift_zero, zero_add]
    exact BasedComplex.mem_grade.mpr (.basisVec rfl)
  | cons a p ih =>
    rw [intDegree, intShift_add, add_assoc]
    exact ((L N).cons p.len ..).deg (BasedComplex.mem_grade.mpr (.basisVec rfl)) (ih y)

theorem toBar_gr (z : Word M N) : toBar z ∈ (dgBar M N).bar.G ((barProduct M N).degree z) := by
  induction z using barWord_cases with
  | word x p y =>
    rw [BarProduct.weight,
      show (N.G _).degree y + (M.G _).degree x+ p.degree = (M.G _).degree x +
        (intShift p.intDegree + (N.G _).degree y) + DoubleComplex.degreeShift p.len by
        rw [show p.degree = intShift p.intDegree + DoubleComplex.degreeShift p.len by ext <;> simp [degree, intShift, DoubleComplex.degreeShift]]
        abel]
    exact (dgBar M N).lengthComplex.inc_G
      (((dgBar M N).pairLayer p.len _).deg (BasedComplex.mem_grade.mpr (.basisVec rfl)) (toLeftTensor_gr p y))

variable (h : ∀ i, IsDegreeZero (N.G i))
include h

theorem toLeftTensor_d (p : Path C i j) (y : N.G j) :
    ((L N).T p.len i).d (toLeftTensor p y) = 0 := by
  induction p with
  | nil => exact (h _).closed _
  | cons a p ih =>
    change ((L N).T (p.len+1) _).d (((L N).cons _ _ _).e ⌜a⌝ (toLeftTensor p y)) = _
    erw [Pairing.deriv, ih]
    have e : (C.dg.semicategory.homComplex _ _).d ⌜a⌝ = 0 := (C.isDegreeZero _ _).closed _
    rw [e, map_zero, map_zero, LinearMap.zero_apply, zero_add]; rfl

theorem internal (x : M.G i) (p : Path C i j) (y : N.G j) :
    toBarWord p.len (((dgBar M N).layer p.len).d
      (((dgBar M N).pairLayer p.len i).e ⌜x⌝ (toLeftTensor p y))) =
      ⨍ₘ u ← (M.G i).d x, ⌜barWord u p y⌝ := by
  erw [Pairing.deriv]
  have e : ((dgBar M N).R.C i).d ⌜x⌝ = (M.G i).d x := extend_basisVec (M.G i).d x
  erw [toLeftTensor_d h p y, map_zero, add_zero, e, unbox_box, unwrap_toLeftTensor]
  simp [close]

theorem undo_d (x : M.G i) (p : Path C i j) (y : N.G j) :
    decodeBar ((dgBar M N).bar.d (toBar (barWord x p y))) = (barProduct M N).d (barWord x p y) := by
  rw [toBar, BarProduct.diff, (h _).diff, BasedComplex.sign, h _ y, KoszulDuality.sign_zero,
      one_smul, extend_zero, zero_add]
  cases p with
  | nil =>
    erw [BarData.d_inc_zero, undo_inc, internal h x nil y]
    simp [μ, BarProduct.nil_left, BarProduct.nil_right]
  | cons a p =>
    change decodeBar ((dgBar M N).bar.d ((dgBar M N).inc (p.len+1)
      (((dgBar M N).pairLayer (p.len+1) i).e ⌜x⌝ (toLeftTensor (cons a p) y)))) = _
    rw [BarData.d_inc_succ, map_add, map_smul, undo_inc, undo_inc, face]
    erw [internal h x (cons a p) y]
    simp only [Path.sign, len, KoszulDuality.sign, zpow_natCast]
    abel

theorem toBar_d (z : Word M N) :
    extend ((barProduct M N).d z) toBar = (dgBar M N).bar.d (toBar z) := by
  obtain ⟨a, ha⟩ := toBar_surj ((dgBar M N).bar.d (toBar z))
  have e : a = (barProduct M N).d z := by
    calc
      a = decodeBar (extendL toBar a) := (left a).symm
      _ = _ := by
        rw [ha]
        clear ha
        induction z using barWord_cases
        apply undo_d h
  exact e ▸ ha

def toBarMap (h : ∀ i, IsDegreeZero (N.G i)) : Hom (barProduct M N).chain (dgBar M N).bar where
  map := extendL toBar
  preservesDegree := fun _ _ hx => extend_mem fun _ k => BasedComplex.mem_grade.mp hx _ k ▸ toBar_gr _
  comm := fun a => by
    change extend (extend a (barProduct M N).d) toBar = (dgBar M N).bar.d (extend a toBar)
    set_option backward.isDefEq.respectTransparency false in simp [map_extend, toBar_d h]

theorem toBarMap_bij : Function.Bijective (toBarMap (M := M) h) :=
  ⟨Function.LeftInverse.injective (g := decodeBar) left, toBar_surj⟩

end BarComparisonData

open Function

theorem iso_bij {X Y : Cochain} (f : Hom X Y) (h : Bijective f) :
    Bijective (Morita.CohomologyMap.ofMap f) := by
  constructor
  · intro x y e
    obtain ⟨a, ca, rfl⟩ := X.surj x
    obtain ⟨b, cb, rfl⟩ := X.surj y
    obtain ⟨z, hz⟩ := (Y.cl_eq ..).mp e
    obtain ⟨t, rfl⟩ := h.surjective z
    exact (X.cl_eq ..).mpr ⟨t, h.injective ((f.comm t).trans (hz.trans (map_sub f.map a b).symm))⟩
  · intro y
    obtain ⟨b, cb, rfl⟩ := Y.surj y
    obtain ⟨a, rfl⟩ := h.surjective b
    exact ⟨X.cl a (h.injective ((f.comm a).trans (cb.trans (map_zero f.map).symm))), rfl⟩

def HomologyIso (X Y : Cochain) := ∃ f : Morita.CohomologyMap X Y, Bijective f

theorem HomologyIso.symm {X Y : Cochain} : HomologyIso X Y → HomologyIso Y X
  | ⟨f,h⟩ => ⟨f.inv h,f.inv_bijective h⟩

theorem HomologyIso.trans {X Y Z : Cochain} : HomologyIso X Y → HomologyIso Y Z → HomologyIso X Z
  | ⟨f,h⟩, ⟨g,k⟩ => ⟨g.comp f,k.comp h⟩

def barTensor {I : Type} {A : Morita.IndexedCategory I} (P : Morita.RightModule A)
    (Q : Morita.LeftModule A) :=
  (P ⊚ Q).c () ()

theorem barTensor_homologyIso {I : Type} {A : Morita.IndexedCategory I}
    {P P' : Morita.RightModule A} {Q Q' : Morita.LeftModule A}
    (u : Morita.DerivedEquivalence P P') (v : Morita.DerivedEquivalence Q Q') :
      HomologyIso (barTensor P Q) (barTensor P' Q') :=
  let f := (u.append Q).trans (v.prepend P')
  ⟨f.cohomMap, f.bijective () ()⟩

variable {I : Type} {C : PositiveCategory I}

theorem barProduct_barTensor (M : KoszulDuality.RightModule C) (N : KoszulDuality.LeftModule C)
    (h : ∀ i, IsDegreeZero (N.G i)) :
    HomologyIso (barProduct M N).chain (barTensor M.dgModule N.dgModule) :=
  ⟨_, iso_bij _ (BarComparisonData.toBarMap_bij h)⟩

theorem hh_barTensor (C : PositiveCategory I) :
    HomologyIso (Hochschild.bar C.delta).chain (barTensor C.delta.out.dgModule
        C.delta.into.dgModule) := by
  refine HomologyIso.trans (HomologyIso.symm ⟨_, DiagonalResolution.quasi_augmentationPairing C⟩) ?_
  refine (barProduct_barTensor C.diagonalResolution.out C.delta.into
      (fun _ => C.isDegreeZero _ _)).trans ?_
  let f := (DiagonalResolution.eps C).out
  exact barTensor_homologyIso (f.dgModule.toDerivedIso
      (f.quasi fun _ => DiagonalResolution.eps_quasi C _ _)) (.refl _)

end

end OAI.Algebra.Graded.KoszulDuality

namespace OAI.Algebra.Graded.KoszulDuality

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open Function BigradedComplex OAI.CategoryTheory.BigradedDG
open BarComparisonData Path

variable {I : Type} {C : PositiveCategory I} {i j k l : I} {M : KoszulDuality.RightModule C}
  {N : KoszulDuality.LeftModule C}

def toTensor : {i j : I} → (p : Path C i j) → BarWord C.dg.semicategory p.len j i
  | _,_, nil => .nil _
  | _,_, cons a p => .cons ⌜a⌝ (toTensor p)

lemma use_toTensor (p : Path C i j) (y : N.G j) :
    (toTensor p).applyTo (L N) ⌜y⌝ = toLeftTensor p y := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [toLeftTensor, ←ih]; rfl

lemma toBar_toTensor (x : M.G i) (p : Path C i j) (y : N.G j) :
    toBar (barWord x p y) =
    (dgBar M N).inc p.len ((dgBar M N).word (toTensor p) ⌜x⌝ ⌜y⌝) := by
  rw [toBar, ←use_toTensor]; rfl

abbrev RightModule.modR (M : KoszulDuality.RightModule C) := M.dgModule.underlying.right ()

abbrev dgBarResolution (M : KoszulDuality.RightModule C) :=
  (M.dgModule ⊚ C.dg.diagonal).underlying.right ()

def barComparisonHom (M : KoszulDuality.RightModule C) (i) :
    Hom ((barResolution M).modR.C i) ((dgBarResolution M).C i) :=
  toBarMap (M := M) (N := C.delta.leftModule i) (fun _ => C.isDegreeZero _ _)

lemma encodeTensor (x : M.G i) (p : Path C i j) (a : C.A j k) (b : C.A k l) :
    ((dgBarResolution M).act l k).e (toBar (M := M) (N := C.delta.leftModule k)
        (barWord x p a)) ⌜b⌝ =
    ⨍ₘ u ← C.comp a b, toBar (M := M) (N := C.delta.leftModule l) (barWord x p u) := by

  simp only [toBar_toTensor]
  refine ((C.dg.diagonal.underlying.terminalAct l k).total_word M.modR
      (toTensor p) ⌜x⌝ ⌜a⌝ ⌜b⌝).trans ?_
  let W := dgBar M (C.delta.leftModule l)
  change W.inc p.len (W.word (toTensor p) ⌜x⌝ (extend₂ C.comp ⌜a⌝ ⌜b⌝)) = _
  rw [extend₂_apply, extend_basisVec, extend_basisVec]
  nth_rw 1 [←extend_id (C.comp a b)]
  exact map_extend ((W.inc p.len).comp (W.word (toTensor p) ⌜x⌝)) _ basisVec

lemma coefficients_bilin {X Y Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (f g : Coefficients X →ₗ[ℂ] Coefficients Y →ₗ[ℂ] Z)
    (h : ∀ x y, f ⌜x⌝ ⌜y⌝ = g ⌜x⌝ ⌜y⌝) (a b) : f a b = g a b := by
  induction a using coefficients_ind' with
  | ket x c =>
    rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
    congr 1
    induction b using coefficients_ind' <;> simp [*]
  | _ => simp [*]

def barComparison (M : KoszulDuality.RightModule C) :
    (barResolution M).modR.Morphism (dgBarResolution M) where
  hom := barComparisonHom M
  naturality l k :=
    coefficients_bilin (X := (barResolution M).G k) (Y := C.A k l)
      (((barResolution M).modR.act l k).post (barComparisonHom M l)).e
      (((dgBarResolution M).act l k).arg₁ (barComparisonHom M k)).e (by
        intro y b
        change extend (extend₂ (barResolution M).act ⌜y⌝ ⌜b⌝)
          (toBar (M := M) (N := C.delta.leftModule l)) =
          ((dgBarResolution M).act l k).e (extend ⌜y⌝ (toBar (M := M) (N := C.delta.leftModule k))) ⌜b⌝
        erw [extend₂_apply, extend_basisVec, extend_basisVec, extend_basisVec]
        induction y using BarResolution.ind with
        | sp x p a =>
          rw [BarResolution.act]
          simp only [extend_extend, extend_basisVec]
          exact (encodeTensor x p a b).symm)

theorem barComparison_bij (M : KoszulDuality.RightModule C) (i) :
    Bijective ((barComparison M).hom i) :=
  toBarMap_bij (M := M) (N := C.delta.leftModule i) (fun _ => C.isDegreeZero _ _)

end

end OAI.Algebra.Graded.KoszulDuality
