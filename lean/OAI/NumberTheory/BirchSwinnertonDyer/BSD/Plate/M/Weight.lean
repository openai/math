module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MBasic

/-!
# Weight operators on arrows

Grouping degrees by weight. Main operations: `scaleW` arbitrary
scaling, `δ` Euler derivation, `wt` weight projection.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M

variable {X Y Z : Obj}

lemma exists_scaleW (f : M X Y) (r : ℤ → ℚ) :
    ∃ g : M X Y, ∀ a b, g.part a b = r b • f.part a b := by
  induction f using M.induction with
  | add _ _ h k =>
    obtain ⟨f,h⟩ := h
    obtain ⟨g,k⟩ := k
    exact ⟨f+g, fun a b => by simp [h,k,smul_add]⟩
  | pure a b f hf =>
    refine ⟨r b • f, fun i j => ?_⟩
    rw [part_smul,hf.part]
    split
    · next h => rw [h.2]
    · simp

/-- Scale weight `b` components by `r b`. -/
def scaleW (f : M X Y) (r : ℤ → ℚ) : M X Y :=
  (exists_scaleW f r).choose

@[simp] lemma part_scaleW (f : M X Y) (r a b) :
    (f.scaleW r).part a b = r b • f.part a b :=
  (exists_scaleW f r).choose_spec a b


def scaleWL (r : ℤ → ℚ) : M X Y →ₗ[ℚ] M X Y :=
  (AddMonoidHom.mk' (fun f : M X Y => f.scaleW r)
    (fun _ _ => ext (by simp [smul_add]))).toRatLinearMap

@[simp] lemma scaleWL_apply (r) (f : M X Y) : scaleWL r f = f.scaleW r := rfl

@[simp] lemma scaleW_zero (q) :
    (0 : M X Y).scaleW q = 0 :=
  map_zero (scaleWL q)

@[simp] lemma scaleW_add (f f' : M X Y) (q) :
    (f+f').scaleW q = f.scaleW q + f'.scaleW q :=
  map_add (scaleWL q) f f'

@[simp] lemma scaleW_neg (f : M X Y) (q) :
    (-f).scaleW q = -(f.scaleW q) :=
  map_neg (scaleWL q) f

@[simp] lemma scaleW_sub (f f' : M X Y) (q) :
    (f-f').scaleW q = f.scaleW q - f'.scaleW q :=
  map_sub (scaleWL q) f f'

@[simp] lemma scaleW_smul (r : ℚ) (f : M X Y) (q) :
    (r • f).scaleW q = r • (f.scaleW q) :=
  map_smul (scaleWL q) r f

@[simp] lemma scaleW_zsmul (r : ℤ) (f : M X Y) (q) :
    (r • f).scaleW q = r • (f.scaleW q) :=
  map_zsmul (scaleWL q) r f

lemma scaleW_sum {ι : Type*} (s : Finset ι) (f : ι → M X Y) (q) :
    (∑ i ∈ s, f i).scaleW q = ∑ i ∈ s, (f i).scaleW q :=
  map_sum (scaleWL q) f s

/-- Projection to weight `b` (sum over co-degree). -/
def wt (f : M X Y) (b : ℤ) : M X Y :=
  f.scaleW (fun j => if j=b then 1 else 0)

def wtL (b : ℤ) : M X Y →ₗ[ℚ] M X Y :=
  scaleWL (fun j => if j=b then 1 else 0)

@[simp] lemma wtL_apply (b) (f : M X Y) : wtL b f = f.wt b := rfl

@[simp] lemma wt_zero (b) :
    (0 : M X Y).wt b = 0 :=
  map_zero (wtL b)

@[simp] lemma wt_add (f f' : M X Y) (b) :
    (f+f').wt b = f.wt b + f'.wt b :=
  map_add (wtL b) f f'

@[simp] lemma wt_neg (f : M X Y) (b) :
    (-f).wt b = -(f.wt b) :=
  map_neg (wtL b) f

@[simp] lemma wt_sub (f f' : M X Y) (b) :
    (f-f').wt b = f.wt b - f'.wt b :=
  map_sub (wtL b) f f'

@[simp] lemma wt_smul (r : ℚ) (f : M X Y) (b) :
    (r • f).wt b = r • (f.wt b) :=
  map_smul (wtL b) r f

@[simp] lemma wt_zsmul (r : ℤ) (f : M X Y) (b) :
    (r • f).wt b = r • (f.wt b) :=
  map_zsmul (wtL b) r f

lemma wt_sum {ι : Type*} (s : Finset ι) (f : ι → M X Y) (b) :
    (∑ i ∈ s, f i).wt b = ∑ i ∈ s, (f i).wt b :=
  map_sum (wtL b) f s

/-- Euler derivation with respect to weight. -/
def δ (f : M X Y) : M X Y := f.scaleW fun j => (j : ℚ)

def δL : M X Y →ₗ[ℚ] M X Y := scaleWL fun j => (j : ℚ)

@[simp] lemma δL_apply (f : M X Y) : δL f = f.δ := rfl

@[simp] lemma δ_zero :
    (0 : M X Y).δ = 0 :=
  map_zero δL

@[simp] lemma δ_add (f f' : M X Y) :
    (f+f').δ = f.δ + f'.δ :=
  map_add δL f f'

@[simp] lemma δ_neg (f : M X Y) :
    (-f).δ = -(f.δ) :=
  map_neg δL f

@[simp] lemma δ_sub (f f' : M X Y) :
    (f-f').δ = f.δ - f'.δ :=
  map_sub δL f f'

@[simp] lemma δ_smul (r : ℚ) (f : M X Y) :
    (r • f).δ = r • (f.δ) :=
  map_smul δL r f

@[simp] lemma δ_zsmul (r : ℤ) (f : M X Y) :
    (r • f).δ = r • (f.δ) :=
  map_zsmul δL r f

lemma δ_sum {ι : Type*} (s : Finset ι) (f : ι → M X Y) :
    (∑ i ∈ s, f i).δ = ∑ i ∈ s, (f i).δ :=
  map_sum δL f s

variable {a b k : ℤ} {A : Type} [AddCommGroup A] {s : Scale A} {i : A}
variable {f g : M X Y}

lemma Deg.scaleW (hf : f.Deg s i) (r) : (f.scaleW r).Deg s i :=
  fun _ _ h => hf (fun k => h (by simp [k]))

lemma Deg.wt (hf : f.Deg s i) (b) : (f.wt b).Deg s i := hf.scaleW _

lemma Deg.δ (hf : f.Deg s i) : f.δ.Deg s i := hf.scaleW _

lemma part_wt (f : M X Y) (b i j) :
    (f.wt b).part i j = if j=b then f.part i j else 0 := by
  by_cases h : j=b <;> simp [wt,h]

lemma weight_wt (f : M X Y) (b) : (f.wt b).Wt b :=
  fun _ i h => of_not_not fun (k : ¬i=b) => h (by rw [part_wt, _root_.ite_eq_right k])

lemma Deg.scaleW_eq (hf : f.Wt b) (r) : f.scaleW r = r b • f := by
  apply ext
  intro i j
  by_cases h : j = b
  · simp [h]
  · simp [hf.part_zero (a := i) h]

lemma Deg.wt_if (hf : f.Wt b) (j) : f.wt j = if j=b then f else 0 := by
  by_cases h : b=j
  · simp [M.wt,hf.scaleW_eq,h]
  · simp [M.wt,hf.scaleW_eq,h,Ne.symm h]

lemma Deg.wt_eq (hf : f.Wt b) : f.wt b = f := by rw [hf.wt_if, _root_.ite_eq_left rfl]

lemma Deg.δ_eq (hf : f.Wt b) : f.δ = (b:ℚ) • f :=
  hf.scaleW_eq _

lemma Deg.wt_pure (hf : f.KDeg k) (b) : (f.wt b).Pure (2*b-k) b := by
  intro i j h
  have hj : j=b := weight_wt f b h
  have : 2*j-i=k := hf.wt b h
  exact Prod.ext (show i = 2*b-k by omega) hj

lemma Deg.wt_pure_co (hf : f.Co a) (b) : (f.wt b).Pure a b :=
  fun _ _ h => Prod.ext (hf.wt b h) (weight_wt f b h)

lemma extW (h : ∀ b, f.wt b = g.wt b) : f = g :=
  ext fun a b => by
    simpa [part_wt] using congrArg (fun x => x.part a b) (h b)

@[simp] lemma wt_scaleW (f : M X Y) (r b) : (f.scaleW r).wt b = r b • f.wt b :=
  ext fun i j => by
    by_cases h : j=b <;> simp [part_wt,h]

@[simp] lemma wt_δ (f : M X Y) (b) : f.δ.wt b = (b:ℚ) • f.wt b :=
  wt_scaleW _ _ _

lemma wt_wt (f : M X Y) (b j) : (f.wt b).wt j = if j=b then f.wt b else 0 :=
  (weight_wt f b).wt_if j

lemma weight_iff : f.Wt b ↔ f.wt b = f :=
  ⟨Deg.wt_eq,fun h => by rw [← h]; exact weight_wt ..⟩

lemma deg_iff_wt : f.Deg s i ↔ ∀ b, (f.wt b).Deg s i :=
  ⟨Deg.wt, fun h _ b k => h b (by simpa [part_wt])⟩

lemma kDeg_iff : f.KDeg k ↔ ∀ b, (f.wt b).Pure (2*b-k) b :=
  ⟨Deg.wt_pure, fun h => deg_iff_wt.mpr (fun b => (h b).kDeg.rez (by omega))⟩

lemma finite_wt (f : M X Y) : {b | f.wt b ≠ 0}.Finite := by
  apply ((finite_part f).image Prod.snd).subset
  intro b hb
  by_contra hn
  apply hb
  apply ext
  intro i j
  by_cases h : j=b
  · subst j
    simp [part_wt]
    exact not_ne_iff.mp (fun k => hn ⟨(i,b),k,rfl⟩)
  · simp [part_wt,h]

lemma sum_wt (f : M X Y) (s : Finset ℤ) (h : ∀ b, f.wt b ≠ 0 → b ∈ s) :
    ∑ b ∈ s, f.wt b = f :=
  extW fun b => by
    simp [wt_sum,wt_wt]
    exact fun k => (not_ne_iff.mp (fun ne => k (h b ne))).symm

lemma δ_comp (f : M X Y) (g : M Y Z) :
    (f ≫ᵐ g).δ = f.δ ≫ᵐ g + f ≫ᵐ g.δ := by
  induction f using M.induction with
  | add _ _ h k => simp [h,k]; abel
  | pure _ _ _ hf =>
    induction g using M.induction with
    | add _ _ h k => simp [h,k]; abel
    | pure _ _ _ hg =>
      simp [(hf.weight.comp hg.weight).δ_eq, hf.weight.δ_eq,hg.weight.δ_eq,add_smul]

lemma δ_mul (f g : M X X) : (f*g).δ = f.δ * g + f * g.δ :=
  δ_comp _ _

lemma Deg.δ_zero (hf : f.Wt 0) : f.δ = 0 := by simp [hf.δ_eq]

@[simp] lemma δ_id (X : Obj) : (id X).δ = 0 := (pure_id X).weight.δ_zero
@[simp] lemma δ_one : (1 : M X X).δ = 0 := δ_id X
@[simp] lemma δ_m (u : X.Hom Y a) : u.m.δ = 0 := u.pure_m.weight.δ_zero

/-- Weight rule when the left factor is Weight-pure. -/
lemma Deg.wt_comp (hf : f.Wt b) (g : M Y Z) (j) :
    (f ≫ᵐ g).wt j = f ≫ᵐ g.wt (j-b) := by
  induction g using M.induction with
  | add _ _ h k => simp [h,k]
  | pure _ d _ hg =>
    rw [(hf.comp hg.weight).wt_if, hg.weight.wt_if]
    by_cases h : j = b + d
    · rw [_root_.ite_eq_left h, _root_.ite_eq_left (by omega)]
    · rw [_root_.ite_eq_right h, _root_.ite_eq_right (by omega), comp_zero]

/-- Weight rule when the right factor is Weight-pure. -/
lemma Deg.wt_pre (hf : f.Wt b) (h : M Z X) (j) :
    (h ≫ᵐ f).wt j = h.wt (j-b) ≫ᵐ f := by
  induction h using M.induction with
  | add _ _ h k => simp [h,k]
  | pure _ d _ hg =>
    rw [(hg.weight.comp hf).wt_if, hg.weight.wt_if]
    by_cases h : j = d + b
    · rw [_root_.ite_eq_left h, _root_.ite_eq_left (by omega)]
    · rw [_root_.ite_eq_right h, _root_.ite_eq_right (by omega), zero_comp]

lemma Deg.wt_comp₀ (hf : f.Wt 0) (g : M Y Z) (j) :
    (f ≫ᵐ g).wt j = f ≫ᵐ g.wt j := by rw [hf.wt_comp, sub_zero]

lemma Deg.wt_pre₀ (hf : f.Wt 0) (h : M Z X) (j) :
    (h ≫ᵐ f).wt j = h.wt j ≫ᵐ f := by rw [hf.wt_pre, sub_zero]

lemma Deg.scaleW_comp (hf : f.Wt 0) (g : M Y Z) (r) :
    (f ≫ᵐ g).scaleW r = f ≫ᵐ g.scaleW r :=
  extW fun _ => by simp [hf.wt_comp₀]

lemma Deg.scaleW_pre (hf : f.Wt 0) (h : M Z X) (r) :
    (h ≫ᵐ f).scaleW r = h.scaleW r ≫ᵐ f :=
  extW fun _ => by simp [hf.wt_pre₀]

lemma wt_comp (f : M X Y) (g : M Y Z) (s : Finset ℤ)
    (h : ∀ b, f.wt b ≠ 0 → b ∈ s) (j) :
    (f ≫ᵐ g).wt j = ∑ b ∈ s, f.wt b ≫ᵐ g.wt (j-b) := by
  conv_lhs => rw [← sum_wt f s h,sum_comp,wt_sum]
  exact Finset.sum_congr rfl (fun b _ => (weight_wt f b).wt_comp g j)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M
