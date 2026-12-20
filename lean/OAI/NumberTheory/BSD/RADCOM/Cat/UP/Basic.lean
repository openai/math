module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Image

/-!
# Basic API for the rank ultraproduct
-/

@[expose] public section
noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}

section Fits

theorem Fits.of_le (hx : Fits U X) (h : ∀ᶠ i in (U : Filter ι), (Y i).rk ≤ (X i).rk) :
    Fits U Y := by
  obtain ⟨b, hb⟩ := hx
  exact ⟨b, (h.and hb).mono fun _ ⟨h₁, h₂⟩ => h₁.trans h₂⟩

theorem Fits.congr (hx : Fits U X) (h : ∀ᶠ i in (U : Filter ι), X i = Y i) : Fits U Y :=
  hx.of_le (h.mono fun _ he => le_of_eq (congrArg _ he.symm))

theorem Fits.of_tendsto {r : ℝ} (h : Tendsto (fun i => (X i).rk) U (𝓝 r)) :
    Fits U X := by
  obtain ⟨b, hb⟩ := exists_gt r
  exact ⟨b, h.eventually (ge_mem_nhds hb)⟩

theorem FitsArr.of_on (hx : Fits U X) (hy : Fits U Y)
    (h : ∀ᶠ i in (U : Filter ι), f i :ₒ X i ⟶ Y i) :
    FitsArr U f :=
  ⟨hx.congr (h.mono fun _ hf => hf.src.symm), hy.congr (h.mono fun _ hf => hf.tgt.symm)⟩

theorem FitsArr.of_par (hf : FitsArr U f)
    (h : ∀ᶠ i in (U : Filter ι), (g i).Par (f i)) :
    FitsArr U g := .of_on hf.src hf.tgt h

theorem FitsArr.congr (hf : FitsArr U f) (h : ∀ᶠ i in (U : Filter ι), f i = g i) :
    FitsArr U g := hf.of_par (h.mono fun _ he => he ▸ .refl _)

theorem FitsCut.congr (ha : FitsCut U A) (h : ∀ᶠ i in (U : Filter ι), A i = B i) :
    FitsCut U B := ha.mono (h.mono fun _ he => he.ge)

theorem fits_zero : Fits U (C := C) (fun _ => 0) :=
  ⟨0, .of_forall fun _ => by rw [Ob.rk, Ob.full_zero, Cut.len_bot]⟩

theorem Fits.id (hx : Fits U X) : FitsArr U (fun i => (X i).id) := ⟨hx, hx⟩

theorem Fits.zero (hx : Fits U X) (hy : Fits U Y) :
    FitsArr U (fun i => (X i).zero (Y i)) := ⟨hx, hy⟩

theorem Fits.full (hx : Fits U X) : FitsCut U (fun i => (X i).full) :=
  .full hx

theorem Fits.cut (hx : Fits U X)
    (h : ∀ᶠ i in (U : Filter ι), A i ≤ (X i).full) :
    FitsCut U A := hx.full.mono h

theorem FitsArr.comp (hg : FitsArr U g) (hf : FitsArr U f) :
    FitsArr U (fun i => g i ⊚ f i) := ⟨hf.src, hg.tgt⟩

theorem FitsArr.neg (hf : FitsArr U f) : FitsArr U (fun i => -f i) :=
  ⟨hf.src, hf.tgt⟩

theorem FitsArr.add (hf : FitsArr U f) : FitsArr U (fun i => f i + g i) :=
  ⟨hf.src, hf.tgt⟩

theorem FitsArr.sub (hf : FitsArr U f) : FitsArr U (fun i => f i - g i) :=
  ⟨hf.src, hf.tgt⟩

theorem FitsCut.bot : FitsCut U (C := C) (fun _ => ⊥) :=
  fits_zero.cut (.of_forall fun _ => bot_le)

theorem FitsCut.inf_left (hb : FitsCut U B) : FitsCut U (fun i => A i ⊓ B i) :=
  hb.mono (.of_forall fun _ => inf_le_right)

theorem FitsCut.inf_right (ha : FitsCut U A) : FitsCut U (fun i => A i ⊓ B i) :=
  ha.mono (.of_forall fun _ => inf_le_left)

theorem FitsArr.map (hf : FitsArr U f) : FitsCut U (fun i => (f i).map (A i)) :=
  hf.tgt.cut (.of_forall fun _ => Arr.map_le_full ..)

theorem FitsArr.comap (hf : FitsArr U f) : FitsCut U (fun i => (f i).comap (A i)) :=
  hf.src.cut (.of_forall fun _ => Arr.comap_le_full ..)

theorem FitsArr.ker (hf : FitsArr U f) : FitsCut U (fun i => (f i).ker) :=
  hf.comap (A := fun _ => ⊥)

theorem FitsArr.im (hf : FitsArr U f) : FitsCut U (fun i => (f i).im) :=
  hf.map (A := fun i => (f i).src.full)

end Fits

variable [Small.{1} ι] [UPTheory]

theorem ob_congr : (∀ᶠ i in (U : Filter ι), X i = Y i) → ob U X = ob U Y :=
  (data U C).ob_congr

theorem cut_congr : (∀ᶠ i in (U : Filter ι), A i = B i) → cut U A = cut U B :=
  (data U C).cut_congr

theorem arr_congr : (∀ᶠ i in (U : Filter ι), f i = g i) → arr U f = arr U g :=
  (data U C).arr_congr

theorem ob_reflect : Fits U X → Fits U Y → ob U X = ob U Y →
    ∀ᶠ i in (U : Filter ι), X i = Y i :=
  (data U C).ob_reflect

theorem ob_lift (X : (UP U C).Ob) : ∃ Y, Fits U Y ∧ ob U Y = X :=
  (data U C).ob_lift X

theorem cut_lift (A : (UP U C).Cut) : ∃ B, FitsCut U B ∧ cut U B = A :=
  (data U C).cut_lift A

theorem cut_len : FitsCut U A → Tendsto (fun i => len (A i)) U (𝓝 (len (cut U A))) :=
  (data U C).cut_len

variable (U C) in
@[simp]
theorem cut_bot : cut (C := C) U (fun _ => ⊥) = ⊥ :=
  (data U C).cut_bot

theorem cut_inf : FitsCut U A → FitsCut U B →
    cut U (fun i => A i ⊓ B i) = cut U A ⊓ cut U B :=
  (data U C).cut_inf

theorem cut_sup : FitsCut U A → FitsCut U B →
    cut U (fun i => A i ⊔ B i) = cut U A ⊔ cut U B :=
  (data U C).cut_sup

theorem cut_full : Fits U X → cut U (fun i => (X i).full) = (ob U X).full :=
  (data U C).cut_full

variable (U) in
@[simp]
theorem src_arr (f : ∀ i, (C i).Arr) : (arr U f).src = ob U (fun i => (f i).src) :=
  (data U C).src_arr f

variable (U) in
@[simp]
theorem tgt_arr (f : ∀ i, (C i).Arr) : (arr U f).tgt = ob U (fun i => (f i).tgt) :=
  (data U C).tgt_arr f

variable (U C) in
@[simp]
theorem ob_zero : ob (C := C) U (fun _ => 0) = 0 :=
  (data U C).ob_zero

theorem arr_id : Fits U X → arr U (fun i => (X i).id) = (ob U X).id :=
  (data U C).arr_id

theorem arr_fst : Fits U X → Fits U Y →
    arr U (fun i => (X i).fst (Y i)) = (ob U X).fst (ob U Y) :=
  (data U C).arr_fst

theorem arr_snd : Fits U X → Fits U Y →
    arr U (fun i => (X i).snd (Y i)) = (ob U X).snd (ob U Y) :=
  (data U C).arr_snd

theorem arr_comp : FitsArr U g → FitsArr U f →
    arr U (fun i => g i ⊚ f i) = arr U g ⊚ arr U f :=
  (data U C).arr_comp

theorem arr_add : FitsArr U f → FitsArr U g →
    arr U (fun i => f i + g i) = arr U f + arr U g :=
  (data U C).arr_add

theorem cut_map : FitsArr U f → FitsCut U A →
    cut U (fun i => (f i).map (A i)) = (arr U f).map (cut U A) :=
  (data U C).cut_map

theorem cut_comap : FitsArr U f → FitsCut U A →
    cut U (fun i => (f i).comap (A i)) = (arr U f).comap (cut U A) :=
  (data U C).cut_comap

theorem ob_eq (hx : Fits U X) (hy : Fits U Y) :
    ob U X = ob U Y ↔ ∀ᶠ i in (U : Filter ι), X i = Y i :=
  ⟨ob_reflect hx hy, ob_congr⟩

theorem arr_src (h : ∀ᶠ i in (U : Filter ι), (f i).src = X i) :
    (arr U f).src = ob U X :=
  (src_arr ..).trans (ob_congr h)

theorem arr_tgt (h : ∀ᶠ i in (U : Filter ι), (f i).tgt = X i) :
    (arr U f).tgt = ob U X :=
  (tgt_arr ..).trans (ob_congr h)

theorem arr_on (h : ∀ᶠ i in (U : Filter ι), f i :ₒ X i ⟶ Y i) :
    arr U f :ₒ ob U X ⟶ ob U Y :=
  ⟨arr_src (h.mono fun _ hi => hi.src), arr_tgt (h.mono fun _ hi => hi.tgt)⟩

theorem arr_on_iff (hf : FitsArr U f) (hx : Fits U X) (hy : Fits U Y) :
    (arr U f :ₒ ob U X ⟶ ob U Y) ↔ ∀ᶠ i in (U : Filter ι), f i :ₒ X i ⟶ Y i := by
  rw [Arr.on_iff, src_arr, tgt_arr, ob_eq hf.src hx, ob_eq hf.tgt hy]
  simp only [Arr.on_iff, eventually_and]

theorem arr_par_iff (hf : FitsArr U f) (hg : FitsArr U g) :
    (arr U f).Par (arr U g) ↔ ∀ᶠ i in (U : Filter ι), (f i).Par (g i) := by
  unfold Arr.Par
  rw [src_arr, tgt_arr]
  exact arr_on_iff hf hg.src hg.tgt

theorem arr_par (h : ∀ᶠ i in (U : Filter ι), (f i).Par (g i)) :
    (arr U f).Par (arr U g) := by
  rw [Arr.Par, src_arr, tgt_arr]
  exact arr_on h

theorem cut_mono (hb : FitsCut U B) (h : ∀ᶠ i in (U : Filter ι), A i ≤ B i) :
    cut U A ≤ cut U B := by
  rw [← inf_eq_left, ← cut_inf (hb.mono h) hb]
  exact cut_congr (h.mono fun _ => inf_eq_left.mpr)

theorem cut_le (hx : Fits U X) (h : ∀ᶠ i in (U : Filter ι), A i ≤ (X i).full) :
    cut U A ≤ (ob U X).full := by rw [← cut_full hx]; exact cut_mono hx.full h

theorem cut_lift_le (hb : FitsCut U B) {a} (ha : a ≤ cut U B) :
    ∃ A, (∀ i, A i ≤ B i) ∧ cut U A = a := by
  obtain ⟨A, h, rfl⟩ := cut_lift a
  exact ⟨_, fun _ => inf_le_right, (cut_inf h hb).trans (inf_eq_left.mpr ha)⟩

theorem cut_lift_on (hx : Fits U X) {a} (ha : a ≤ (ob U X).full) :
    ∃ A, (∀ i, A i ≤ (X i).full) ∧ cut U A = a :=
  cut_lift_le hx.full ((cut_full hx).symm ▸ ha)

theorem cut_im (hf : FitsArr U f) :
    cut U (fun i => (f i).im) = (arr U f).im := by
  unfold Arr.im
  rw [cut_map hf hf.src.full, cut_full hf.src, src_arr]

theorem cut_ker (hf : FitsArr U f) :
    cut U (fun i => (f i).ker) = (arr U f).ker := by
  unfold Arr.ker
  rw [cut_comap hf .bot, cut_bot]

theorem arr_mono (hf : FitsArr U f) (h : ∀ᶠ i in (U : Filter ι), (f i).Mono) :
    (arr U f).Mono := by
  rw [Arr.Mono, ← cut_ker hf, ← cut_bot U C]
  exact cut_congr h

theorem arr_epi (hf : FitsArr U f) (h : ∀ᶠ i in (U : Filter ι), (f i).Epi) :
    (arr U f).Epi := by
  rw [Arr.Epi, ← cut_im hf, tgt_arr, ← cut_full hf.tgt]
  exact cut_congr h

theorem arr_iso (hf : FitsArr U f) (h : ∀ᶠ i in (U : Filter ι), (f i).Iso) :
    (arr U f).Iso :=
  ⟨arr_mono hf (h.mono fun _ => And.left), arr_epi hf (h.mono fun _ => And.right)⟩

theorem arr_exact (hf : FitsArr U f) (hg : FitsArr U g)
    (h : ∀ᶠ i in (U : Filter ι), Exact (f i) (g i)) :
    Exact (arr U f) (arr U g) := by
  constructor
  · rw [tgt_arr, src_arr]
    exact ob_congr (h.mono fun _ => Exact.mid)
  · rw [← cut_im hf, ← cut_ker hg]
    exact cut_congr (h.mono fun _ => Exact.eq)

theorem arr_shortExact (hf : FitsArr U f) (hg : FitsArr U g)
    (h : ∀ᶠ i in (U : Filter ι), ShortExact (f i) (g i)) :
    ShortExact (arr U f) (arr U g) where
  toExact := arr_exact hf hg (h.mono fun _ => ShortExact.toExact)
  mono := arr_mono hf (h.mono fun _ => ShortExact.mono)
  epi := arr_epi hg (h.mono fun _ => ShortExact.epi)

theorem ob_plus (hx : Fits U X) (hy : Fits U Y) :
    ob U (fun i => X i ⊞ Y i) = ob U X ⊞ ob U Y := by
  have h := congrArg Arr.src (arr_fst hx hy)
  rw [src_arr] at h
  exact h

theorem ob_rk (hx : Fits U X) :
    Tendsto (fun i => (X i).rk) U (𝓝 (ob U X).rk) := by
  unfold Ob.rk
  rw [← cut_full hx]
  exact cut_len hx.full

theorem arr_len (hf : FitsArr U f) :
    Tendsto (fun i => len (f i)) U (𝓝 (len (arr U f))) := by
  rw [← Arr.len_im, ← cut_im hf]
  exact cut_len hf.im

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP
