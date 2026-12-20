module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Plus
public import OAI.NumberTheory.BSD.RADCOM.Cat.Sub

/-!
# Additive structure, subobjects and quotients in a rank ultraproduct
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

theorem Fits.of_mono (ht : Fits U (fun i => (f i).tgt))
    (h : ∀ᶠ i in (U : Filter ι), (f i).Mono) :
    Fits U (fun i => (f i).src) :=
  ht.of_le (h.mono fun _ => Arr.Mono.rk_le)

theorem Fits.of_epi (hs : Fits U (fun i => (f i).src))
    (h : ∀ᶠ i in (U : Filter ι), (f i).Epi) :
    Fits U (fun i => (f i).tgt) :=
  hs.of_le (h.mono fun _ => Arr.Epi.rk_le)

theorem Fits.plus (hx : Fits U X) (hy : Fits U Y) :
    Fits U (fun i => X i ⊞ Y i) := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy⟩ := hy
  refine ⟨x+y, (hx.and hy).mono fun i h => ?_⟩
  rw [Ob.rk_plus]
  exact add_le_add h.1 h.2

theorem Fits.fst (hx : Fits U X) (hy : Fits U Y) :
    FitsArr U (fun i => (X i).fst (Y i)) :=
  ⟨hx.plus hy, hx⟩

theorem Fits.snd (hx : Fits U X) (hy : Fits U Y) :
    FitsArr U (fun i => (X i).snd (Y i)) :=
  ⟨hx.plus hy, hy⟩

theorem Fits.inl (hx : Fits U X) (hy : Fits U Y) :
    FitsArr U (fun i => (X i).inl (Y i)) :=
  ⟨hx, hx.plus hy⟩

theorem Fits.inr (hx : Fits U X) (hy : Fits U Y) :
    FitsArr U (fun i => (X i).inr (Y i)) :=
  ⟨hy, hx.plus hy⟩

theorem FitsArr.plus (hf : FitsArr U f) (hg : FitsArr U g) :
    FitsArr U (fun i => f i ⊞ g i) :=
  ⟨hf.src.plus hg.src, hf.tgt.plus hg.tgt⟩

theorem FitsArr.pair (hf : FitsArr U f) (hg : FitsArr U g) :
    FitsArr U (fun i => (f i).pair (g i)) :=
  ⟨hf.src, hf.tgt.plus hg.tgt⟩

theorem FitsArr.copair (hf : FitsArr U f) (hg : FitsArr U g) :
    FitsArr U (fun i => (f i).copair (g i)) :=
  ⟨hf.src.plus hg.src, hf.tgt⟩

theorem FitsArr.graph (hf : FitsArr U f) :
    FitsCut U (fun i => (f i).graph) :=
  (hf.src.id.pair hf).im

theorem Fits.box (hx : Fits U X) (hy : Fits U Y) :
    FitsCut U (fun i => (X i).box (Y i) (A i) (B i)) :=
  ((hx.inl hy).map (A := A)).sup ((hx.inr hy).map (A := B))

theorem FitsArr.inv (hf : FitsArr U f) :
    FitsArr U (fun i => (f i).inv) :=
  .of_on hf.tgt hf.src (.of_forall fun _ => ⟨Arr.src_inv _, Arr.tgt_inv _⟩)

theorem Fits.incl [∀ i, (C i).Reg] (hx : Fits U X) :
    FitsArr U (fun i => (X i).incl (A i)) := by
  have ht : Fits U (fun i => ((X i).incl (A i)).tgt) := by simpa only [Ob.tgt_incl]
  exact ⟨ht.of_mono (.of_forall fun _ => Ob.mono_incl ..), ht⟩

theorem Fits.sub [∀ i, (C i).Reg] (hx : Fits U X) :
    Fits U (fun i => (X i).sub (A i)) :=
  (hx.incl (A := A)).src

theorem Fits.proj [∀ i, (C i).Coker] (hx : Fits U X) :
    FitsArr U (fun i => (X i).proj (A i)) := by
  have hs : Fits U (fun i => ((X i).proj (A i)).src) := by simpa only [Ob.src_proj]
  exact ⟨hs, hs.of_epi (.of_forall fun _ => Ob.epi_proj ..)⟩

theorem Fits.quot [∀ i, (C i).Coker] (hx : Fits U X) :
    Fits U (fun i => (X i).quot (A i)) :=
  (hx.proj (A := A)).tgt

variable [Small.{1} ι] [UPTheory]

omit [UPTheory] in
private theorem zero_aux {D : Sheet} {x y : D.Ob} {g : D.Arr}
    (hg : g :ₒ x ⟶ y) (h : g + g = g) : g = x.zero y := by
  apply Arr.ext hg.src hg.tgt
  intro v
  have e := Arr.congr_apply h v
  rw [Arr.add_apply (.refl _)] at e
  exact add_left_cancel (e.trans (add_zero _).symm)

theorem arr_zero (hx : Fits U X) (hy : Fits U Y) :
    arr U (fun i => (X i).zero (Y i)) = (ob U X).zero (ob U Y) := by
  refine zero_aux (arr_on (.of_forall fun _ => ⟨rfl, rfl⟩)) ?_
  rw [← arr_add (hx.zero hy) (hx.zero hy)]
  exact arr_congr (.of_forall fun _ => Arr.add_zero_arr ..)

omit [UPTheory] in
private theorem neg_aux {D : Sheet} {a b : D.Arr}
    (hp : a.Par b) (h : a + b = a.src.zero a.tgt) :
    b = -a := by
  refine Arr.ext hp.src.symm hp.tgt.symm ?_
  intro v
  have e := Arr.congr_apply h v
  rw [Arr.add_apply hp] at e
  exact add_left_cancel (e.trans (add_neg_cancel _).symm)

theorem arr_neg (hf : FitsArr U f) :
    arr U (fun i => -f i) = -arr U f := by
  refine neg_aux (arr_par (.of_forall fun _ => ⟨rfl, rfl⟩)) ?_
  rw [← arr_add hf hf.neg, src_arr, tgt_arr, ← arr_zero hf.src hf.tgt]
  exact arr_congr (.of_forall fun _ => Arr.add_neg_arr _)

theorem arr_sub (hf : FitsArr U f) (hg : FitsArr U g) :
    arr U (fun i => f i - g i) = arr U f - arr U g :=
  (arr_add hf hg.neg).trans (by rw [arr_neg hg]; rfl)

theorem arr_inl (hx : Fits U X) (hy : Fits U Y) :
    arr U (fun i => (X i).inl (Y i)) = (ob U X).inl (ob U Y) := by
  apply Arr.tgt_plus_ext _ rfl
  · rw [Ob.fst_inl, ← arr_fst hx hy, ← arr_comp (hx.fst hy) (hx.inl hy), ← arr_id hx]
    exact arr_congr (.of_forall fun _ => Ob.fst_inl ..)
  · rw [Ob.snd_inl, ← arr_snd hx hy, ← arr_comp (hx.snd hy) (hx.inl hy), ← arr_zero hx hy]
    exact arr_congr (.of_forall fun _ => Ob.snd_inl ..)
  · rw [tgt_arr]
    exact ob_plus hx hy

theorem arr_inr (hx : Fits U X) (hy : Fits U Y) :
    arr U (fun i => (X i).inr (Y i)) = (ob U X).inr (ob U Y) := by
  apply Arr.tgt_plus_ext _ rfl
  · rw [Ob.fst_inr, ← arr_fst hx hy, ← arr_comp (hx.fst hy) (hx.inr hy), ← arr_zero hy hx]
    exact arr_congr (.of_forall fun _ => Ob.fst_inr ..)
  · rw [Ob.snd_inr, ← arr_snd hx hy, ← arr_comp (hx.snd hy) (hx.inr hy), ← arr_id hy]
    exact arr_congr (.of_forall fun _ => Ob.snd_inr ..)
  · rw [tgt_arr]
    exact ob_plus hx hy

theorem arr_pair (hf : FitsArr U f) (hg : FitsArr U g) :
    arr U (fun i => (f i).pair (g i)) = (arr U f).pair (arr U g) := by
  unfold Arr.pair
  have hl := hf.tgt.inl hg.tgt
  have hr := hf.tgt.inr hg.tgt
  rw [arr_add (hl.comp hf) (hr.comp hg), arr_comp hl hf, arr_comp hr hg,
    arr_inl hf.tgt hg.tgt, arr_inr hf.tgt hg.tgt, tgt_arr, tgt_arr]

theorem arr_copair (hf : FitsArr U f) (hg : FitsArr U g) :
    arr U (fun i => (f i).copair (g i)) = (arr U f).copair (arr U g) := by
  unfold Arr.copair
  have hl := hf.src.fst hg.src
  have hr := hf.src.snd hg.src
  rw [arr_add (hf.comp hl) (hg.comp hr), arr_comp hf hl, arr_comp hg hr,
    arr_fst hf.src hg.src, arr_snd hf.src hg.src, src_arr, src_arr]

theorem arr_plus (hf : FitsArr U f) (hg : FitsArr U g) :
    arr U (fun i => f i ⊞ g i) = arr U f ⊞ arr U g := by
  simp only [Arr.plus_eq_pair]
  have hl := hf.src.fst hg.src
  have hr := hf.src.snd hg.src
  rw [arr_pair (hf.comp hl) (hg.comp hr), arr_comp hf hl, arr_comp hg hr,
    arr_fst hf.src hg.src, arr_snd hf.src hg.src, src_arr, src_arr]

theorem cut_graph (hf : FitsArr U f) :
    cut U (fun i => (f i).graph) = (arr U f).graph := by
  unfold Arr.graph
  rw [cut_im (hf.src.id.pair hf), arr_pair hf.src.id hf, arr_id hf.src, src_arr]

theorem cut_box (hx : Fits U X) (hy : Fits U Y) (ha : FitsCut U A) (hb : FitsCut U B) :
    cut U (fun i => (X i).box (Y i) (A i) (B i)) =
    (ob U X).box (ob U Y) (cut U A) (cut U B) := by
  unfold Ob.box
  have hl := hx.inl hy
  have hr := hx.inr hy
  rw [cut_sup (hl.map (A := A)) (hr.map (A := B)), cut_map hl ha, cut_map hr hb,
    arr_inl hx hy, arr_inr hx hy]

section Reg
variable [∀ i, (C i).Reg]

theorem im_arr_incl (hx : Fits U X)
    (h : ∀ᶠ i in (U : Filter ι), A i ≤ (X i).full) :
    (arr U (fun i => (X i).incl (A i))).im = cut U A := by
  rw [← cut_im hx.incl]
  exact cut_congr (h.mono fun _ => Ob.im_incl)

theorem exists_incl (x : (UP U C).Ob) (a) (ha : a ≤ x.full) :
    ∃ f : (UP U C).Arr, f.tgt = x ∧ f.Mono ∧ f.im = a := by
  obtain ⟨X, hx, rfl⟩ := ob_lift x
  obtain ⟨A, h, rfl⟩ := cut_lift_on hx ha
  exact ⟨_, arr_tgt (.of_forall fun _ => Ob.tgt_incl ..),
    arr_mono hx.incl (.of_forall fun _ => Ob.mono_incl ..),
    im_arr_incl hx (.of_forall h)⟩

instance : (UP U C).Reg where
  incl x a h := (exists_incl x a h).choose
  incl_tgt x a h := (exists_incl x a h).choose_spec.1
  incl_mono x a h := (exists_incl x a h).choose_spec.2.1
  incl_im x a h := (exists_incl x a h).choose_spec.2.2

end Reg

section Coker
variable [∀ i, (C i).Coker]

theorem ker_arr_proj (hx : Fits U X)
    (h : ∀ᶠ i in (U : Filter ι), A i ≤ (X i).full) :
    (arr U (fun i => (X i).proj (A i))).ker = cut U A := by
  rw [← cut_ker hx.proj]
  exact cut_congr (h.mono fun _ => Ob.ker_proj)

theorem exists_proj (x : (UP U C).Ob) (a) (ha : a ≤ x.full) :
    ∃ f : (UP U C).Arr, f.src = x ∧ f.Epi ∧ f.ker = a := by
  obtain ⟨X, hx, rfl⟩ := ob_lift x
  obtain ⟨A, h, rfl⟩ := cut_lift_on hx ha
  exact ⟨_, arr_src (.of_forall fun _ => Ob.src_proj ..),
    arr_epi hx.proj (.of_forall fun _ => Ob.epi_proj ..),
    ker_arr_proj hx (.of_forall h)⟩

instance : (UP U C).Coker where
  proj x a h := (exists_proj x a h).choose
  proj_src x a h := (exists_proj x a h).choose_spec.1
  proj_epi x a h := (exists_proj x a h).choose_spec.2.1
  proj_ker x a h := (exists_proj x a h).choose_spec.2.2

end Coker

instance [∀ i, (C i).Ab] : (UP U C).Ab where
  toReg := inferInstance
  toCoker := inferInstance

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP
