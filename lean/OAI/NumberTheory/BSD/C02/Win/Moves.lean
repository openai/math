module
public import OAI.NumberTheory.BSD.C02.Win.Transfer
public import OAI.NumberTheory.HeckeWeil.G.Trim
public import OAI.NumberTheory.HeckeWeil.G.Scaled
public import OAI.NumberTheory.HeckeWeil.G.UBare
public import OAI.NumberTheory.HeckeWeil.G.Diagonal

/-!
# Windows across changes of web

Inheritance by subweb with diagonal reflection, restriction to tight,
trimming, scaling, ultralimit and return to a constant frame.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil G

/-! ### Subweb -/

namespace OAI.NumberTheory.BSD.C02.Win

open AR Filter Topology

variable {F : Frame} [Copies F] {W : Web F} [Lat W] [Blocks W] {A : F}

lemma diag_tensor (I : Slots) (x : W A) :
    diag I x = 0 ⊗ᵍ x := Blocks.stack_const I x

lemma diag_isometry (I : Slots) : Isometry (diag I (W := W) (A := A)) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [diag_tensor, diag_tensor]
  exact W.dist_ten_l ..

lemma coord_dist_sq_le (I : Slots) (i : I) (x y : I → W A) :
    dist (x i) (y i)^2 ≤ Fintype.card I * dist (stack I x) (stack I y)^2 := by
  rw [dist_sq_stack, Fintype.expect_eq_sum_div_card,
    mul_div_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card I : ℝ) ≠ 0)]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (dist (x j) (y j))) (Finset.mem_univ i)

lemma tendsto_of_stack {ι : Type*} {l : Filter ι}
    {I : Slots} {x : ι → I → W A} {y : I → W A}
    (h : Tendsto (fun n => stack I (x n)) l (𝓝 (stack I y))) (i : I) :
    Tendsto (fun n => x n i) l (𝓝 (y i)) := by
  rw [tendsto_iff_dist_tendsto_zero] at h ⊢
  have e := ((h.pow 2).const_mul (Fintype.card I : ℝ)).sqrt
  rw [show (0:ℝ)^2 = 0 by norm_num, mul_zero, Real.sqrt_zero] at e
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun _ => Real.le_sqrt_of_sq_le (coord_dist_sq_le ..)) e

section
open scoped Classical

variable [Windows W]

lemma exists_stroke (I : Slots) (i : I) (x y : W A) (z : W (F.copy I ▣ A)) :
    ∃ a, stack I (I.only i a x) =
      ((z ⊔ diag I x) ⊓ stack I (I.only i (y ⊔ x) x)) := by
  refine Windows.axis I i (le_inf le_sup_right ?_) inf_le_right
  refine stack_mono I fun j => ?_
  dsimp [Slots.only]
  split
  · exact le_sup_right
  · exact le_rfl

/-- Clamp to one axis and extract that coordinate. -/
def stroke (I : Slots) (i : I) (x y : W A) (z : W (F.copy I ▣ A)) : W A :=
  (exists_stroke I i x y z).choose

lemma stroke_stack (I : Slots) (i : I) (x y : W A) (z : W (F.copy I ▣ A)) :
    stack I (I.only i (stroke I i x y z) x) =
      ((z ⊔ diag I x) ⊓ stack I (I.only i (y ⊔ x) x)) :=
  (exists_stroke I i x y z).choose_spec

lemma stroke_stack_of_between (I : Slots) (i : I) {x y : W A}
    {z : W (F.copy I ▣ A)} (lo : diag I x ≤ z)
    (hi : z ≤ stack I (I.only i y x)) :
    stack I (I.only i (stroke I i x y z) x) = z := by
  have e : x ≤ y := by simpa [Slots.only] using (stack_le_iff ..).mp (lo.trans hi) i
  rw [stroke_stack, sup_eq_left.mpr e, sup_eq_left.mpr lo, inf_eq_left.mpr hi]

lemma stroke_lo (I : Slots) (i : I) (x y : W A) (z : W (F.copy I ▣ A)) :
    x ≤ stroke I i x y z := by
  have h : diag I x ≤ stack I (I.only i (stroke I i x y z) x) := by
    rw [stroke_stack]
    refine le_inf le_sup_right (stack_mono I fun j => ?_)
    dsimp [Slots.only]
    split
    · exact le_sup_right
    · exact le_rfl
  simpa [Slots.only] using (stack_le_iff ..).mp h i

lemma continuous_stroke (I : Slots) (i : I) :
    Continuous (fun p : W A × W A × W (F.copy I ▣ A) => stroke I i p.1 p.2.1 p.2.2) := by
  let f (p : W A × W A × W (F.copy I ▣ A)) :=
    I.only i (stroke I i p.1 p.2.1 p.2.2) p.1
  have hc : Continuous (fun p => stack I (f p)) := by
    simp_rw [f, stroke_stack]
    refine (continuous_snd.snd.sup ((diag_isometry I).continuous.comp continuous_fst)).inf ?_
    refine (continuous_stack I).comp (continuous_pi fun j => ?_)
    by_cases e : j = i
    · simpa [Slots.only, e] using continuous_snd.fst.sup continuous_fst
    · simpa [Slots.only, e] using continuous_fst
  apply continuous_iff_continuousAt.mpr
  intro p
  simpa [ContinuousAt, f, Slots.only] using tendsto_of_stack (hc.tendsto p) i


/-- Stability of regions under axis slicing. -/
def StrokeClosed (s : ∀ A, Set (W A)) : Prop :=
  ∀ {A} (I : Slots) (i : I) {x y : W A} {z : W (F.copy I ▣ A)},
    x ∈ s A → y ∈ s A → z ∈ s _ → stroke I i x y z ∈ s A

lemma StrokeClosed.closure {s : ∀ A, Set (W A)} (h : StrokeClosed s) :
    StrokeClosed (fun A => closure (s A)) := by
  intro A I i x y z hx hy hz
  let Z := s A ×ˢ (s A ×ˢ s (F.copy I ▣ A))
  have e : (x,y,z) ∈ _root_.closure Z := by
    dsimp [Z]
    rw [closure_prod_eq, closure_prod_eq]
    exact ⟨hx,hy,hz⟩
  exact Set.MapsTo.closure (show Set.MapsTo _ Z _ from fun _ p => h I i p.1 p.2.1 p.2.2)
    (continuous_stroke I i) e

end

/-- Regions closed under operations and diagonal extraction are stroke closed. -/
lemma strokeClosed_of_diag [Windows W] {s : ∀ A, Set (W A)}
    (infMem : ∀ {A} {x y : W A}, x ∈ s A → y ∈ s A → x ⊓ y ∈ s A)
    (supMem : ∀ {A} {x y : W A}, x ∈ s A → y ∈ s A → x ⊔ y ∈ s A)
    (stackMem : ∀ {A} (I : Slots) {x : I → W A}, (∀ i, x i ∈ s A) → stack I x ∈ s _)
    (actMem : ∀ {A B} (g : A ⟶ᵍ B) {x : W A}, x ∈ s A → g ▷ᵍ x ∈ s _)
    (extract : ∀ {A} (I : Slots) {x : W A}, diag I x ∈ s _ → x ∈ s A) :
    StrokeClosed s := by
  classical
  intro A I i x y z hx hy hz
  let a := stroke I i x y z
  have lo : x ≤ a := stroke_lo ..
  have first : stack I (I.only i a x) ∈ s _ := by
    rw [stroke_stack]
    refine infMem (supMem hz (stackMem I (fun _ => hx))) (stackMem I (fun j => ?_))
    unfold Slots.only
    split
    · exact supMem hy hx
    · exact hx
  have each (j : I) : stack I (I.only j a x) ∈ s _ := by
    have h := actMem (F.perm I I (Equiv.swap i j) ⊠ᵍ F.id A) first
    rw [Blocks.perm_stack] at h
    convert h using 2
    funext k
    simp only [Slots.only, Equiv.symm_apply_eq, Equiv.swap_apply_left]
  have many (t : Finset I) : stack I (fun j => if j ∈ t then a else x) ∈ s _ := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, ↓reduceIte]
      exact stackMem I (fun _ => hx)
    | @insert j t hj ih =>
      have h := supMem (each j) ih
      rw [← Blocks.stack_sup] at h
      convert h using 2
      funext k
      by_cases e : k = j
      · simp [Slots.only,e,hj,lo]
      by_cases m : k ∈ t <;> simp [Slots.only,e,m,lo]
  apply extract I
  simpa [diag] using many Finset.univ


variable {s : ∀ A, Set (W A)}
  [∀ A, Region.Pointed (s A)] [Subweb s] [Subweb.ArrayClosed s]
  [∀ A, Region.Geo (s A)] [∀ A, Region.Lat (s A)]
  [∀ A, Region.ShiftClosed (s A)]

def subHom {x y : W.sub s A} (h : x ≤ y) :
    (box h).Hom (box (show x.val ≤ y.val from h)) where
  app _ z := ⟨z.val.val, z.prop⟩
  map_bot _ := rfl
  map_top _ := rfl
  map_inf _ _ _ := rfl
  map_sup _ _ _ := rfl
  map_mix _ _ _ := rfl
  map_perm _ _ _ _ := rfl
  map_block _ _ _ := rfl

omit [∀ A, Region.Geo (s A)] [∀ A, Region.Lat (s A)] [∀ A, Region.ShiftClosed (s A)] in
lemma only_sub (I : Slots) (i : I) (x y : W.sub s A) :
    (stack I (I.only i y x)).val = stack I (I.only i y.val x.val) :=
  congrArg _ (only_map I i (fun p : W.sub s A => p.val) _ _)

variable [Windows W]

lemma StrokeClosed.windows (e : StrokeClosed s) : Windows (W.sub s) where
  axis {A} I i x y z lo hi := by
    have st := e I i x.mem y.mem z.mem
    refine ⟨⟨_,st⟩, Region.ext ?_⟩
    rw [only_sub]
    apply stroke_stack_of_between (W := W) I i
    · exact lo
    rw [← only_sub]
    exact hi
  rep h :=
    (Windows.rep _).map fun p =>
      p.restrict (subHom h) fun _ _ _ he =>
        Subtype.ext (Region.ext (congrArg Subtype.val he))
  mix_fuse I J g z := Region.ext (Windows.mix_fuse I J g z.val)


/-- Subweb inheritance of windows, assuming diagonal reflection. -/
lemma windows_sub
    (extract : ∀ {A} (I : Slots) {x : W A}, diag I x ∈ s _ → x ∈ s A) :
    Windows (W.sub s) :=
  StrokeClosed.windows (strokeClosed_of_diag Region.Lat.inf_mem Region.Lat.sup_mem
    (fun I => Subweb.ArrayClosed.stack_mem I _) Subweb.act extract)

omit [Windows W] in
lemma tight_of_diag (I : Slots) {x : W A} (h : Tight (diag I x)) : Tight x := by
  suffices Tendsto (fun t : ℝ => clip x (-t) t) atTop (𝓝 x) from
    isClosed_tight.mem_of_tendsto this (.of_forall fun t => (capped_clip ..).tight)
  apply (diag_isometry I).tendsto_nhds_iff.mpr
  simpa [Function.comp_def, diag, clip_stack] using h.tendsto_clip

/-- Restricting to the tight part preserves windows. -/
lemma windows_tight : Windows W.tight :=
  windows_sub tight_of_diag

end OAI.NumberTheory.BSD.C02.Win

/-! ### Trim -/

namespace OAI.NumberTheory.BSD.C02.Win

variable {P : Type} {ν : P → ℝ} {S : Stage ν}

lemma windowed_clean [Windowed S.toBare] : Windowed S.clean.toBare where
  loc := Windowed.loc (S := S.toBare)
  generic := by
    change Windows S.cleanX
    apply windows_sub
    intro A I x h
    rwa [S.mem_cleanSet, diag_tensor, S.h_ten, S.h_zero, zero_add] at h

lemma windowed_trim [Windowed S.toBare] : Windowed S.trim.toBare where
  loc := Windowed.loc (S := S.toBare)
  generic := by
    change Windows S.trimX
    apply StrokeClosed.windows
    apply StrokeClosed.closure
    refine strokeClosed_of_diag (s := fun A => {x : S.X A | S.h x ≠ ⊤}) ?_ ?_ ?_ ?_ ?_
    · exact fun hx hy => ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨hx,hy⟩) (S.h_inf_le ..)
    · exact fun hx hy => ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨hx,hy⟩) (S.h_sup_le ..)
    · intro A I x h
      rw [Set.mem_ofPred, S.h_stack]
      exact WithTop.mul_ne_top WithTop.coe_ne_top (WithTop.sum_ne_top.mpr fun i _ => h i)
    · intro A B g x h
      rwa [Set.mem_ofPred, S.h_act]
    · intro A I x h
      rwa [Set.mem_ofPred, diag_tensor, S.h_ten, S.h_zero, zero_add] at h

end OAI.NumberTheory.BSD.C02.Win

/-! ### Scaled -/

namespace OAI.NumberTheory.BSD.C02.Win

variable {F : Frame} [Copies F] (W : Web F) [Lat W] [Blocks W] (c : ℝ)

def scaledHom {A : F} {x y : W.scaled c A} (h : x ≤ y) :
    (box h).Hom (box (show x.val ≤ y.val from h)) where
  app _ z := ⟨z.val.val, z.prop⟩
  map_bot _ := rfl
  map_top _ := rfl
  map_inf _ _ _ := rfl
  map_sup _ _ _ := rfl
  map_mix _ _ _ := rfl
  map_perm _ _ _ _ := rfl
  map_block _ _ _ := rfl

open AR

lemma windows_scaled [Windows W] : Windows (W.scaled c) where
  axis {A} I i x y z lo hi := by
    have hi' : z.val ≤ stack I (I.only i y.val x.val) := by
      rw [← Scaled.val_stack_only]
      exact hi
    obtain ⟨a, e⟩ := Windows.axis (W := W) I i (x := x.val) (z := z.val) lo hi'
    refine ⟨scalePt c a, Rescale.ext ?_⟩
    rw [Scaled.val_stack_only, val_scalePt, e]
  rep h := (Windows.rep _).map fun e =>
    e.restrict (scaledHom W c h) (fun _ _ _ he =>
      Subtype.ext (Rescale.ext (congrArg Subtype.val he)))
  mix_fuse I J g z := Rescale.ext (Windows.mix_fuse I J g z.val)

lemma windowed_scaled {P : Type} {ν : P → ℝ} (S : Bare ν) [Windowed S] (c : ℝ) :
    Windowed (S.scaled c) where
  generic := windows_scaled S.X c
  loc v := windows_scaled (S.Y v) c

end OAI.NumberTheory.BSD.C02.Win

/-! ### Ultra -/

namespace OAI.NumberTheory.BSD.C02.Win

open Ultra Transcendence.Schanuel.CAT UL

variable {ι : Type 1} (U : Ultrafilter ι) [Free U]
variable {F : ι → Frame} [∀ i, Copies (F i)]
variable (W : ∀ i, Web (F i)) [∀ i, Lat (W i)] [∀ i, Blocks (W i)]

def ultraLat (A : frame U F) : LatTransfer (web U W A) (fun i => W i (A i)) where
  lim := Lim
  lift x := ⟨_, x.lim_rep⟩
  unique := Lim.unique
  inf := Lim.inf
  sup := Lim.sup

omit [Free U] in
lemma total_fuse (A : frame U F) (I J : Slots) :
    fuse I J A = total U fun i => fuse I J (A i) := by
  rw [fuse,assoc_total,inv_total,fuse_total,id_total,par_total,seq_total]
  rfl

variable {U W} {A : frame U F}

omit [Free U] in
lemma reflect_ultra_stack (I : Slots)
    {u : ∀ i, I → W i (A i)}
    {z : web U W ((frame U F).copy I ▣ A)}
    (h : Lim (fun i => stack I (u i)) z) (j : I) :
    ∃ y : web U W A, Lim (fun i => u i j) y := by
  apply Near.lim
  refine Near.of_le_tendsto
    (((h.bounded.tendsto.pow 2).const_mul (Fintype.card I : ℝ)).sqrt)
    (.of_forall fun i => Real.le_sqrt_of_sq_le ?_)
  simpa using coord_dist_sq_le I j (u i) (fun _ => 0)

variable (U W)

def ultraTransfer (B : frame U F) :
    WindowTransfer (web U W) W B B where
  t := ultraLat U W _
  c _ := ultraLat U W _
  lim_mix I g _ _ h := Lim.gmix I g h
  lim_perm I J e _ _ h := by
    rw [perm_total,id_total,par_total]
    exact Lim.gact h _
  lim_stack I _ _ h := lim_stack I h
  stack_reflect := reflect_ultra_stack
  lim_block I J _ _ h := by
    rw [block,total_fuse]
    exact (lim_stack I h).gact _
  block_reflect I J u z h := by
    have h' := Lim.gact h (fun i => (fuse I J (B i))⁻¹ᵍ)
    simp [block] at h'
    exact reflect_ultra_stack I h'

theorem windows_ultra [Box.HSP] [∀ i, Windows (W i)] : Windows (web U W) where
  axis {B} := (ultraTransfer U W B).axis
  rep {B} _ _ h := ((ultraTransfer U W B).linear h).rep
  mix_fuse {B} I J g x := by
    rw [total_fuse]
    exact ((x.lim_rep.gmix I g).gact _).eq
      ((x.lim_rep.gact _).gmix _ _) fun _ => Windows.mix_fuse I J g _

theorem windowed_ultra_bare [Box.HSP] {P : Type} {ν : P → ℝ}
    (S : ι → Bare ν) [∀ i, Windowed (S i)] : Windowed (bare U S) where
  loc v := windows_ultra U fun i => (S i).Y v
  generic :=
    letI := windows_ultra U fun i => (S i).X
    windows_tight

end OAI.NumberTheory.BSD.C02.Win

/-! ### Back -/

namespace OAI.NumberTheory.BSD.C02.Win

open Ultra

variable {ι : Type 1} {U : Ultrafilter ι} {F : Frame} [Copies F]
variable (W : Web (frame U fun _ => F)) [Lat W] [Blocks W]

omit [Lat W] [Blocks W] in
lemma back_fuse (I J : Slots) {A : F} (x : back W (F.copy I ▣ F.copy J ▣ A)) :
    fuse I J A ▷ᵍ x = W.act (fuse I J (constReg U A)) x := by
  rw [back_act,fuse,constGate_seq,constGate_par]
  rfl

def backHom {A : F} {x y : back W A} (h : x ≤ y) :
    (box h).Hom (box (W := W) (A := constReg U A) h) where
  app _ z := z
  map_bot _ := rfl
  map_top _ := rfl
  map_inf _ _ _ := rfl
  map_sup _ _ _ := rfl
  map_mix _ _ _ := rfl
  map_perm I J e z := by
    apply Subtype.ext
    change ((F.perm I J e ⊠ᵍ F.id A) ▷ᵍ z.val) = _
    rw [back_act, constGate_par]; rfl
  map_block I J _ := Subtype.ext (back_fuse W I J _)

theorem windows_back [Windows W] : Windows (back W) where
  axis {A} := Windows.axis (A := constReg U A) (W := W)
  rep h := (Windows.rep _).map fun e => e.restrict (backHom W h) (fun _ _ _ he => he)
  mix_fuse {A} I J g z := by
    rw [back_fuse,back_fuse]
    exact Windows.mix_fuse (W := W) (A := constReg U A) I J g z

end OAI.NumberTheory.BSD.C02.Win
