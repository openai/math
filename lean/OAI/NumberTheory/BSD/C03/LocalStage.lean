module

public import OAI.NumberTheory.BSD.C03.TorsionStage
public import OAI.NumberTheory.BSD.C03.Place.Local
public import OAI.NumberTheory.BSD.C03.Place.Defs


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC

open ShaFiniteness Stage Obj HeckeWeil.AR Function

variable {A : AC}

namespace BarePlace

variable (v : A.BarePlace) {X Y : A.C.Obj}
  {s t : ℝ} {B D : A.Bundle}

/-! ## Local objects -/

/-- Ordinary local length. -/
@[implicit_reducible] def ord : Slice A.C where
  ok := v.IsLocal
  wt X := A.degree X / v.n

theorem ord_ok : v.ord.ok X ↔ v.IsLocal X := Iff.rfl

theorem ord_wt (X : A.C.Obj) : v.ord.wt X = A.degree X / v.n := rfl

theorem ord_len (U : X.Cut) : v.ord.len U = A.dlen U / v.n := rfl

/-- Slice axioms for any reweighting on local objects. -/
theorem slice_law (w : A.C.Obj → ℝ)
    (hn : ∀ {X : A.C.Obj}, v.IsLocal X → 0 ≤ w X)
    (hs : ∀ {X Y Z : A.C.Obj}, v.IsLocal Y →
      ∀ {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z}, f.Short g → w X + w Z = w Y) :
    (Slice.mk v.IsLocal w).Law where
  ok_zero _ := v.isLocal_of_subsingleton _
  ok_inj := IsLocal.of_injective
  ok_surj := IsLocal.of_surjective
  ok_prod := IsLocal.prod
  wt_nonneg := hn
  wt_short := hs

instance : v.ord.Law :=
  v.slice_law _ (fun h => div_nonneg (A.degree_nonneg h.vol) v.n_pos.le)
    (fun _ _ _ e => by rw [← add_div, A.degree_short e])

theorem ord_scale : A.TorScale v.ord v.n where
  pos := v.n_pos
  vol_zero := IsLocal.vol
  wt _ := rfl

theorem ord_d1 (h : v.IsLocal X) (U V : X.Cut) :
    v.ord.d1 U V = A.ddist U V / v.n :=
  v.ord_scale.d1 h U V

@[simp] theorem ord_wt_R (t : ℝ) (B : A.Bundle) :
    v.ord.wt (v.R t B) = max t 0 * B.rank := by
  rw [ord_wt, degree_R, mul_assoc, mul_div_cancel_left₀ _ v.n_pos.ne']

theorem ord_len_sp (t : ℝ) {U : B.Cut} (h : B.Good U) :
    v.ord.len (v.sp t B U) = max t 0 * len U := by
  rw [ord_len, v.dlen_sp t h, mul_assoc, mul_div_cancel_left₀ _ v.n_pos.ne']

abbrev L := v.ord.stage

instance : v.L.Strict := v.ord_scale.strict

instance [A.TorsionComplete] : v.L.Full := v.ord_scale.full

theorem isLocal_forget (x : v.L.Obj) : v.IsLocal (v.ord.forget.obj x) :=
  v.ord.ok_forget x

/-! ### Reduction -/

@[implicit_reducible] def redL (t : ℝ) : AddFun A.C v.L :=
  v.ord.lift (v.red t) (v.isLocal_red t)

instance (t : ℝ) : (v.redL t).RExact := by unfold redL; infer_instance

abbrev RL (t : ℝ) (B : A.Bundle) : v.L.Obj := (v.redL t).obj B.obj

@[implicit_reducible]
def wrapR (t : ℝ) (B : A.Bundle) : (v.R t B).Cut ≃o (v.RL t B).Cut :=
  v.ord.wrapCut (v.isLocal_R t B)

@[simp] theorem vol_RL (t : ℝ) (B : A.Bundle) :
    (v.RL t B).vol = max t 0 * B.rank :=
  (v.ord.vol_wrap _ _).trans (v.ord_wt_R ..)

@[simp] theorem len_wrapR (U : (v.R t B).Cut) :
    len (v.wrapR t B U) = v.ord.len U :=
  v.ord.len_wrapCut ..

@[simp] theorem gap_wrapR (U V : (v.R t B).Cut) :
    gap (v.wrapR t B U) (v.wrapR t B V) = v.ord.gap U V :=
  v.ord.gap_wrapCut ..

@[simp] theorem dist_wrapR (U V : (v.R t B).Cut) :
    dist (v.wrapR t B U) (v.wrapR t B V) = v.ord.d1 U V :=
  v.ord.dist_wrapCut ..

theorem redL_cut (t : ℝ) (U : X.Cut) :
    (v.redL t).cut U = v.ord.wrapCut (v.isLocal_red t X) ((v.red t).cut U) := rfl

theorem redL_cut_bundle (t : ℝ) (B : A.Bundle) (U : B.obj.Cut) :
    (v.redL t).cut U = v.wrapR t B ((v.red t).cut U) := rfl

theorem wrapR_sp (t : ℝ) (B : A.Bundle) (U : B.Cut) :
    v.wrapR t B (v.sp t B U) = (v.redL t).cut (B.sat U) := rfl

@[implicit_reducible] def shorterL (h : s ≤ t) (X : A.C.Obj) :
    (v.redL t).obj X ⟶ₒ (v.redL s).obj X :=
  v.ord.preimage (v.shorter h X)

theorem shorterL_surjective (h : s ≤ t) (X : A.C.Obj) :
    Surjective (v.shorterL h X) := v.shorter_surjective h X

@[simp] theorem shorterL_refl (t : ℝ) (X : A.C.Obj) :
    v.shorterL (le_refl t) X = ((v.redL t).obj X).id :=
  v.ord.forget.injective_map (v.shorter_refl t X)

theorem shorterL_comp {r : ℝ} (hr : r ≤ s) (hs : s ≤ t) (X : A.C.Obj) :
    v.shorterL hr X ∘ₒ v.shorterL hs X = v.shorterL (hr.trans hs) X :=
  v.ord.forget.injective_map (v.shorter_comp hr hs X)

theorem shorterL_natural (h : s ≤ t) (f : X ⟶ₒ Y) :
    v.shorterL h Y ∘ₒ (v.redL t).map f = (v.redL s).map f ∘ₒ v.shorterL h X :=
  v.ord.forget.injective_map (v.shorter_natural h f)

theorem map_shorterL_wrapR (h : s ≤ t) (U : (v.R t B).Cut) :
    (v.shorterL h B.obj).map (v.wrapR t B U) = v.wrapR s B ((v.shorter h B.obj).map U) := rfl

theorem comap_shorterL_wrapR (h : s ≤ t) (U : (v.R s B).Cut) :
    (v.shorterL h B.obj).comap (v.wrapR s B U) = v.wrapR t B ((v.shorter h B.obj).comap U) := rfl

/-! ### Wrapped maps -/

@[implicit_reducible]
def wrapRHom (s : ℝ) (B : A.Bundle) (t : ℝ) (D : A.Bundle) :
    (v.R s B ⟶ₒ v.R t D) ≃+ (v.RL s B ⟶ₒ v.RL t D) where
  toFun f := v.ord.preimage (x := v.RL s B) (y := v.RL t D) f
  invFun f := v.ord.forget.map f
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[implicit_reducible]
def wrapRIso (s : ℝ) (B : A.Bundle) (t : ℝ) (D : A.Bundle)
    (e : v.R s B ≅ₒ v.R t D) : v.RL s B ≅ₒ v.RL t D :=
  v.ord.preimageIso e

@[simp] theorem wrapRIso_hom (e : v.R s B ≅ₒ v.R t D) :
    (v.wrapRIso s B t D e).hom = v.wrapRHom s B t D e.hom := rfl

theorem wrapRHom_id (s : ℝ) (B : A.Bundle) :
    v.wrapRHom s B s B (v.R s B).id = (v.RL s B).id := rfl

theorem wrapRHom_comp {u : ℝ} {E : A.Bundle}
    (g : v.R t D ⟶ₒ v.R u E) (f : v.R s B ⟶ₒ v.R t D) :
    v.wrapRHom s B u E (g ∘ₒ f) = v.wrapRHom t D u E g ∘ₒ v.wrapRHom s B t D f := rfl

theorem wrapRHom_map (f : v.R s B ⟶ₒ v.R t D) (U : (v.R s B).Cut) :
    (v.wrapRHom s B t D f).map (v.wrapR s B U) = v.wrapR t D (f.map U) := rfl

theorem wrapRHom_comap (f : v.R s B ⟶ₒ v.R t D) (V : (v.R t D).Cut) :
    (v.wrapRHom s B t D f).comap (v.wrapR t D V) = v.wrapR s B (f.comap V) := rfl

theorem wrapRHom_ker (f : v.R s B ⟶ₒ v.R t D) :
    (v.wrapRHom s B t D f).ker = v.wrapR s B f.ker := rfl

theorem wrapRHom_range (f : v.R s B ⟶ₒ v.R t D) :
    (v.wrapRHom s B t D f).range = v.wrapR t D f.range := rfl

theorem wrapRHom_red (s : ℝ) (B D : A.Bundle) (f : B.obj ⟶ₒ D.obj) :
    v.wrapRHom s B s D ((v.red s).map f) = (v.redL s).map f := rfl

theorem wrapRHom_shorter (h : s ≤ t) (B : A.Bundle) :
    v.wrapRHom t B s B (v.shorter h B.obj) = v.shorterL h B.obj := rfl

variable {v} in
@[implicit_reducible] def LocalHom.appL (f : v.LocalHom B D) (t : ℝ) :
    v.RL t B ⟶ₒ v.RL t D :=
  v.wrapRHom t B t D (f.app t)

variable {v} in
theorem LocalHom.shorterL_comm (f : v.LocalHom B D) (h : s ≤ t) :
    v.shorterL h D.obj ∘ₒ f.appL t = f.appL s ∘ₒ v.shorterL h B.obj :=
  congrArg (v.wrapRHom t B s D) (f.shorter_comm h)

@[simp] theorem localHom_appL (B D : A.Bundle) (f : B.obj ⟶ₒ D.obj) (t : ℝ) :
    (v.localHom B D f).appL t = (v.redL t).map f := rfl

/-! ## Objects killed at fixed duration -/

@[implicit_reducible] def ordK (t : ℝ) : Slice A.C where
  ok := v.Killed t
  wt X := v.ord.wt X / t

theorem ordK_ok : (v.ordK t).ok X ↔ v.Killed t X := Iff.rfl

theorem ordK_wt (t : ℝ) (X : A.C.Obj) :
    (v.ordK t).wt X = v.ord.wt X / t := rfl

theorem ordK_len (t : ℝ) (U : X.Cut) :
    (v.ordK t).len U = v.ord.len U / t := rfl

theorem ordK_gap (t : ℝ) (U V : X.Cut) :
    (v.ordK t).gap U V = v.ord.gap U V / t := (sub_div ..).symm

theorem ordK_d1 (t : ℝ) (U V : X.Cut) :
    (v.ordK t).d1 U V = v.ord.d1 U V / t := by
  rw [Slice.d1_eq, Slice.d1_eq, ordK_gap, ordK_gap, add_div]

instance (t : ℝ) : (v.ordK t).Law where
  ok_zero _ := v.killed_of_subsingleton _ _
  ok_inj := Killed.of_injective
  ok_surj := Killed.of_surjective
  ok_prod := Killed.prod
  wt_nonneg h := by
    rw [ordK_wt]
    rcases le_total t 0 with ht | ht
    · rw [v.ord.wt_zero (Killed.subsingleton h ht), zero_div]
    · exact div_nonneg (v.ord.wt_nonneg (Killed.isLocal h)) ht
  wt_short h _ _ s := by
    rw [ordK_wt, ordK_wt, ordK_wt, ← add_div, v.ord.wt_short (Killed.isLocal h) s]

theorem ordK_scale (ht : 0 < t) : A.TorScale (v.ordK t) (v.n * t) where
  pos := mul_pos v.n_pos ht
  vol_zero := Killed.vol
  wt _ := div_div ..

theorem exists_ordK_scale (t : ℝ) : ∃ c, A.TorScale (v.ordK t) c := by
  rcases lt_or_ge 0 t with ht | ht
  · exact ⟨_, v.ordK_scale ht⟩
  · refine ⟨1, one_pos, Killed.vol, ?_⟩
    intro X h
    have hs := Killed.subsingleton h ht
    rw [div_one, (v.ordK t).wt_zero hs]
    exact (A.torSlice.wt_zero hs).symm

abbrev K (t : ℝ) := (v.ordK t).stage

instance (t : ℝ) : (v.K t).Strict := by
  obtain ⟨_, h⟩ := v.exists_ordK_scale t
  exact h.strict

instance [A.TorsionComplete] (t : ℝ) : (v.K t).Full := by
  obtain ⟨_, h⟩ := v.exists_ordK_scale t
  exact h.full

theorem killed_forget (x : (v.K t).Obj) :
    v.Killed t ((v.ordK t).forget.obj x) :=
  (v.ordK t).ok_forget x

/-! ### Reduction into K -/

@[implicit_reducible] def redK (t : ℝ) : AddFun A.C (v.K t) :=
  (v.ordK t).lift (v.red t) (v.killed_red t)

instance (t : ℝ) : (v.redK t).RExact := by unfold redK; infer_instance

abbrev RK (t : ℝ) (B : A.Bundle) := (v.redK t).obj B.obj

@[implicit_reducible]
def wrapRK (t : ℝ) (B : A.Bundle) : (v.R t B).Cut ≃o (v.RK t B).Cut :=
  (v.ordK t).wrapCut (v.killed_R t B)

theorem vol_RK (ht : 0 < t) (B : A.Bundle) : (v.RK t B).vol = B.rank :=
  ((v.ordK t).vol_wrap _ _).trans <| by
    rw [ordK_wt, ord_wt_R, max_eq_left ht.le, mul_div_cancel_left₀ _ ht.ne']

@[simp] theorem len_wrapRK (U : (v.R t B).Cut) :
    len (v.wrapRK t B U) = v.ord.len U / t :=
  (v.ordK t).len_wrapCut ..

@[simp] theorem gap_wrapRK (U V : (v.R t B).Cut) :
    gap (v.wrapRK t B U) (v.wrapRK t B V) = v.ord.gap U V / t :=
  ((v.ordK t).gap_wrapCut ..).trans (v.ordK_gap ..)

@[simp] theorem dist_wrapRK (U V : (v.R t B).Cut) :
    dist (v.wrapRK t B U) (v.wrapRK t B V) = v.ord.d1 U V / t :=
  ((v.ordK t).dist_wrapCut ..).trans (v.ordK_d1 ..)

@[implicit_reducible]
def wrapRKHom (t : ℝ) (B D : A.Bundle) :
    (v.R t B ⟶ₒ v.R t D) ≃+ (v.RK t B ⟶ₒ v.RK t D) where
  toFun f := (v.ordK t).preimage (x := v.RK t B) (y := v.RK t D) f
  invFun f := (v.ordK t).forget.map f
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[implicit_reducible]
def wrapRKIso (t : ℝ) (B D : A.Bundle)
    (e : v.R t B ≅ₒ v.R t D) : v.RK t B ≅ₒ v.RK t D :=
  (v.ordK t).preimageIso e

@[simp] theorem wrapRKIso_hom (e : v.R t B ≅ₒ v.R t D) :
    (v.wrapRKIso t B D e).hom = v.wrapRKHom t B D e.hom := rfl

theorem wrapRKHom_id (t : ℝ) (B : A.Bundle) :
    v.wrapRKHom t B B (v.R t B).id = (v.RK t B).id := rfl

theorem wrapRKHom_comp {E : A.Bundle}
    (g : v.R t D ⟶ₒ v.R t E) (f : v.R t B ⟶ₒ v.R t D) :
    v.wrapRKHom t B E (g ∘ₒ f) = v.wrapRKHom t D E g ∘ₒ v.wrapRKHom t B D f := rfl

theorem wrapRKHom_map (f : v.R t B ⟶ₒ v.R t D) (U : (v.R t B).Cut) :
    (v.wrapRKHom t B D f).map (v.wrapRK t B U) = v.wrapRK t D (f.map U) := rfl

theorem wrapRKHom_comap (f : v.R t B ⟶ₒ v.R t D) (V : (v.R t D).Cut) :
    (v.wrapRKHom t B D f).comap (v.wrapRK t D V) = v.wrapRK t B (f.comap V) := rfl

theorem wrapRKHom_ker (f : v.R t B ⟶ₒ v.R t D) :
    (v.wrapRKHom t B D f).ker = v.wrapRK t B f.ker := rfl

theorem wrapRKHom_range (f : v.R t B ⟶ₒ v.R t D) :
    (v.wrapRKHom t B D f).range = v.wrapRK t D f.range := rfl

theorem wrapRKHom_red (t : ℝ) (B D : A.Bundle) (f : B.obj ⟶ₒ D.obj) :
    v.wrapRKHom t B D ((v.red t).map f) = (v.redK t).map f := rfl

theorem redK_cut (t : ℝ) (U : X.Cut) :
    (v.redK t).cut U = (v.ordK t).wrapCut (v.killed_red t X) ((v.red t).cut U) := rfl

theorem redK_cut_bundle (t : ℝ) (B : A.Bundle) (U : B.obj.Cut) :
    (v.redK t).cut U = v.wrapRK t B ((v.red t).cut U) := rfl

variable {v} in
@[implicit_reducible] def LocalHom.appK (f : v.LocalHom B D) (t : ℝ) :
    v.RK t B ⟶ₒ v.RK t D :=
  v.wrapRKHom t B D (f.app t)

@[simp] theorem localHom_appK (B D : A.Bundle) (f : B.obj ⟶ₒ D.obj) (t : ℝ) :
    (v.localHom B D f).appK t = (v.redK t).map f := rfl

/-! ### Crossing between L and K -/

@[implicit_reducible] def forgetK (t : ℝ) : AddFun (v.K t) v.L :=
  v.ord.lift (v.ordK t).forget (fun x => (v.killed_forget x).isLocal)

instance (t : ℝ) : (v.forgetK t).Exact := by unfold forgetK; infer_instance

theorem forgetK_comp_redK (t : ℝ) : (v.forgetK t).comp (v.redK t) = v.redL t := rfl

section

private theorem dist_eq {C : Stage} [C.Strict] {X : C.Obj} (U V : X.Cut) :
    dist U V = d1 U V := rfl

variable {x y : (v.K t).Obj}

@[implicit_reducible] def forgetKCut :
    x.Cut ≃o ((v.forgetK t).obj x).Cut :=
  (v.ordK t).cut.trans (v.ord.cut (x := (v.forgetK t).obj x)).symm

@[simp] theorem forgetK_cut (U : x.Cut) :
    (v.forgetK t).cut U = v.forgetKCut U := (v.forgetKCut U).range_incl

@[implicit_reducible] def forgetKHom :
    (x ⟶ₒ y) ≃+ ((v.forgetK t).obj x ⟶ₒ (v.forgetK t).obj y) where
  toFun := (v.forgetK t).map
  invFun f := (v.ordK t).preimage (v.ord.forget.map f)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

instance (t : ℝ) : (v.forgetK t).Full where
  surjective_map := v.forgetKHom.surjective

instance (t : ℝ) : (v.forgetK t).Faithful where
  injective_map h := v.forgetKHom.injective h

theorem vol_forgetK_div (x : (v.K t).Obj) :
    ((v.forgetK t).obj x).vol / t = x.vol := by
  rw [← v.ord.wt_forget]
  exact (v.ordK t).wt_forget x

@[simp] theorem vol_forgetK (x : (v.K t).Obj) :
    ((v.forgetK t).obj x).vol = t * x.vol := by
  rw [← v.vol_forgetK_div]
  by_cases ht : t = 0
  · subst t
    rw [zero_mul, ← v.ord.wt_forget]
    exact v.ord.wt_zero ((v.killed_forget x).subsingleton le_rfl)
  · exact (mul_div_cancel₀ _ ht).symm

@[simp] theorem len_forgetKCut (U : x.Cut) :
    len (v.forgetKCut U) = t * len U := by
  rw [← Cut.vol_sub, ← Cut.vol_sub U]
  exact v.vol_forgetK U.sub

@[simp] theorem gap_forgetKCut (U V : x.Cut) :
    gap (v.forgetKCut U) (v.forgetKCut V) = t * gap U V := by
  rw [gap_eq, ← map_inf, len_forgetKCut, len_forgetKCut, gap_eq, mul_sub]

@[simp] theorem dist_forgetKCut (U V : x.Cut) :
    dist (v.forgetKCut U) (v.forgetKCut V) = t * dist U V := by
  rw [dist_eq, dist_eq, d1_eq, gap_forgetKCut, gap_forgetKCut, d1_eq, mul_add]

theorem len_forgetKCut_div (U : x.Cut) :
    len (v.forgetKCut U) / t = len U := by
  rw [← Cut.vol_sub, ← Cut.vol_sub U]
  exact v.vol_forgetK_div U.sub

theorem gap_forgetKCut_div (U V : x.Cut) :
    gap (v.forgetKCut U) (v.forgetKCut V) / t = gap U V := by
  rw [gap_eq, ← map_inf, sub_div, len_forgetKCut_div, len_forgetKCut_div, gap_eq]

theorem dist_forgetKCut_div (U V : x.Cut) :
    dist (v.forgetKCut U) (v.forgetKCut V) / t = dist U V := by
  rw [dist_eq, dist_eq, d1_eq, add_div, gap_forgetKCut_div, gap_forgetKCut_div, d1_eq]

end

@[implicit_reducible] def cutK (t : ℝ) (B : A.Bundle) :
    (v.RL t B).Cut ≃o (v.RK t B).Cut :=
  (v.forgetKCut (x := v.RK t B)).symm

@[simp] theorem cutK_wrapR (U : (v.R t B).Cut) :
    v.cutK t B (v.wrapR t B U) = v.wrapRK t B U := rfl

@[simp] theorem cutK_symm_wrapRK (U : (v.R t B).Cut) :
    (v.cutK t B).symm (v.wrapRK t B U) = v.wrapR t B U := rfl

@[simp] theorem len_cutK (U : (v.RL t B).Cut) :
    len (v.cutK t B U) =
      len U / t :=
  (v.len_forgetKCut_div (v.cutK t B U)).symm

@[simp] theorem len_cutK_symm (U : (v.RK t B).Cut) :
    len ((v.cutK t B).symm U) =
      t * len U :=
  v.len_forgetKCut U

@[simp] theorem gap_cutK (U V : (v.RL t B).Cut) :
    gap (v.cutK t B U) (v.cutK t B V) =
      gap U V / t :=
  (v.gap_forgetKCut_div (v.cutK t B U) (v.cutK t B V)).symm

@[simp] theorem gap_cutK_symm (U V : (v.RK t B).Cut) :
    gap ((v.cutK t B).symm U) ((v.cutK t B).symm V) =
      t * gap U V :=
  v.gap_forgetKCut U V

@[simp] theorem dist_cutK (U V : (v.RL t B).Cut) :
    dist (v.cutK t B U) (v.cutK t B V) =
      dist U V / t :=
  (v.dist_forgetKCut_div (v.cutK t B U) (v.cutK t B V)).symm

@[simp] theorem dist_cutK_symm (U V : (v.RK t B).Cut) :
    dist ((v.cutK t B).symm U) ((v.cutK t B).symm V) =
      t * dist U V :=
  v.dist_forgetKCut U V

@[implicit_reducible] def homK (t : ℝ) (B D : A.Bundle) :
    (v.RL t B ⟶ₒ v.RL t D) ≃+ (v.RK t B ⟶ₒ v.RK t D) :=
  (v.forgetKHom (x := v.RK t B) (y := v.RK t D)).symm

@[simp] theorem homK_wrapRHom (f : v.R t B ⟶ₒ v.R t D) :
    v.homK t B D (v.wrapRHom t B t D f) = v.wrapRKHom t B D f := rfl

@[simp] theorem homK_symm_wrapRKHom (f : v.R t B ⟶ₒ v.R t D) :
    (v.homK t B D).symm (v.wrapRKHom t B D f) = v.wrapRHom t B t D f := rfl

theorem homK_map (f : v.RL t B ⟶ₒ v.RL t D) (U : (v.RL t B).Cut) :
    (v.homK t B D f).map (v.cutK t B U) = v.cutK t D (f.map U) := rfl

theorem homK_comap (f : v.RL t B ⟶ₒ v.RL t D) (V : (v.RL t D).Cut) :
    (v.homK t B D f).comap (v.cutK t D V) = v.cutK t B (f.comap V) := rfl

theorem continuous_forgetKCut {x : (v.K t).Obj} :
    Continuous (v.forgetKCut (x := x)) :=
  (LipschitzWith.of_dist_le_mul (K := t.toNNReal) fun U V => by
    rw [dist_forgetKCut]
    exact mul_le_mul_of_nonneg_right (le_max_left _ 0) dist_nonneg).continuous

theorem continuous_forgetKCut_symm {x : (v.K t).Obj} :
    Continuous (v.forgetKCut (x := x)).symm :=
  (LipschitzWith.of_dist_le_mul (K := (t⁻¹).toNNReal) fun U V => by
    rw [← dist_forgetKCut_div, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ 0) dist_nonneg).continuous

theorem continuous_cutK (t : ℝ) (B : A.Bundle) : Continuous (v.cutK t B) :=
  v.continuous_forgetKCut_symm (x := v.RK t B)

theorem continuous_cutK_symm (t : ℝ) (B : A.Bundle) : Continuous (v.cutK t B).symm :=
  v.continuous_forgetKCut (x := v.RK t B)

end BarePlace

namespace Place

variable [A.Tensor] (v : A.Place) {B D : A.Bundle} {s t : ℝ}

/-! ## Specialization -/

@[simp] theorem ord_len_spec (t : ℝ) (B : A.Bundle) (X : B.Cut) :
    v.ord.len (v.spec t B X) = max t 0 * len X := by
  rw [v.ord_len, dlen_spec, mul_assoc, mul_div_cancel_left₀ _ v.n_pos.ne']

theorem ord_gap_spec_le (t : ℝ) (B : A.Bundle) (X Y : B.Cut) :
    v.ord.gap (v.spec t B X) (v.spec t B Y) ≤ max t 0 * gap X Y := by
  rw [Slice.gap_eq, ord_len_spec, gap_eq, mul_sub, ← v.ord_len_spec t B (X ⊓ Y)]
  exact sub_le_sub_left (v.ord.len_mono (v.isLocal_R t B)
    (le_inf (v.spec_mono t B inf_le_left) (v.spec_mono t B inf_le_right))) _

theorem ord_d1_spec_le (t : ℝ) (B : A.Bundle) (X Y : B.Cut) :
    v.ord.d1 (v.spec t B X) (v.spec t B Y) ≤ max t 0 * d1 X Y := by
  rw [d1_eq, mul_add]
  exact add_le_add (v.ord_gap_spec_le ..) (v.ord_gap_spec_le ..)

def specL (t : ℝ) (B : A.Bundle) (X : B.Cut) : (v.RL t B).Cut :=
  v.wrapR t B (v.spec t B X)

theorem wrapR_spec (t : ℝ) (B : A.Bundle) (X : B.Cut) :
    v.wrapR t B (v.spec t B X) = v.specL t B X := rfl

@[simp] theorem len_specL (t : ℝ) (B : A.Bundle) (X : B.Cut) :
    len (v.specL t B X) = max t 0 * len X := by
  rw [specL, v.toBarePlace.len_wrapR, ord_len_spec]

theorem gap_specL_le (t : ℝ) (B : A.Bundle) (X Y : B.Cut) :
    gap (v.specL t B X) (v.specL t B Y) ≤ max t 0 * gap X Y :=
  (v.toBarePlace.gap_wrapR ..).trans_le (v.ord_gap_spec_le ..)

theorem dist_specL_le (t : ℝ) (B : A.Bundle) (X Y : B.Cut) :
    dist (v.specL t B X) (v.specL t B Y) ≤ max t 0 * dist X Y :=
  (v.toBarePlace.dist_wrapR ..).trans_le (v.ord_d1_spec_le ..)

theorem lipschitz_specL (t : ℝ) (B : A.Bundle) :
    LipschitzWith t.toNNReal (v.specL t B) :=
  LipschitzWith.of_dist_le_mul (v.dist_specL_le t B)

theorem continuous_specL (t : ℝ) (B : A.Bundle) : Continuous (v.specL t B) :=
  (v.lipschitz_specL t B).continuous

@[simp] theorem specL_bot (t : ℝ) (B : A.Bundle) : v.specL t B ⊥ = ⊥ :=
  (eq_of_len_eq bot_le (by rw [len_specL, Cut.len_bot, Cut.len_bot, mul_zero])).symm

@[simp] theorem specL_top (t : ℝ) (B : A.Bundle) : v.specL t B ⊤ = ⊤ :=
  eq_of_len_eq le_top (by rw [len_specL, Obj.len_top, Obj.len_top, v.toBarePlace.vol_RL]; rfl)

theorem specL_mono (t : ℝ) (B : A.Bundle) : Monotone (v.specL t B) :=
  (v.wrapR t B).monotone.comp (v.spec_mono t B)

theorem map_specL_le (t : ℝ) (f : B ⟶ᵦ D) {X : B.Cut} {Y : D.Cut}
    (h : f.fiber.map X ≤ Y) :
    ((v.redL t).map f.obj).map (v.specL t B X) ≤ v.specL t D Y :=
  v.map_spec_le t f h

theorem shorterL_specL (h : s ≤ t) (B : A.Bundle) (X : B.Cut) :
    (v.shorterL h B.obj).map (v.specL t B X) = v.specL s B X :=
  congrArg (v.wrapR s B) (v.shorter_spec h B X)

def specK (t : ℝ) (B : A.Bundle) (X : B.Cut) : (v.RK t B).Cut :=
  v.wrapRK t B (v.spec t B X)

theorem wrapRK_spec (t : ℝ) (B : A.Bundle) (X : B.Cut) :
    v.wrapRK t B (v.spec t B X) = v.specK t B X := rfl

@[simp] theorem cutK_specL (t : ℝ) (B : A.Bundle) (X : B.Cut) :
    v.cutK t B (v.specL t B X) = v.specK t B X := rfl

@[simp] theorem cutK_symm_specK (t : ℝ) (B : A.Bundle) (X : B.Cut) :
    (v.cutK t B).symm (v.specK t B X) = v.specL t B X := rfl

theorem len_specK (ht : 0 < t) (B : A.Bundle) (X : B.Cut) :
    len (v.specK t B X) = len X := by
  rw [← cutK_specL, v.len_cutK, len_specL, max_eq_left ht.le, mul_div_cancel_left₀ _ ht.ne']

theorem gap_specK_le (t : ℝ) (B : A.Bundle) (X Y : B.Cut) :
    gap (v.specK t B X) (v.specK t B Y) ≤ gap X Y := by
  rw [← cutK_specL, ← cutK_specL, v.gap_cutK]
  rcases lt_or_ge 0 t with ht | ht
  · apply (div_le_iff₀' ht).mpr
    simpa only [max_eq_left ht.le] using v.gap_specL_le t B X Y
  · exact le_trans (div_nonpos_of_nonneg_of_nonpos (gap_nonneg ..) ht) (gap_nonneg ..)

theorem dist_specK_le (t : ℝ) (B : A.Bundle) (X Y : B.Cut) :
    dist (v.specK t B X) (v.specK t B Y) ≤ dist X Y :=
  add_le_add (v.gap_specK_le ..) (v.gap_specK_le ..)

theorem lipschitz_specK (t : ℝ) (B : A.Bundle) :
    LipschitzWith 1 (v.specK t B) :=
  LipschitzWith.of_dist_le_mul fun X Y => by simpa using v.dist_specK_le t B X Y

theorem continuous_specK (t : ℝ) (B : A.Bundle) : Continuous (v.specK t B) :=
  (v.lipschitz_specK t B).continuous

@[simp] theorem specK_bot (t : ℝ) (B : A.Bundle) : v.specK t B ⊥ = ⊥ := by
  rw [← cutK_specL, specL_bot, map_bot]

@[simp] theorem specK_top (t : ℝ) (B : A.Bundle) : v.specK t B ⊤ = ⊤ := by
  rw [← cutK_specL, specL_top, map_top]

theorem specK_mono (t : ℝ) (B : A.Bundle) : Monotone (v.specK t B) :=
  (v.wrapRK t B).monotone.comp (v.spec_mono t B)

theorem map_specK_le (t : ℝ) (f : B ⟶ᵦ D) {X : B.Cut} {Y : D.Cut}
    (h : f.fiber.map X ≤ Y) :
    ((v.redK t).map f.obj).map (v.specK t B X) ≤ v.specK t D Y :=
  v.map_spec_le t f h

end Place
end OAI.NumberTheory.BSD.AC
