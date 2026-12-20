module
public import OAI.NumberTheory.BSD.C03.Place.Shift

/-!
# Interval subdivision

If `t = s + r` we give two versions of the prefix arrow:
* `initial` from the r-reduction of the (-s)-shift;
* `earlier` from the (-s)-shift of the r-reduction.

They have image the kernel of suffix projection to the s-reduction,
and are injections for bundles. Local arrows act compatibly on earlier
intervals via their shifted reductions.
-/

noncomputable section
public section
open OAI.NumberTheory.ShaFiniteness Stage Obj Function
namespace OAI.NumberTheory.BSD.AC.BarePlace

variable {A : AC} (v : A.BarePlace) {s r t : ℝ} {X Y Z : A.C.Obj}

/-! ## Shift of reduction -/

theorem SH_proj_ker (s t) (X) :
    ((v.SH s).map (v.proj t X)).ker = v.ideal t ((v.SH s).obj X) := by
  have h : (v.enter (neg_nonpos.mpr (le_max_right t 0)) X).RExact (v.proj t X) :=
    ⟨(v.ker_proj t X).symm, v.proj_surjective t X⟩
  rw [← ((v.SH s).map_rexact h).exact.range, map_enter_range]
  rfl

@[simp] theorem SH_ideal (s t) (X) :
    (v.SH s).cut (v.ideal t X) = v.ideal t ((v.SH s).obj X) := by
  have h : (v.ideal t X).incl.RExact (v.proj t X) := (v.ideal t X).short.rexact
  rw [AddFun.cut, ((v.SH s).map_rexact h).exact.range, SH_proj_ker]

def shiftRedIso (s t) (X) :
    (v.SH s).obj ((v.red t).obj X) ≅ₒ (v.red t).obj ((v.SH s).obj X) :=
  (((v.SH s).map (v.proj t X)).quotIso
    ((v.SH s).map_surjective (v.proj_surjective t X)) (v.SH_proj_ker s t X)).symm

@[simp] theorem shiftRedIso_proj (s t) (X) (x) :
    v.shiftRedIso s t X ((v.SH s).map (v.proj t X) x) =
      v.proj t ((v.SH s).obj X) x := by
  unfold shiftRedIso
  rw [← Hom.quotIso_proj _ ((v.SH s).map_surjective (v.proj_surjective t X))
    (v.SH_proj_ker s t X), Iso.symm_apply_apply]
  rfl

@[simp] theorem shiftRedIso_symm_proj (s t) (X) (x) :
    (v.shiftRedIso s t X).symm (v.proj t ((v.SH s).obj X) x) =
      (v.SH s).map (v.proj t X) x := by
  rw [← v.shiftRedIso_proj, Iso.symm_apply_apply]

theorem shiftRedIso_comp_proj (s t) (X) :
    (v.shiftRedIso s t X).hom ∘ₒ (v.SH s).map (v.proj t X) =
      v.proj t ((v.SH s).obj X) :=
  Hom.ext (v.shiftRedIso_proj s t X)

theorem shiftRedIso_natural (s t) (f : X ⟶ₒ Y) :
    (v.shiftRedIso s t Y).hom ∘ₒ (v.SH s).map ((v.red t).map f) =
      (v.red t).map ((v.SH s).map f) ∘ₒ (v.shiftRedIso s t X).hom := by
  apply (Hom.cancel_right ((v.SH s).map_surjective (v.proj_surjective t X))).mp
  rw [Hom.assoc, Hom.assoc, shiftRedIso_comp_proj, ← AddFun.map_comp, red_map_comp_proj,
    AddFun.map_comp, ← Hom.assoc, shiftRedIso_comp_proj, red_map_comp_proj]

theorem shiftRedIso_shorter (s) (h : r ≤ t) (X) :
    (v.shiftRedIso s r X).hom ∘ₒ (v.SH s).map (v.shorter h X) =
      v.shorter h ((v.SH s).obj X) ∘ₒ (v.shiftRedIso s t X).hom := by
  apply (Hom.cancel_right ((v.SH s).map_surjective (v.proj_surjective t X))).mp
  rw [Hom.assoc, Hom.assoc, shiftRedIso_comp_proj, ← AddFun.map_comp,
    shorter_comp_proj, shiftRedIso_comp_proj, shorter_comp_proj]

theorem Killed.shift {v : A.BarePlace} (h : v.Killed t X) (s) :
    v.Killed t ((v.SH s).obj X) :=
  (v.SH_proj_ker s t X).symm.trans (Hom.ker_eq_bot.mpr
    ((v.SH s).map_injective h.proj_bijective.1))

@[simp] theorem killed_SH_iff (t s) (X) : v.Killed t ((v.SH s).obj X) ↔ v.Killed t X :=
  ⟨fun h => (h.shift (-s)).iso ((v.shUndo s).app X), fun h => h.shift s⟩

@[simp] theorem isLocal_SH_iff (s) (X) :
    v.IsLocal ((v.SH s).obj X) ↔ v.IsLocal X :=
  exists_congr (fun _ => v.killed_SH_iff ..)

theorem IsLocal.shift {v : A.BarePlace} (h : v.IsLocal X) (s) :
    v.IsLocal ((v.SH s).obj X) :=
  (v.isLocal_SH_iff s X).mpr h

/-! ## Initial interval -/

-- e,t params explicit proof always.
section
variable (hs : 0 ≤ s) (hr : 0 ≤ r) (e : t = s + r)
include hs hr e

theorem enter_map_ideal (X) :
    (v.enter (neg_nonpos.mpr hs) X).map (v.ideal r ((v.SH (-s)).obj X)) =
      v.ideal t X := by
  have ht := (add_nonneg hs hr).trans_eq e.symm
  have h := v.enter_add (neg_nonpos.mpr hr) (neg_nonpos.mpr hs)
    (show -t = -r + -s from by rw [e, neg_add_rev]) X
  rw [v.ideal_eq hr, v.ideal_eq ht, ← h, Hom.range_comp, Hom.range_comp,
    Iso.range_hom, Hom.map_top]

/-- Prefix map. -/
def initial (X : A.C.Obj) :
    (v.red r).obj ((v.SH (-s)).obj X) ⟶ₒ (v.red t).obj X :=
  ((v.proj t X) ∘ₒ (v.enter (neg_nonpos.mpr hs) X)).descend _ (by
    rw [Hom.ker_comp, ← Hom.gc, v.enter_map_ideal hs hr e, ker_proj])

@[simp] theorem initial_proj (X) (x) :
    v.initial hs hr e X (v.proj r _ x) =
      v.proj t X (v.enter (neg_nonpos.mpr hs) X x) := by
  exact Hom.descend_proj _ _ _ _

theorem initial_comp_proj (X) :
    v.initial hs hr e X ∘ₒ v.proj r _ = v.proj t X ∘ₒ v.enter (neg_nonpos.mpr hs) X :=
  Hom.ext (v.initial_proj hs hr e X)

theorem initial_natural (f : X ⟶ₒ Y) :
    v.initial hs hr e Y ∘ₒ (v.red r).map ((v.SH (-s)).map f) =
      (v.red t).map f ∘ₒ v.initial hs hr e X := by
  ext x
  obtain ⟨x,rfl⟩ := v.proj_surjective r _ x
  simp [v.enter_natural_apply]

theorem initial_injective (h : TF X) : Injective (v.initial hs hr e X) := by
  apply Hom.ker_eq_bot.mp
  apply bot_unique
  intro x hx
  obtain ⟨x,rfl⟩ := v.proj_surjective r _ x
  rw [Hom.mem_ker, initial_proj, proj_eq_zero] at hx
  rw [Cut.mem_bot, proj_eq_zero,
    ← Hom.comap_map_of_injective (v.enter_injective (neg_nonpos.mpr hs) h) (v.ideal r _),
    v.enter_map_ideal hs hr e]
  exact hx

theorem initial_shorter (X) :
    v.initial hs hr e X ∘ₒ v.shorter (show r ≤ t from by rw [e]; exact le_add_of_nonneg_left hs) _ =
      (v.red t).map (v.enter (neg_nonpos.mpr hs) X) :=
  (Hom.cancel_right (v.proj_surjective t _)).mp rfl

@[simp] theorem range_initial (X) :
    (v.initial hs hr e X).range = v.ideal s ((v.red t).obj X) := by
  rw [← v.map_ideal _ (v.proj_surjective _ _), v.ideal_eq hs, ← Hom.range_comp,
    ← v.initial_comp_proj hs hr e, Hom.range_comp,
    Hom.range_eq_top.mpr (v.proj_surjective r _), Hom.map_top]

theorem initial_exact (X) :
    (v.initial hs hr e X).Exact (v.shorter (show s ≤ t from by
      rw [e]; exact le_add_of_nonneg_right hr) X) := by
  rw [Hom.Exact, range_initial, ker_shorter]

theorem initial_short (h : TF X) :
    (v.initial hs hr e X).Short (v.shorter (show s ≤ t from by
      rw [e]; exact le_add_of_nonneg_right hr) X) :=
  ⟨v.initial_injective hs hr e h, v.initial_exact hs hr e X, v.shorter_surjective _ _⟩

theorem shorter_initial {t' r'} (hr' : 0 ≤ r') (e' : t' = s + r') (h : r' ≤ r) (X) :
    v.shorter (show t' ≤ t from by rwa [e',e,add_le_add_iff_left]) X ∘ₒ v.initial hs hr e X =
      v.initial hs hr' e' X ∘ₒ v.shorter h _ :=
  (Hom.cancel_right (v.proj_surjective r _)).mp rfl

/-- Nested prefixes. -/
theorem initial_comp {s' r' u} (hs' : 0 ≤ s') (hr' : 0 ≤ r') (e' : r = s' + r')
    (eu : u = s + s') (X) :
    v.initial hs hr e X ∘ₒ v.initial hs' hr' e' _ ∘ₒ
      (v.red r').map ((v.shAdd (show -u = -s' + -s from by rw [eu, neg_add_rev])).app X).hom =
      v.initial ((add_nonneg hs hs').trans_eq eu.symm) hr' (show t = u + r' from by
        rw [e,e',eu,add_assoc]) X := by
  ext x
  obtain ⟨x,rfl⟩ := v.proj_surjective r' _ x
  simp only [Hom.comp_apply, red_map_proj, initial_proj]
  exact congrArg (v.proj t X) (DFunLike.congr_fun (v.enter_add _ _ _ X) x)

/-! ## Earlier interval -/

@[expose] def earlier (X : A.C.Obj) :
    (v.SH (-s)).obj ((v.red r).obj X) ⟶ₒ (v.red t).obj X :=
  v.initial hs hr e X ∘ₒ (v.shiftRedIso (-s) r X).hom

theorem earlier_comp_proj (X) :
    v.earlier hs hr e X ∘ₒ (v.SH (-s)).map (v.proj r X) =
      v.proj t X ∘ₒ v.enter (neg_nonpos.mpr hs) X := by
  rw [earlier, Hom.assoc, shiftRedIso_comp_proj, initial_comp_proj]

@[simp] theorem earlier_proj (X) (x) :
    v.earlier hs hr e X ((v.SH (-s)).map (v.proj r X) x) =
      v.proj t X (v.enter (neg_nonpos.mpr hs) X x) :=
  DFunLike.congr_fun (v.earlier_comp_proj hs hr e X) x

theorem earlier_shorter (X) :
    v.earlier hs hr e X ∘ₒ
      (v.SH (-s)).map (v.shorter (show r ≤ t from by rw [e]; exact le_add_of_nonneg_left hs) X) =
      v.enter (neg_nonpos.mpr hs) ((v.red t).obj X) := by
  apply (Hom.cancel_right ((v.SH (-s)).map_surjective (v.proj_surjective t X))).mp
  rw [Hom.assoc, ← AddFun.map_comp, shorter_comp_proj, earlier_comp_proj, enter_natural]

/-- Compatibility with maps respecting suffix projection. -/
theorem earlier_comm {fr : (v.red r).obj X ⟶ₒ (v.red r).obj Y}
    {ft : (v.red t).obj X ⟶ₒ (v.red t).obj Y}
    {h : r ≤ t} (hf : v.shorter h Y ∘ₒ ft = fr ∘ₒ v.shorter h X) :
    v.earlier hs hr e Y ∘ₒ (v.SH (-s)).map fr = ft ∘ₒ v.earlier hs hr e X := by
  apply (Hom.cancel_right ((v.SH (-s)).map_surjective (v.shorter_surjective h X))).mp
  rw [Hom.assoc, Hom.assoc, earlier_shorter, ← AddFun.map_comp, ← hf,
    AddFun.map_comp, ← Hom.assoc, earlier_shorter, enter_natural]

theorem earlier_natural (f : X ⟶ₒ Y) :
    v.earlier hs hr e Y ∘ₒ (v.SH (-s)).map ((v.red r).map f) =
      (v.red t).map f ∘ₒ v.earlier hs hr e X :=
  v.earlier_comm hs hr e (v.shorter_natural (by rw [e]; exact le_add_of_nonneg_left hs) f)

theorem LocalHom.earlier_comm {v : A.BarePlace} {B D : A.Bundle} (f : v.LocalHom B D) :
    v.earlier hs hr e D.obj ∘ₒ (v.SH (-s)).map (f.app r) = f.app t ∘ₒ v.earlier hs hr e B.obj :=
  v.earlier_comm hs hr e (f.shorter_comm (by rw [e]; exact le_add_of_nonneg_left hs))

theorem earlier_injective (h : TF X) : Injective (v.earlier hs hr e X) :=
  (v.initial_injective hs hr e h).comp (v.shiftRedIso (-s) r X).injective

@[simp] theorem range_earlier (X) :
    (v.earlier hs hr e X).range = v.ideal s ((v.red t).obj X) := by
  rw [earlier, Hom.range_comp, Iso.range_hom, Hom.map_top, range_initial]

theorem earlier_exact (X) :
    (v.earlier hs hr e X).Exact (v.shorter (show s ≤ t from by
      rw [e]; exact le_add_of_nonneg_right hr) X) := by
  rw [Hom.Exact, range_earlier, ker_shorter]

theorem earlier_short (h : TF X) :
    (v.earlier hs hr e X).Short (v.shorter (show s ≤ t from by
      rw [e]; exact le_add_of_nonneg_right hr) X) :=
  ⟨v.earlier_injective hs hr e h, v.earlier_exact hs hr e X, v.shorter_surjective _ _⟩

theorem shorter_earlier {t' r'} (hr' : 0 ≤ r') (e' : t' = s + r') (h : r' ≤ r) (X) :
    v.shorter (show t' ≤ t from by rwa [e',e,add_le_add_iff_left]) X ∘ₒ v.earlier hs hr e X =
      v.earlier hs hr' e' X ∘ₒ (v.SH (-s)).map (v.shorter h X) := by
  rw [earlier, earlier, ← Hom.assoc, v.shorter_initial hs hr e hr' e' h, Hom.assoc,
    ← shiftRedIso_shorter, Hom.assoc]

theorem earlier_comp {s' r' u} (hs' : 0 ≤ s') (hr' : 0 ≤ r') (e' : r = s' + r')
    (eu : u = s + s') (X) :
    v.earlier hs hr e X ∘ₒ (v.SH (-s)).map (v.earlier hs' hr' e' X) ∘ₒ
      ((v.shAdd (show -u = -s + -s' from by rw [eu, neg_add])).app _).hom =
      v.earlier ((add_nonneg hs hs').trans_eq eu.symm) hr' (show t = u + r' from by
        rw [e,e',eu,add_assoc]) X := by
  apply (Hom.cancel_right ((v.SH (-u)).map_surjective (v.proj_surjective r' X))).mp
  rw [earlier_comp_proj, Hom.assoc, Hom.assoc, shAdd_natural, ← Hom.assoc ((v.SH _).map _),
    ← AddFun.map_comp, earlier_comp_proj, AddFun.map_comp, Hom.assoc,
    ← transition_via_map, ← Hom.assoc, earlier_comp_proj, Hom.assoc, enter_transition]

/-! ## Extension closure -/

/-- Composition rule on ideals. -/
theorem ideal_ideal (X) :
    (v.ideal s X).incl.map (v.ideal r (v.ideal s X).sub) = v.ideal t X := by
  rw [v.ideal_eq hs, ← v.map_ideal _ (v.enter _ X).toRange_surjective, ← Hom.comp_map]
  exact v.enter_map_ideal hs hr e X

theorem killed_ideal (X) : v.Killed r (v.ideal s X).sub ↔ v.Killed t X := by
  rw [Killed, Killed, ← v.ideal_ideal hs hr e]
  generalize v.ideal s X = U
  constructor
  · intro h; rw [h, Hom.map_bot]
  · intro h
    rw [← Hom.comap_map_of_injective U.incl_injective (v.ideal r _), h, Hom.comap_bot,
      Hom.ker_eq_bot.mpr U.incl_injective]

theorem killed_extension {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z}
    (h : f.Exact g) (hx : v.Killed r X) (hz : v.Killed s Z) :
    v.Killed t Y := by
  have hrange := hx.of_surjective _ f.toRange_surjective
  have hu : v.ideal s Y ≤ f.range := h.range.symm ▸ hz.ideal_le_ker g
  rw [← v.killed_ideal hs hr e]
  apply hrange.of_injective ((v.ideal s Y).incl.restrict f.range (by rwa [Cut.range_incl]))
  intro x y he
  exact (v.ideal s Y).incl_injective (congrArg f.range.incl he)

end

theorem isLocal_extension {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z}
    (h : f.Exact g) (hx : v.IsLocal X) (hz : v.IsLocal Z) :
    v.IsLocal Y := by
  obtain ⟨r,hr,hx⟩ := hx.exists_pos
  obtain ⟨s,hs,hz⟩ := hz.exists_pos
  exact (v.killed_extension hs.le hr.le rfl h hx hz).isLocal

end OAI.NumberTheory.BSD.AC.BarePlace
