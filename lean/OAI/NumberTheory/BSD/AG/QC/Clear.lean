module
public import OAI.NumberTheory.BSD.AG.QC.AffineChart
public import OAI.NumberTheory.BSD.AG.VB.Twist
public import OAI.NumberTheory.BSD.AG.VB.Sheaf
public import OAI.NumberTheory.BSD.AG.Pos.Defs

/-!
# Clearing powers of a line section

On QCS, a vector bundle section over the nonvanishing locus of a
line section extends after multiplication by a high power, to the
corresponding twist. We instantiate the `Sh.Ladder` lemma.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG

variable {X Y : Space}

private theorem shOfPull_square_smul {f : Hom Y X} {E F : VB X} {G : VB Y}
    (u : E ⟶ᵥ F) (p : E.pull f ⟶ᵥ G) (q : F.pull f ⟶ᵥ G) (a : O Y)
    (e : q.comp (u.pull f) = a • p) (y) (w) :
    (VB.shOfPull f q).app y (u.sh.app _ w) = a • (VB.shOfPull f p).app y w := by
  have k : (VB.shOfPull f q).comp u.sh = a • VB.shOfPull f p := by
    erw [← VB.shOfPull_id, VB.shOfPull_comp, e]
    exact (VB.shOfPullEquiv _ _ _).map_smul _ _
  exact congrArg (fun g => g.app y w) k

namespace Line.Section
open Filter

variable {L : Line X} {s : Val X}

def powerJump (hs : L.Section s) (E : VB X) (n k : ℕ) :
    E.twist (n • L) ⟶ᵥ E.twist ((n + k) • L) :=
  shift (s := s^k) (by rw [add_smul, add_sub_cancel_left]; exact hs.pow k) E

@[implicit_reducible] def ladder (hs : L.Section s) (E : VB X) : Sh.Ladder E.sh where
  layer n := (E.twist (n • L)).sh
  start n := ((hs.pow n).act E).sh
  jump n k := (hs.powerJump E n k).sh

private theorem triv_ex (f : Hom Y X) (E : VB X) (e : (L.pull f).Iso 0) (n : ℕ) :
    ∃ u : (E.twist (n • L)).pull f ⟶ᵥ E.pull f, u.Bij ∧
      ∀ y v, u.fiber y v = e.val y.x ^ n • v := by
  let e' : ((n • L).pull f).Iso 0 :=
    ⟨e.unit ^ n, by
      rw [Units.val_pow_eq_pow_val, nsmul_pull]
      simpa only [smul_sub, smul_zero] using e.isSection'.pow n⟩
  let d := (e'.twist (E.pull f)).trans (E.pull f).isoTwistZero
  have he : e'.val = e.val ^ n := Units.val_pow_eq_pow_val _ _
  exact ⟨d.hom, d.bij, fun y v => by change e'.val y.x • v = _; rw [he]; rfl⟩

private theorem patch_ex (hs : L.Section s) (E : VB X)
    (U : Open X) (h : (E.pull U.incl).sh.Charted) (e : (L.pull U.incl).Iso 0) :
    Nonempty ((hs.ladder E).Patch hs.basic U) := by
  choose u hu ufiber using triv_ex U.incl E e
  let a : O U.space := ⟨_, zero_section_iff.mp (e.transport (hs.pull U.incl))⟩
  refine ⟨⟨a, fun y => isUnit_normalize e.unit, (E.pull U.incl).sh, h,
    VB.shOfPull (E := E) U.incl (E.pull U.incl).id,
    fun n => VB.shOfPull (E := E.twist (n • L)) U.incl (u n),
    (VB.isPull_shOfPull_iff _ _).mpr (VB.bij_id _),
    fun n => (VB.isPull_shOfPull_iff _ _).mpr (hu n), ?_, ?_⟩⟩
  · intro n
    apply shOfPull_square_smul ((hs.pow n).act E) _ (u n)
    refine VB.Hom.ext fun y => LinearMap.ext fun v => ?_
    change (u n).fiber y (s (U.incl y.x) ^ n • v) =
      (e.val y.x * s (U.incl y.x)) ^ n • v
    rw [ufiber, smul_smul, mul_pow]
  · intro n k
    apply shOfPull_square_smul (hs.powerJump E n k) (u n) (u _)
    refine VB.Hom.ext fun y => LinearMap.ext fun v => ?_
    change (u (n + k)).fiber y (s (U.incl y.x) ^ k • v) =
      (e.val y.x * s (U.incl y.x)) ^ k • (u n).fiber y v
    rw [ufiber, ufiber, smul_smul, smul_smul, pow_add, mul_pow, mul_assoc, mul_comm]

theorem regular_ladder (hs : L.Section s) (E : VB X) :
    (hs.ladder E).Regular hs.basic := by
  intro x
  obtain ⟨U, hx, h⟩ := E.sh_qc x
  obtain ⟨V, hV, op, hxV⟩ := mem_nhds_iff.mp ((L.regAt_frame x).eventually.and
    (show ∀ᶠ z in nhds x, z ∈ U from U.isOpen.mem_nhds hx))
  let W : Open X := ⟨V, op⟩
  let e : (0 : Line W.space).Iso (L.pull W.incl) :=
    ⟨Units.map W.incl.val.toMonoidHom (L.frame x), by
      rw [sub_zero]
      exact fun y => (hV y.x.property).1.pull⟩
  exact ⟨W, hxV, patch_ex hs E W
    (h W.incl (fun y => (hV y.x.property).2) _ (E.isPull_shPull _)) e.symm⟩

variable [QCS X] {E : VB X}

theorem clear_eval (hs : L.Section s) (v : (E.pull hs.basic.incl).Γ) :
    ∀ᶠ n : ℕ in atTop, ∃ w : (E.twist (n • L)).Γ, ∀ y,
      (E.twist (n • L)).eval (hs.basic.incl.point y) w =
        (s (hs.basic.incl y.x)) ^ n • (E.pull hs.basic.incl).eval y v := by
  let f := hs.basic.incl
  have hp := E.isPull_shPull f
  have hf := hs.basic.isOpenImmersion_incl
  obtain ⟨u, hu⟩ := hp.act_surjective hf ((E.pull f).shΓ v).val
  have hreg x (hx : x ∈ hs.basic) : E.sh.RegAt x u :=
    (hp.reg_iff hf ⟨_, x.x, hx⟩ u).mp (by rw [hu]; exact ((E.pull f).shΓ v).property _)
  have eq (y) : (E.pull f).eval y v = E.stalkEval (f.point y) (u (f.point y)) := by
    rw [← VB.stalkEval_shPull, ← Sh.Map.act_apply, hu, VB.shΓ_val_apply]
    exact (VB.stalkEval_germ (v.isSection y)).symm
  filter_upwards [(hs.regular_ladder E).clear u hreg] with n hn
  obtain ⟨t, ht⟩ := hn
  refine ⟨(E.twist _).shΓ.symm t, fun y => ?_⟩
  rw [VB.eval_shΓ_symm, ← ht (f.point y) y.x.property, eq]
  exact ((hs.pow n).act E).stalkEval_stalk _ _

theorem clear (hs : L.Section s) (v : (E.pull hs.basic.incl).Γ) :
    ∀ᶠ n : ℕ in atTop, ∃ w : (E.twist (n • L)).Γ,
      ∀ (i : E.ι) {R} (x : hs.basic.space R),
        w.val i (hs.basic.incl x) = (s (hs.basic.incl x)) ^ n * v.val i x :=
  (hs.clear_eval v).mono fun _ h => by
    obtain ⟨w, hw⟩ := h
    exact ⟨w, fun i _ x => congrFun (hw ⟨_, x⟩) i⟩

end Line.Section
end OAI.NumberTheory.BSD.AG
