module
public import OAI.NumberTheory.BSD.AG.VB.Detect
public import OAI.NumberTheory.BSD.AG.VB.Triv
public import OAI.NumberTheory.BSD.AG.QC.Free

/-!
# From vector bundles to sheaves

* `E.sh`, `E.shΓ`, `E.shPull` (exhibits pullback), `f.sh`.
* Fully faithful; compatible with SES.
* The essential image consists of the locally free sheaves of constant finite rank.

Stalks are germs in chosen frames (`E.Stalk`); the fiber is identified
via `E.stalkEval` with its scalar extension. Regular sections in either
model recover each other already near each point (`up`, `down`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG.VB
open Filter Topology

variable {X Y Z : Space} {E F G : VB X} {p : Point X}

@[implicit_reducible] def sh (E : VB X) : Sh X where
  stalk := E.Stalk
  RegAt p u := ∃ s, E.RegAt p s ∧ ∀ᶠ q in 𝓝 p, E.germ q s = u q
  congr := by
    rintro p u v ⟨s, hs, e⟩ h
    exact ⟨s, hs, (e.and h).mono fun _ he => he.1.trans he.2⟩
  spread := by
    rintro p u ⟨s, hs, e⟩
    filter_upwards [hs.eventually, eventually_eventually_nhds.mpr e]
    exact fun _ h h' => ⟨s, h, h'⟩
  zero := ⟨0, E.regAt_zero _, Eventually.of_forall fun _ => germ_zero⟩
  add := by
    rintro p u v ⟨s, hs, e⟩ ⟨t, ht, e'⟩
    refine ⟨_, hs.add ht, ?_⟩
    filter_upwards [hs.eventually, ht.eventually, e, e'] with q h k he he'
    rw [germ_add h k, he, he']
    rfl
  smul := by
    rintro p u a ⟨s, hs, e⟩ ha
    refine ⟨_, hs.smul_val ha, ?_⟩
    filter_upwards [hs.eventually, ha.eventually, e] with q h k he
    rw [germ_smul h k, he]
  repr := by
    intro p v
    obtain ⟨s, hs, rfl⟩ := E.germ_surj p v
    exact ⟨(fun q => E.germ q s), ⟨s, hs, Eventually.of_forall fun _ => rfl⟩, rfl⟩
  determines := by
    rintro p u v ⟨s, hs, e⟩ ⟨t, ht, e'⟩ h
    have he := (germ_eq hs ht).mp (e.self_of_nhds.trans (h.trans e'.self_of_nhds.symm))
    filter_upwards [eventually_eventually_nhds.mpr he, e, e']
    exact fun _ h h₁ h₂ => h₁.symm.trans ((germ_congr h).trans h₂)

def up (E : VB X) (s : E.Raw) : E.sh.Raw :=
  fun p => E.germ p s

theorem up_apply (s : E.Raw) : E.up s p = E.germ p s := rfl

theorem RegAt.up {s : E.Raw} (hs : E.RegAt p s) : E.sh.RegAt p (E.up s) :=
  ⟨s, hs, Eventually.of_forall fun _ => rfl⟩

def down (E : VB X) : E.sh.Raw →ₗ[O X] E.Raw where
  toFun u := pack fun p => E.stalkEval p (u p)
  map_add' u v := raw_ext fun p => (E.stalkEval p).map_add _ _
  map_smul' a u := raw_ext fun p => by
    change E.stalkEval p (Germ.mouth p a.val • u p) = _
    rw [LinearMap.map_smulₛₗ, Germ.eval_mouth (a.reg.regAt p)]
    rfl

theorem evalRaw_down (u : E.sh.Raw) : evalRaw p (E.down u) = E.stalkEval p (u p) := rfl

theorem down_up {s : E.Raw} (hs : E.RegAt p s) :
    evalRaw p (E.down (E.up s)) = evalRaw p s :=
  stalkEval_germ hs

theorem down_of_evalRaw {u : E.sh.Raw} (hu : E.sh.RegAt p u) {t : E.Raw}
    (he : ∀ᶠ q in 𝓝 p, E.stalkEval q (u q) = evalRaw q t) :
    E.RegAt p t ∧ E.germ p t = u p := by
  obtain ⟨s, hs, e⟩ := hu
  have h : ∀ᶠ q in 𝓝 p, evalRaw q s = evalRaw q t := by
    filter_upwards [e, hs.eventually, he] with q eq hq heq
    rw [← stalkEval_germ hq, eq]
    exact heq
  exact ⟨hs.congr h, (germ_congr h).symm.trans e.self_of_nhds⟩

theorem regAt_down {u : E.sh.Raw} (hu : E.sh.RegAt p u) : E.RegAt p (E.down u) :=
  (down_of_evalRaw hu (.of_forall fun _ => rfl)).1

theorem up_down {u : E.sh.Raw} (hu : E.sh.RegAt p u) : E.up (E.down u) p = u p :=
  (down_of_evalRaw hu (.of_forall fun _ => rfl)).2

def shΓ (E : VB X) : E.Γ ≃ₗ[O X] E.sh.Γ where
  toFun s := ⟨E.up s.val, fun p => (s.isSection p).up⟩
  invFun u := ⟨E.down u.val, fun p => regAt_down (u.property p)⟩
  left_inv s := Γ_ext fun p => down_up (s.isSection p)
  right_inv u := Sh.Γ.ext fun p => up_down (u.property p)
  map_add' s t := Sh.Γ.ext fun p => germ_add (s.isSection p) (t.isSection p)
  map_smul' a s := Sh.Γ.ext fun p => germ_smul (s.isSection p) (a.reg.regAt p)

theorem shΓ_val (s : E.Γ) : (E.shΓ s).val = E.up s.val := rfl

@[simp] theorem shΓ_val_apply (s : E.Γ) (p : Point X) : (E.shΓ s).val p = E.germ p s.val := rfl

theorem shΓ_symm_val (s : E.sh.Γ) : (E.shΓ.symm s).val = E.down s.val := rfl

@[simp] theorem eval_shΓ_symm (s : E.sh.Γ) :
    E.eval p (E.shΓ.symm s) = E.stalkEval p (s.val p) := rfl

/-! ### Morphisms -/

namespace Hom

def sh (f : E ⟶ᵥ F) : Sh.Arrow E.sh F.sh where
  app p := f.stalk p
  map_add p := (f.stalk p).map_add
  map_smul p _ _ := by rw [AG.Hom.germ_id]; exact (f.stalk p).map_smul _ _
  reg := by
    rintro p u ⟨s, hs, e⟩
    refine ⟨_, f.regAt hs, ?_⟩
    filter_upwards [hs.eventually, e] with q hq eq
    exact (f.stalk_germ hq).symm.trans (congrArg (f.stalk q) eq)

theorem sh_app (f : E ⟶ᵥ F) (p : Point X) (u) : f.sh.app p u = f.stalk p u := rfl

@[simp] theorem sh_lin (f : E ⟶ᵥ F) (p : Point X) : f.sh.lin p = f.stalk p := rfl

theorem sh_Γ (f : E ⟶ᵥ F) (s : E.Γ) :
    f.sh.Γ (E.shΓ s) = F.shΓ (f.Γ s) :=
  Sh.Γ.ext fun p => by rw [shΓ_val_apply, Γ_val]; exact f.stalk_germ (s.isSection p)

theorem down_sh (f : E ⟶ᵥ F) (u : E.sh.Raw) :
    F.down (f.sh.act u) = f.act (E.down u) :=
  raw_ext fun p => f.stalkEval_stalk p _

theorem comp_sh (g : F ⟶ᵥ G) (f : E ⟶ᵥ F) :
    (g.comp f).sh = g.sh.comp f.sh :=
  Sh.Map.ext fun _ u => LinearMap.congr_fun (comp_stalk g f) u

@[simp] theorem id_sh (E : VB X) : E.id.sh = E.sh.id :=
  Sh.Map.ext fun _ u => LinearMap.congr_fun id_stalk u

@[simp] theorem zero_sh : (0 : E ⟶ᵥ F).sh = 0 :=
  Sh.Map.ext fun _ u => LinearMap.congr_fun zero_stalk u

@[simp] theorem add_sh (f g : E ⟶ᵥ F) : (f+g).sh = f.sh + g.sh :=
  Sh.Map.ext fun _ u => LinearMap.congr_fun (add_stalk f g) u

@[simp] theorem osmul_sh (a : O X) (f : E ⟶ᵥ F) :
    (a • f).sh = a • f.sh :=
  Sh.Map.ext fun _ u => LinearMap.congr_fun (osmul_stalk f a) u

theorem sh_injective : Function.Injective (sh (E := E) (F := F)) :=
  fun _ _ h => stalk_ext fun p => congrArg (fun φ => φ.lin p) h

end Hom

theorem bc_stalkEval (E : VB X) (p : Point X) : BC (E.stalkEval p) := by
  rw [(Sh.IsFrame.basis (Pi.basisFun (Germ p) E.ι)).bc_iff]
  exact ⟨E.vecBasis p p, fun i => by
    beta_reduce
    rw [vecBasis_apply, Pi.basisFun_apply, ← germ_vec, stalkEval_germ (E.regAt_vec p i)]⟩

namespace Hom

theorem sh_surjective : Function.Surjective (sh (E := E) (F := F)) := by
  intro φ
  choose f hf using fun p =>
    ((E.bc_stalkEval p).lift_unique ((F.stalkEval p).comp (φ.lin p))).exists
  have H (p) (s : E.Raw) (hs : E.RegAt p s) :
      F.RegAt p (rawAct f s) ∧ F.germ p (rawAct f s) = φ.app p (E.germ p s) := by
    apply down_of_evalRaw (φ.reg_act hs.up)
    filter_upwards [hs.eventually] with q hq
    rw [evalRaw_rawAct, ← stalkEval_germ hq]
    exact (hf q _).symm
  let g := ofAct f (fun p s hs => (H p s hs).1)
  refine ⟨g, Sh.Map.ext fun p v => ?_⟩
  obtain ⟨s, hs, rfl⟩ := E.germ_surj p v
  exact (g.stalk_germ hs).trans (H p s hs).2

def shEquiv (E F : VB X) : (E ⟶ᵥ F) ≃ₗ[O X] Sh.Arrow E.sh F.sh :=
  LinearEquiv.ofBijective
    { toFun := sh
      map_add' := add_sh
      map_smul' := osmul_sh }
    ⟨sh_injective, sh_surjective⟩

@[simp] theorem shEquiv_apply (f : E ⟶ᵥ F) : shEquiv E F f = f.sh := rfl

variable {f : E ⟶ᵥ F}

theorem Inj.sh (h : f.Inj) : f.sh.Injective := h.stalk

theorem Surj.sh (h : f.Surj) : f.sh.Surjective := h.stalk

theorem Bij.sh (h : f.Bij) : f.sh.Bijective := ⟨h.inj.sh, h.surj.sh⟩

theorem surj_iff_sh : f.Surj ↔ f.sh.Surjective :=
  ⟨Surj.sh, fun h p => (surjective_stalk f p).mp (h p)⟩

theorem bij_iff_sh : f.Bij ↔ f.sh.Bijective :=
  ⟨Bij.sh, fun h p => (bijective_stalk f p).mp (h.app p)⟩

end Hom

theorem SES.sh {f : E ⟶ᵥ F} {g : F ⟶ᵥ G} (h : SES f g) :
    Sh.SES f.sh g.sh :=
  ⟨h.inj.sh, fun p => (h.stalk p).exact, h.surj.sh⟩

theorem ses_iff_sh {f : E ⟶ᵥ F} {g : F ⟶ᵥ G} :
    SES f g ↔ Sh.SES f.sh g.sh :=
  ⟨SES.sh, fun h => ses_iff_stalk.mpr fun p => ⟨h.1 p, h.2.1 p, h.2.2 p⟩⟩

/-! ### Pullback -/

def shPull (E : VB X) (k : AG.Hom Y X) : Sh.Map k E.sh (E.pull k).sh where
  app q v i := k.germ q (v i)
  map_add q _ _ := funext fun _ => map_add (k.germ q) _ _
  map_smul q _ _ := funext fun _ => map_mul (k.germ q) _ _
  reg := by
    rintro q u ⟨s, hs, e⟩
    refine ⟨_, hs.pull, ?_⟩
    filter_upwards [(k.continuous_point.tendsto q).eventually (hs.eventually.and e)] with q' h
    rw [← h.2]
    exact funext (germ_pull h.1)

theorem shPull_app (k : AG.Hom Y X) (q) (v : E.Stalk (k.point q)) (i) :
    (E.shPull k).app q v i = k.germ q (v i) := rfl

theorem shPull_germ {k : AG.Hom Y X} {q : Point Y} {s : E.Raw} (hs : E.RegAt (k.point q) s) :
    (E.shPull k).app q (E.germ _ s) = (E.pull k).germ q (pullRaw k s) :=
  (funext (germ_pull hs)).symm

theorem shPull_Γ (k : AG.Hom Y X) (s : E.Γ) :
    (E.shPull k).Γ (E.shΓ s) = (E.pull k).shΓ (E.Γpull k s) :=
  Sh.Γ.ext fun _ => shPull_germ (s.isSection _)

theorem stalkEval_shPull (E : VB X) (k : AG.Hom Y X) (q : Point Y) (v) :
    (E.pull k).stalkEval q ((E.shPull k).app q v) = E.stalkEval (k.point q) v := by
  obtain ⟨s, hs, rfl⟩ := E.germ_surj (k.point q) v
  rw [shPull_germ hs, stalkEval_germ hs.pull, stalkEval_germ hs, evalRaw_pullRaw]

theorem down_shPull (k : AG.Hom Y X) (u : E.sh.Raw) :
    (E.pull k).down ((E.shPull k).act u) = pullRaw k (E.down u) :=
  raw_ext fun q => E.stalkEval_shPull k q _

theorem isPull_shPull (E : VB X) (k : AG.Hom Y X) : (E.shPull k).IsPull := by
  intro q
  rw [(Sh.IsFrame.basis (Pi.basisFun (Germ (k.point q)) E.ι)).bc_iff]
  refine ⟨Pi.basisFun (Germ q) E.ι, fun i => ?_⟩
  funext j
  change E.ι at j
  change Pi.basisFun (Germ q) E.ι i j = k.germ q (Pi.basisFun _ E.ι i j)
  simp only [Pi.basisFun_apply, Pi.single_apply]
  split <;> simp

theorem shPull_id (E : VB X) : E.shPull (.id X) = E.sh.id :=
  Sh.Map.ext fun p _ => funext fun _ => RingHom.congr_fun (AG.Hom.germ_id p) _

theorem shPull_comp (E : VB X) (k : AG.Hom Y X) (l : AG.Hom Z Y) :
    E.shPull (k.comp l) = ((E.pull k).shPull l).comp (E.shPull k) :=
  Sh.Map.ext fun r _ => funext fun _ => RingHom.congr_fun (k.germ_comp l r) _

theorem sh_ext_down {M : Sh Y} {k : AG.Hom X Y} {φ ψ : Sh.Map k M E.sh}
    (h : ∀ u, E.down (φ.act u) = E.down (ψ.act u)) : φ = ψ := by
  refine Sh.Map.ext fun p v => ?_
  obtain ⟨u, hu, rfl⟩ := M.repr v
  change φ.act u p = ψ.act u p
  rw [← up_down (φ.reg_act hu), h, up_down (ψ.reg_act hu)]

theorem shPull_natural (f : E ⟶ᵥ F) (k : AG.Hom Y X) :
    (F.shPull k).comp f.sh = (f.pull k).sh.comp (E.shPull k) := by
  apply sh_ext_down
  intro u
  rw [Sh.Map.comp_act, Sh.Map.comp_act, down_shPull, f.down_sh, (f.pull k).down_sh,
    down_shPull, f.pullRaw_act]

section
variable {V : VB Y}

def shOfPull (k : AG.Hom Y X) (f : E.pull k ⟶ᵥ V) : Sh.Map k E.sh V.sh :=
  f.sh.comp (E.shPull k)

theorem down_shOfPull (k : AG.Hom Y X) (f : E.pull k ⟶ᵥ V) (u : E.sh.Raw) :
    V.down ((shOfPull k f).act u) = f.act (pullRaw k (E.down u)) := by
  rw [shOfPull, Sh.Map.comp_act, f.down_sh, down_shPull]

theorem shOfPull_Γ (k : AG.Hom Y X) (f : E.pull k ⟶ᵥ V) (s : E.Γ) :
    (shOfPull k f).Γ (E.shΓ s) = V.shΓ (f.Γ (E.Γpull k s)) := by
  rw [shOfPull, Sh.Map.comp_Γ_apply, shPull_Γ, f.sh_Γ]

theorem shOfPull_bijective (E : VB X) (V : VB Y) (k : AG.Hom Y X) :
    Function.Bijective (shOfPull (E := E) (V := V) k) := by
  have h := E.isPull_shPull k
  constructor
  · intro f g e
    exact Hom.sh_injective (h.cancel e)
  · intro φ
    obtain ⟨ψ, he, _⟩ := h.unique (.id Y) φ
    obtain ⟨f, rfl⟩ := Hom.sh_surjective ψ
    exact ⟨f, he⟩

def shOfPullEquiv (E : VB X) (V : VB Y) (k : AG.Hom Y X) :
    (E.pull k ⟶ᵥ V) ≃ₗ[O Y] Sh.Map k E.sh V.sh :=
  LinearEquiv.ofBijective
    { toFun := shOfPull k
      map_add' := by intros; unfold shOfPull; rw [Hom.add_sh]; rfl
      map_smul' := by intros; unfold shOfPull; rw [Hom.osmul_sh]; rfl }
    (shOfPull_bijective E V k)

@[simp] theorem shOfPullEquiv_apply (k : AG.Hom Y X) (f : E.pull k ⟶ᵥ V) :
    shOfPullEquiv E V k f = shOfPull k f := rfl

theorem shOfPull_id (f : E ⟶ᵥ F) : shOfPull (E := E) (.id X) f = f.sh := by
  erw [shOfPull, shPull_id]; rfl

theorem shOfPull_comp {W : VB Z} (k : AG.Hom Y X) (l : AG.Hom Z Y)
    (f : E.pull k ⟶ᵥ V) (g : V.pull l ⟶ᵥ W) :
    (shOfPull l g).comp (shOfPull k f) =
      shOfPull (E := E) (k.comp l) (g.comp (f.pull l)) := by
  apply sh_ext_down
  intro u
  rw [Sh.Map.comp_act, down_shOfPull, down_shOfPull, down_shOfPull]
  rfl

theorem isPull_shOfPull_iff (k : AG.Hom Y X) (f : E.pull k ⟶ᵥ V) :
    (shOfPull k f).IsPull ↔ f.Bij :=
  ((E.isPull_shPull k).comp_iff f.sh).trans (Sh.Map.isPull_id_iff.trans Hom.bij_iff_sh.symm)

end

/-! ### Frames and local freeness -/

theorem HomAt.bijective_iff {f : E.RawLin F} (hf : HomAt p f) :
    Function.Bijective (f p) ↔ Function.Bijective (stalkRaw p f) :=
  ⟨fun h => ⟨(hf.splitInj_iff.mp (.of_bijective h)).injective, hf.surjective_iff.mp h.2⟩,
   fun h => ⟨(hf.splitInj_iff.mpr (.of_bijective h)).injective, hf.surjective_iff.mpr h.2⟩⟩

theorem isFrame_stalkEval_iff {ι : Type} [Finite ι] (a : ι → E.Stalk p) :
    Sh.IsFrame p.R (fun i => E.stalkEval p (a i)) ↔ Sh.IsFrame (Germ p) a := by
  classical
  let := Fintype.ofFinite ι
  let T := triv X ι
  let b : Module.Basis ι (Germ p) (T.Stalk p) := Pi.basisFun _ _
  obtain ⟨f, hf, e⟩ := stalkRaw_surj (b.constr (Germ p) a)
  have c := ((Sh.IsFrame.basis b).bc_iff _).mp (T.bc_stalkEval p)
  have h :=
    calc
      _ ↔ BC (f p) := (c.bc_iff (f p)).symm
      _ ↔ Function.Bijective (f p) := BC.linear_iff _
      _ ↔ Function.Bijective (stalkRaw p f) := hf.bijective_iff
      _ ↔ BC (stalkRaw p f) := (BC.linear_iff _).symm
      _ ↔ _ := (Sh.IsFrame.basis b).bc_iff (stalkRaw p f)
  simpa only [← stalkEval_stalkRaw hf, e, Module.Basis.constr_basis] using h

theorem sh_locallyFree (E : VB X) : E.sh.LocallyFree E.ι := by
  intro p
  refine ⟨fun i => E.up (E.vec p i), ?_⟩
  filter_upwards [eventually_all.mpr fun i => (E.regAt_vec p i).eventually] with q hq
  refine ⟨fun i => (hq i).up, (isFrame_stalkEval_iff _).mp ?_⟩
  exact ⟨E.vecBasis p q, fun i => (vecBasis_apply ..).trans (down_up (hq i)).symm⟩

theorem sh_qc (E : VB X) : E.sh.QC :=
  E.sh_locallyFree.qc

theorem sh_frame_iff {ι : Type} [Finite ι] (s : ι → E.Γ) :
    Sh.Frame (fun i => E.shΓ (s i)) ↔
    ∀ p, Sh.IsFrame p.R (fun i => E.eval p (s i)) := by
  refine forall_congr' fun p => ((isFrame_stalkEval_iff _).symm).trans ?_
  simp only [shΓ_val_apply, stalkEval_germ ((s _).isSection p), eval_apply]

end OAI.NumberTheory.BSD.AG.VB

namespace OAI.NumberTheory.BSD.AG.Line

/-! ### Line version -/

open Filter Topology

variable {X Y : Space} {L M : Line X} {p : Point X} {s t : Val X}

abbrev sh (L : Line X) : Sh X := L.vb.sh

def shΓ (L : Line X) : L.Γ ≃ₗ[O X] L.sh.Γ :=
  L.ΓEquiv.symm.trans L.vb.shΓ

theorem shΓ_eq (s : L.Γ) : L.shΓ s = L.vb.shΓ (L.ΓEquiv.symm s) := rfl

def up (L : Line X) (s : Val X) : L.sh.Raw :=
  L.vb.up (fun _ => s)

def down (L : Line X) : L.sh.Raw →ₗ[O X] Val X :=
  (LinearMap.proj ()).comp L.vb.down

theorem RegAt.vb (hs : L.RegAt p s) : L.vb.RegAt p (fun _ => s) :=
  (L.vb_regAt _ _).mpr hs

theorem RegAt.up (hs : L.RegAt p s) : L.sh.RegAt p (L.up s) :=
  hs.vb.up

theorem down_up (hs : L.RegAt p s) : L.down (L.up s) p.x = s p.x :=
  congrFun (VB.down_up hs.vb) ()

theorem regAt_down {u : L.sh.Raw} (hu : L.sh.RegAt p u) : L.RegAt p (L.down u) :=
  (L.vb_regAt _ _).mp (VB.regAt_down hu)

theorem up_down {u : L.sh.Raw} (hu : L.sh.RegAt p u) : L.up (L.down u) p = u p :=
  VB.up_down hu

@[simp] theorem shΓ_val (s : L.Γ) : (L.shΓ s).val = L.up s.val := rfl

@[simp] theorem shΓ_symm_val (s : L.sh.Γ) : (L.shΓ.symm s).val = L.down s.val := rfl

theorem up_congr (L : Line X) (h : ∀ᶠ q in 𝓝 p, s q.x = t q.x) :
    L.up s p = L.up t p :=
  VB.germ_congr (h.mono fun _ hq => funext fun _ => hq)

theorem down_congr {u v : L.sh.Raw} (h : u p = v p) :
    L.down u p.x = L.down v p.x :=
  congrArg (fun w => L.vb.stalkEval p w ()) h

@[simp] theorem up_zero (L : Line X) : L.up 0 = 0 :=
  funext fun _ => VB.germ_zero

theorem up_add (hs : L.RegAt p s) (ht : L.RegAt p t) :
    L.up (s+t) p = L.up s p + L.up t p :=
  VB.germ_add hs.vb ht.vb

theorem up_mul (hs : AG.RegAt p s) (ht : L.RegAt p t) :
    L.up (s*t) p = Germ.mouth p s • L.up t p :=
  VB.germ_smul ht.vb hs

theorem down_sh (f : L.vb ⟶ᵥ M.vb) (u : L.sh.Raw) :
    M.down (f.sh.act u) = f.scalar * L.down u := by
  change M.vb.down _ () = _
  rw [f.down_sh, f.act_scalar]
  rfl

theorem Iso.sh_Γ (e : L.Iso M) (s : L.Γ) :
    e.vb.hom.sh.Γ (L.shΓ s) = M.shΓ (e.Γ s) := by
  rw [shΓ_eq, e.vb.hom.sh_Γ, shΓ_eq]
  congr 1
  rw [LinearEquiv.eq_symm_apply, ← VB.Iso.Γ_apply, e.vb_Γ, LinearEquiv.apply_symm_apply]

abbrev shPull (L : Line X) (k : AG.Hom Y X) : Sh.Map k L.sh (L.pull k).sh :=
  L.vb.shPull k

theorem isPull_shPull (L : Line X) (k : AG.Hom Y X) : (L.shPull k).IsPull :=
  L.vb.isPull_shPull k

theorem down_shPull (k : AG.Hom Y X) (u : L.sh.Raw) :
    (L.pull k).down ((L.shPull k).act u) = k.val (L.down u) :=
  congrFun (VB.down_shPull k u) ()

theorem shPull_up {k : AG.Hom Y X} {q : Point Y} (hs : L.RegAt (k.point q) s) :
    (L.shPull k).act (L.up s) q = (L.pull k).up (k.val s) q :=
  VB.shPull_germ hs.vb

theorem shPull_Γ (k : AG.Hom Y X) (s : L.Γ) :
    (L.shPull k).Γ (L.shΓ s) = (L.pull k).shΓ (L.Γpull k s) :=
  VB.shPull_Γ k (L.ΓEquiv.symm s)

end OAI.NumberTheory.BSD.AG.Line

/-! ### Essential image

From a locally free sheaf of constant finite rank choose bases of the stalks
locally. Evaluating change-of-basis matrices gives frame data. Evaluating
sections in diagonal bases gives regular bundle sections. On stalks one
recovers exactly the original coordinates by taking germs.
-/

namespace OAI.NumberTheory.BSD.AG.Sh
open Filter Topology
open scoped Matrix

variable {X : Space} {M : Sh X} {p : Point X} {ι : Type} [Fintype ι] [DecidableEq ι]

namespace LocallyFree

omit [Fintype ι] [DecidableEq ι] in
abbrev Bases (M : Sh X) (ι : Type) := ∀ p, Module.Basis ι (Germ p) (M.stalk p)

def changeMatrix (b c : Bases M ι) : Matrix ι ι (Val X) :=
  VB.assemble fun p => (LinearMap.toMatrix (c p) (b p) .id).map (Germ.eval p)

theorem changeMatrix_mul (a b c : Bases M ι) :
    changeMatrix a b * changeMatrix b c = changeMatrix a c :=
  VB.mat_ext fun _ => by
    unfold changeMatrix
    rw [Matrix.map_mul, VB.assemble_eval, VB.assemble_eval, VB.assemble_eval,
      ← Matrix.map_mul, ← LinearMap.toMatrix_comp, LinearMap.id_comp]

theorem changeMatrix_self (b : Bases M ι) : changeMatrix b b = 1 :=
  VB.mat_ext fun _ => by simp [changeMatrix, LinearMap.toMatrix_id]

def changeUnit (b c : Bases M ι) : (Matrix ι ι (Val X))ˣ where
  val := changeMatrix b c
  inv := changeMatrix c b
  val_inv := by rw [changeMatrix_mul, changeMatrix_self]
  inv_val := by rw [changeMatrix_mul, changeMatrix_self]

section
omit [Fintype ι] [DecidableEq ι]

def value (b : Bases M ι) (s : M.Raw) : ι → Val X :=
  fun i => unit.toVal (fun q => (b q).repr (s q) i)

def Regular (p : Point X) (b : Bases M ι) : Prop :=
  ∀ i, M.RegAt p (fun q => b q i)

theorem value_spec {b : Bases M ι} {s : M.Raw} (hs : M.RegAt p s)
    (hb : Regular p b) (i) :
    AG.RegAt p (value b s i) ∧ Germ.mouth p (value b s i) = (b p).repr (s p) i :=
  unit.toVal_spec (hs.coord b hb i)

end

theorem changeMatrix_regular {b c : Bases M ι} (hb : Regular p b) (hc : Regular p c) :
    MatReg p (changeMatrix b c) := by
  intro i j
  have e : changeMatrix b c i j = value b (fun q => c q j) i := by
    apply Val.ext
    intro R x
    exact congrArg (Germ.eval _) (LinearMap.toMatrix_apply ..)
  rw [e]
  exact (value_spec (hc j) hb i).1

theorem changeMatrix_value (b c : Bases M ι) (s : M.Raw) :
    changeMatrix b c *ᵥ value c s = value b s :=
  VB.raw_ext fun p => by
    rw [VB.evalRaw_mulVec, changeMatrix, VB.assemble_eval]
    have := funext ((Germ.eval p).map_mulVec (LinearMap.toMatrix (c p) (b p) .id)
      ((c p).repr (s p)))
    rw [LinearMap.toMatrix_mulVec_repr] at this
    exact this.symm

variable (h : M.LocallyFree ι)

section
omit [Fintype ι] [DecidableEq ι]

def localBases (p : Point X) : Bases M ι := (locallyFree_iff.mp h p).choose

theorem regular_localBases (p : Point X) : ∀ᶠ q in 𝓝 p, Regular q (h.localBases p) :=
  (locallyFree_iff.mp h p).choose_spec

def diagonal : Bases M ι := fun p => h.localBases p p

end

@[implicit_reducible] def vb : VB X where
  ι := ι
  frame p := changeUnit h.diagonal (h.localBases p)
  coherence p := by
    filter_upwards [h.regular_localBases p] with q h₁
    have h₂ := (h.regular_localBases q).self_of_nhds
    change MatReg _ (changeMatrix _ h.diagonal * changeMatrix h.diagonal _) ∧
      MatReg _ (changeMatrix _ h.diagonal * changeMatrix h.diagonal _)
    rw [changeMatrix_mul, changeMatrix_mul]
    exact ⟨changeMatrix_regular h₂ h₁, changeMatrix_regular h₁ h₂⟩

@[simp] theorem rank_vb : h.vb.rank = Fintype.card ι := rfl

theorem vb_spec {s : M.Raw} (hs : M.RegAt p s) :
    h.vb.RegAt p (value h.diagonal s) ∧
    h.vb.germ p (value h.diagonal s) = (h.diagonal p).equivFun (s p) := by
  have he : h.vb.coords p (value h.diagonal s) = value (h.localBases p) s :=
    changeMatrix_value ..
  rw [VB.regAt_iff_coords]
  unfold VB.germ
  rw [he, Module.Basis.equivFun_apply]
  have hb := (h.regular_localBases p).self_of_nhds
  exact ⟨fun i => (value_spec hs hb i).1, funext fun i => (value_spec hs hb i).2⟩

def toSh : Arrow M h.vb.sh where
  app p := (h.diagonal p).equivFun
  map_add p := (h.diagonal p).equivFun.map_add
  map_smul p _ _ := by rw [Hom.germ_id]; exact (h.diagonal p).equivFun.map_smul _ _
  reg hs := ⟨_, (h.vb_spec hs).1, hs.spread.mono fun _ ht => (h.vb_spec ht).2⟩

theorem bijective_toSh : h.toSh.Bijective :=
  ⟨fun p => (h.diagonal p).equivFun.injective,
   fun p => (h.diagonal p).equivFun.surjective⟩

def fromSh : Arrow h.vb.sh M :=
  h.bijective_toSh.inv

theorem bijective_fromSh : h.fromSh.Bijective := by
  rw [← Map.isPull_id_iff,
    ← (Map.isPull_id_iff.mpr h.bijective_toSh).comp_iff,
    fromSh, h.bijective_toSh.inv_comp]
  exact Map.isPull_id

end LocallyFree

omit [DecidableEq ι] in
theorem locallyFree_iff_vb :
    M.LocallyFree ι ↔
    ∃ E : VB X, E.rank = Fintype.card ι ∧ ∃ φ : Arrow E.sh M, φ.Bijective := by
  classical
  constructor
  · intro h
    exact ⟨h.vb, h.rank_vb, h.fromSh, h.bijective_fromSh⟩
  · rintro ⟨E, he, φ, hφ⟩
    exact (E.sh_locallyFree.pull (Map.isPull_id_iff.mpr hφ)).reindex
      (Fintype.equivOfCardEq he.symm)

end OAI.NumberTheory.BSD.AG.Sh
