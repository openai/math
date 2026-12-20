module
public import OAI.NumberTheory.BSD.AG.QC.AffineChart

/-!
# Quasi-coherence on affines

Every quasi-coherent sheaf on an affine has a chart, namely its
global sections. More generally, this holds for the push of a QC
sheaf from a QCS space. Thus maps, pull, push and exactness between
QC sheaves on affines can be tested on global sections.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG.Sh

open Filter Topology

variable {X Y : Space} {M : Sh X} {N : Sh Y} {f : Hom Y X}

section affine
variable [Affine X]

/-- Global sections generate the stalks with the right relations,
for the push of a QC sheaf from a QCS space. -/
theorem Map.IsPush.chart [QCS Y] {φ : Map f M N} (hφ : φ.IsPush) (h : N.QC) :
    IsChart (LinearMap.id : M.Γ →ₗ[O X] M.Γ) := by
  apply isChart_iff.mpr
  intro x
  refine (BC.localization_iff (Germ.prime x).primeCompl).mpr ⟨?_, ?_⟩
  · intro v
    obtain ⟨s, hs, rfl⟩ := M.repr v
    obtain ⟨a, ha, k⟩ := Affine.mem_nhds_iff.mp hs.spread
    obtain ⟨n, t, ht⟩ := (h.clear (f.reg a) (φ.act s) (fun y hy => φ.reg_act (k hy))).exists
    obtain ⟨t, rfl⟩ := hφ.Γ.2 t
    refine ⟨a^n, Germ.notMem_prime.mpr (basic_pow ha n), t,
      hφ.inj (hs.smulO (a^n)) (t.property x) ?_⟩
    refine ⟨_, (basicOpen a).isOpen.mem_nhds ha, fun y hy => ?_⟩
    simp only [Set.mem_ofPred_eq]

    erw [act_apply, Pi.smul_apply, map_smulO, map_pow]
    exact ht y hy
  · intro s t e
    obtain ⟨a, ha, k⟩ := Affine.mem_nhds_iff.mp
      ((s.property x).determines (t.property x) e)
    obtain ⟨n, hn⟩ := (h.kill (f.reg a) (φ.Γ s) (φ.Γ t) (fun y hy =>
      congrArg (φ.app y) (k hy))).exists
    refine ⟨a^n, Germ.notMem_prime.mpr (basic_pow ha n), hφ.Γ.1 ?_⟩
    dsimp only
    rw [φ.Γ.map_smulₛₗ, φ.Γ.map_smulₛₗ, map_pow]
    exact hn

namespace QC

theorem chart (h : M.QC) : IsChart (LinearMap.id : M.Γ →ₗ[O X] M.Γ) :=
  Map.isPush_id.chart h

theorem charted (h : M.QC) : M.Charted := h.chart.charted

theorem bc (h : M.QC) (x) : BC (M.evalS x) := h.chart.bc x

theorem localized (h : M.QC) (x) :
    IsLocalizedModule (Germ.prime x).primeCompl (M.eval x) :=
  (isLocalizedModule_iff_isBaseChange _ (Germ x) _).mpr (h.chart x)

theorem maps (h : M.QC) (f : Hom Y X) (N : Sh Y) :
    Function.Bijective (fun φ : Map f M N => φ.Γ) := by
  constructor
  · intro φ ψ e
    exact (h.chart.rep ψ.Γ).unique (LinearMap.congr_fun e) (fun _ => rfl)
  · intro l
    obtain ⟨φ, e, -⟩ := h.chart.rep l
    exact ⟨φ, LinearMap.ext e⟩

theorem map_ext (h : M.QC) {φ ψ : Map f M N}
    (e : ∀ s, φ.Γ s = ψ.Γ s) : φ = ψ :=
  (h.maps f N).1 (LinearMap.ext e)

theorem map_ext_act (h : M.QC) {g : Hom Y X} {φ : Map f M N} {ψ : Map g M N}
    (hf : f = g) (e : ∀ s, φ.Γ s = ψ.Γ s) :
    ∀ s, φ.act s = ψ.act s := by
  subst hf
  rw [h.map_ext e]
  exact fun _ => rfl

def map (h : M.QC) (f : Hom Y X) (N : Sh Y) :
    Map f M N ≃ₗ[O Y] (M.Γ →ₛₗ[f.reg] N.Γ) :=
  LinearEquiv.ofBijective
    ⟨⟨Map.Γ, fun _ _ => rfl⟩, fun _ _ => rfl⟩ (h.maps f N)

@[simp] theorem map_apply (h : M.QC) (φ : Map f M N) : h.map f N φ = φ.Γ :=
  rfl

@[simp] theorem map_symm (h : M.QC) (l : M.Γ →ₛₗ[f.reg] N.Γ) :
    ((h.map f N).symm l).Γ = l :=
  (h.map f N).apply_symm_apply l

end QC

namespace Map
variable {φ : Map f M N}

theorem IsPull.bc [Affine Y] (hφ : φ.IsPull) (h : M.QC) : BC φ.Γ :=
  h.charted.bc hφ

theorem isPull_iff_bc [Affine Y] (hM : M.QC) (hN : N.QC) :
    φ.IsPull ↔ BC φ.Γ :=
  ⟨fun hφ => hφ.bc hM, fun h =>
    (hM.chart.change_iff φ h (k := LinearMap.id) (fun _ => rfl)).mpr hN.chart⟩

theorem bijective_iff_Γ {K : Sh X} {u : Arrow M K} (hM : M.QC) (hK : K.QC) :
    u.Bijective ↔ Function.Bijective u.Γ := by
  rw [← isPull_id_iff, isPull_iff_bc hM hK]
  exact BC.linear_iff _

theorem isPush_iff_Γ [QCS Y] (hM : M.QC) (hN : N.QC) :
    φ.IsPush ↔ Function.Bijective φ.Γ := by
  refine ⟨IsPush.Γ, fun h => ?_⟩
  obtain ⟨u, rfl, -⟩ := (N.isPush f).unique (Hom.id X) φ
  exact (N.isPush f).comp (isPush_id_iff.mpr
    ((bijective_iff_Γ hM ((N.isPush f).chart hN).charted.qc).mpr
      (((N.isPush f).Γ.of_comp_iff' _).mp h)))

end Map

/-! ### Exactness on affines -/

theorem QC.clear_stalk (h : M.QC) (x) (a : M.stalk x) :
    ∃ b : O X, x ∈ basicOpen b ∧ ∃ s : M.Γ, b • a = s.val x :=
  h.chart.clear x a

theorem QC.clear_eq (h : M.QC) (x) (s t : M.Γ) (e : s.val x = t.val x) :
    ∃ b : O X, x ∈ basicOpen b ∧ b • s = b • t := by
  obtain ⟨b, hb, he⟩ := h.chart.eq_zero x (s - t) (sub_eq_zero.mpr e)
  rw [smul_sub, sub_eq_zero] at he
  exact ⟨b, hb, he⟩

namespace Map

variable {L K : Sh X} {u : Arrow M L} {v : Arrow L K}

omit [Affine X] in
theorem map_smulO_id (u : Arrow M L) (x) (b : O X) (a) :
    u.app x (b • a) = b • u.app x a :=
  u.map_smulO _ _ _

theorem clear_range (hM : M.QC) (hL : L.QC) (x) (t : L.Γ)
    (ht : t.val x ∈ Set.range (u.app x)) :
    ∃ b : O X, x ∈ basicOpen b ∧ b • t ∈ Set.range u.Γ := by
  obtain ⟨a, ha⟩ := ht
  obtain ⟨b, hb, s, e⟩ := hM.clear_stalk x a
  obtain ⟨c, hc, he⟩ := hL.clear_eq x (u.Γ s) (b • t) (by
    change u.app x (s.val x) = b • t.val x
    rw [← e, map_smulO_id, ha])
  refine ⟨c*b, by rw [basicOpen_mul]; exact ⟨hc, hb⟩, c • s, ?_⟩
  rw [mul_smul]
  exact (u.G.map_smul c s).trans he

theorem range_Γ (hM : M.QC) (hL : L.QC) (t : L.Γ) :
    t ∈ Set.range u.Γ ↔ ∀ x, t.val x ∈ Set.range (u.app x) := by
  constructor
  · rintro ⟨s, rfl⟩ x
    exact ⟨_, rfl⟩
  · exact fun h => Affine.mem_of_cover (LinearMap.range u.G) t
      (fun x => clear_range hM hL x t (h x))

theorem Surjective.Γ (h : u.Surjective) (hM : M.QC) (hL : L.QC) :
    Function.Surjective u.Γ :=
  fun t => (range_Γ hM hL t).mpr fun x => h x _

omit [Affine X] in
theorem range_of_basic (x) (t : L.stalk x) {b : O X} (hb : x ∈ basicOpen b)
    (ht : b • t ∈ Set.range (u.app x)) : t ∈ Set.range (u.app x) := by
  obtain ⟨s, hs⟩ := ht
  obtain ⟨w, rfl'⟩ := ((Germ.algebraMap_unit _ _).mpr (Germ.notMem_prime.mpr hb)).smul_bijective.2 (show M.stalk x from s)
  exact ⟨w, (cancel_basic hb).mp ((u.map_smulO_id _ _ _).symm.trans
    ((congrArg (u.app x) rfl').trans hs))⟩

theorem surjective_of_Γ (hL : L.QC) (h : Function.Surjective u.Γ) :
    u.Surjective := by
  intro x t
  obtain ⟨b, hb, s, e⟩ := hL.clear_stalk x t
  obtain ⟨s, rfl⟩ := h s
  exact range_of_basic x t hb ⟨_, e.symm⟩

theorem surjective_iff_Γ (hM : M.QC) (hL : L.QC) :
    u.Surjective ↔ Function.Surjective u.Γ :=
  ⟨fun h => h.Γ hM hL, surjective_of_Γ hL⟩

theorem clear_ker (hM : M.QC) (hL : L.QC) (x) (a) (ha : u.app x a = 0) :
    ∃ b : O X, x ∈ basicOpen b ∧ ∃ s : M.Γ, b • a = s.val x ∧ u.Γ s = 0 := by
  obtain ⟨b, hb, s, e⟩ := hM.clear_stalk x a
  obtain ⟨c, hc, he⟩ := hL.chart.eq_zero x (u.Γ s) (by
    change u.app x (s.val x) = 0
    rw [← e, map_smulO_id, ha, smul_zero])
  exact ⟨c*b, by rw [basicOpen_mul]; exact ⟨hc, hb⟩, c • s, by rw [mul_smul, e];rfl,
    (u.G.map_smul c s).trans he⟩

theorem injective_iff_Γ (hM : M.QC) (hL : L.QC) :
    u.Injective ↔ Function.Injective u.Γ := by
  refine ⟨Injective.Γ, fun h x => (injective_iff_map_eq_zero (u.lin x)).mpr ?_⟩
  intro a ha
  obtain ⟨b, hb, s, e, k⟩ := clear_ker hM hL x a ha
  have : s = 0 := h (k.trans u.Γ.map_zero.symm)
  exact (cancel_basic hb).mp (by rw [e, this, smul_zero]; rfl)

theorem Exact.affine_Γ (h : u.Exact v) (hM : M.QC) (hL : L.QC) :
    Function.Exact u.Γ v.Γ := by
  intro t
  rw [range_Γ hM hL]
  exact ⟨fun e x => (h x _).mp (congrArg (fun z => z.val x) e),
    fun e => Sh.Γ.ext fun x => (h x _).mpr (e x)⟩

theorem exact_iff_Γ (hM : M.QC) (hL : L.QC) (hK : K.QC) :
    u.Exact v ↔ Function.Exact u.Γ v.Γ := by
  refine ⟨fun h => h.affine_Γ hM hL, fun h x t => ⟨fun e => ?_, ?_⟩⟩
  · obtain ⟨b, hb, s, es, k⟩ := clear_ker hL hK x t e
    obtain ⟨s, rfl⟩ := (h s).mp k
    exact range_of_basic x t hb ⟨_, es.symm⟩
  · have z : v.comp u = 0 := hM.map_ext h.apply_apply_eq_zero
    rintro ⟨a, rfl⟩
    exact congrArg (fun z => z.app x a) z

theorem ses_iff_Γ (hM : M.QC) (hL : L.QC) (hK : K.QC) :
    SES u v ↔ Function.Injective u.Γ ∧ Function.Exact u.Γ v.Γ ∧ Function.Surjective v.Γ := by
  rw [SES, injective_iff_Γ hM hL, exact_iff_Γ hM hL hK, surjective_iff_Γ hL hK]

private theorem Exact.qc_left_affine (h : u.Exact v) (hu : u.Injective)
    (hL : L.QC) (hK : K.QC) : M.QC := by
  apply Charted.qc
  refine ⟨_, _, _, LinearMap.id, isChart_iff.mpr fun x =>
    (BC.localization_iff (Germ.prime x).primeCompl).mpr ⟨?_, ?_⟩⟩
  · intro a
    obtain ⟨b, hb, s, e, k⟩ := clear_ker hL hK x _ ((h x).apply_apply_eq_zero a)
    obtain ⟨s, rfl⟩ := (h.Γ hu s).mp k
    exact ⟨b, Germ.notMem_prime.mpr hb, s,
      hu x ((u.map_smulO_id _ _ _).trans e)⟩
  · intro s t e
    obtain ⟨b, hb, he⟩ := hL.clear_eq x (u.Γ s) (u.Γ t) (congrArg (u.app x) e)
    refine ⟨b, Germ.notMem_prime.mpr hb, hu.Γ ?_⟩
    change u.G _ = u.G _
    rw [u.G.map_smul, u.G.map_smul]
    exact he

private theorem Exact.qc_right_affine (h : u.Exact v) (hv : v.Surjective)
    (hM : M.QC) (hL : L.QC) : K.QC := by
  apply Charted.qc
  refine ⟨_, _, _, (LinearMap.range v.G).subtype, isChart_iff.mpr fun x =>
    (BC.localization_iff (Germ.prime x).primeCompl).mpr ⟨?_, ?_⟩⟩
  · intro a
    obtain ⟨a, rfl⟩ := hv x a
    obtain ⟨b, hb, s, e⟩ := hL.clear_stalk x a
    exact ⟨b, Germ.notMem_prime.mpr hb, ⟨v.G s, s, rfl⟩,
      (v.map_smulO_id _ _ _).symm.trans (congrArg (v.app x) e)⟩
  · rintro ⟨-, s, rfl⟩ ⟨-, t, rfl⟩ e
    obtain ⟨b, hb, r, er⟩ := clear_range hM hL x (s - t)
      ((h x _).mp (by rw [Sh.Γ.sub_val, Pi.sub_apply, map_sub]; exact sub_eq_zero.mpr e))
    refine ⟨b, Germ.notMem_prime.mpr hb, Subtype.ext ?_⟩
    change b • v.G s = b • v.G t
    rw [← sub_eq_zero, ← smul_sub, ← v.G.map_sub, ← v.G.map_smul, ← er]
    exact (h.affine_Γ hM hL).apply_apply_eq_zero _

end Map
end affine

/-! ### Passing from affine opens to spaces -/

theorem QC.restrict (h : M.QC) (U : Open X) : (M.restrict U).QC :=
  h.pullCanonical _

theorem qc_of_affine [QCS X]
    (h : ∀ (U : Open X) [Affine U.space], (M.restrict U).QC) : M.QC := by
  obtain ⟨_, U, _, hU⟩ := QCS.cover (X := X)
  exact qc_iff.mpr fun x => by
    obtain ⟨i, hx⟩ := hU x
    exact ⟨U i, hx, (h _).charted⟩

section

variable [QCS X] {L K : Sh X} {u : Arrow M L} {v : Arrow L K}

theorem Map.Exact.qc_left (h : u.Exact v) (hu : u.Injective)
    (hL : L.QC) (hK : K.QC) : M.QC :=
  qc_of_affine fun U _ => (h.pull_open U.isOpenImmersion_incl).qc_left_affine
    (hu.pull_open U.isOpenImmersion_incl) (hL.restrict U) (hK.restrict U)

theorem Map.Exact.qc_right (h : u.Exact v) (hv : v.Surjective)
    (hM : M.QC) (hL : L.QC) : K.QC :=
  qc_of_affine fun U _ => (h.pull_open U.isOpenImmersion_incl).qc_right_affine
    (hv.pull _) (hM.restrict U) (hL.restrict U)

theorem Part.qc_quot_iff (S : Part M) (hM : M.QC) :
    S.quot.QC ↔ S.obj.QC :=
  ⟨S.ses.2.1.qc_left S.ses.1 hM, fun h => S.ses.2.1.qc_right S.ses.2.2 h hM⟩

theorem Map.qc_ker (u : Arrow M L) (hM : M.QC) (hL : L.QC) :
    u.ker.obj.QC :=
  u.ker_exact.qc_left u.ker.incl_injective hM hL

theorem Map.qc_image (u : Arrow M L) (hM : M.QC) (hL : L.QC) :
    u.image.obj.QC :=
  (u.image.qc_quot_iff hL).mp (u.image_exact.qc_right u.image.proj_surjective hM hL)

end

namespace Map

variable {φ : Map f M N}

theorem IsPush.qc [QCS X] [QCS Y] (hφ : φ.IsPush) (h : N.QC) : M.QC := by
  apply qc_of_affine
  intro U _
  have := (f.cart_restrict U).qcs
  exact ((hφ.restrict U).chart (h.restrict _)).charted.qc

theorem isPush_iff_affine [QCS X] :
    φ.IsPush ↔ ∀ (U : Open X) [Affine U.space], Function.Bijective (φ.restrict U).Γ := by
  refine ⟨fun h U _ => (h.restrict U).Γ, fun h => isPush_of_basis ?_⟩
  intro x V hV
  obtain ⟨U, hx, hU, ha⟩ := QCS.affine_basis hV
  exact ⟨U, hx, hU, h U⟩

section

variable {L K : Sh X} {u : Arrow M L} {v : Arrow L K}

theorem injective_at_open (U : Open X) (h : (u.onOpen U).Injective)
    (x) (hx : x ∈ U) : Function.Injective (u.app x) :=
  (injective_app_iff (M.toRestrict_bijective U) (L.toRestrict_bijective U)
    (u.pull_comp_toPull U.incl).symm ⟨x.R, x.x, hx⟩).mpr (h _)

theorem surjective_at_open (U : Open X) (h : (u.onOpen U).Surjective)
    (x) (hx : x ∈ U) : Function.Surjective (u.app x) :=
  (surjective_app_iff (M.toRestrict_bijective U) (L.toRestrict_bijective U)
    (u.pull_comp_toPull U.incl).symm ⟨x.R, x.x, hx⟩).mpr (h _)

theorem exact_at_open (U : Open X) (h : (u.onOpen U).Exact (v.onOpen U))
    (x) (hx : x ∈ U) : Function.Exact (u.app x) (v.app x) :=
  (exact_app_iff (M.toRestrict_bijective U) (L.toRestrict_bijective U) (K.toRestrict_bijective U)
    (u.pull_comp_toPull U.incl).symm (v.pull_comp_toPull U.incl).symm ⟨x.R, x.x, hx⟩).mpr (h _)

variable [QCS X]

theorem injective_iff_affine (hM : M.QC) (hL : L.QC) :
    u.Injective ↔ ∀ (U : Open X) [Affine U.space],
      Function.Injective (u.onOpen U).Γ := by
  refine ⟨fun h U _ => (h.pull_open U.isOpenImmersion_incl).Γ, ?_⟩
  intro h x
  obtain ⟨_, U, ha, hU⟩ := QCS.cover (X := X)
  obtain ⟨i, hx⟩ := hU x
  exact injective_at_open (U i) ((injective_iff_Γ
    (hM.restrict _) (hL.restrict _)).mpr (h _)) x hx

theorem surjective_iff_affine (hM : M.QC) (hL : L.QC) :
    u.Surjective ↔ ∀ (U : Open X) [Affine U.space],
      Function.Surjective (u.onOpen U).Γ := by
  refine ⟨fun h U _ => (h.pull _).Γ (hM.restrict _) (hL.restrict _), ?_⟩
  intro h x
  obtain ⟨_, U, ha, hU⟩ := QCS.cover (X := X)
  obtain ⟨i, hx⟩ := hU x
  exact surjective_at_open (U i) ((surjective_iff_Γ
    (hM.restrict _) (hL.restrict _)).mpr (h _)) x hx

theorem exact_iff_affine (hM : M.QC) (hL : L.QC) (hK : K.QC) :
    u.Exact v ↔ ∀ (U : Open X) [Affine U.space],
      Function.Exact (u.onOpen U).Γ (v.onOpen U).Γ := by
  refine ⟨fun h U _ => (h.pull_open U.isOpenImmersion_incl).affine_Γ (hM.restrict _) (hL.restrict _), ?_⟩
  intro h x
  obtain ⟨_, U, ha, hU⟩ := QCS.cover (X := X)
  obtain ⟨i, hx⟩ := hU x
  exact exact_at_open (U i) ((exact_iff_Γ
    (hM.restrict _) (hL.restrict _) (hK.restrict _)).mpr (h _)) x hx

end

/-! ### Affine push preserves and reflects exactness -/

section

variable {L K : Sh X} {L' K' : Sh Y}
variable {u : Arrow M L} {v : Arrow L K} {u' : Arrow N L'} {v' : Arrow L' K'}
variable {ψ : Map f L L'} {χ : Map f K K'}

theorem square_Γ (e : ψ.comp u = u'.comp φ) (s) :
    ψ.Γ (u.Γ s) = u'.Γ (φ.Γ s) :=
  congrArg (fun k : Map f M L' => k.Γ s) e

theorem IsPush.exact_Γ_iff (hφ : φ.IsPush) (hψ : ψ.IsPush) (hχ : χ.IsPush)
    (e : ψ.comp u = u'.comp φ) (d : χ.comp v = v'.comp ψ) :
    Function.Exact u.Γ v.Γ ↔ Function.Exact u'.Γ v'.Γ := by
  have r (t) : t ∈ Set.range u.Γ ↔ ψ.Γ t ∈ Set.range u'.Γ := by
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨_, (square_Γ e s).symm⟩
    · rintro ⟨s, hs⟩
      obtain ⟨s, rfl⟩ := hφ.Γ.2 s
      exact ⟨s, hψ.Γ.1 ((square_Γ e s).trans hs)⟩
  unfold Function.Exact
  refine Iff.trans ?_ hψ.Γ.2.forall.symm
  apply forall_congr'
  intro t
  rw [r, ← square_Γ d, ← χ.Γ.map_zero]
  exact iff_congr hχ.Γ.1.eq_iff.symm Iff.rfl

theorem exact_zero_left (u : Arrow M L) :
    (0 : Arrow M M).Exact u ↔ u.Injective := by
  constructor
  · intro h x
    apply (injective_iff_map_eq_zero (u.lin x)).mpr
    intro a e
    obtain ⟨_, rfl⟩ := (h x a).mp e
    rfl
  · intro h x a
    constructor
    · intro e
      exact ⟨0, h x ((u.map_zero x).trans e.symm)⟩
    · rintro ⟨_, rfl⟩
      exact u.map_zero _

theorem exact_zero_right (u : Arrow M L) :
    u.Exact (0 : Arrow L L) ↔ u.Surjective :=
  ⟨fun h x b => (h x b).mp rfl, fun h x b => iff_of_true rfl (h x b)⟩

variable [QCS X]

theorem IsPush.exact_iff (hφ : φ.IsPush) (hψ : ψ.IsPush) (hχ : χ.IsPush)
    (e : ψ.comp u = u'.comp φ) (d : χ.comp v = v'.comp ψ)
    (hf : f.IsAff) (hN : N.QC) (hL : L'.QC) (hK : K'.QC) :
    u.Exact v ↔ u'.Exact v' := by
  have := hf.qcs
  rw [exact_iff_affine (hφ.qc hN) (hψ.qc hL) (hχ.qc hK)]
  have r (U : Open X) [Affine U.space] :
      Function.Exact (u.onOpen U).Γ (v.onOpen U).Γ ↔
      (u'.onOpen (f.pre U)).Exact (v'.onOpen (f.pre U)) := by
    have := hf.affine_pre U
    rw [exact_iff_Γ (hN.restrict _) (hL.restrict _) (hK.restrict _)]

    exact (hφ.restrict U).exact_Γ_iff (hψ.restrict U) (hχ.restrict U)
      (restrict_square e U) (restrict_square d U)
  constructor
  · intro h y
    obtain ⟨_, U, ha, hU⟩ := QCS.cover (X := X)
    obtain ⟨i, hy⟩ := hU (f.point y)
    exact exact_at_open _ ((r (U i)).mp (h _)) y hy
  · intro h U _
    exact (r U).mpr (h.pull_open (f.pre U).isOpenImmersion_incl)

theorem IsPush.injective_iff (hφ : φ.IsPush) (hψ : ψ.IsPush)
    (e : ψ.comp u = u'.comp φ) (hf : f.IsAff) (hN : N.QC) (hL : L'.QC) :
    u.Injective ↔ u'.Injective := by
  rw [← exact_zero_left, ← exact_zero_left]
  exact hφ.exact_iff hφ hψ (by rw [zero_comp, comp_zero]) e hf hN hN hL

theorem IsPush.surjective_iff (hφ : φ.IsPush) (hψ : ψ.IsPush)
    (e : ψ.comp u = u'.comp φ) (hf : f.IsAff) (hN : N.QC) (hL : L'.QC) :
    u.Surjective ↔ u'.Surjective := by
  rw [← exact_zero_right, ← exact_zero_right]
  exact hφ.exact_iff hψ hψ e (by rw [zero_comp, comp_zero]) hf hN hL hL

theorem IsPush.bijective_iff (hφ : φ.IsPush) (hψ : ψ.IsPush)
    (e : ψ.comp u = u'.comp φ) (hf : f.IsAff) (hN : N.QC) (hL : L'.QC) :
    u.Bijective ↔ u'.Bijective :=
  and_congr (hφ.injective_iff hψ e hf hN hL) (hφ.surjective_iff hψ e hf hN hL)

theorem IsPush.ses_iff (hφ : φ.IsPush) (hψ : ψ.IsPush) (hχ : χ.IsPush)
    (e : ψ.comp u = u'.comp φ) (d : χ.comp v = v'.comp ψ)
    (hf : f.IsAff) (hN : N.QC) (hL : L'.QC) (hK : K'.QC) :
    SES u v ↔ SES u' v' :=
  and_congr (hφ.injective_iff hψ e hf hN hL)
    (and_congr (hφ.exact_iff hψ hχ e d hf hN hL hK) (hψ.surjective_iff hχ d hf hL hK))

theorem ses_push_iff (hf : f.IsAff) (hN : N.QC) (hL : L'.QC) (hK : K'.QC) :
    SES (u'.push f) (v'.push f) ↔ SES u' v' :=
  (N.isPush f).ses_iff (L'.isPush f) (K'.isPush f)
    (u'.ofPush_comp_push f) (v'.ofPush_comp_push f) hf hN hL hK

end
end Map

theorem QC.push [QCS X] [QCS Y] (h : N.QC) (f : Hom Y X) : (N.push f).QC :=
  (N.isPush f).qc h

end OAI.NumberTheory.BSD.AG.Sh
