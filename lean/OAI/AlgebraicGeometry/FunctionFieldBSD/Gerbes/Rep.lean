module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Sheaf
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Regular
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Faithful
public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeRank

/-!
# Coordinates of vector bundles

Basic properties of `A.Rep c`. The stalkwise coordinates are
base changes; regular sections match in both directions.

-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme
open Function Matrix Topology Filter

lemma _root_.Matrix.mulVec_eq_sum_col {R i j : Type*} [CommRing R] [Fintype i]
    (F : Matrix j i R) (x) :
    F *ᵥ x = ∑ a, x a • F.col a := by
  rw [mulVec_eq_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ funext fun _ ↦ mul_comm _ _

lemma _root_.Matrix.isEquiv_of_basis {R i j : Type*} [CommRing R] [Fintype i] [Fintype j]
    {F : Matrix j i R} (b : Module.Basis i R (j → R)) (h : ∀ a, b a = F.col a) :
    F.IsEquiv := by
  have e : F.mulVec = b.equivFun.symm := by
    funext x
    rw [Module.Basis.equivFun_symm_apply, mulVec_eq_sum_col]
    simp_rw [h]
  exact show Bijective F.mulVec from e.symm ▸ b.equivFun.symm.bijective

lemma _root_.OAI.NumberTheory.Transcendence.ModSh.exists_frame_raw {X : Type} [TopologicalSpace X]
    {R : RingSh (TopSite X)} {M : ModSh R} {i : Type*}
    (h : ∀ x, M.FreeAt x i) (x : X) :
    ∃ s : i → M.Raw, (∀ a, M.RegAt x (s a)) ∧
      ∀ y, ∃ b : Module.Basis i (R y) (M y), ∀ a, b a = s a y := by
  obtain ⟨U,hx,hU⟩ := h x
  obtain ⟨t,ht,hb⟩ := ModSh.freeOn_iff_basis.mp hU
  have e (y : X) : ∃ b : Module.Basis i (R y) (M y), y ∈ U → ∀ a, b a = t a y := by
    by_cases hy : y ∈ U
    · exact (hb y hy).imp fun _ h _ ↦ h
    · exact ⟨(h y).exists_basis.some, fun e ↦ (hy e).elim⟩
  choose b hb using e
  exact ⟨fun a y ↦ b y a, fun a ↦ (ht a (mem_of_mem_nhds hx)).congr
    (eventually_of_mem hx fun _ hy ↦ (hb _ hy a).symm), fun y ↦ ⟨b y,fun _ ↦ rfl⟩⟩

namespace TB

variable {X : Scheme.{0}} {M : X.Mod} {i j : Type}

namespace Coord

variable {c : Coord i M}

lemma IsBC.injective (h : c.IsBC) (p : X.GeomPt) : Injective (c.stalk p) :=
  (h p).injective_faithfullyFlat p.faithfullyFlat_ofOs

lemma IsBC.eq_iff (h : c.IsBC) (s t : M.Raw) (p : X.GeomPt) :
    p.r0 ∘ c.raw s = p.r0 ∘ c.raw t ↔ s p.center = t p.center := by
  rw [eval_raw,eval_raw]
  exact (h.injective p).eq_iff

lemma IsBC.raw_injective (h : c.IsBC) : Injective c.raw := by
  intro s t e
  funext x
  obtain ⟨p,rfl⟩ := OverPoint.center_surjective x
  exact (h.eq_iff s t p).mp (by rw [e])

lemma IsBC.near_iff (h : c.IsBC) {x : X} (s t : M.Raw) :
    (∀ᶠ p in geomNear x, p.r0 ∘ c.raw s = p.r0 ∘ c.raw t) ↔
      ∀ᶠ y in 𝓝 x, s y = t y := by
  simp_rw [h.eq_iff]
  rw [geomNear, eventually_comap]
  constructor
  · intro e
    filter_upwards [e] with y ey
    obtain ⟨p,rfl⟩ := OverPoint.center_surjective y
    exact ey _ rfl
  · intro e
    filter_upwards [e] with y ey p ep
    subst y; exact ey

/-- Coordinates of columns. -/
def cols (c : Coord i M) (s : j → M.Raw) : Matrix i j X.R0 :=
  of fun a b ↦ c.raw (s b) a

lemma col_cols (c : Coord i M) (s : j → M.Raw) (a) :
    (c.cols s).col a = c.raw (s a) := rfl

lemma mulVec_cols [Fintype j] (c : Coord i M) (s : j → M.Raw) (a : j → X.Raw) :
    c.cols s *ᵥ (X.rawR0 ∘ a) = c.raw (∑ b, a b • s b) := by
  rw [mulVec_eq_sum_col, map_sum]
  simp only [col_cols, LinearMap.map_smulₛₗ, Function.comp_apply]

lemma IsBC.cols_equiv [Fintype i] [Fintype j] (h : c.IsBC) {s : j → M.Raw}
    (hs : ∀ x, ∃ b : Module.Basis j (X.𝒪 x) (M x), ∀ a, b a = s a x) :
    (c.cols s).IsEquiv := by
  apply R0.isEquiv_iff.mpr
  intro p
  obtain ⟨b,e⟩ := hs p.center
  apply Matrix.isEquiv_of_basis ((h p).basis b)
  intro a
  rw [OAI.NumberTheory.Transcendence.IsBC.basis_apply, e, ← eval_raw]
  rfl

lemma IsBC.rank [Fintype i] (h : c.IsBC) (hv : M.VB) :
    M.VBOfRank (Fintype.card i) := by
  have : ∀ x, Nontrivial (X.𝒪 x) := fun x ↦ inferInstanceAs (Nontrivial (X.Os x))
  rw [ModSh.vbOfRank_iff_vb_finrank]
  refine ⟨hv, fun x ↦ ?_⟩
  obtain ⟨p,rfl⟩ := OverPoint.center_surjective x
  have : Module.Free (X.Os p.center) (M.stalk p.center) := (hv p.center).free
  exact (h p).finrank_eq.symm.trans (Module.finrank_fintype_fun_eq_card ..)

lemma IsBC.exists_regular_basis [Fintype i] (h : c.IsBC) (hv : M.VB) (x : X) :
    ∃ s : i → M.Raw, (∀ a, M.RegAt x (s a)) ∧ (c.cols s).IsEquiv := by
  obtain ⟨s,hs,e⟩ := ModSh.exists_frame_raw
    (fun y ↦ (h.rank hv y).reindex (Fintype.equivFin i).symm) x
  exact ⟨s,hs,h.cols_equiv e⟩

end Coord

variable [Fintype i] [DecidableEq i] {A : X.TB i} {c : Coord i M} {x : X}

namespace Rep

lemma rank (h : A.Rep c) : M.VBOfRank (Fintype.card i) := h.bc.rank h.vb

lemma regAt (h : A.Rep c) {s} (hs : M.RegAt x s) : A.RegAt x (c.raw s) :=
  regAt_iff_small.mpr (by
    filter_upwards [nhds_small hs.eventually] with U hu
    exact h.reg (fun _ hx ↦ hu _ hx))

lemma mk' (hv : M.VB) (bc : c.IsBC)
    (reg : ∀ x s, M.RegAt x s → A.RegAt x (c.raw s)) :
    A.Rep c :=
  ⟨hv,bc,fun hs ↦ regOn_iff_reg.mp (fun _ hx ↦ reg _ _ (hs hx))⟩

lemma frame (h : A.Rep c) (x : X) :
    ∃ s : i → M.Raw, (∀ a, M.RegAt x (s a)) ∧ A.IsFrameAt x (c.cols s) := by
  obtain ⟨s,hs,e⟩ := h.bc.exists_regular_basis h.vb x
  exact ⟨s,hs,e,fun a ↦ h.regAt (hs a)⟩

lemma neutral (h : A.Rep c) : A.Neutral :=
  neutral_of_isFrameAt fun x ↦ let ⟨_,_,e⟩ := h.frame x; ⟨_,e⟩

lemma lift_regAt (h : A.Rep c) {v} (hv : A.RegAt x v) :
    ∃ s, M.RegAt x s ∧ ∀ᶠ p in geomNear x, p.r0 ∘ c.raw s = p.r0 ∘ v := by
  obtain ⟨t,ht,F⟩ := h.frame x
  obtain ⟨a,ha,e⟩ := F.exists_coeff hv
  refine ⟨∑ b, a b • t b, M.regAt_sum (fun b _ ↦ ?_), ?_⟩
  · exact Sheets.RegAt.smul (X.regAt_𝒪.mpr (ha b)) (ht b)
  filter_upwards [e] with p e
  rw [e, ← Coord.mulVec_cols, rmap_mulVec,
    show p.r0 ∘ (X.rawR0 ∘ a) = p.ofOs ∘ (fun b ↦ a b p.center) from
      funext fun _ ↦ eval_rawR0 ..]

lemma regAt_iff (h : A.Rep c) {s} : A.RegAt x (c.raw s) ↔ M.RegAt x s := by
  refine ⟨fun hs ↦ ?_, h.regAt⟩
  obtain ⟨t,ht,e⟩ := h.lift_regAt hs
  exact ht.congr ((h.bc.near_iff t s).mp e)

lemma regOn_iff (h : A.Rep c) {s W} : A.RegOn W (c.raw s) ↔ M.RegOn W s :=
  ⟨fun hs _ hx ↦ h.regAt_iff.mp (hs _ hx), fun hs _ hx ↦ h.regAt (hs hx)⟩

lemma reg_iff (h : A.Rep c) {s} : A.Reg (c.raw s) ↔ M.sheets.Global s := by
  rw [← regOn_univ, h.regOn_iff, Sheets.global_iff_regAt]
  exact ⟨fun h _ ↦ h trivial, fun h _ _ ↦ h _⟩

lemma lift_raw (h : A.Rep c) (v : i → X.R0) :
    ∃ s, (∀ p : X.GeomPt, A.RegAt p.center v → p.r0 ∘ c.raw s = p.r0 ∘ v) ∧
      ∀ x, A.RegAt x v → M.RegAt x s := by
  have k (x : X) : ∃ t, A.RegAt x v →
      ∀ᶠ p in geomNear x, p.r0 ∘ c.raw t = p.r0 ∘ v := by
    by_cases hx : A.RegAt x v
    · obtain ⟨t,_,e⟩ := h.lift_regAt hx
      exact ⟨t,fun _ ↦ e⟩
    · exact ⟨0,fun e ↦ (hx e).elim⟩
  choose t ht using k
  let s : M.Raw := fun x ↦ t x x
  have e (p : X.GeomPt) (hp : A.RegAt p.center v) :
      p.r0 ∘ c.raw s = p.r0 ∘ v := by
    obtain ⟨_,hx,eq⟩ := eventually_geomNear.mp (ht _ hp)
    exact ((h.bc.eq_iff s (t p.center) p).mpr rfl).trans (eq p hx)
  refine ⟨s,e,fun x hx ↦ h.regAt_iff.mp (hx.congr ?_)⟩
  filter_upwards [tendsto_comap.eventually hx.eventually] with p hp
  exact (e p hp).symm

lemma lift_regOn (h : A.Rep c) {v W} (hv : A.RegOn W v) :
    ∃ s, M.RegOn W s ∧ ∀ p : X.GeomPt, p.center ∈ W → p.r0 ∘ c.raw s = p.r0 ∘ v := by
  obtain ⟨s,e,hs⟩ := h.lift_raw v
  exact ⟨s, fun _ hx ↦ hs _ (hv _ hx),fun _ hp ↦ e _ (hv _ hp)⟩

lemma lift_section (h : A.Rep c) {v} (hv : A.Reg v) :
    ∃ s : M.Sections, c.raw (fun x ↦ s x ()) = v := by
  obtain ⟨s,e,-⟩ := h.lift_raw v
  have es : c.raw s = v := R0.vec_ext fun p ↦ e p (hv.regAt _)
  exact ⟨M.sheets.mkGlobal s (h.reg_iff.mp (by rwa [es])),es⟩

lemma reg_section (h : A.Rep c) (s : M.Sections) : A.Reg (c.raw (fun x ↦ s x ())) :=
  h.reg_iff.mpr s.isGlobal

end Rep
end TB
end AlgebraicGeometry.Scheme
