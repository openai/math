module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Rep
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Neutral

/-!
# Zariski model of a neutral TB

`Neutral.rep` tells that chosen `A.sheaf` and coordinates represent A.

Construction: choose raw frame near each point x, giving coordinate
maps over x from free stalks. Define regularity by testing raw coordinates.

-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme
open Function Matrix Topology Filter

namespace TB
variable {X : Scheme.{0}} {i : Type} [Fintype i] [DecidableEq i] {A : X.TB i}

lemma Neutral.frameAt (h : A.Neutral) (x : X) : ∃ F, A.IsFrameAt x F := by
  obtain ⟨U,hx,G,hG⟩ := h.local_frame x
  obtain ⟨F,hF,rfl⟩ := R0.lift_isEquiv_open U.ι hG.equiv
  refine ⟨F,hF,fun a ↦ ?_⟩
  have h : A.RegOn U (F.col a) := regOn_iff_reg.mpr (hom_from_one_col.mp hG.hom a)
  exact h x hx

lemma _root_.OAI.NumberTheory.Transcendence.IsBC.piRing (ι : Type*) [Finite ι] {R S : Type*}
    [CommRing R] [CommRing S] (σ : R →+* S) :
    IsBC σ (fun s : ι → R ↦ σ ∘ s) :=
  IsBC.pi (f := fun _ ↦ σ) fun _ ↦ IsBC.ringHom σ

variable {M : X.Mod}

lemma Coord.IsBC.basis_hence {c : Coord i M} (h : c.IsBC) (p : X.GeomPt)
    (s : i → M p.center) {F : Matrix i i p.O}
    (hf : F.IsEquiv) (hs : ∀ a, c.stalk p (s a) = F.col a) :
    ∃ b : Module.Basis i (X.𝒪 p.center) (M p.center), ∀ a, b a = s a := by
  let m : (i → X.𝒪 p.center) →ₗ[X.𝒪 p.center] M p.center :=
    ∑ a, (LinearMap.proj a).smulRight (s a)
  have hm v : m v = ∑ a, v a • s a := by simp [m]
  have sq v : F *ᵥ (p.ofOs ∘ v) = c.stalk p (m v) := by
    rw [mulVec_eq_sum_col,hm,map_sum]
    simp only [LinearMap.map_smulₛₗ, hs, Function.comp_apply]
  have hb : Bijective m := ((OAI.NumberTheory.Transcendence.IsBC.piRing i p.ofOs).ff_bijective_iff (h p)
    p.faithfullyFlat_ofOs m (mulVecLin F) sq).mp hf
  refine ⟨(Pi.basisFun _ _).map (.ofBijective m hb),fun a ↦ ?_⟩
  simp [hm,Pi.single_apply]

/-- A basis-free vector-bundle test. -/
lemma vb_of_germ (h : A.Neutral) {c : Coord i M} (bc : c.IsBC)
    (lift : ∀ x v, A.RegAt x v → ∃ s, M.RegAt x s ∧
      ∀ᶠ p in geomNear x, p.r0 ∘ c.raw s = p.r0 ∘ v) :
    M.VB := by
  intro x
  obtain ⟨F,hF⟩ := h.frameAt x
  choose s hs eq using fun a ↦ lift x _ (hF.reg a)
  obtain ⟨U,hx,hr,he⟩ := ((smallOpens_mem x).and
    ((nhds_small (eventually_all.mpr fun a ↦ (hs a).eventually)).and
      (geomNear_iff_small.mp (eventually_all.mpr eq)))).exists
  have free : M.FreeOn U i := by
    rw [ModSh.freeOn_iff_basis]
    refine ⟨s,fun a _ hy ↦ hr _ hy a, fun y hy ↦ ?_⟩
    obtain ⟨p,rfl⟩ := OverPoint.center_surjective y
    exact bc.basis_hence p _ (hF.equiv.map p.r0)
      (fun a ↦ (c.eval_raw p (s a)).symm.trans (he p hy a))
  exact (show M.FreeAt x i from ⟨_,U.isOpen.mem_nhds hx,free⟩).vbAt

private lemma rep_of_stalks (h : A.Neutral) {c : Coord i M} (bc : c.IsBC)
    (lift : ∀ x v, A.RegAt x v → ∃ s, ∀ᶠ p in geomNear x, p.r0 ∘ c.raw s = p.r0 ∘ v)
    (through : ∀ (p : X.GeomPt) (a : M p.center), ∃ v, A.RegAt p.center v ∧
      p.r0 ∘ v = c.stalk p a) : ∃ (N : X.Mod) (d : Coord i N), A.Rep d := by
  let g : ModSh.GermData X.𝒪 M := {
    RegAt x s := A.RegAt x (c.raw s)
    congr := fun h e ↦ h.congr ((bc.near_iff ..).mpr e)
    eventually := fun h ↦ h.eventually
    exists_regAt := by
      intro x a
      obtain ⟨p,rfl⟩ := OverPoint.center_surjective x
      obtain ⟨v,hv,e⟩ := through p a
      obtain ⟨s,hs⟩ := lift _ _ hv
      refine ⟨s,hv.congr (hs.mono fun _ ↦ Eq.symm),bc.injective p ?_⟩
      obtain ⟨_,hp,h⟩ := eventually_geomNear.mp hs
      rw [← c.eval_raw, h p hp, e]
    local_eq := by
      intro x s t hs ht e
      obtain ⟨p,rfl⟩ := OverPoint.center_surjective x
      exact (bc.near_iff ..).mp (hs.agree ht ((bc.eq_iff s t p).mpr e))
    zero := by intro; rw [map_zero]; exact regAt_zero ..
    add := by intros; rw [map_add]; exact RegAt.add ‹_› ‹_›
    neg := by intros; rw [map_neg]; exact RegAt.neg ‹_›
    smul := by
      intro x a s ha hs
      rw [LinearMap.map_smulₛₗ]
      exact hs.smul (X.regAt_𝒪.mp ha)
  }
  let d : Coord i g.modSh := ⟨c.stalk⟩
  refine ⟨_,d,.mk' (vb_of_germ h (c := d) bc ?_) bc
    (fun _ _ hs ↦ g.regAt_modSh.mp hs)⟩
  intro x v hv
  obtain ⟨s,hs⟩ := lift x v hv
  exact ⟨s,g.regAt_modSh.mpr (hv.congr (hs.mono fun _ ↦ Eq.symm)),hs⟩

lemma Neutral.rep (h : A.Neutral) : A.Rep A.coords := by
  apply A.sheafData.is_rep
  choose F hF using h.frameAt
  let N := ModSh.pi (fun _ : i ↦ X.𝒪.self)
  let bc (p : X.GeomPt) : OAI.NumberTheory.Transcendence.IsBC p.ofOs
      (fun v ↦ (F p.center).map p.r0 *ᵥ (p.ofOs ∘ v)) :=
    ((OAI.NumberTheory.Transcendence.IsBC.iff_bijective_id (mulVecLin _)).mpr
      ((hF p.center).equiv.map p.r0)).comp (OAI.NumberTheory.Transcendence.IsBC.piRing i _)
  let d : Coord i N := ⟨fun p ↦ (bc p).linearMap⟩
  apply rep_of_stalks h (c := d) bc
  · intro x v hv
    classical
    have k (y : X) : ∃ a : i → X.Raw, A.RegAt y v → ∀ᶠ p in geomNear y,
        p.r0 ∘ v = (F y).map p.r0 *ᵥ (p.ofOs ∘ (fun b ↦ (a b : X.Raw) p.center)) := by
      by_cases hy : A.RegAt y v
      · obtain ⟨a,_,e⟩ := (hF y).exists_coeff hy
        exact ⟨a,fun _ ↦ e⟩
      · exact ⟨0,fun e ↦ (hy e).elim⟩
    choose a ha using k
    refine ⟨fun y b ↦ a y b y, ?_⟩
    filter_upwards [tendsto_comap.eventually hv.eventually] with p hp
    obtain ⟨_,hp,e⟩ := eventually_geomNear.mp (ha _ hp)
    rw [e p hp, d.eval_raw]
    rfl
  · intro p a
    choose s hs e using fun b ↦ X.exists_regAt (a b)
    refine ⟨_,(hF p.center).regAt_mulVec.mpr ((regAt_one_raw s).mpr hs),?_⟩
    have eq : p.r0 ∘ (X.rawR0 ∘ s) = p.ofOs ∘ a :=
      funext fun b ↦ (eval_rawR0 p _).trans (congrArg p.ofOs (e b))
    rw [rmap_mulVec,eq]
    rfl

lemma Neutral.vb (h : A.Neutral) : A.sheaf.VB := h.rep.vb

lemma Neutral.rank (h : A.Neutral) : A.sheaf.VBOfRank (Fintype.card i) := h.rep.rank

lemma Neutral.bc (h : A.Neutral) : A.coords.IsBC := h.rep.bc

lemma Neutral.coord_injective (h : A.Neutral) : Injective A.coord := h.bc.raw_injective

lemma Neutral.reg_coord (h : A.Neutral) (s) :
    A.Reg (A.coord s) ↔ A.sheaf.sheets.Global s := h.rep.reg_iff

end TB
end AlgebraicGeometry.Scheme
