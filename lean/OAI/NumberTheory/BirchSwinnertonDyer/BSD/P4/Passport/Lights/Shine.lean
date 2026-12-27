module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Lights.Beam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProperTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Sync
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Arena
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Caps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Normalize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DiskSeries.DiskLift
import Mathlib.Analysis.Analytic.IteratedFDeriv
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Fold
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Coupled


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport
open BSD.Common TruncPath CategoryTheory Interp Set Filter Topology

namespace Lights
open scoped Analytic
open Real (exp)
open Propagation

variable {D : Desk} {T : Tower} {U S : DivTable T} {n : ℕ+}
  {K : Set D.Pose} {γ : ArchSector} {f : T.O ⟶ D.XΩ}

/-!
## Fixed low scene for nearby sectors
-/

section House

/-- Scene chosen large enough to contain lifts of all low centers of interest. -/
structure House (S : DivTable T) (K : Set D.Pose) where
  scene : Scene T
  source : scene.Mark S
  stadium : Stadium source
  cov : IsCoveringMap scene.π
  target : C(T.O.pt scene.τ, D.Pt)
  proper : IsProperMap target
  compact : IsCompact K
  cover : target ⁻¹' (Univ.proj '' K) ⊆ scene.π '' interior scene.core

structure Wired (H : House S K) (f : T.O ⟶ D.XΩ) {γ : ArchSector}
    (L : Link T H.scene.τ (em γ)) : Prop where
  sync : L.Sync S
  spot (x) : D.project f γ (L.openMap x) = H.target x

private lemma house {τ : Emb} {g : C(T.O.pt τ, D.Pt)} (hg : IsProperMap g)
    (hK : IsCompact K) (δ : ArchSector)
    (h : ∀ᶠ γ in 𝓝 δ, ∃ L : Link T τ (em γ), L.Sync S ∧
      ∀ x, D.project f γ (L.openMap x) = g x) :
    ∃ H : House S K, ∀ᶠ γ in 𝓝 δ, ∃ L, Wired H f (γ:=γ) L := by
  classical
  let t : ∀ ρ : Emb, Set (T.O.pt ρ) :=
    Function.update (fun _ => ∅) τ (g ⁻¹' (Univ.proj '' K))
  have ht (ρ) : IsCompact (t ρ) := by
    rcases eq_or_ne ρ τ with rfl|e
    · rw [show t ρ = _ from Function.update_self ..]
      exact hg.isCompact_preimage (hK.image Univ.continuous_proj)
    · rw [show t ρ = ∅ from Function.update_of_ne e ..]
      exact isCompact_empty
  obtain ⟨V,e,hv⟩ := venue S (fun _ : Empty => S) t ht τ
  subst τ
  rw [show t V.scene.τ = _ from Function.update_self ..] at hv
  refine ⟨⟨V.scene,V.source,V.stadium,V.cov,g,hg,hK,hv⟩, ?_⟩
  filter_upwards [h] with γ h
  obtain ⟨L,hs,hf⟩ := h
  exact ⟨L,hs,hf⟩

lemma houses (S : DivTable T) (hf : AlgebraicGeometry.IsFinite f.scheme.left)
    (hK : IsCompact K) (δ : ArchSector) :
    ∃ H : House S K, ∀ᶠ γ in 𝓝 δ, ∃ L, Wired H f (γ:=γ) L := by
  have proper : IsProperMap (D.project f δ) :=
    (D.sect δ).symm.isProperMap.comp (f.isProperMap_app _)
  apply house proper hK
  obtain ⟨s,hs,near⟩ := nearby_links S (fun _ : Empty => S)
  have := hs.to_subtype
  filter_upwards [eventually_all.mpr (fun x : s => near_em δ x),
    D.project_slide (near_em δ) (fpO T) f] with γ e h
  obtain ⟨L,hs,-,j,hj⟩ := near (em δ, em γ) (fun x hx => e ⟨x,hx⟩)
  exact ⟨L,hs,fun x => by rw [hj]; exact h j x⟩

end House

/-!
## Trapping paths by pencil ratio

On knowing that the ratio S/R along a path stays nearly constant, that path
can be lifted to the compact core if its initial point is in the prescribed
compact. Uniformly; we need this only when the ratio stays bounded.
-/

section Trap

lemma blanket {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    {I : Type*} {l : Filter I} {P : X → I → Prop}
    (h : ∀ x ∈ s, ∃ t ∈ 𝓝 x, ∀ᶠ i in l, ∀ y ∈ t, P y i) :
    ∀ᶠ i in l, ∀ x ∈ s, P x i := by
  refine hs.induction_on (p := fun t => ∀ᶠ i in l, ∀ x ∈ t, P x i) (by simp) ?_ ?_ ?_
  · intro _ _ sub k; filter_upwards [k] with _ k x hx; exact k x (sub hx)
  · intro _ _ k j; filter_upwards [k,j]; exact fun _ a b x hx => hx.elim (a x) (b x)
  · intro x hx
    obtain ⟨t,e,k⟩ := h x hx
    exact ⟨t, mem_nhdsWithin_of_mem_nhds e, k⟩

private lemma capture {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T3Space X]
    {p : Y → X} (hp : IsLocalHomeomorph p)
    {band W : Set X} {core : Set Y} (hb : IsCompact band) (hw : IsCompact W)
    (hc : W ⊆ p '' interior core)
    {r : X → ℂ} (hr : ∀ x ∈ band, ContinuousAt r x)
    (hf : ∀ c, {x ∈ band | r x = c}.Finite) :
    ∀ᶠ δ in 𝓝 (0:ℝ), ∀ x ∈ band ∩ W,
      ∀ {α : Type} [TopologicalSpace α] [PreconnectedSpace α]
        (w : α → X), Continuous w → x ∈ range w →
        (∀ a, w a ∈ band ∧ dist (r (w a)) (r x) ≤ δ) →
        ∃ v : α → Y, Continuous v ∧ ∀ a, v a ∈ core ∧ p (v a) = w a := by
  apply blanket (hb.inter hw)
  rintro x ⟨hx,hx'⟩
  obtain ⟨y,hy,rfl⟩ := hc hx'
  obtain ⟨e,hey,rfl⟩ := hp y
  let bad := {z ∈ band | r z = r (e y)} \ {e y}
  have closed : IsClosed bad := ((hf _).subset sdiff_subset).isClosed
  have nh := inter_mem (e.open_target.mem_nhds (e.map_source hey))
    (inter_mem ((e.continuousAt_symm (e.map_source hey)).preimage_mem_nhds
      (show core ∈ 𝓝 (e.symm (e y)) by rw [e.left_inv hey]; exact mem_interior_iff_mem_nhds.mp hy))
      (closed.isOpen_compl.mem_nhds (x:=e y) (fun h => h.2 rfl)))
  obtain ⟨Q,hQ,cQ,h⟩ := exists_mem_nhds_isClosed_subset nh
  have cf : IsClosed (r '' (band ∩ frontier Q)) :=
    ((hb.inter_right isClosed_frontier).image_of_continuousOn
      (fun z hz => (hr z hz.1).continuousWithinAt)).isClosed
  have out : r (e y) ∈ (r '' (band ∩ frontier Q))ᶜ := by
    rintro ⟨z,⟨hz,hfz⟩,rz⟩
    exact (h (cQ.frontier_subset hfz)).2.2 ⟨⟨hz,rz⟩,fun eq =>
      hfz.2 ((mem_singleton_iff.mp eq) ▸ mem_interior_iff_mem_nhds.mpr hQ)⟩
  obtain ⟨b,pos,avoid⟩ := Metric.isOpen_iff.mp cf.isOpen_compl _ out
  refine ⟨_,inter_mem hQ ((hr _ hx).preimage_mem_nhds
    (Metric.ball_mem_nhds _ (half_pos pos))),?_⟩
  filter_upwards [ge_mem_nhds (half_pos pos)] with δ hδ
  rintro x ⟨hq,rx⟩ α _ _ w cw ⟨a,rfl⟩ fw
  have int (i) (hi : w i ∈ Q) : w i ∈ interior Q := by
    by_contra he
    apply avoid (a:=r (w i)) _ ⟨_,⟨(fw i).1,subset_closure hi,he⟩,rfl⟩
    rw [Metric.mem_ball]
    apply (dist_triangle _ (r (w a)) _).trans_lt
    linarith only [Metric.mem_ball.mp rx, (fw i).2,hδ]
  have cl : IsClopen (w ⁻¹' Q) :=
    ⟨cQ.preimage cw, isOpen_iff_mem_nhds.mpr fun i hi => cw.continuousAt.preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp (int i hi))⟩
  have ins (i) : w i ∈ Q :=
    show i ∈ w ⁻¹' Q from (cl.eq_univ ⟨a,hq⟩).symm ▸ mem_univ i
  exact ⟨_,e.continuousOn_symm.comp_continuous cw (fun i => (h (ins i)).1),
    fun i => ⟨(h (ins i)).2.1,e.right_inv (h (ins i)).1⟩⟩

attribute [local instance] Tower.compactC Tower.hausC
open BasisRatio

variable {τ : Emb}

private lemma other (S : DivTable T) {x : T.C.pt τ} (h : ¬ On T.refLow x) :
    On S.low x := S.on_low fun a hx => h (hx ▸ S.ref_here _ a)

lemma reflect {σ : Emb} {L : Link T τ σ} (h : L.Sync S)
    {x : T.C.pt τ} (hx : On T.refLow (L.compactMap x)) : On T.refLow x := by
  by_contra he
  have ho := other S he
  exact he ((ratio_ne _ ho).mp (by rw [← h.revRatio ho]; exact (ratio_ne _ (h.on ho)).mpr hx))

private lemma band (S : DivTable T) (B : ℝ) :
    IsCompact {x : T.C.pt τ | On T.refLow x ∧ ‖ratio T.refLow S.low x‖ ≤ B} := by
  apply IsClosed.isCompact
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  by_cases h : On T.refLow x
  · have hr : B < ‖ratio T.refLow S.low x‖ := not_le.mp fun hr => hx ⟨h,hr⟩
    filter_upwards [(ratio_continuous _ h).norm.eventually (lt_mem_nhds hr)] with y hy
    exact fun e => hy.not_ge e.2
  have ho := other S h
  have z : B * ‖ratio S.low T.refLow x‖ < 1 := by
    rw [not_not.mp (mt (ratio_ne _ ho).mp h)]
    simp
  filter_upwards [(on_open _ _).mem_nhds ho,
    (continuousAt_const.mul (ratio_continuous _ ho).norm).eventually (gt_mem_nhds z)]
    with y hoy hy
  rintro ⟨e,r⟩
  refine hy.not_ge ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right r (norm_nonneg _))
  rw [← norm_mul,ratio_cross e hoy,norm_one]

private lemma fibers (S : DivTable T) (c : ℂ) :
    {x : T.C.pt τ | On T.refLow x ∧ ratio T.refLow S.low x = c}.Finite := by
  refine ((finite_range (S.here τ)).union (finite_ratio S τ (c⁻¹))).subset ?_
  rintro x ⟨hx,rfl⟩
  by_cases mem : x ∈ range (S.here τ)
  · exact .inl mem
  have ho := S.on_low (x:=x) (fun a e => mem ⟨a,e.symm⟩)
  exact .inr ⟨ho,(inv_eq_of_mul_eq_one_right (ratio_cross hx ho)).symm⟩

/-- Capture a small path given an anchor point over our region of interest.
Uniform in the sector (with wiring). -/
def Trap (H : House S K) (f : T.O ⟶ D.XΩ) (B δ : ℝ) : Prop :=
  ∀ {γ : ArchSector} {L}, Wired H f (γ:=γ) L →
  ∀ {α : Type} [TopologicalSpace α] [PreconnectedSpace α]
    (w : α → T.C.pt (em γ)), Continuous w →
    ∀ (a : α) (o : T.O.pt (em γ)), T.j.app _ o = w a →
    D.project f γ o ∈ Univ.proj '' K →
    (∀ i, On T.refLow (w i)) →
    let r := ratio T.refLow S.low ∘ w
    (∀ i, ‖r i‖ ≤ B ∧ dist (r i) (r a) ≤ δ) →
    ∃ v : α → H.scene.D, Continuous v ∧
      ∀ i, v i ∈ H.scene.core ∧
        On T.refLow (H.scene.foot (v i)) ∧
        L.compactMap (H.scene.foot (v i)) = w i

attribute [local instance] Tower.j_open

lemma trap (H : House S K) (f : T.O ⟶ D.XΩ) (B : ℝ) :
    ∃ δ, 0 < δ ∧ Trap H f B δ := by
  have foot : IsLocalHomeomorph H.scene.foot :=
    (T.j.isOpenEmbedding_app _).isLocalHomeomorph.comp H.cov.isLocalHomeomorph
  let W := T.j.app H.scene.τ '' (H.target ⁻¹' (Univ.proj '' K))
  have c : IsCompact W := (H.proper.isCompact_preimage
    (H.compact.image Univ.continuous_proj)).image (T.j.continuous_app _)
  have cov : W ⊆ H.scene.foot '' interior H.scene.core := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,rfl⟩ := H.cover hx
    exact ⟨y,hy,rfl⟩
  have cap := capture foot (band S B) c cov
    (fun _ hx => ratio_continuous S.low hx.1)
    (fun z => (fibers S z).subset (fun _ h => ⟨h.1.1,h.2⟩))
  have pos : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,p,cap⟩ := (pos.and (eventually_nhdsWithin_of_eventually_nhds cap)).exists
  refine ⟨δ,p,?_⟩
  intro γ L wire α _ _ w hw a o e k hr r b
  obtain ⟨g,eg⟩ := L.isoCompact
  let v := g.inv.onPts ℂ ∘ w
  have cv : Continuous v := (g.inv.continuous_app _).comp hw
  let eqv := Sch.isoPt g (.id ℂ)
  have eq (i) : L.compactMap (v i) = w i := by
    rw [eg]; exact eqv.apply_symm_apply _
  have vr (i) : On T.refLow (v i) := reflect wire.sync (by rw [eq]; exact hr i)
  have rr (i) : ratio T.refLow S.low (v i) = r i := by
    rw [← wire.sync.showRatio (vr i), eq]; rfl
  have vw : v a ∈ W := by
    obtain ⟨g',hg'⟩ := L.isoOpen
    have sur : Function.Surjective L.openMap := by
      rw [hg']; exact (Sch.isoPt g' (.id ℂ)).surjective
    obtain ⟨y,rfl⟩ := sur o
    have inj : Function.Injective L.compactMap := by rw [eg]; exact eqv.injective
    rw [wire.spot] at k
    exact ⟨y,k,inj (by rw [← L.comm,e,eq])⟩
  have b' (i) : ‖ratio T.refLow S.low (v i)‖ ≤ B := by rw [rr]; exact (b i).1
  obtain ⟨z,cz,hz⟩ := cap _ ⟨⟨vr a,b' a⟩,vw⟩ v cv ⟨a,rfl⟩ (fun i =>
    ⟨⟨vr i,b' i⟩,by rw [rr,rr]; exact (b i).2⟩)
  exact ⟨z,cz,fun i => ⟨(hz i).1,by rw [(hz i).2]; exact ⟨vr i,eq i⟩⟩⟩

end Trap

/-!
## Traveling a moving disk

Walk a small subdisk provided by Windows. Lift to core using Trap,
and high points trace a single ride there. Smallness in Display on
that ride therefore controls the disk and hence radical jets.

-/

section Chart

open BasisRatio DivTable DiskSeries
open scoped PowerSeries
variable {σ : Emb}

section disk
variable {r s A : ℝ}

private lemma half (d : DiskSeries ℂ r) (hs : 0 < s) (hsr : s < r) (ha : 0 ≤ A)
    (h : ∀ z : ℂ, ∀ hz : ‖z‖ ≤ s, ‖eval z (hz.trans_lt hsr) d‖ ≤ A) :
    Bound d.val (s/2) (A*2) := by
  have t : Interp.taylor 0 d.run = d.val := by
    ext i
    rw [coeff_taylor,iteratedDeriv_eq_iteratedFDeriv,
      (d.run_series (hs.trans hsr)).iteratedFDeriv_eq_sum_of_completeSpace]
    simp [fml,Fintype.card_perm,Nat.factorial_ne_zero]
  rw [← t]
  exact half_bound hs ha (norm_coeff_taylor hs
    (fun z hz => d.analytic_run z ((mem_closedBall_zero_iff.mp hz).trans_lt hsr))
    (by
      intro z hz
      have h' := mem_closedBall_zero_iff.mp hz
      rw [d.run_eq_eval z (h'.trans_lt hsr)]
      exact h z h'))

private lemma close (d : DiskSeries ℂ r) (h : Bound d.val s A) (hs : 0 ≤ s)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (z : ℂ) (hz : ‖z‖ < r) (hz' : ‖(0:ℂ)‖ < r) (hzs : ‖z‖ ≤ u * s) :
    dist (eval z hz d) (eval 0 hz' d) ≤ u * (A + A) := by
  let e := d - algebraMap ℂ _ (eval 0 hz' d)
  have v : e.val = d.val - PowerSeries.C (eval 0 hz' d) := by
    simp [e,PowerSeries.algebraMap_eq]
  have he : Bound e.val s (A+A) := by
    rw [v]; exact h.sub ((bound_C _ _).of_le (h.norm_eval_le hz' (by simpa)))
  simpa [dist_eq_norm,e] using
    (he.shrink (by simp [v]) hs hu hu').norm_eval_le hz hzs

end disk

private lemma face (c : Interp.Chart T n σ) (S : DivTable T)
    (z : ℂ) (hz : ‖z‖ < c.radius) :
    let y := c.eval z hz
    let x := (T.p n).app σ y
    On T.refLow x ∧
    ratio T.refLow S.low x = eval z hz (c.series S.U) ∧
    ∀ d (s : (Bun T n σ ^ d).Section),
      gr (ref T n σ) s (f:=RingHom.id ℂ) y = eval z hz (c.disk.read s) := by
  intro y x
  let b := eval z hz
  let u := (Bun T n σ).mapTotal b.toRingHom (show _ = .id ℂ from b.comp_algebraMap) c.disk
  have h : u.coord (ref T n σ) = 1 := by
    rw [show u.coord _ = _ from (Bun T n σ).mapTotal_coord ..,
      show c.disk.coord (ref T n σ) = 1 from c.coord_R, map_one]
  have ho : On (ref T n σ) u.point := by
    rw [on_field]
    intro h0
    have hz : u.coord (ref T n σ) = 0 := by
      change u.frame.coord _ = _
      rw [h0,map_zero]
    exact zero_ne_one (hz.symm.trans h)
  have he := framed_eq (ref T n σ) u ho rfl h
  refine ⟨ho, ?_, fun d s => ?_⟩
  · change ratio (ref T n σ) (arm S n σ) u.point = _
    rw [ratio_ok _ ho, he]
    exact (Bun T n σ).mapTotal_coord ..
  · change gr _ _ u.point = _
    rw [gr_ok _ ho, he]
    exact LineBundle.Total.map_read ..

open Sch in
private lemma circuit (C : Scene T) (L : Link T C.τ σ)
    {α : Type} [TopologicalSpace α] [PreconnectedSpace α]
    {v : α → C.D} (cv : Continuous v)
    {z : α → (T.X n).pt σ} (cz : Continuous z)
    (e : ∀ i, L.compactMap (C.foot (v i)) = (T.p n).app σ (z i)) (a : α) :
    ∃ G : Ride C L n, ∀ i, G.g (v i) = z i := by
  let A := L.access C
  let w (i) : (fiberProd (T.p n) T.j).pt σ :=
    ⟨⟨z i,A.π (v i)⟩, (e i).symm.trans (L.comm _).symm⟩
  let f := fiberFst (T.p n) T.j
  have : AlgebraicGeometry.IsOpenImmersion f.scheme.left :=
    MorphismProperty.of_isPullback (fiberSquare ..).scheme.flip T.j_open
  have cw : Continuous w :=
    (f.isOpenEmbedding_app _).isEmbedding.continuous_iff.mpr cz
  obtain ⟨g,⟨ga,h⟩,_⟩ := (T.cov σ n).existsUnique_continuousMap_lifts
    ⟨A.π,A.cont⟩ (v a) (w a) rfl
  have eq : g ∘ v = w := (T.cov σ n).eq_of_comp_eq (g.continuous.comp cv) cw
    (funext fun i => congrFun h (v i)) a ga
  exact ⟨⟨f.app _ ∘ g, (f.continuous_app _).comp g.continuous,
    fun x => (g x).prop.trans (congrArg _ (congrFun h x))⟩,
    fun i => congrArg (f.app _) (congrFun eq i)⟩

variable {H : House S K} {L : Link T H.scene.τ (em γ)} {β : ℝ}

/-- One disk with radius r. -/
private def Walks (wire : Wired H f L)
    (a : U.Index n) (c : Interp.Chart T n (em γ)) (r F : ℝ) : Prop :=
  ∃ G : Ride H.scene L n, ∃ y ∈ H.scene.core, G.g y = (T.X n).geometric (em γ) a.pt ∧
    ∀ {d : ℕ} (z : S.Mon n d → ℂ) {E : ℝ}, Display (G.form wire.sync z) E →
      ∀ t : ℂ, ∀ ht : ‖t‖ < c.radius, ‖t‖ ≤ r →
        ‖eval t ht (c.disk.read (S.sections (em γ) z))‖ ≤ exp (E + F*d)

/-- The relevant low point really is inside the house. -/
def Home (_ : House S K) (f : T.O ⟶ D.XΩ) (γ : ArchSector) (a : U.Index n) : Prop :=
  D.spot γ (f.onPts Ω (U.pt a.base)) ∈ Univ.proj '' K

private lemma walk {δ : ℝ} (trap : Trap H f (exp β) δ)
    (wire : Wired H f L)
    (a : U.Index n) (home : Home H f γ a)
    (c : Interp.Chart T n (em γ)) (good : GoodChart c a S β)
    {u : ℝ} (hu : 0 < u) (hu' : u < 1) (small : u * (exp β + exp β) ≤ δ) :
    Walks wire a c (u * exp (-β)) (exp β) := by
  let r := u * exp (-β)
  have hr : r < exp (-β) := mul_lt_of_lt_one_left (Real.exp_pos _) hu'
  let disk := Metric.closedBall (0:ℂ) r
  have : PreconnectedSpace disk := isPreconnected_iff_preconnectedSpace.mp
    (convex_closedBall ..).isPreconnected
  let b : disk := ⟨0,Metric.mem_closedBall_self (by unfold r; positivity)⟩
  have bd (t : disk) : ‖(t:ℂ)‖ ≤ r := mem_closedBall_zero_iff.mp t.prop
  have sub (t : disk) : ‖(t:ℂ)‖ < c.radius := ((bd t).trans_lt hr).trans_le good.radius
  let z (t : disk) := c.eval t (sub t)
  have cz : Continuous z := by
    refine Sch.continuous_family c.pt _ _ (fun s => ?_)
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have h := (s.analytic_run t (sub t)).continuousAt.comp
      (continuous_subtype_val.continuousAt (x:=t))
    exact h.congr (Eventually.of_forall fun t => s.run_eq_eval t (sub t))
  let w := (T.p n).app _ ∘ z
  have cw := ((T.p n).continuous_app _).comp cz
  let o := T.O.geometric (em γ) (U.pt a.base)
  have mark : T.j.app _ o = w b := by
    have e : z b = _ := good.center
    change T.j.app _ (T.O.map (em γ) rfl (f:=.id Ω) _) = (T.p n).app _ (z b)
    rw [e,T.j.naturality,(T.p n).naturality]
    exact congrArg _ a.over.symm
  have hit : D.project f γ o ∈ Univ.proj '' K := by
    unfold o; rw [D.project_geometric]; exact home
  let s := ratio T.refLow S.low ∘ w
  have fs (i : disk) : s i = _ := (face c S i (sub i)).2.1
  have ok (i : disk) : ‖s i‖ ≤ exp β ∧ dist (s i) (s b) ≤ δ := by
    rw [fs,fs]
    exact ⟨good.cross.norm_eval_le _ ((bd i).trans hr.le),
      (close _ good.cross (Real.exp_pos _).le hu.le hu'.le _ _ (sub b) (bd i)).trans small⟩
  obtain ⟨v,cv,vw⟩ := trap wire w cw b o mark hit (fun i => (face c S i (sub i)).1) ok
  obtain ⟨G,hG⟩ := circuit _ L cv cz (fun i => (vw i).2.2) b
  refine ⟨G,v b,(vw b).1,(hG b).trans good.center,?_⟩
  intro d Z E hZ t ht ht'
  let i : disk := ⟨t,mem_closedBall_zero_iff.mpr ht'⟩
  have pr := hZ _ (vw i).1 (vw i).2.1
  rw [← (face c S i ht).2.2]
  rw [← show G.g (v i) = c.eval i ht from hG i]
  apply pr.trans
  rw [Real.exp_add,mul_comm (exp β),Real.exp_nat_mul,
    ← wire.sync.showRatio (vw i).2.1, (vw i).2.2]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine pow_le_pow_left₀ (spanFS_pos _).le ?_ d
  change Real.sqrt (1 + ‖s i‖^2) ≤ _
  rw [Real.sqrt_le_iff]
  refine ⟨(Real.exp_pos _).le,?_⟩
  nlinarith [(ok i).1,norm_nonneg (s i),Real.add_one_le_exp (exp β)]

/-- Core readout: through twice ordinary depth. -/
def Reads (H : House S K) (f : T.O ⟶ D.XΩ) (M : ℕ) (β F : ℝ) : Prop :=
  ∀ {γ : ArchSector} {L} (wire : Wired H f (γ:=γ) L)
    {n} {U : DivTable T}, U.Windows S n (em γ) M β →
    ∀ a : U.Index n, Home H f γ a →
    ∃ G : Ride H.scene L n, ∃ y ∈ H.scene.core, G.g y = (T.X n).geometric (em γ) a.pt ∧
      ∀ {d : ℕ}, 1 ≤ d → ∀ (z : S.Mon n d → ℂ) {E : ℝ}, Display (G.form wire.sync z) E →
        ∀ {l : ℕ}, (l:ℝ) ≤ 2 * a.mult * d →
          ‖a.coeffs S (em γ) l z‖ ≤ exp (E + F*d)

lemma reads (H : House S K) (f : T.O ⟶ D.XΩ) (M : ℕ) (β : ℝ) :
    ∃ F ≥ 0, Reads H f M β F := by
  obtain ⟨δ,hd,trap⟩ := trap H f (exp β)
  obtain ⟨u,hu,hu',small⟩ : ∃ u > 0, u < 1 ∧ u * (exp β + exp β) ≤ δ := by
    obtain ⟨u,p,q⟩ := exists_between (show 0 < min 1 (δ / (exp β + exp β)) by positivity)
    exact ⟨u,p,(lt_min_iff.mp q).1,(le_div_iff₀ (by positivity)).mp (lt_min_iff.mp q).2.le⟩
  let r := u * exp (-β)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨b,hb,hb',tiny⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((eventually_gt_atTop β).and
      (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (ge_mem_nhds (half_pos hr))))).exists
  let F := fee M b
  have hF : 0 ≤ F := hb.trans (fee_ge M hb)
  refine ⟨exp β + F*2*M + 1, by positivity, ?_⟩
  intro γ L wire n U hw a home
  obtain ⟨c,hc⟩ := hw.chart a
  obtain ⟨G,y,hy,gy,view⟩ := walk trap wire a home c hc hu hu' small
  obtain ⟨θ,hθ,bθ,vθ⟩ := hw.normalize hb' hc
  have radius : r < c.radius :=
    (mul_lt_of_lt_one_left (Real.exp_pos _) hu').trans_le hc.radius
  refine ⟨G,y,hy,gy,?_⟩
  intro d hd z E dz l hl
  have jet := (((half _ hr radius (Real.exp_pos _).le
    (fun t ht => view z dz _ _ ht)).mono tiny).subst hθ bθ)
  rw [← vθ,← Index.read_eq] at jet
  refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun i => ?_
  have ile : (i.val:ℝ) ≤ 2*M*d := (Nat.cast_le.mpr i.isLt.le).trans (hl.trans (by
    gcongr
    exact hw.cap _))
  calc
    _ ≤ exp (E + exp β * d + F*i.val) * 2 := norm_coeff_exp jet i.val
    _ ≤ _ := by
      apply le_trans (mul_le_mul_of_nonneg_left
        (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le)
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left ile hF, show (1:ℝ) ≤ d by exact_mod_cast hd]

end Chart

/-!
## Bounded words become bounded paths
-/

section Echo

abbrev Stage (D : Desk) : Prop :=
  IsQuotientCoveringMap (Univ.proj (a:=D.src)) (Loop D.src)

variable (len : Gauge (Loop D.src))

private lemma hops (h : Stage D)
    {P Q : Set D.Pose} (hp : IsCompact P) (hq : IsCompact Q) :
    ∀ᶠ b : ℝ in atTop, ∀ z ∈ P ×ˢ Q, z.1.proj = z.2.proj →
      ∃ g, len.len g ≤ b ∧ g • z.2 = z.1 := by
  apply blanket (hp.prod hq)
  intro z _
  have : T2Space D.Pt := D.X.t2Space_pt _
  by_cases e : z.1.proj = z.2.proj
  · obtain ⟨g,hg⟩ := h.apply_eq_iff_mem_orbit.mp e
    change g • z.2 = z.1 at hg
    obtain ⟨s,o,hz,inj⟩ :=
      (h.isCoveringMap _ _).isLocalHomeomorph.isLocallyInjective z.1
    refine ⟨_,inter_mem
      (continuous_fst.continuousAt.preimage_mem_nhds (o.mem_nhds hz))
      ((continuous_snd.const_smul g).continuousAt.preimage_mem_nhds
        (o.mem_nhds (show g • z.2 ∈ s by rwa [hg]))),?_⟩
    filter_upwards [eventually_ge_atTop (len.len g : ℝ)] with b hb y hy ey
    exact ⟨g,hb,inj hy.2 hy.1 ey.symm⟩
  · refine ⟨_,(isOpen_ne_fun (Univ.continuous_proj.comp continuous_fst)
      (Univ.continuous_proj.comp continuous_snd)).mem_nhds e,?_⟩
    filter_upwards with b y hy ey
    exact (hy ey).elim

private def Address (H : House S K) (b : ℝ) : Prop :=
  ∀ x y : H.scene.D, x ∈ H.scene.core → y ∈ H.scene.core →
  ∀ a c : D.Pose, a ∈ K → c ∈ K →
    H.target (H.scene.π x) = a.proj →
    H.target (H.scene.π y) = c.proj →
  ∀ l : H.scene.Word,
    ∃ g, len.len g ≤ b * ((l.length:ℝ)+2) ∧
    ∃ m : H.scene.D → D.Pose, Continuous m ∧ m x = a ∧ m (H.scene.act l y) = g • c ∧
      ∀ z, (m z).proj = H.target (H.scene.π z)

private lemma addresses (h : Stage D) (H : House S K) :
    ∃ b ≥ 0, Address len H b := by
  have cov := h.isCoveringMap _ _
  let z : H.scene.D := Classical.ofNonempty
  obtain ⟨p,hp⟩ := h.surjective (H.target (H.scene.π z))
  obtain ⟨m,⟨_,e⟩,_⟩ := cov.existsUnique_continuousMap_lifts
    (H.target.comp ⟨_,H.scene.cont⟩) z p hp
  have e' (x) : (m x).proj = H.target (H.scene.π x) := congrFun e x
  have move (k : H.scene.moves) :
      ∀ᶠ b : ℝ in atTop, ∃ g, len.len g ≤ b ∧ ∀ x, m (k.val x) = g • m x := by
    have eq (x) : (m (k.val x)).proj = (m x).proj := by
      rw [e', e', H.scene.π_move k.val k.prop]
    obtain ⟨g,hg⟩ := h.apply_eq_iff_mem_orbit.mp (eq z)
    have eg := cov.eq_of_comp_eq (m.continuous.comp (H.scene.continuous_move _ k.prop))
      (m.continuous.const_smul g) (funext eq) z hg.symm
    filter_upwards [eventually_ge_atTop (len.len g : ℝ)] with b hb
    exact ⟨g,hb,congrFun eg⟩
  obtain ⟨b,hb,u,w⟩ := ((eventually_ge_atTop _).and
    ((eventually_all.mpr move).and (hops len h H.compact (H.scene.compact.image m.continuous)))).exists
  have mul g k : (len.len (g*k):ℝ) ≤ len.len g + len.len k := by exact_mod_cast len.mul _ _
  refine ⟨b,hb,fun x y hx hy a c ha hc ea ec l => ?_⟩
  obtain ⟨i,hi,ei⟩ := w (a,m x) ⟨ha,_,hx,rfl⟩ ((e' x).trans ea).symm
  obtain ⟨j,hj,ej⟩ := w (c,m y) ⟨hc,_,hy,rfl⟩ ((e' y).trans ec).symm
  obtain ⟨g,hg,eg⟩ : ∃ g, len.len g ≤ b*l.length ∧ m (H.scene.act l y) = g • m y := by
    induction l with
    | nil => exact ⟨1,by simp [len.one],by simp⟩
    | cons k l ih =>
      obtain ⟨g,hg,eg⟩ := ih
      obtain ⟨i,hi,e⟩ := u k
      exact ⟨i*g,(mul ..).trans (by simp; linarith only [hg,hi]), by
        rw [H.scene.act_cons,e,eg,mul_smul]⟩
  change j • m y = c at ej
  refine ⟨i*g*j⁻¹,(mul ..).trans (by rw [len.inv]; linarith only [mul i g, hi,hj,hg]),
    fun z => i • m z, m.continuous.const_smul i,ei,
    by dsimp only; rw [eg,← ej,mul_smul,inv_smul_smul,mul_smul], e'⟩

attribute [local instance] Tower.j_open

variable {H : House S K} {L : Link T H.scene.τ (em γ)}

private lemma base (G : Ride H.scene L n)
    {x} {a : U.Index n} (hit : G.g x = (T.X n).geometric (em γ) a.pt) :
    (L.access H.scene).π x = T.O.geometric (em γ) (U.pt a.base) := by
  apply (T.j.isOpenEmbedding_app (em γ)).injective
  rw [← G.lifts.2 x,hit]
  unfold Sch.geometric
  rw [(T.p n).naturality,T.j.naturality]
  exact congrArg _ a.over

def Echo (H : House S K) (b : ℝ) : Prop :=
  ∀ {f : T.O ⟶ D.XΩ} {γ : ArchSector} {L}, Wired H f (γ:=γ) L →
  ∀ {n : ℕ+} (G : Ride H.scene L n)
    {x y}, x ∈ H.scene.core → y ∈ H.scene.core →
  ∀ {U V : DivTable T} {a : U.Index n → D.Pose} {c : V.Index n → D.Pose},
    Based f γ K a → Based f γ K c →
  ∀ (l : H.scene.Word) {i : U.Index n} {j : V.Index n},
    G.g x = (T.X n).geometric (em γ) i.pt →
    G.g (H.scene.act l y) = (T.X n).geometric (em γ) j.pt →
    ∀ {R}, b * ((l.length:ℝ)+2) ≤ R → Near len f γ R i j (a i) (c j)

lemma echoes (h : Stage D) (H : House S K) :
    ∃ b ≥ 0, Echo len H b := by
  obtain ⟨b,hb,address⟩ := addresses len h H
  refine ⟨b,hb,?_⟩
  intro f γ L wire n G x y hx hy U V a c ha hc l i j hi hj R r
  let A := L.access H.scene
  have p z : D.project f γ (A.π z) = H.target (H.scene.π z) := wire.spot _
  have bi := base G hi
  have bj := base G hj
  have ei : H.target (H.scene.π x) = (a i).proj := by
    rw [← p,bi,D.project_geometric,(ha i).2]
  have ej : H.target (H.scene.π y) = (c j).proj := by
    rw [← p,← A.act l y,bj,D.project_geometric,(hc j).2]
  obtain ⟨g,hg,m,cm,mi,mj,mp⟩ := address _ _ hx hy _ _ (ha i).1 (hc j).1 ei ej l
  let w := PathConnectedSpace.somePath x (H.scene.act l y)
  exact ⟨g,hg.trans r,
    (w.map cm).cast mi.symm mj.symm,
    (w.map G.lifts.1).cast hi.symm hj.symm,
    (w.map A.cont).cast bi.symm bj.symm,
    fun t => ⟨(p (w t)).trans (mp _).symm, G.lifts.2 (w t)⟩⟩

end Echo

/-!
## Core peaks give moving-destination propagation
-/

section Shine

open Propagation.Package DivTable
variable {len : Gauge (Loop D.src)}
  {H : House S K} {L : Link T H.scene.τ (em γ)}
  {w : ℚ} {J M : ℕ} {η β k : ℝ}

private def fog (wire : Wired H f L) (J A η : ℝ) : Cloud S n w :=
  fun keep k z =>
    ∀ G : Ride H.scene L n,
      (∀ l : H.scene.Word, l.length ≤ A*J^2 →
        ∀ b, (G.move l).Hits H.source b → b ∉ keep) →
      Display (G.form wire.sync z) ((A - J*η) * S.degAt n w k)

variable {A F b : ℝ} {s bad : Set (S.Index n)} {u : Set (U.Index n)}
  {x : S.Index n → D.Pose} {y : U.Index n → D.Pose}

private lemma flip {R} (p : Lights.Probe len f γ R x s bad y u) :
    Lights.Probe len f γ R x sᶜ bad y uᶜ :=
  fun i j h e => not_congr (p i j h e)

private lemma shadow (wire : Wired H f L)
    (reads : Reads H f M β F)
    (echo : Echo len H b) (hb : 0 ≤ b)
    (hk : b*(A+2) ≤ k)
    (pay : A + F + 500*rate M (fee M (β+1)) ≤ k)
    (branch : S.Branch) (hw : 0 < w) (hj : 1 ≤ J)
    (hx : Based f γ K x)
    (pair : U.Paired) (win : U.Windows S n (em γ) M β)
    (hy : Based f γ K y)
    (probe : Lights.Probe len f γ (k*J^2) x s bad y u) :
    Obscures (w:=w) (fog wire J A η) (em γ) ((J * η - k)*w) (sᶜ \ bad) u := by
  intro ε hε
  have flex := (win.almost.2 (β+1) (by linarith)).flex branch pair
  filter_upwards [flex.scale hw (by norm_num) le_rfl (half_pos hε),
    S.eventually_degAt n hw.le, (S.degAt_top n hw).eventually (eventually_ge_atTop 1)]
    with m hm he hd
  obtain ⟨P,hp,corr⟩ := hm
  refine ⟨P,hp,fun z hz _ haze a ha => ?_⟩
  obtain ⟨G,x₀,hx₀,hit,read⟩ := reads wire win a ⟨_,hy a⟩
  have showG := haze G (by
    intro l hl c hit'
    rintro ⟨hc,hgood⟩
    refine hc ((probe a c ?_ hgood).mp ha)
    refine echo wire G hx₀
      (H.source.core c.base (Metric.mem_ball_self H.source.pos)) hy hx l hit hit' ?_
    calc
      _ ≤ b * ((A+2)*J^2) := by
        apply mul_le_mul_of_nonneg_left _ hb
        linarith only [hl,one_le_pow₀ (show (1:ℝ) ≤ J by exact_mod_cast hj) (n:=2)]
      _ ≤ _ := by rw [← mul_assoc]; gcongr)
  obtain ⟨e,tiny,jet⟩ := corr z hz a
  refine ⟨e,tiny.trans ((mul_le_mul_of_nonneg_left (read hd z showG ?_) (Real.exp_pos _).le).trans ?_),jet⟩
  · apply le_trans (reach_le hw (by norm_num) a)
    rw [he,depth]; exact le_of_eq (by ring)
  · rw [← Real.exp_add,he,Real.exp_le_exp]
    have nw : 0 ≤ (m.factorial:ℝ) * w := by positivity
    linarith only [mul_le_mul_of_nonneg_left pay nw,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) m.factorial) hε.le]

private lemma stars (len : Gauge (Loop D.src)) (f : T.O ⟶ D.XΩ) (stage : Stage D)
    (branch : S.Branch) (M : ℕ) (β : ℝ) (H : House S K) :
    ∀ᶠ k in atTop, ∀ γ L, Wired H f (γ:=γ) L → Beam len f γ S M β K k := by
  obtain ⟨A,bed⟩ := (Fold.core_bed H.stadium).exists
  obtain ⟨F,-,reads⟩ := reads H f M β
  obtain ⟨b,hb,echo⟩ := echoes len stage H
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (b*(A+2)),
    eventually_ge_atTop (A + F + 500*rate M (fee M (β+1)))] with k h1 hk pay
  intro γ L wire n w J η U V x y z s bad u v
    hw hj hη pu pv wu wv hx hy hz probe probe' hbad d c size ε slack
  rcases le_total (1/3) η with big|small
  · exact coupled_trivial (by linarith only [big,slack])
  have thick : Thick (S:=S) (n:=n) (w:=w) (fog wire J A η) η := by
    intro keep
    filter_upwards [(S.degAt_top n hw).eventually (bed _ L wire.sync n hη small
      (show (1:ℝ) ≤ J by exact_mod_cast hj))] with m hm
    obtain ⟨p,h⟩ := hm
    exact ⟨_,h keep⟩
  refine thick.coupled
    (shadow wire reads echo hb hk pay branch hw hj hx pu wu hy probe)
    (shadow wire reads echo hb hk pay branch hw hj hx pv wv hz probe')
    (shadow wire reads echo hb hk pay branch hw hj hx pu wu hy (flip probe))
    (shadow wire reads echo hb hk pay branch hw hj hx pv wv hz (flip probe'))
    ((div_le_iff₀ (by exact_mod_cast T.deg_pos n)).mpr hbad) ?_ slack
  have le : J*η*w/k ≤ J*η*w := div_le_self (by positivity) h1
  linarith only [size,le,mul_nonneg (zero_le_one.trans h1) (show 0 ≤ (w:ℝ) by positivity)]

public theorem lights_aux
    (stage : IsQuotientCoveringMap (Univ.proj (a:=D.src)) (Loop D.src))
    (len : Gauge (Loop D.src)) (f : T.O ⟶ D.XΩ)
    (hf : AlgebraicGeometry.IsFinite f.scheme.left)
    (branch : S.Branch) (M : ℕ) (β : ℝ) {K : Set D.Pose} (hK : IsCompact K) :
    ∃ k : ℝ, 1 ≤ k ∧ ∀ k' : ℝ, k ≤ k' → ∀ γ, Beam len f γ S M β K k' := by
  have ev : ∀ᶠ k in atTop, ∀ γ ∈ Set.univ, Beam len f γ S M β K k := by
    apply blanket isCompact_univ
    intro γ _
    obtain ⟨H,hH⟩ := houses S hf hK γ
    refine ⟨_,hH,?_⟩
    filter_upwards [stars len f stage branch M β H] with k hk
    rintro τ ⟨L,h⟩
    exact hk τ L h
  obtain ⟨k,hk⟩ := eventually_atTop.mp ev
  exact ⟨max 1 k,le_max_left ..,fun _ h γ => hk _ ((le_max_right ..).trans h) γ trivial⟩

end Shine

end Lights
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport
