module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Rim.Rim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Tubes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen.Dome
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.PoGeo.Specimen.Good

open Common Plate CategoryTheory AlgebraicGeometry Filter _root_.Topology Topology Rim
open scoped Common.Analytic

variable {d : ℕ} {p : Specimen d ℂ} (h : p.Good)

abbrev space : TopCat := h.Y.pt (.id ℂ)
abbrev view : Scene h.space := h.Y.scene (.id ℂ)
abbrev stage : Stage h.space := h.view.toStage

open Classical in
def X (i : Fin (d+1)) (z : h.space) := if b : z.InChart i then b.X else 0
open Classical in
def W (i : Fin (d+1)) (z : h.space) := if b : z.InChart i then b.W else 0

variable {i : Fin (d+1)} {z : h.space}

theorem X_eq (b : z.InChart i) : h.X i z = b.X := _root_.dite_eq_left b

theorem W_eq (b : z.InChart i) : h.W i z = b.W := _root_.dite_eq_left b

theorem coords (b : z.InChart i) :
    z.Coords (i.insertNth 1 (h.X i z)) (h.W i z) := by
  rw [h.X_eq b,h.W_eq b]; exact b.coords

theorem near (b : z.InChart i) : ∀ᶠ t in 𝓝 z, t.InChart i :=
  (open_contains (.id ℂ) (p.patch i)).mem_nhds b

theorem sq (b : z.InChart i) :
    h.W i z ^ 2 = MvPolynomial.eval (h.X i z) (p.chart i) := by
  rw [h.X_eq b,h.W_eq b]; exact b.sq

theorem dome_iff (b : z.InChart i) : z ∈ h.dome ↔ h.W i z ≠ 0 :=
  h.mem_dome (h.coords b)

def tuple (i : Fin (d+1)) (z : h.space) : Fin (d+1) → ℂ := Fin.cons (h.W i z) (h.X i z)

namespace Box

variable {R I : Type} [CommRing R] [Fintype I] {A : QP R}
  (u : A ⟶ QP.affine R I) (r : R →+* ℂ)

def pt (x : A.pt r) : I → ℂ := u.pt r x

theorem hol : (A.scene r).Hol (Salon _) (pt u r) :=
  (u.hol_pt r).trans (QP.hol_affine r I).1

variable [IsImmersion u.hom.scheme.left]

theorem holAt {D : Type} [TopologicalSpace D] {M : Scene D}
    {f : D → A.pt r} {x : D}
    (hf : M.HolAt (Salon _) (fun y => pt u r (f y)) x) :
    M.HolAt (A.scene r) f x :=
  u.hom.holAt_iff.mpr (hf.trans ((QP.hol_affine r I).2 _))

theorem inj (x : A.pt r) : Function.Injective ((A.scene r).dv (pt u r) x) := by
  have hu : Function.Injective ((A.scene r).D ((QP.affine R I).scene r) (u.pt r) x) := by
    rw [u.D_pt]
    intro v w he
    change u.hom.tangent x v = u.hom.tangent x w at he
    exact Sch.Split.ext (u.hom.app_injective_of_mono _ (congrArg Sch.Split.val he))
  have e := ((u.hol_pt r) x).smooth.dv_trans (((QP.hol_affine r I).1 _).smooth)
  change (A.scene r).dv (pt u r) x = _ at e
  rw [e]
  have i : ((QP.affine R I).scene r).toStage.LocalIso
      (Room (I → ℂ)) (fun z => z) (fun z => z) (u.pt r x) :=
    ⟨⟨.rfl,.rfl⟩,((QP.hol_affine r I).1 _).smooth,((QP.hol_affine r I).2 _).smooth⟩
  exact i.bijective.1.comp hu

end Box

/-- Chart geometry. -/
def panel (i : Fin (d+1)) : QP ℂ :=
  h.Y.onOpen (p.patch i) (by infer_instance)

def inc (i : Fin (d+1)) : h.panel i ⟶ h.Y := h.Y.incl _ _

instance (i : Fin (d+1)) : IsOpenImmersion (h.inc i).hom.scheme.left :=
  inferInstanceAs (IsOpenImmersion (p.patch i).ι.scheme.left)

def coordsMap (i : Fin (d+1)) : h.panel i ⟶ QP.affine ℂ (Fin (d+1)) :=
  ⟨p.dataMap i⟩

instance (i : Fin (d+1)) : IsClosedImmersion (h.coordsMap i).hom.scheme.left := p.data_closed i

local notation "here" => RingHom.id ℂ

theorem tuple_panel :
    (fun x => h.tuple i ((h.inc i).pt here x)) = Box.pt (h.coordsMap i) here := by
  funext x
  change h.tuple i x.val = _
  rw [tuple,h.X_eq x.property,h.W_eq x.property]
  rfl

theorem hol_tuple (b : z.InChart i) : h.view.HolAt (Salon _) (h.tuple i) z := by
  obtain ⟨_,q⟩ := (h.inc i).hom.localIso_app (r := here) ⟨z,b⟩
  refine q.holAt_iff.mpr ?_
  exact h.tuple_panel.symm ▸ Box.hol _ _ _

theorem dv_tuple (b : z.InChart i) :
    Function.Injective (h.stage.dv (h.tuple i) z) := by
  let t : (h.panel i).pt here := ⟨z,b⟩
  obtain ⟨_,q⟩ := (h.inc i).hom.localIso_app t
  have e := ((h.inc i).hol_pt here t).smooth.dv_trans (h.hol_tuple b).smooth
  erw [h.tuple_panel (i := i)] at e
  intro u v eq
  obtain ⟨a,rfl⟩ := q.bijective.2 u
  obtain ⟨a',rfl⟩ := q.bijective.2 v
  have f : a = a' := Box.inj (h.coordsMap i) here t (by rw [e]; exact eq)
  rw [f]

theorem hol_X (b : z.InChart i) : h.view.HolAt (Salon _) (h.X i) z := by
  apply Scene.HolAt.pi; intro j
  simpa [tuple] using (h.hol_tuple b).apply j.succ

theorem hol_W (b : z.InChart i) : h.view.HolAt (Salon _) (h.W i) z :=
  (h.hol_tuple b).apply 0

variable {D : Type} [TopologicalSpace D] {M : Scene D}
    {f : D → h.space} {x : D}

theorem hol_of_tuple (b : ∀ᶠ y in 𝓝 x, (f y).InChart i)
    (hx : M.HolAt (Salon _) (fun y => h.X i (f y)) x)
    (hw : M.HolAt (Salon _) (fun y => h.W i (f y)) x) :
    M.HolAt h.view f x := by
  classical
  let g (y : D) : (h.panel i).pt here :=
    if c : (f y).InChart i then ⟨f y,c⟩ else ⟨_,b.self_of_nhds⟩
  have e : (fun y => (h.inc i).pt here (g y)) =ᶠ[𝓝 x] f := by
    filter_upwards [b] with y hy
    unfold g; rw [_root_.dite_eq_left hy]
    rfl
  have k : M.HolAt (Salon _) (fun y => h.tuple i (f y)) x := by
    apply Scene.HolAt.pi; intro j
    cases j using Fin.cases with
    | zero => exact hw
    | succ j => simpa [tuple] using hx.apply j
  have t : M.HolAt ((h.panel i).scene here) g x := Box.holAt (h.coordsMap i) here
    (by rw [← h.tuple_panel]; exact k.congr (e.symm.fun_comp (h.tuple i)))
  exact (t.trans ((h.inc i).hol_pt here _)).congr e

theorem hol_of_coords {a : D → Fin (d+1) → ℂ} {w : D → ℂ}
    (ha : M.HolAt (Salon _) a x) (hw : M.HolAt (Salon _) w x)
    (c : ∀ᶠ y in 𝓝 x, (f y).Coords (a y) (w y)) :
    M.HolAt h.view f x := by
  obtain ⟨i,bi⟩ := (f x).exists_chart
  have hn := ((c.self_of_nhds.inChart i).mp bi).ne_zero
  have b : ∀ᶠ y in 𝓝 x, (f y).InChart i := by
    filter_upwards [c,(ha.apply i).continuousAt.eventually_ne hn]
      with y cy ny using (cy.inChart i).mpr ny.isUnit
  apply h.hol_of_tuple b
  · apply Scene.HolAt.pi; intro j
    apply ((ha.apply (i.succAbove j)).div (ha.apply i) hn).congr
    filter_upwards [c,b] with y cy by'
    rw [h.X_eq by',by'.X_ratio cy]
  · apply (hw.div ((ha.apply i).pow (d+1)) (pow_ne_zero _ hn)).congr
    filter_upwards [c,b] with y cy by'
    rw [h.W_eq by',by'.W_ratio cy]

open MvPolynomial

def edge (i : Fin (d+1)) (j : Fin d) (z : h.space) : ℂ :=
  eval (h.X i z) (pderiv j (p.chart i))

theorem hol_edge (b : z.InChart i) (j : Fin d) :
    h.view.HolAt (Salon _) (h.edge i j) z := hol_poly (h.hol_X b) _

def switch (i : Fin (d+1)) (j : Fin d) (z : h.space) :=
  Function.update (h.X i z) j (h.W i z)

theorem hol_switch (b : z.InChart i) (j : Fin d) :
    h.view.HolAt (Salon _) (h.switch i j) z := by
  apply Scene.HolAt.pi; intro k
  by_cases t : k = j
  · simpa [switch,t] using h.hol_W b
  · simpa [switch,t] using (h.hol_X b).apply k

theorem cdim (z : h.space) : h.view.cdim z = d := h.dim.cdim z

theorem bij (g : h.space → Fin d → ℂ)
    (hk : ∀ v, h.stage.dv g z v = 0 → v = 0) :
    Function.Bijective (h.stage.dv g z) := by
  have inj := (injective_iff_map_eq_zero _).mpr hk
  refine ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp inj⟩
  change h.view.dim z = Module.finrank ℝ (Fin d → ℂ)
  rw [← h.view.two_cdim,h.cdim,← Module.finrank_mul_finrank ℝ ℂ]
  simp

theorem dv_rel (b : z.InChart i) (v : h.stage.Tx z) :
    (2 * h.W i z) * h.stage.dv (h.W i) z v =
      ∑ j, h.edge i j z * (ds h.stage (h.X i) z j) v := by
  have e : (fun t => h.W i t * h.W i t) =ᶠ[𝓝 z] (fun t => eval (h.X i t) (p.chart i)) := by
    filter_upwards [h.near b] with t bt
    exact (pow_two _).symm.trans (h.sq bt)
  have k := ((dv_mul (h.hol_W b).smooth (h.hol_W b).smooth).symm.trans
    (h.stage.dv_congr e)).trans (dv_poly (h.hol_X b).smooth _)
  simpa only [LinearMap.sum_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    edge,two_mul,add_mul] using DFunLike.congr_fun k v

theorem dv_zero (b : z.InChart i) {v : h.stage.Tx z}
    (w : h.stage.dv (h.W i) z v = 0) (k : ∀ j, ds h.stage (h.X i) z j v = 0) : v = 0 := by
  apply h.dv_tuple b
  rw [map_zero]
  funext j
  rw [← (h.hol_tuple b).smooth.dv_apply]
  cases j using Fin.cases with
  | zero => exact w
  | succ j =>
      simp only [tuple,Fin.cons_succ]
      exact k j

theorem dv_X (b : z.InChart i) (hn : h.W i z ≠ 0) :
    Function.Bijective (h.stage.dv (h.X i) z) := by
  apply h.bij; intro v hv
  have k (j) : ds h.stage (h.X i) z j v = 0 :=
    ((h.hol_X b).smooth.dv_apply j v).trans (congrFun hv j)
  exact h.dv_zero b ((mul_eq_zero.mp ((h.dv_rel b v).trans (by simp [k]))).resolve_left
    (mul_ne_zero two_ne_zero hn)) k

theorem dv_switch (b : z.InChart i) {j : Fin d} (hn : h.edge i j z ≠ 0) :
    Function.Bijective (h.stage.dv (h.switch i j) z) := by
  apply h.bij; intro v hv
  have r (k) : ds h.stage (h.switch i j) z k v = 0 :=
    ((h.hol_switch b j).smooth.dv_apply k v).trans (congrFun hv k)
  unfold switch at r
  simp_rw [ds_update] at r
  have w : h.stage.dv (h.W i) z v = 0 := by simpa using r j
  have s (k) (ne : k ≠ j) : ds h.stage (h.X i) z k v = 0 := by simpa [ne] using r k
  apply h.dv_zero b w; intro k
  by_cases e : k = j
  · subst k
    have rel := h.dv_rel b v
    rw [w,mul_zero,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at rel
    · exact (mul_eq_zero.mp rel.symm).resolve_left hn
    · intro l _ ne; rw [s l ne,mul_zero]
  exact s k e

theorem exists_edge (b : z.InChart i) (hw : h.W i z = 0) : ∃ j, h.edge i j z ≠ 0 :=
  h.chart_grad _ (by rw [← h.sq b,hw]; simp)

theorem dense : Dense (h.dome : Set h.space) := by
  intro z
  by_contra e
  obtain ⟨i,b⟩ := z.exists_chart
  have w : h.W i =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [h.near b,isClosed_closure.isOpen_compl.mem_nhds e] with t bt ht
    by_contra n
    exact ht (subset_closure ((h.dome_iff bt).mpr n))
  obtain ⟨j,hj⟩ := h.exists_edge b w.eq_of_nhds
  obtain ⟨v,hv⟩ := (h.dv_switch b hj).2 (fun _ => 1)
  have a : h.stage.dv (fun y => h.switch i j y j) z v = 1 :=
    ((h.hol_switch b j).smooth.dv_apply j v).trans (congrFun hv j)
  simp only [switch,Function.update_self] at a
  rw [h.stage.dv_congr w,h.stage.dv_const] at a
  exact zero_ne_one a

end BSD.P6.PoGeo.Specimen.Good

/-! ## Holomorphic tubes -/

namespace BSD.P6.PoGeo

open Common Plate CategoryTheory AlgebraicGeometry Filter _root_.Topology Topology Rim Ad.Door
open scoped Common.Analytic

variable {d : ℕ}

lemma hol_pale {D : Type} [TopologicalSpace D] {M : Scene D}
    {w : D → ℂ} {x : D} (hw : M.HolAt (Salon _) w x) (n : ‖w x - 1‖ < 1/2) :
    M.HolAt (Salon ℂ) (fun t => pale (w t)) x :=
  hw.trans (Scene.holAt_salon_iff.mpr
    (analyticAt_id.cpow analyticAt_const (Flower.Splits.Pod.Adequate.slit n)))

namespace Specimen

local notation "here" => RingHom.id ℂ

theorem rays_hol (q : Specimen d ℂ) :
    (q.T.scene here).Hol (Salon _) (fun t => t.val) := Good.Box.hol q.rays here

namespace Good

variable {p : Specimen d ℂ} (h : p.Good)

theorem launch_hol (q : Specimen d ℂ) {x : q.T.pt (.id ℂ)}
    (n : ‖MvPolynomial.eval x.val p.Q - 1‖ < 1/2) :
    (q.T.scene here).HolAt h.view (p.launch q) x :=
  h.hol_of_coords (q.rays_hol x) (hol_pale (hol_poly (q.rays_hol x) p.Q) n)
    (Eventually.of_forall (p.coords_launch q))

variable (b : BaseLeaf d ℂ)

theorem peek_val (t : h.glade b) : (h.peek b t).val = h.X 0 t :=
  (h.X_eq (h.glade_chart b t)).symm

theorem peek_hol :
    (h.view.cut (h.glade b)).Hol ((U b.g).scene here) (h.peek b) := by
  intro t
  apply Box.holAt (U.ι b.g) here
  have e := h.hol_X (h.glade_chart b t)
  exact ((h.view.hol_cut _ t).trans e).congr (Eventually.of_forall fun s => (h.peek_val b s).symm)

theorem peek_bij (t : h.glade b) :
    Function.Bijective ((h.view.cut (h.glade b)).D ((U b.g).scene here) (h.peek b) t) := by
  have co := (h.peek_hol b t).smooth.dv_trans ((Box.hol (U.ι b.g) here _).smooth)
  have c : (fun s => Box.pt (U.ι b.g) here (h.peek b s)) = fun s => h.X 0 s.val :=
    funext (h.peek_val b)
  erw [c] at co
  have ct := h.glade_chart b t
  have w := h.glade_w b t
  have bij : Function.Bijective
      ((h.view.cut (h.glade b)).dv (fun s => h.X 0 s.val) t) := by
    have eq : (h.view.cut (h.glade b)).dv (fun s => h.X 0 s.val) t = h.stage.dv (h.X 0) t.val :=
      h.stage.D_fromCut _ (Room _) _ _
    rw [eq]
    exact h.dv_X ct (by rw [h.W_eq ct]; exact w)
  rw [co] at bij
  refine ⟨fun v w e => bij.1 (by rw [LinearMap.comp_apply,LinearMap.comp_apply,e]), ?_⟩
  intro v
  obtain ⟨a,ha⟩ := bij.2 (((U b.g).scene here).dv (Box.pt (U.ι b.g) here) _ v)
  exact ⟨a,Box.inj (U.ι b.g) here _ ha⟩

theorem peek_iso (t : h.glade b) :
    ∃ g, (h.view.cut (h.glade b)).LocalIso ((U b.g).scene here) (h.peek b) g t :=
  (h.peek_hol b t).localIso (h.peek_bij b t)

end Good
end Specimen

namespace Flower.Splits.Flask

variable {B : Latch} {F : Flower B d} {b : BaseLeaf d B.K} {h : F.Splits b}
    {R : ℝ} (f : h.Flask R) (z : B.U)

/-- Scene on U through base change. -/
abbrev ground (b : BaseLeaf d B.K) := (U (b.bc B.σ).g).scene (.id ℂ)

def patch : TopologicalSpace.Opens ((U (b.bc B.σ).g).pt (.id ℂ)) :=
  ⟨f.tube.domain z, f.tube.isOpen_domain z⟩

def fork : C(f.patch z, (F.spec_good z).glade (b.bc B.σ)) :=
  ⟨fun x => ⟨_, f.mem_glade z x⟩, (f.u z).continuous.subtype_mk _⟩

theorem fork_hol : ((ground b).cut (f.patch z)).Hol
    ((F.spec_good z).view.cut ((F.spec_good z).glade (b.bc B.σ))) (f.fork z) := by
  intro x
  obtain ⟨g,hg⟩ := (F.spec_good z).peek_iso _ (f.fork z x)
  exact (hg.holAt_iff_post (f.fork z).continuous.continuousAt).mpr
    (((ground b).hol_cut (f.patch z) x).congr (Eventually.of_forall fun y => (f.peek z y).symm))

theorem u_hol : ((ground b).cut (f.patch z)).Hol (F.spec_good z).view (f.u z) :=
  (f.fork_hol z).trans ((F.spec_good z).view.hol_cut _)

end Flower.Splits.Flask
end BSD.P6.PoGeo

end OAI.NumberTheory.BirchSwinnertonDyer
