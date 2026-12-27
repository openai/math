module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Kahler.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Holo

/-!
# Compact Kähler theory

The analytic package (simultaneous homotopy retract) yields purity,
finite dimensionality and canonical representatives.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace Tint.Bi

variable {A : Type} [Ring A] [Algebra ℂ A]
    {t l r : Tint A} (g : Bi t l r) {k p : ℤ} {a : A}
include g

lemma split_high (h : t.Deg k a) (p) :
    ∃ b, l.High p b ∧ ∃ c, r.High (k+1-p) c ∧ a = b+c := by
  refine ⟨_,l.high_tail p a,a-l.tail p a,?_,(add_sub_cancel ..).symm⟩
  intro i hi
  have ht : t.Deg k (l.tail p a) :=
    (g.mix_left_total ..).symm.trans (congrArg _ h)
  rw [g.swap.left_right_of_total (h.sub ht),map_sub,l.part_tail,_root_.ite_eq_left (by omega),sub_self]

lemma disjoint_high (h : t.Deg k a) (hl : l.High p a) (hr : r.High (k+1-p) a) :
    a = 0 := h.eq.symm.trans (g.high_inter hl hr k (by omega))

end Tint.Bi

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {C : Scene X} {D : Scene Y}
    {p q : ℤ} {a : C.dR} {u : C.dR.H}

namespace Scene

/-- Vanishing from left degree. No metric or compactness needed. -/
lemma cup_zero {v} (hu : u ∈ (C.dRF p).hIm) (hv : v ∈ (C.dRF q).hIm)
    (h : ∀ x, C.cdim x < p+q) :
    C.dRCup.H u v = 0 := by
  obtain ⟨a,ac,am,rfl⟩ := DG.Sub.mem_hIm.mp hu
  obtain ⟨b,bc,bm,rfl⟩ := DG.Sub.mem_hIm.mp hv
  rw [C.dRCup.H_cl]
  have e := C.dRF_mul am bm
  rw [C.dRF_bot h] at e
  exact DG.cl_congr (show a * b = 0 from e) |>.trans (DG.cl_zero _)

lemma holo_dR_iff :
    (∀ x, C.Holo a.val x) ↔ C.dRR.Deg 0 a ∧ C.dRDelbar a = 0 := by
  rw [C.dRR_deg]
  constructor
  · exact fun h ↦ ⟨C.right_iff_forall.mpr (fun x ↦ (h x).right),
      C.dR_ext (funext fun x ↦ (h x).delbar)⟩
  · rintro ⟨ha,h⟩ x
    have e : C.delbar a.val = 0 := congrArg Subtype.val h
    exact ⟨a.2 _,Filter.Eventually.of_forall (C.right_iff_forall.mp ha),
      Filter.Eventually.of_forall (congrFun e)⟩

lemma holo_top_iff (hd : C.dR.Deg p a) (hc : C.dR.Cycle a) :
    (∀ x, C.Holo a.val x) ↔ a ∈ C.dRF p := by
  rw [holo_dR_iff,C.mem_dRF']
  have ht : C.dRT.Deg (p+0) a := by rw [add_zero]; exact hd
  constructor
  · exact fun h ↦ (C.dRBi.both_of_right h.1 ht).left.high
  · intro h
    have b := C.dRBi.both_inter h (C.dRR.high_of_nonpos le_rfl _) ht
    exact ⟨b.right,(C.dR_cycle_del hc b.left).2⟩

end Scene

namespace Kahler

variable (g : Kahler C)

lemma harmonic_holo (ha : ∀ x, C.Holo a.val x) : g.Harmonic a :=
  g.harmonic_right_zero (Scene.holo_dR_iff.mp ha).2 (Scene.holo_dR_iff.mp ha).1

variable [CompactSpace X]

def pkg : g.Package := Classical.choice g.nonempty_package

section
include g

theorem pure_bar : C.dR.Pure 0 C.dRF C.dRFbar := by
  refine g.pkg.dR.pure _ _ g.pkg.h_dRF C.dRBar C.dRBar_dRBar g.pkg.p_bar
    (fun _ _ ↦ C.dRBar_mem_dRF) ?_ ?_
  · intro i k x dx
    obtain ⟨y,hy,z,hz,h⟩ := C.dRBi.split_high dx k
    exact ⟨y,C.mem_dRF'.mpr hy,z,C.mem_dRFbar'.mpr hz,h⟩
  · exact fun _ _ _ d h e ↦
      C.dRBi.disjoint_high d (C.mem_dRF'.mp h) (C.mem_dRFbar'.mp e)

theorem pure : C.dR.Pure 0 C.dRF (fun p ↦ (C.dRF p).comap C.dRBar) := by
  rw [← funext C.dRFbar_eq]
  exact g.pure_bar

theorem finite_dR : FiniteDimensional ℂ C.dR.H :=
  g.pkg.dR.finite g.pkg.finite

theorem finite_dol : FiniteDimensional ℂ C.dol.H :=
  g.pkg.dol.finite g.pkg.finite

theorem finite_dRF (p) : FiniteDimensional ℂ (C.dRF p).dg.H :=
  g.pkg.dR.finite_sub g.pkg.finite _ (g.pkg.h_dRF _)

theorem finite_dolLeft (p) : FiniteDimensional ℂ (C.dolLeft p).dg.H :=
  g.pkg.dol.finite_sub g.pkg.finite _ (g.pkg.h_dolLeft _)

end

/-- The harmonic representative. -/
def rep : C.dR.H.Hom C.dR := g.pkg.dR.rep

lemma cycle_rep (u) : C.dR.Cycle (g.rep u) := g.pkg.dR.cycle_rep u
lemma cl_rep (u) : C.dR.cl _ (g.cycle_rep u) = u := g.pkg.dR.cl_rep u
lemma harmonic_rep (u) : g.Harmonic (g.rep u) :=
  (g.pkg.harmonic _).mpr (g.pkg.dR.proj_rep u)

lemma rep_injective : Function.Injective g.rep := g.pkg.dR.rep_injective
lemma rep_linear : g.rep.Linear ℂ := g.pkg.dR.rep_linear

lemma deg_rep_iff : C.dR.Deg p (g.rep u) ↔ C.dR.H.Deg p u :=
  g.pkg.dR.deg_rep_iff

lemma rep_mem_iff : g.rep u ∈ C.dRF p ↔ u ∈ (C.dRF p).hIm :=
  g.pkg.dR.rep_mem_iff _ (g.pkg.p_dRF _)

lemma rep_mem_bar_iff : g.rep u ∈ C.dRFbar q ↔ u ∈ (C.dRFbar q).hIm :=
  g.pkg.dR.rep_mem_iff _ (g.pkg.p_dRFbar _)

lemma rep_bar (u) : g.rep (C.dRBar.H u) = C.dRBar (g.rep u) :=
  (g.pkg.dR.natural g.pkg.dR C.dRBar (fun a ↦ (g.pkg.p_bar a).symm) u).symm

lemma rep_mem_bar_iff' : g.rep u ∈ C.dRFbar q ↔ C.dRBar.H u ∈ (C.dRF q).hIm := by
  rw [← C.dRBar_mem_dRF,← g.rep_bar,g.rep_mem_iff]

lemma rep_L (u) : g.rep (g.LHom.H u) = g.L (g.rep u) := by
  rw [← g.LHom_eq]
  refine (g.pkg.dR.natural g.pkg.dR _ ?_ u).symm
  intro a
  simp only [LHom_eq,g.pkg.p_L]

lemma Harmonic.cycle {g : Kahler C} (ha : g.Harmonic a) : C.dR.Cycle a := by
  rw [← (g.pkg.harmonic _).mp ha]
  exact g.pkg.dR.cycle a

lemma rep_unique (ha : g.Harmonic a) : g.rep (C.dR.cl a ha.cycle) = a :=
  (g.pkg.dR.rep_cl ..).trans ((g.pkg.harmonic _).mp ha)

lemma rep_pull [CompactSpace Y] (g' : Kahler D) {f : X → Y}
    (hf : C.Hol D f) (hi : ∀ x, g.Iso g' f x) (u) :
    g.rep ((C.dRPull D.toStage hf.smooth).H u) =
    C.dRPull D.toStage hf.smooth (g'.rep u) := by
  have e := g.rep_unique (g.harmonic_pull g' hf hi (g'.harmonic_rep u))
  simpa only [← (C.dRPull D.toStage hf.smooth).H_cl _ (g'.cycle_rep u),g'.cl_rep] using e

lemma rep_both (d : C.dR.H.Deg (p+q) u)
    (h : u ∈ (C.dRF p).hIm) (h' : C.dRBar.H u ∈ (C.dRF q).hIm) :
    C.Both p q (g.rep u).val :=
  C.bi.both_inter (C.mem_dRF.mp (g.rep_mem_iff.mpr h))
    (C.mem_dRFbar.mp (g.rep_mem_bar_iff'.mpr h'))
    (C.dR_deg.mp (g.deg_rep_iff.mpr d))

/-- The top step in degree p has holomorphic representatives. -/
lemma rep_top (d : C.dR.H.Deg p u) :
    (∀ x, C.Holo (g.rep u).val x) ↔ u ∈ (C.dRF p).hIm := by
  rw [Scene.holo_top_iff (g.deg_rep_iff.mpr d) (g.cycle_rep u),g.rep_mem_iff]

include g in
lemma cycle_holo (ha : ∀ x, C.Holo a.val x) : C.dR.Cycle a :=
  (g.harmonic_holo ha).cycle

lemma rep_holo (ha : ∀ x, C.Holo a.val x) : g.rep (C.dR.cl a (g.cycle_holo ha)) = a :=
  g.rep_unique (g.harmonic_holo ha)

include g in
/-- Uniqueness of holomorphic representatives. -/
lemma zero_holo (ha : ∀ x, C.Holo a.val x) (hz : C.dR.cl a (g.cycle_holo ha) = 0) : a = 0 := by
  rw [← g.rep_holo ha,hz,map_zero]

include g in
lemma cl_top (d : C.dR.Deg p a) (ha : ∀ x, C.Holo a.val x) :
    C.dR.cl a (g.cycle_holo ha) ∈ (C.dRF p).hIm :=
  DG.Sub.cl_hIm _ _ ((Scene.holo_top_iff d (g.cycle_holo ha)).mp ha)

/-- For σ preserving ω: if the degree two above is missing in the anti
part, representatives of anti classes are primitive in middle degree.
Here no dimension restrictions are needed to get the L vanishing. -/
theorem primitive {σ : X → X} (h : C.Smooth C σ) (e : C.pull C σ g.ω = g.ω)
    {d : ℤ}
    (hz : ∀ v, C.dR.H.Deg (d+2) v → (C.dRPull C.toStage h).H v = -v → v = 0)
    (hd : C.dR.H.Deg d u) (ha : (C.dRPull C.toStage h).H u = -u) :
    g.L (g.rep u) = 0 := by
  let f := C.dRPull C.toStage h
  have comm : f.H (g.LHom.H u) = g.LHom.H (f.H u) := by
    obtain ⟨a,hc,rfl⟩ := C.dR.exists_cl u
    rw [g.LHom.H_cl,f.H_cl,f.H_cl,g.LHom.H_cl]
    apply DG.cl_congr
    rw [g.LHom_eq,g.LHom_eq]
    exact g.pull_L g h e a
  rw [← g.rep_L,hz _ (g.LHom.H.deg hd),map_zero]
  exact comm.trans (by rw [show f.H u = -u from ha,map_neg])

lemma rep_anti {σ : X → X} (h : C.Hol C σ) (hi : Function.Involutive σ)
    (e : C.pull C σ g.ω = g.ω) (ha : (C.dRPull C.toStage h.smooth).H u = -u) :
    C.dRPull C.toStage h.smooth (g.rep u) = -g.rep u := by
  have iso x : g.Iso g σ x := by
    have hl : C.toStage.LocalIso C σ σ x :=
      ⟨⟨.of_forall hi,.of_forall hi⟩,(h x).smooth,(h _).smooth⟩
    exact g.iso (h x) hl.bijective (congrFun e x)
  rw [← g.rep_pull g h iso,ha,map_neg]

end Kahler
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
