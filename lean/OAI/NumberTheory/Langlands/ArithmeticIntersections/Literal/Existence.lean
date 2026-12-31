module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.BoxLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Roots
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Uniform
import OAI.NumberTheory.Langlands.BLine.BoxBasic
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Existence of characteristic-zero sheets
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open Filter Topology

open Polynomial BLine Study

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
variable {S : Study (Tilt p (Cp p))} {A : S.Star}

lemma star_maps (x : SheetDom A) : pt (A.z x) ∈ A.base.set :=
  A.proj_pt x x.2 ▸ A.maps_proj x.2

lemma star_z (x : SheetDom A) : ‖A.z x‖ ≤ 1 := star_outer (star_maps x)

lemma star_u (x : SheetDom A) : ‖A.u x‖ ≤ 1 :=
  (PolyBound₂.base A.coeff_le (star_z x)).root (A.monic.map _) (A.equation _ x.2)

lemma star_cont {f} (h : S.RegOn A.dom.set f) : Continuous (fun x : SheetDom A => f x) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨c,hc⟩ := S.germ_tendsto_norm (A.region x.2)
    (h.sub (regOn_const (f x)) _ x.2)
  rw [cn_pt] at hc
  change Tendsto (fun y => ‖f y - f x‖) _ _ at hc
  have eq := tendsto_nhds_unique (hc.mono_left (pure_le_nhds _)) (tendsto_pure_nhds _ _)
  rw [eq, sub_self, norm_zero] at hc
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (hc.comp (continuous_subtype_val.tendsto x))

variable {N : ℕ}

private def z (N : ℕ) (x : SheetDom A) := (A.z x).val N
private def w (N : ℕ) (x : SheetDom A) := (A.u x).val N

private lemma dense_z (N : ℕ) : Dense {x : SheetDom A | z N x ∈ algField p} := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hm : Metric.ball x.val ε ∩ pt ⁻¹' A.dom.set ∈ 𝓝 x.val :=
    inter_mem (Metric.ball_mem_nhds _ hε) (continuous_pt.continuousAt
      (mem_interior_iff_mem_nhds.mp (A.dom.pt_mem_interior x.2)))
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp
    (A.open_z _ x.2 (image_mem_map hm))
  obtain ⟨a,ha,hal⟩ := val_alg_close _ (star_z x) N hδ
  rw [dist_comm] at ha
  obtain ⟨y,⟨hy,hy'⟩,rfl⟩ := h ha
  exact ⟨⟨y,hy'⟩,hal, (dist_comm ..).trans_lt hy⟩

private structure Sound (A : S.Star) (N : ℕ) (G : Polynomial (Cp p)[X]) : Prop where
  lift : Bridge₂ N A.F G
  monic : G.Monic
  degree : G.natDegree = A.F.natDegree
  deriv (x : SheetDom A) :
    9/10 ≤ sheetScale p N ‖(derivative (baseEval A.F (A.z x))).eval (A.u x)‖

variable {G : Polynomial (Cp p)[X]}

private lemma sound (A : S.Star) : ∀ᶠ N in atTop, ∃ G, Sound A N G := by
  obtain ⟨c,cp,hc⟩ := A.deriv_bound
  have : ∀ᶠ N in atTop, 9/10 < sheetScale p N c :=
    (tendsto_sheetScale cp).eventually (lt_mem_nhds (by norm_num))
  filter_upwards [this] with N hn
  obtain ⟨G,hg,h⟩ := Bridge₂.lift N A.coeff_le
  exact ⟨G,hg,(h A.monic).1,(h A.monic).2, fun x =>
    hn.le.trans ((scale_le cp.le (norm_nonneg _)).mpr (hc _ x.2))⟩

private def u (G : Polynomial (Cp p)[X]) (N : ℕ) (x : SheetDom A) :=
  hensel (baseEval G (z N x)) (w N x)

namespace Sound

private lemma start (h : Sound A N G) (x : SheetDom A) :
    HenselData (baseEval G (z N x)) (w N x) (9/10) (3/4) := by
  have bz : Bridge N (A.z x) (z N x) := .val (star_z x)
  have bu : Bridge N (A.u x) (w N x) := .val (star_u x)
  have bc := h.lift.base bz
  refine ⟨fun i => (bc i).norm', bu.norm', by norm_num, by norm_num, ?_, ?_⟩
  · have hd := h.deriv x
    rw [sheetScale_val] at hd
    exact hd.trans_eq (Ultra.norm_eq
      ((h.lift.deriv bz bu).dist.trans_lt (lt_of_lt_of_le (by norm_num) hd))).symm
  · have hb := (bu.eval bc).dist
    rw [A.equation _ x.2] at hb
    simpa using hb.trans (show (1 : ℝ)/2 ≤ 3/4*(9/10) by norm_num)

private lemma cap (h : Sound A N G) (x y : SheetDom A) :
    max (dist (u G N x) (u G N y)) (3/4) =
      max (sheetScale p N (dist (A.u x) (A.u y))) (3/4) :=
  dist_capped (star_u x) (star_u y) (h.start x).close (h.start y).close

private lemma inj (h : Sound A N G) (x y : SheetDom A)
    (he : A.z x = A.z y) (hu : u G N x = u G N y) : A.u x = A.u y := by
  by_contra hn
  have hd := (PolyBound₂.base A.coeff_le (star_z y)).sep (A.monic.map _)
    (he ▸ A.equation _ x.2) (A.equation _ y.2) hn
  have hh := ((h.deriv y).trans ((scale_le (norm_nonneg _) dist_nonneg).mpr hd)).trans
    (le_max_left _ (3/4))
  rw [← h.cap x y, hu, dist_self] at hh
  norm_num at hh

private lemma surj (h : Sound A N G) (L : BaseLift A N) {a b}
    (ha : pt a ∈ L.base.set) (hb : (baseEval G a).eval b = 0) :
    ∃ x : SheetDom A, z N x = a ∧ u G N x = b := by
  obtain ⟨t,rfl⟩ := val_surj a N
  have ht := (L.maps t).mp ha
  have hs (v : K) (hv : (baseEval A.F t).eval v = 0) :
      (derivative (baseEval A.F t)).eval v ≠ 0 := by
    obtain ⟨x,hx,rfl,rfl⟩ := A.surj ht hv
    obtain ⟨c,hc,h⟩ := A.deriv_bound
    exact norm_pos_iff.mp (hc.trans_le (h _ hx))
  obtain ⟨r,hr,he⟩ := roots_enum (A.monic.map _).ne_zero (A.monic.natDegree_map _) hs
  have lift i : ∃ x : SheetDom A, A.z x = t ∧ A.u x = r i := by
    obtain ⟨x,hx,h⟩ := A.surj ht (he i)
    exact ⟨⟨x,hx⟩,h⟩
  choose x hz hu using lift
  have eq i : z N (x i) = t.val N := by rw [z,hz]
  have hi : Function.Injective (fun i => u G N (x i)) := by
    intro i j h'
    apply hr
    rw [← hu, ← hu]
    exact h.inj _ _ ((hz i).trans (hz j).symm) h'
  have he' i : (baseEval G (t.val N)).eval (u G N (x i)) = 0 := by
    rw [← eq i]
    exact (h.start _).equation
  obtain ⟨i,ei⟩ := roots_exhaust (h.monic.map _).ne_zero
    ((h.monic.natDegree_map _).trans h.degree) hi he' hb
  exact ⟨_, eq i, ei⟩

end Sound

theorem sheet_existence (A : S.Star) : ∀ᶠ N in atTop, ∃ L : Sheet A, L.N = N := by
  filter_upwards [baseLift A, sound A] with N hl hg
  obtain ⟨L⟩ := hl
  obtain ⟨G,h⟩ := hg
  have cz : Continuous (z (A := A) N) :=
    (Tilt.continuous_val _).comp (star_cont A.reg_z)
  have cw : Continuous (w (A := A) N) :=
    (Tilt.continuous_val _).comp (star_cont A.reg_u)
  have nz (x : SheetDom A) : ‖z N x‖ ≤ 1 := val_one.mpr (star_z x)
  have nu (x : SheetDom A) : ‖u G N x‖ ≤ 1 := (h.start x).norm_le_of_dist (h.start x).close
  refine ⟨{
    N := N
    z := z N
    u := u G N
    continuous_z := cz
    continuous_u := continuous_hensel cz cw nz h.start
    norm_z := nz
    norm_u := nu
    z_eq := fun _ => rfl
    u_le := fun x => (h.start x).close
    dist_z := ?_
    dist_u := h.cap
    base := L.base
    holes := L.holes
    outer_lift := L.outer
    hole_lift := L.hole
    F := G
    monic := h.monic
    degree_pos := h.degree.symm ▸ A.degree_pos
    alg := h.lift.alg
    coeff_le := fun i j => (h.lift.coeff i j).norm'
    maps := fun x => (L.maps _).mpr (star_maps x)
    equation := fun x => (h.start x).equation
    start := h.start
    derivative := fun x => (h.start x).deriv.trans_eq
      ((h.start x).norm_deriv (h.start x).close).symm
    surj := h.surj L
    dense_good := ?_
    arena := pairArena nz nu
    reg_z := fun _ hz _ => hz
    reg_u := fun _ _ hu => hu
    generates := fun B hz hu _ hf => hf B hz hu
    reg_uniform := ?_
  }, rfl⟩
  · intro x y
    apply dist_capped (star_z x) (star_z y) <;> rw [z, dist_self] <;> norm_num
  · exact (dense_z (A := A) N).mono (fun x hx =>
      ⟨hx, alg_of_root (coeff_baseEval_mem h.lift.alg hx) (h.monic.map _).ne_zero
        (h.start x).equation⟩)
  · intro f hf ε hε
    obtain ⟨δ,hδ,hd⟩ := UC.uniform
      (hf (uniformArena _ _) (pair_left nz) (pair_right nu)) ε hε
    exact ⟨δ,hδ,fun x y hx hy => hd x y (max_le hx hy)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal
