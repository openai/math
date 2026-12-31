module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Path

import OAI.MathematicalPhysics.NewtonianGravity.Hop
import OAI.MathematicalPhysics.NewtonianGravity.CAt
import OAI.MathematicalPhysics.NewtonianGravity.ChainTo

@[expose] public section
noncomputable section

/-!
## Reversal calculus
-/

namespace OAI.MathematicalPhysics.NewtonianGravity

open Filter Symp
open scoped Topology ContDiff FastNormed Pair Two.PortCache

namespace Center

/-- On the east pair, negate the position; on the north pair, negate
the momentum. -/
def back (d : ℕ) : Center d →L[ℝ] Center d :=
  (meridian d).comp (rev d)

theorem back_two (x : Center 2) : back 2 x = (-x.1, x.2) :=
  Prod.ext rfl (neg_neg _)

theorem back_three (x : Center 3) :
    back 3 x = ((-x.1.1, x.1.2), (x.2.1, -x.2.2)) :=
  Prod.ext (Prod.ext rfl (neg_neg _)) rfl

variable {d : ℕ}

@[simp] theorem back_back (x : Center d) : back d (back d x) = x := by
  match d with
  | 0 | 1 | _ + 4 => rfl
  | 2 => rw [back_two, back_two]; exact Prod.ext (neg_neg _) rfl
  | 3 =>
    rw [back_three, back_three]
    exact Prod.ext (Prod.ext (neg_neg _) rfl) (Prod.ext rfl (neg_neg _))

@[simp] theorem norm_back (x : Center d) : ‖back d x‖ = ‖x‖ := by
  match d with
  | 0 | 1 | _ + 4 => rfl
  | 2 =>
    rw [back_two]
    exact congrArg (fun r => max r ‖x.2‖) (norm_neg x.1)
  | 3 =>
    rw [back_three]
    change max (max ‖-x.1.1‖ _) (max _ ‖-x.2.2‖) = _
    rw [norm_neg, norm_neg]
    rfl

theorem back_form (hd : d = 2 ∨ d = 3) (u v : Center d) :
    centerForm d (back d u) (back d v) = -centerForm d u v := by
  have two (x y : Pair) :
      canon ℝ (-x.1, x.2) (-y.1, y.2) = -canon ℝ x y := by
    simp only [canon_real_apply, neg_mul]
    abel
  have three (x y : Pair × Pair) :
      prodForm (canon ℝ) (canon ℝ)
          ((-x.1.1, x.1.2), (x.2.1, -x.2.2)) ((-y.1.1, y.1.2), (y.2.1, -y.2.2)) =
        -prodForm (canon ℝ) (canon ℝ) x y := by
    simp only [prodForm_apply, canon_real_apply, neg_mul, mul_neg]
    abel
  rcases hd with rfl | rfl
  · rw [back_two, back_two]; exact two u v
  · rw [back_three, back_three]; exact three u v

end Center

namespace Two

variable {d : ℕ} {α : ℝ}

namespace Port

def back (d : ℕ) : Port d →L[ℝ] Port d :=
  (meridian d).comp (rev d)

theorem back_apply (z : Port d) :
    back d z = (Center.back d z.1, z.2.1, -z.2.2) := rfl

@[simp] theorem back_back (z : Port d) : back d (back d z) = z :=
  Prod.ext (Center.back_back _) (Prod.ext rfl (neg_neg _))

@[simp] theorem norm_back (z : Port d) : ‖back d z‖ = ‖z‖ := by
  simp only [back_apply, Prod.norm_def, Center.norm_back, norm_neg]

theorem back_form (hd : d = 2 ∨ d = 3) (u v : Port d) :
    scaledPortForm d α (back d u) (back d v) = -scaledPortForm d α u v := by
  simp only [scaledPortForm_apply, back_apply, Center.back_form hd, mul_neg]
  abel

theorem back_portScale (z : Port d) :
    back d (portScale α z) = portScale α (back d z) :=
  Prod.ext (map_smul (Center.back d) α z.1) rfl

end Port

namespace Cross

/-- Crossed input for the reversed passage. -/
def back (F : Cross d) (z : Port d) : Port d :=
  (Center.back d (F z).1, z.2.2, z.2.1)

/-- Crossed output for the reversed passage. -/
def reversed (F : Cross d) (z : Port d) : Port d :=
  (Center.back d z.1, -(F z).2.2, -(F z).2.1)

/-- `G` gives the reversed passage, here at the point corresponding to `z`. -/
def IsReverse (F G : Cross d) (z : Port d) : Prop :=
  G (F.back z) = F.reversed z

variable {F G : Cross d} {z : Port d}

theorem IsReverse.src (e : F.IsReverse G z) :
    G.src (F.back z) = Port.back d (F.dst z) := by
  unfold Cross.src
  rw [e]
  rfl

theorem IsReverse.dst (e : F.IsReverse G z) :
    G.dst (F.back z) = Port.back d (F.src z) := by
  unfold Cross.dst
  rw [e]
  rfl

theorem IsReverse.back (e : F.IsReverse G z) : G.back (F.back z) = z := by
  rw [Cross.back, e]
  exact Prod.ext (Center.back_back _) rfl

theorem IsReverse.symm (e : F.IsReverse G z) : G.IsReverse F (F.back z) := by
  rw [IsReverse, e.back, reversed, e]
  exact (Prod.ext (Center.back_back _) (Prod.ext (neg_neg _) (neg_neg _))).symm

theorem Dx_back (hf : DifferentiableAt ℝ F z) (v : Port d) :
    Dx z v F.back ((F.tangent z).back v) :=
  have i := Dx.id z v
  ((Dx.fderiv hf v).fst.clm_comp _).prodMk (i.snd.snd.prodMk i.snd.fst)

theorem Dx_reversed (hf : DifferentiableAt ℝ F z) (v : Port d) :
    Dx z v F.reversed ((F.tangent z).reversed v) :=
  have f := Dx.fderiv hf v
  ((Dx.id z v).fst.clm_comp _).prodMk (f.snd.snd.neg.prodMk f.snd.fst.neg)

theorem SympAt.isInvertible_back (h : F.SympAt α z) (hα : α ≠ 0) :
    (fderiv ℝ F.back z).IsInvertible := by
  refine isInvertible_of_injective ((injective_iff_map_eq_zero _).mpr ?_) rfl
  rintro ⟨x, b, c⟩ he
  rw [(Dx_back h.diff _).eq] at he
  have hb : b = 0 := congrArg (·.2.2) he
  have hc : c = 0 := congrArg (·.2.1) he
  subst b c
  have hx : Center.back d (F.block z x) = 0 := congrArg Prod.fst he
  have : x = 0 := by
    apply (h.isInvertible hα).injective
    rw [map_zero, ← Center.back_back (F.block z x), hx, map_zero]
  exact Prod.ext this rfl

section
variable (he : ∀ᶠ w in 𝓝 z, F.IsReverse G w)
  (hf : DifferentiableAt ℝ F z)
  (hg : DifferentiableAt ℝ G (F.back z))
include he hf hg

theorem tangent_reverse (v : Port d) :
    (F.tangent z).IsReverse (G.tangent (F.back z)) v :=
  ((Dx_back hf v).chainToF hg).eq_of_sameGerm (Dx_reversed hf v) he

theorem surjective_tangent_back : Function.Surjective (F.tangent z).back := by
  have eq : (fderiv ℝ F.back z : Port d → Port d) = (F.tangent z).back :=
    funext fun u => (Dx_back hf u).eq
  have hi : Function.Injective (fderiv ℝ F.back z) := by
    rw [eq]
    exact Function.LeftInverse.injective (fun u => (tangent_reverse he hf hg u).back)
  rw [← eq]
  exact (isInvertible_of_injective hi rfl).surjective

theorem sympAt_reverse_iff (hd : d = 2 ∨ d = 3) :
    F.SympAt α z ↔ G.SympAt α (F.back z) := by
  have tr := tangent_reverse he hf hg
  constructor
  · intro h
    refine sympAt_of_tangent hg (fun u v => ?_)
    obtain ⟨x, rfl⟩ := surjective_tangent_back he hf hg u
    obtain ⟨y, rfl⟩ := surjective_tangent_back he hf hg v
    rw [(tr x).dst, (tr y).dst, (tr x).src, (tr y).src,
      Port.back_form hd, Port.back_form hd, h.tangent]
  · intro h
    refine sympAt_of_tangent hf (fun x y => ?_)
    have e := h.tangent ((F.tangent z).back x) ((F.tangent z).back y)
    rw [(tr x).dst, (tr y).dst, (tr x).src, (tr y).src,
      Port.back_form hd, Port.back_form hd] at e
    exact (neg_inj.mp e).symm

/-- The center blocks are inverses up to conjugation by the reversal. -/
theorem block_reverse (v : Center d) :
    G.block (F.back z) (Center.back d (F.block z v)) = Center.back d v := by
  have e := congrArg Prod.fst (tangent_reverse he hf hg (v, 0))
  exact e

end

/-- Fixed-spin reversal preserves transmission. -/
theorem SympAt.transit_reverse (h : F.SympAt α z)
    (he : ∀ᶠ w in 𝓝 z, F.IsReverse G w)
    (hg : DifferentiableAt ℝ G (F.back z)) :
    G.transit (F.back z) = F.transit z := by
  obtain ⟨v, hv⟩ := surjective_tangent_back he h.diff hg (0, 0, 1)
  have hb : v.2.1 = 1 := congrArg (·.2.2) hv
  have hc : v.2.2 = 0 := congrArg (·.2.1) hv
  have hy : (fderiv ℝ F z v).1 = 0 := by
    have hy : Center.back d (fderiv ℝ F z v).1 = 0 := congrArg Prod.fst hv
    rw [← Center.back_back (fderiv ℝ F z v).1, hy, map_zero]
  rw [transit, ← hv]
  have e := congrArg (·.2.1) (tangent_reverse he h.diff hg v)
  refine e.trans ?_
  change -(fderiv ℝ F z v).2.2 = _
  rw [h.variation v hc, hy, map_zero, mul_zero, sub_zero, neg_neg, hb, one_mul]

end Cross
end Two
end OAI.MathematicalPhysics.NewtonianGravity

/-!
## Reversing genuine passages
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Filter Triple
open scoped Topology ContDiff FastNormed Pair PortCache

variable {P : Type*} {d : ℕ} {H K : Harbor}

def backR (x : RPt d) : RPt d := mapR (flipAxis d 1) (revR d x)

theorem Hop.back {m : M} {h : ℝ} {x y : RPt d} {δ : Pair}
    (a : Hop m h x y δ) (hm : m.Pos) (hd : d = 2 ∨ d = 3) :
    Hop m h (backR y) (backR x) δ := by
  have b := (a.rev hm hd).meridian hm hd
  simp only [neg_neg, Prod.mk.eta] at b
  exact b

theorem FlowsAlong.back [TopologicalSpace P] {m : P → M} {h : P → ℝ} {x y : P → RPt d}
    {l : Filter P} (a : FlowsAlong l m h x y)
    (hok : ∀ᶠ p in l, (m p).Pos ∧ (d = 2 ∨ d = 3)) :
    FlowsAlong l m h (fun p => backR (y p)) (fun p => backR (x p)) := by
  obtain ⟨δ, hδ⟩ := a
  refine ⟨δ, ?_⟩
  filter_upwards [hδ, hok] with _ h h'
  exact ⟨h.1, h.2.1.back h'.1 h'.2, h.2.2⟩

namespace Harbor

variable (H) {m : M} {h j : ℝ} {z : Port d}

theorem safe_back (hz : H.safe d m h (j, z)) : H.safe d m h (j, Port.back d z) := by
  have b := H.safe_meridian (H.safe_rev hz)
  simp only [neg_neg] at b
  exact b

theorem shore_back (hz : H.safe d m h (j, z)) (dir : Side) :
    H.shore d dir.flip m h (j, Port.back d z) = backR (H.shore d dir m h (j, z)) := by
  have b := H.shore_meridian (H.safe_rev hz) dir.flip
  rw [H.shore_rev hz] at b
  simp only [neg_neg] at b
  exact b

end Harbor

theorem PortPath.back [TopologicalSpace P] {m : P → M} {h j : P → ℝ} {x y : P → Port d}
    {l : Filter P} (a : PortPath H K m h j x y l) :
    PortPath K H m h j (fun p => Port.back d (y p)) (fun p => Port.back d (x p)) l := by
  have hok : ∀ᶠ p in l, (m p).Pos ∧ (d = 2 ∨ d = 3) := a.safe.mono fun _ h =>
    ⟨(H.slice h.1 .past).pos, (H.slice h.1 .past).hd⟩
  obtain ⟨δ, hδ⟩ := a.flow.back hok
  refine ⟨?_, a.safe.mono (fun _ h => ⟨K.safe_back h.2, H.safe_back h.1⟩), δ, ?_⟩
  · have c := (Port.back d).continuous
    filter_upwards [a.cont] with _ h
    obtain ⟨cm, ch, cj, cx, cy⟩ := h
    exact ⟨cm, ch, cj, (ContinuousAt.chainTo cy) c.continuousAt, (ContinuousAt.chainTo cx) c.continuousAt⟩
  · filter_upwards [hδ, a.safe] with _ h hs
    rw [← K.shore_back hs.2, ← H.shore_back hs.1] at h
    exact h

namespace Cross
variable {α : ℝ}

section
variable [NormedAddCommGroup P] [NormedSpace ℝ P] {F : P → Cross d}
    {n : ℕ∞ω} {z : P × Port d}
    (hf : ContDiffAt ℝ n (fun x : P × Port d => F x.1 x.2) z)
include hf

theorem contDiffAt_back : ContDiffAt ℝ n (fun x => (F x.1).back x.2) z :=
  (ContDiffAt.chainTo hf.fst (Center.back d).contDiff.contDiffAt).prodMk
    (contDiffAt_snd.snd.snd.prodMk contDiffAt_snd.snd.fst)

theorem contDiffAt_reversed : ContDiffAt ℝ n (fun x => (F x.1).reversed x.2) z := by
  have c := (Center.back d).contDiff.comp_contDiffAt z (n := n) contDiffAt_snd.fst
  exact c.prodMk (hf.snd.snd.neg.prodMk hf.snd.fst.neg)

end

namespace Realizes

variable [NormedAddCommGroup P] [NormedSpace ℝ P]
    {m : P → M} {h j : P → ℝ} {F : P → Cross d}

theorem of_reverse {G : P → Cross d} {l r : Filter (P × Port d)} [OpenFilter r]
    (a : Realizes H K m h j α F l)
    (ht : Tendsto (fun z => (z.1, (G z.1).back z.2)) r l)
    (hs : ∀ᶠ z in r, ContDiffAt ℝ ∞ (fun x : P × Port d => G x.1 x.2) z)
    (he : ∀ᶠ z in r, (G z.1).IsReverse (F z.1) z.2) :
    Realizes K H m h j α G r := by
  refine ⟨a.ne, ht.eventually a.params, hs, ?_⟩
  have pth := a.path.comp ht
    (hs.mono fun _ h => continuousAt_fst.prodMk (contDiffAt_back h).continuousAt)
  refine pth.back.congr_ports ?_ ?_
  · filter_upwards [he] with _ e
    rw [e.dst, Port.back_portScale, Port.back_back]
  · filter_upwards [he] with _ e
    rw [e.src, Port.back_portScale, Port.back_back]

/-- Genuine passages admit local reverses at the same spin. Use the
invertibility of the center block to recoordinatize the reversed graph. -/
theorem reverse [CompleteSpace P] {z : P × Port d}
    (a : Realizes H K m h j α F (𝓝 z)) :
    ∃ G : P → Cross d, Realizes K H m h j α G (𝓝 (z.1, (F z.1).back z.2)) ∧
      (∀ᶠ w in 𝓝 z, (F w.1).IsReverse (G w.1) w.2) ∧
      (∀ᶠ w in 𝓝 (z.1, (F z.1).back z.2), (G w.1).IsReverse (F w.1) w.2) := by
  let B := fun x : P × Port d => (F x.1).back x.2
  let R := fun x : P × Port d => (F x.1).reversed x.2
  let y := (z.1, B z)
  have cb : CAt ∞ B z := a.smooth.mono fun _ h => contDiffAt_back h
  have cr : CAt ∞ R z := a.smooth.mono fun _ h => contDiffAt_reversed h
  -- Solve for original crossed input given the reversed one.
  have i := CAt.id (n := ∞) (x := (y, z.2))
  have ci := (cb.fun_comp (f := fun w => (w.1.1, w.2)) (y, z.2)
    (i.fst.fst.prodMk i.snd)).sub i.fst.snd
  have hi : (fderiv ℝ (fun t => B (y.1, t) - y.2) z.2).IsInvertible := by
    rw [fderiv_sub_const]
    exact a.passes.sympAt.isInvertible_back a.ne
  obtain ⟨g, hg, cg, hsol, hu⟩ := ci.exists_implicit (by decide) (sub_self _) hi
  let G : P → Cross d := fun p t => R (p, g (p, t))
  have cG : CAt ∞ (fun w : P × Port d => G w.1 w.2) y :=
    CAt.comp y (f := fun w => (w.1, g w)) (g := R) (by simpa only [hg] using cr)
      (cAt_fst.prodMk cg)
  have fwd : ∀ᶠ w in 𝓝 z, (F w.1).IsReverse (G w.1) w.2 := by
    have ct := (continuousAt_fst.prodMk cb.continuousAt).prodMk continuousAt_snd
    filter_upwards [ct.eventually hu] with w h
    have e : g (w.1, B w) = w.2 := h.mp (sub_self _)
    change R (w.1, g (w.1, B w)) = R w
    rw [e]
  have cg' : Tendsto (fun w => (w.1, g w)) (𝓝 y) (𝓝 z) := by
    have t := (continuousAt_fst.prodMk cg.continuousAt).tendsto
    rwa [hg] at t
  have rev : ∀ᶠ w in 𝓝 y, (G w.1).IsReverse (F w.1) w.2 := by
    filter_upwards [hsol, cg'.eventually fwd] with w hw h
    rw [← sub_eq_zero.mp hw]
    exact h.symm
  refine ⟨G, a.of_reverse ?_ cG rev, fwd, rev⟩
  have t := (continuousAt_fst.prodMk (contDiffAt_back cG.contDiffAt).continuousAt).tendsto
  have e : (G y.1).back y.2 = z.2 := fwd.self_of_nhds.back
  rwa [e] at t

end Realizes

theorem Passes.reverse {m : M} {h j : ℝ} {F : Cross d} {z : Port d}
    (a : F.Passes H K m h j α (𝓝 z)) :
    ∃ G : Cross d, G.Passes K H m h j α (𝓝 (F.back z)) ∧
      (∀ᶠ w in 𝓝 z, F.IsReverse G w) ∧
      (∀ᶠ w in 𝓝 (F.back z), G.IsReverse F w) := by
  obtain ⟨G, b, fwd, rev⟩ :=
    (a.const (r := 𝓝 ((0 : ℝ), z)) continuousAt_snd).reverse
  exact ⟨G 0, b.passes, (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually fwd,
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually rev⟩

end Cross
end OAI.MathematicalPhysics.NewtonianGravity.Two
