module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Bark.Twig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Hollow
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Motion of sheets

Transport and continuous motion on universal covers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Bark

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.Topology Topology Filter Plate Common.TruncPath
open scoped unitInterval

private lemma lift_end {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (hp : IsCoveringMap p) {a b : X} (u : p ⁻¹' {a}) (r : Path a b)
    (g : I → E) (hc : Continuous g) (hs : g 0 = u) (h : ∀ t, p (g t) = r t) :
    (hp.monodromy (.mk r) u).val = g 1 := by
  let v : p ⁻¹' {b} := ⟨_,(h 1).trans r.target⟩
  let s : Path (u:E) (v:E) := ⟨⟨g,hc⟩,hs,rfl⟩
  refine congrArg Subtype.val ((hp.monodromy_eq_iff _ u v).mpr ⟨.mk s,?_⟩)
  apply congrArg Path.Homotopic.Quotient.mk
  exact Path.ext (funext h)

private lemma small_motion {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (hp : IsCoveringMap p) {a : X} (u : p ⁻¹' {a})
    {S : Set E} (hs : S ∈ 𝓝 (u:E)) :
    ∃ V ∈ 𝓝 a, ∀ b (r : Path a b), (∀ t, r t ∈ V) →
      (hp.monodromy (.mk r) u).val ∈ S := by
  obtain ⟨e,he,eh⟩ := hp.isLocalHomeomorph u
  have eqa : e u = a := (congrFun eh _).symm.trans u.2
  have ha : a ∈ e.target := eqa ▸ e.map_source he
  have es : e.symm a = u := (congrArg e.symm eqa.symm).trans (e.left_inv he)
  refine ⟨e.target ∩ e.symm ⁻¹' S, inter_mem (e.open_target.mem_nhds ha)
    ((e.continuousAt_symm ha) (by rwa [es])),?_⟩
  intro b r hr
  rw [lift_end hp u r (fun t => e.symm (r t))]
  · exact (hr 1).2
  · exact continuous_iff_continuousAt.mpr fun t =>
      (e.continuousAt_symm (hr t).1).comp r.continuous.continuousAt
  · rw [r.source,es]
  · intro t
    rw [eh, e.right_inv (hr t).1]

section Strip
variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {U : Strip K}
    (X : Bark U.R) {a b c : U.U}

abbrev At (a : U.U) := X.Leaf (U.atPoint a)

lemma at_z (x : X.At a) : x.1 X.z = a :=
  (X.leaf_A x _).trans (U.atPoint_z a)
lemma at_C (x : X.At a) (d) : x.1 (X.C d) = U.σ d :=
  (X.leaf_A x _).trans (U.atPoint_C a d)

def sway (p : Arc a b) : X.At a ≃ X.At b := (U.trail p).act _ X.rep

lemma sway_refl : X.sway (.refl a) = .refl _ := by rw [sway, U.trail_refl]; rfl
lemma sway_symm (p : Arc a b) : X.sway p.symm = (X.sway p).symm := by
  rw [sway,U.trail_symm]; rfl
lemma sway_trans (p : Arc a b) (q : Arc b c) :
    X.sway (p.trans q) = (X.sway p).trans (X.sway q) := by rw [sway,U.trail_trans]; rfl
lemma sway_spin (γ : Loop a) :
    X.sway (Loop.arc γ) = ((U.spin a γ).act _ X.rep).symm := rfl

/-- Branch evaluation on universal cover. -/
def rustle (x : X.At a) (u : Univ a) : X.S →+* ℂ :=
  (X.sway u.q x).1

lemma rustle_z (x : X.At a) (u) : X.rustle x u X.z = u.proj := X.at_z _
lemma rustle_C (x : X.At a) (u) (d) : X.rustle x u (X.C d) = U.σ d := X.at_C _ _
lemma rustle_A (x : X.At a) (u) r : X.rustle x u (X.A r) = U.atPoint u.proj r := X.leaf_A _ _

lemma rustle_smul (x : X.At a) (γ : Loop a) (u : Univ a) :
    X.rustle x (γ • u) = X.rustle (X.sway (Loop.arc γ) x) u := by
  change (X.sway ((Loop.arc γ).trans u.q) x).1 = _
  rw [sway_trans]; rfl

lemma continuous_rustle (x : X.At a) : Continuous (X.rustle x) := by
  apply continuous_def.mpr
  intro S hs u hu
  obtain ⟨V,hV,h⟩ := small_motion X.cov.top.isCoveringMap (X.sway u.q x)
    (S := S) (hs.mem_nhds hu)
  refine ⟨U.atPoint ⁻¹' V,U.continuous_atPoint.continuousAt hV,?_⟩
  intro b p hp
  change (X.sway (u.q.trans (.mk p)) x).1 ∈ S
  rw [X.sway_trans]
  exact h _ (p.map U.continuous_atPoint) hp

lemma analytic_rustle (x : X.At a) (u : ℂ → Univ a) (z)
    (hc : ContinuousAt u z)
    (ha : AnalyticAt ℂ (fun t => ((u t).proj : ℂ)) z)
    (s) : AnalyticAt ℂ (fun t => X.rustle x (u t) s) z :=
  X.analytic_at _ _ ((X.continuous_rustle x).continuousAt.comp hc)
    (fun d => analyticAt_const.congr (Eventually.of_forall fun _ => (X.rustle_C x _ d).symm))
    (by simpa only [Function.comp_def,rustle_z] using ha) s

lemma sway_hom (Y : Bark U.R) (φ : X.S →ₐ[U.R] Y.S)
    (p : Arc a b) (y : Y.At a) :
    (X.hom Y φ).app _ (Y.sway p y) = X.sway p ((X.hom Y φ).app _ y) :=
  (U.trail p).naturality (X.hom Y φ) _ _ _

lemma rustle_hom (Y : Bark U.R) (φ : X.S →ₐ[U.R] Y.S)
    (y : Y.At a) (u : Univ a) (s) :
    Y.rustle y u (φ s) = X.rustle ((X.hom Y φ).app _ y) u s :=
  congrArg (fun x : X.At u.proj => x.1 s) (X.sway_hom Y φ u.q y)

variable {V : Strip K} {Y : Bark V.R}
variable {X}

lemma Push.sway_pull {i : V.R →+* U.R} (P : Push i Y X)
    (f : C(U.U, V.U)) (h : ∀ a, (U.atPoint a).comp i = V.atPoint (f a))
    (p : Arc a b) (x : X.At a) :
    P.pull (h b) (X.sway p x) = Y.sway (p.map f) (P.pull (h a) x) := by
  have h₁ := (U.trail p).naturality P.iso.hom X.rep (Y.rep.bc i) x
  change _ = ((U.trail p).map i).act Y.web Y.rep _ at h₁
  rw [U.trail_map i f h, Trail.trans_act, Trail.trans_act, Trail.ofEq_act,
    Trail.ofEq_act] at h₁
  have e : (P.iso.hom.app _ (X.sway p x)).1 =
      (Y.web.cast (h b).symm (Y.sway (p.map f) (P.pull (h a) x))).1 :=
    congrArg Subtype.val h₁
  rw [Y.cast_val] at e
  apply Subtype.ext
  rw [P.pull_val]
  exact e

lemma Push.rustle_pull {i : V.R →+* U.R} (P : Push i Y X)
    (f : C(U.U, V.U)) (h : ∀ a, (U.atPoint a).comp i = V.atPoint (f a))
    {a' : V.U} (ha : a' = f a) (h' : (U.atPoint a).comp i = V.atPoint a')
    (x : X.At a) (u : Univ a) (s) :
    X.rustle x u (P.j s) =
      Y.rustle (P.pull h' x) ⟨_,(u.q.map f).cast ha rfl⟩ s := by
  subst a'
  have e : (u.q.map f).cast rfl rfl = u.q.map f := by
    generalize u.q.map f = p; induction p using Path.Homotopic.Quotient.ind; rfl
  rw [e]
  have ee := congrArg (fun y : Y.At (f u.proj) => y.1 s) (P.sway_pull f h u.q x)
  rw [P.pull_val] at ee
  exact ee

end Strip

section Tip
variable {B : Latch} (X : Bark B.R) (t : Tip B.U)

abbrev End := X.Leaf (B.probe t)
def breeze (x : X.End t) (w : ℂ) : X.S →+* ℂ := X.rustle x (t.mark w)

lemma breeze_z (x : X.End t) {w : ℂ} (hw : t.floor < w.im) :
    X.breeze t x w X.z = qexp w :=
  (X.rustle_z ..).trans (t.proj_mark hw)

lemma breeze_C (x : X.End t) (w) (a) :
    X.breeze t x w (X.C a) = B.σ a := X.rustle_C ..

lemma breeze_inj (w) : Function.Injective (fun x => X.breeze t x w) :=
  fun _ _ h => (X.sway (t.mark w).q).injective (Subtype.ext h)

/-- Backward-forward convention: spin is inverse monodromy. -/
def fan : Equiv.Perm (X.End t) := (B.spin t t.turn).act _ X.rep

lemma breeze_add (x : X.End t) {w : ℂ} (hw : t.floor < w.im) (n : ℤ) :
    X.breeze t x (w + n) = X.breeze t ((X.fan t ^ n)⁻¹ x) w := by
  rw [breeze,t.mark_add_int hw,X.rustle_smul,X.sway_spin]
  have e : (B.spin t (t.turn ^ n)).act _ X.rep = (X.fan t ^ n) :=
    map_zpow ((Trail.permHom _ X.rep).comp (B.spin t)) t.turn n
  rw [e]; rfl

lemma continuous_breeze (x : X.End t) {w : ℂ} (hw : t.floor < w.im) :
    ContinuousAt (X.breeze t x) w :=
  (X.continuous_rustle x).continuousAt.comp (t.continuousAt_mark hw)

variable {X} {e : ℕ+} {Y : Bark (B.root e).R}

lemma Push.breeze_root (P : Push (B.power e) X Y)
    (y : Y.End (t.root e)) (s : X.S) {w : ℂ} (hw : (t.root e).floor < w.im) :
    Y.breeze (t.root e) y w (P.j s) =
      X.breeze t (P.pull (B.probe_power t e) y) ((e:ℕ)*w) s := by
  rw [breeze,breeze,t.root_mark e hw]
  exact P.rustle_pull (B.powPoint e) (B.atPoint_power e) (t.root_base e).symm
    (B.probe_power t e) ..

lemma Push.fan_root (P : Push (B.power e) X Y) (y : Y.End (t.root e)) :
    P.pull (B.probe_power t e) (Y.fan (t.root e) y) =
      (X.fan t ^ (e:ℕ)) (P.pull (B.probe_power t e) y) := by
  have h := congrArg (X.web.cast (B.probe_power t e))
    (((B.root e).spin (t.root e) (t.root e).turn).naturality P.iso.hom Y.rep (X.rep.bc _) y)
  refine h.trans ?_
  change X.web.cast _ ((((B.root e).spin (t.root e) (t.root e).turn).map (B.power e)).act _ X.rep _) = _
  rw [B.spin_power]
  have h' := (Trail.ofEq (B.probe_power t e)).pull_act (B.spin t (t.turn ^ (e:ℕ))) X.rep
    (P.iso.hom.app _ y)
  have h'' : (B.spin t (t.turn ^ (e:ℕ))).act _ X.rep = (X.fan t ^ (e:ℕ)) :=
    map_pow ((Trail.permHom _ X.rep).comp (B.spin t)) t.turn _
  rw [Trail.ofEq_act, h''] at h'
  exact h'

end Tip

section Disk

variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {U : Strip K}
    (X : Bark U.R)

structure BudDisk (f : ℂ → X.S →+* ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  cont (w) : ‖w‖ < r → ContinuousAt f w
  const (w) : ‖w‖ < r → ∀ a, f w (X.C a) = f 0 (X.C a)
  coord (w) : ‖w‖ < r → f w X.z = f 0 X.z + w

variable {X} {f : ℂ → X.S →+* ℂ} {r : ℝ}

lemma BudDisk.bud (h : X.BudDisk f r) {w} (hw : ‖w‖ < r) : X.Bud f w := by
  have e : ∀ᶠ u in 𝓝 w, ‖u‖ < r := (isOpen_lt continuous_norm continuous_const).mem_nhds hw
  refine ⟨e.mono h.cont, e.mono fun u hu a => (h.const u hu a).trans (h.const w hw a).symm,
    e.mono fun u hu => ?_⟩
  rw [h.coord u hu,h.coord w hw]; ring

lemma BudDisk.zero (h : X.BudDisk f r) : X.Bud f 0 := h.bud (by simpa using h.pos)

open Metric
variable (X)

lemma exists_disk (x : X.S →+* ℂ) (hr : 0 < r)
    (h : ∀ w : ℂ, ‖w‖ < r → U.p.eval₂ (x.comp X.C) (x X.z + w) ≠ 0) :
    ∃ f, X.BudDisk f r ∧ f 0 = x := by
  let B := ball (0:ℂ) r
  let o : B := ⟨0, mem_ball_self hr⟩
  let g : B → U.R →+* ℂ := fun w =>
    U.eval _ _ (Ne.isUnit (h w (mem_ball_zero_iff.mp w.2)))
  have cg : Continuous g := by
    rw [continuous_ringHom_iff]
    intro s; apply continuous_iff_continuousAt.mpr
    intro w
    exact U.continuous_hom (f := g)
      (by intro; simp only [g, Strip.eval_C]; fun_prop)
      (by simp only [g, Strip.eval_z]; fun_prop) s
  have hg : x.comp X.A = g o := by
    apply U.ext
    · intro; rw [Strip.eval_C]; rfl
    · rw [Strip.eval_z, show (o:ℂ) = 0 from rfl, add_zero]; rfl
  have : ContractibleSpace B := (convex_ball ..).contractibleSpace ⟨o,o.2⟩
  have : LocallyPathConnectedSpace B := (convex_ball ..).locallyPathConnectedSpace
  obtain ⟨l,⟨el,hl⟩,-⟩ := X.cov.top.isCoveringMap.existsUnique_continuousMap_lifts ⟨g,cg⟩ o x hg
  classical
  let f := fun w => if hw : w ∈ B then l ⟨w,hw⟩ else x
  have ef : f 0 = x := (_root_.dite_eq_left o.2).trans el
  have hf {w} (hw : w ∈ B) : (f w).comp X.A = g ⟨w,hw⟩ := by
    unfold f; rw [_root_.dite_eq_left hw]; exact congrFun hl _
  have cf : ContinuousOn f B := _root_.continuousOn_iff_continuous_domRestrict.mpr
    (l.continuous.congr fun w => (show f w = l w from _root_.dite_eq_left w.2).symm)
  refine ⟨f,⟨hr,fun w hw => cf.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw)),?_,?_⟩,ef⟩
  · intro w hw a; rw [ef]
    change ((f w).comp X.A) (U.C a) = _
    rw [hf (mem_ball_zero_iff.mpr hw), Strip.eval_C]; rfl
  · intro w hw; rw [ef]
    change ((f w).comp X.A) U.z = _
    rw [hf (mem_ball_zero_iff.mpr hw), Strip.eval_z]

lemma exists_disk_at {a : U.U} (x : X.At a) (hr : 0 < r)
    (h : ∀ w : ℂ, ‖w‖ < r → (a:ℂ) + w ∈ U.U) :
    ∃ f, X.BudDisk f r ∧ f 0 = x.1 := by
  refine X.exists_disk _ hr fun w hw => ?_
  rw [show x.1.comp X.C = U.σ from RingHom.ext (X.at_C x), X.at_z]
  exact h w hw

variable {X}

/-- Sway the initial leaf along any path within the disk. -/
lemma BudDisk.along (h : X.BudDisk f r) {a b : U.U} (x : X.At a) (e : f 0 = x.1)
    (p : Path a b) (hp : ∀ t, ‖(p t : ℂ) - a‖ < r) :
    (X.sway (.mk p) x).1 = f ((b:ℂ) - a) := by
  let w (t) := (p t : ℂ) - a
  have cw : Continuous w := by fun_prop
  suffices (X.sway (.mk p) x).1 = f (w 1) by simpa [w] using this
  refine lift_end X.cov.top.isCoveringMap x (p.map U.continuous_atPoint) (f ∘ w)
    (continuous_iff_continuousAt.mpr fun t => (h.cont (w t) (hp t)).comp cw.continuousAt)
    (by simpa [w]) ?_
  intro t
  apply U.ext
  · intro c
    change f (w t) (X.C c) = U.atPoint (p t) _
    rw [h.const _ (hp t), e, X.at_C, Strip.atPoint_C]
  · change f (w t) X.z = U.atPoint (p t) _
    rw [h.coord _ (hp t), e, X.at_z, Strip.atPoint_z]
    ring

end Disk

section Plus

variable {B : Latch} (X : Bark B.A) (t : Tip B.U)

abbrev Heart := X.At B.zero

lemma exists_disk_zero (x : X.Heart) :
    ∃ f, X.BudDisk f t.radius ∧ f 0 = x.1 :=
  X.exists_disk_at x t.radius_pos fun w hw => by simpa using t.disk_mem hw

variable {X} {Y : Bark B.R}

namespace Push

/-- Match leaves via central ray. -/
def meet (P : Push B.delete X Y) : X.Heart ≃ Y.End t :=
  (X.sway (.mk t.ray)).trans (P.pull (B.atPoint_delete t.base)).symm

lemma meet_cross (P : Push B.delete X Y) (x) :
    P.iso.hom.app _ (P.meet t x) = B.crossFiber t X.web x := by
  have h : P.pull (B.atPoint_delete t.base) (P.meet t x) = X.sway (.mk t.ray) x :=
    Equiv.apply_symm_apply ..
  apply Subtype.ext
  erw [Latch.crossFiber, Equiv.trans_apply, X.cast_val (B.atPoint_delete t.base).symm]
  exact (P.pull_val (B.atPoint_delete t.base) _).symm.trans (congrArg Subtype.val h)

lemma breeze_meet (P : Push B.delete X Y) (x : X.Heart)
    {f} (h : X.BudDisk f t.radius) (e : f 0 = x.1)
    {w : ℂ} (hw : t.floor < w.im) (s : X.S) :
    Y.breeze t (P.meet t x) w (P.j s) = f (qexp w) s := by
  have hm : P.pull (B.atPoint_delete t.base) (P.meet t x) = X.sway (.mk t.ray) x :=
    Equiv.apply_symm_apply ..
  have hs := P.sway_pull B.incl B.atPoint_delete (t.mark w).q (P.meet t x)
  erw [hm] at hs
  rw [← Equiv.trans_apply (X.sway (.mk t.ray)),← X.sway_trans,t.mark_fill hw] at hs
  have hp := h.along x e (t.radial (t.incl_mark_mem hw)) fun u => by
    rw [Latch.coe_zero,sub_zero]; exact t.radial_mem _ u
  rw [← hs, P.pull_val, Latch.coe_zero, sub_zero,
    show (B.incl (t.mark w).proj : ℂ) = qexp w from t.proj_mark hw] at hp
  exact DFunLike.congr_fun hp s

end Push
end Plus

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Bark
