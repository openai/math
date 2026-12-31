module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.System
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Extension

/-!
# Linear operators

Some gauge operator toolkit for the Render system.

* `LinOn p f`: linear on the space.
* `BoundOp p q f`: also bounded.
* Neumann inversion (`Resolves`).
* SmoothNear over a compact family.
* Extension, dilation and local compactness lemmas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl Filter Set
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped ModuleShortcut

/-!
Optional instance cache (`open scoped ...`) for the fixed system spaces.
Use with the same instance setup as above. This can save elaboration time
when working heavily with gauges on these tuples (and isn't intended for
more general use). Instances are reducible aliases.
-/

namespace SystemCache

local macro "stashSystem " T:term : command =>
  `(
    @[reducible] scoped instance (priority := 1002) : AddCommGroup $T := by infer_instance
    @[reducible] scoped instance (priority := 1002) : Module ℝ $T := by infer_instance
    @[reducible] scoped instance (priority := 1002) : Dilate $T := by infer_instance
    @[reducible] scoped instance (priority := 1002) : TopologicalSpace $T := by infer_instance)

stashSystem Tensor
stashSystem Launch
stashSystem VField
stashSystem BlockField
stashSystem Seed
stashSystem Data
stashSystem Ctrl
stashSystem Force

end SystemCache

open scoped SystemCache

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
variable {p p' : Gauge E} {q q' : Gauge F} {r : Gauge G}
variable {x y : E} {f : E → F}

structure LinOn (p : Gauge E) (f : E → F) : Prop where
  src : p.Valid
  add ⦃x y : E⦄ : p.mem x → p.mem y → f (x + y) = f x + f y
  smul (a : ℝ) ⦃x : E⦄ : p.mem x → f (a • x) = a • f x

structure BoundOp (p : Gauge E) (q : Gauge F) (f : E → F) : Prop extends LinOn p f where
  tgt : q.Valid
  op : (p.op q).mem f

namespace LinOn

theorem linear (hp : p.Valid) (f : E →ₗ[ℝ] F) : LinOn p f :=
  ⟨hp, fun _ _ _ _ => map_add .., fun _ _ _ => map_smul ..⟩

variable (h : LinOn p f)
include h

theorem zero : f 0 = 0 := by simpa using h.smul 0 h.src.zero_mem

theorem neg (hx : p.mem x) : f (-x) = -f x := by simpa using h.smul (-1) hx

theorem sub (hx : p.mem x) (hy : p.mem y) : f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, h.add hx (h.src.neg_mem hy), h.neg hy, sub_eq_add_neg]

theorem extension : ∃ L : E →ₗ[ℝ] F, ∀ ⦃x⦄, p.mem x → L x = f x := by
  let f' : h.src.dom →ₗ[ℝ] F := {
    toFun x := f x
    map_add' x y := h.add x.2 y.2
    map_smul' a x := h.smul a x.2
  }
  obtain ⟨L, hL⟩ := f'.exists_extend
  exact ⟨L, fun x hx => LinearMap.congr_fun hL (⟨x, hx⟩ : h.src.dom)⟩

theorem congr {g : E → F} (he : ∀ x, p.mem x → f x = g x) : LinOn p g where
  src := h.src
  add x y hx hy := by rw [← he _ (h.src.add_mem hx hy), ← he _ hx, ← he _ hy, h.add hx hy]
  smul a x hx := by rw [← he _ (h.src.smul_mem a hx), ← he _ hx, h.smul a hx]

theorem pre (hp : p'.Valid) (hi : ∀ ⦃x⦄, p'.mem x → p.mem x) :
    LinOn p' f :=
  ⟨hp, fun _ _ hx hy => h.add (hi hx) (hi hy), fun a _ hx => h.smul a (hi hx)⟩

theorem pair {g : E → G} (hg : LinOn p g) :
    LinOn p (fun x => (f x, g x)) where
  src := h.src
  add _ _ hx hy := Prod.ext (h.add hx hy) (hg.add hx hy)
  smul a _ hx := Prod.ext (h.smul a hx) (hg.smul a hx)

theorem sum {ι : Type*} {u : ι → E} {s : Finset ι} (hu : ∀ i ∈ s, p.mem (u i)) :
    f (∑ i ∈ s, u i) = ∑ i ∈ s, f (u i) := by
  obtain ⟨L, hL⟩ := h.extension
  rw [← hL (h.src.dom.sum_mem hu), map_sum]
  exact Finset.sum_congr rfl fun i hi => hL (hu i hi)

theorem map_cscale (z : ℂ) {u : Fin 2 → E} (hu : ∀ i, p.mem (u i)) (i : Fin 2) :
    f (cscale z u i) = cscale z (fun j => f (u j)) i := by
  simp only [cscale]
  change f (∑ j, cscaleMat z i j • u j) = ∑ j, cscaleMat z i j • f (u j)
  rw [h.sum (fun j _ => h.src.smul_mem _ (hu j))]
  exact Finset.sum_congr rfl fun j _ => h.smul _ (hu j)

theorem twist [Dilate E] [Dilate F] {n : ℕ} {z : Circle} {u : Fin 2 → E}
    (hu : ∀ i, p.mem (u i)) (ht : LoopTwist n z u)
    (he : ∀ i, f (scroll n (u i)) = scroll n (f (u i))) :
    LoopTwist n z (fun i => f (u i)) := by
  intro i
  rw [← he, ht.eq, h.map_cscale _ hu]

end LinOn

namespace BoundOp

theorem linear (hp : p.Valid) (hq : q.Valid) (L : E →ₗ[ℝ] F) (h : (p.op q).mem L) :
    BoundOp p q L :=
  ⟨.linear hp L, hq, h⟩

theorem of_ball (hp : p.Valid) (hq : q.Valid) (L : E →ₗ[ℝ] F)
    (h : ∀ x r, p x r → q (L x) r) : BoundOp p q L :=
  linear hp hq L ⟨1, zero_le_one, fun x r hx => by simpa only [one_mul] using h x r hx⟩

theorem fst (hp : p.Valid) (hq : q.Valid) : BoundOp (p.prod q) p Prod.fst :=
  of_ball (hp.prod hq) hp (LinearMap.fst ..) fun _ _ h => h.1

theorem snd (hp : p.Valid) (hq : q.Valid) : BoundOp (p.prod q) q Prod.snd :=
  of_ball (hp.prod hq) hq (LinearMap.snd ..) fun _ _ h => h.2

theorem of_drop (h : Drop p p') : BoundOp p p' id :=
  linear h.src h.tgt LinearMap.id h.op

theorem of_near (hf : LinOn p f) (hq : q.Valid) {r : ℝ}
    (h : ∀ᶠ x in p.around 0, q (f x) r) :
    BoundOp p q f := by
  obtain ⟨δ, hδ, hd⟩ := hf.src.around_iff.mp h
  refine ⟨hf, hq, |δ⁻¹| * r, Gauge.op_of_unit hf.src hq hf.smul ?_⟩
  intro x hx
  have h := hd (δ • x) (by simpa [abs_of_pos hδ] using hf.src.smul δ hx)
  simpa only [hf.smul δ ⟨_, hx⟩, inv_smul_smul₀ hδ.ne'] using hq.smul δ⁻¹ h

variable (h : BoundOp p q f)
include h

theorem mem (hx : p.mem x) : q.mem (f x) := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨_, hm⟩ := h.op
  exact ⟨_, hm.2 hx⟩

theorem bound : ∃ C : ℝ, 0 < C ∧ ∀ ⦃x r⦄, p x r → q (f x) (C * r) := by
  obtain ⟨C, hC⟩ := h.op
  have h' := (h.src.op h.tgt).mono hC (lt_add_one C).le
  exact ⟨C + 1, hC.1.trans_lt (lt_add_one _), h'.2⟩

theorem congr {g : E → F} (he : ∀ x, p.mem x → f x = g x) : BoundOp p q g := by
  obtain ⟨C, hC, hh⟩ := h.op
  exact ⟨h.toLinOn.congr he, h.tgt, C, hC, fun _ _ hx => he _ ⟨_, hx⟩ ▸ hh hx⟩

theorem smoothNear (hx : p.mem x) (d : ℕ) : p.SmoothNear q d f x := by
  obtain ⟨L, hL⟩ := h.extension
  refine (Gauge.SmoothNear.linear h.src h.tgt hx L (h.congr (fun _ hx => (hL hx).symm)).op).congr ?_
  exact (h.src.around_mem hx).mono fun _ hy => hL hy

theorem around (hx : p.mem x) : Tendsto f (p.around x) (q.around (f x)) :=
  (h.smoothNear hx 1).around le_rfl

theorem tendsto {ι : Type*} {l : Filter ι} {g : ι → E} (hx : p.mem x) (hg : p.Tendsto g l x) :
    q.Tendsto (f ∘ g) l (f x) :=
  (h.smoothNear hx 1).tendsto le_rfl hg

theorem pair {g : E → G} (hg : BoundOp p r g) :
    BoundOp p (q.prod r) (fun x => (f x, g x)) := by
  obtain ⟨C, hC⟩ := h.op
  obtain ⟨D, hD⟩ := hg.op
  have hC' := (h.src.op h.tgt).mono hC (le_max_left C D)
  have hD' := (hg.src.op hg.tgt).mono hD (le_max_right C D)
  exact ⟨h.toLinOn.pair hg.toLinOn, h.tgt.prod hg.tgt, max C D, hC'.1,
    fun _ _ hx => ⟨hC'.2 hx, hD'.2 hx⟩⟩

theorem comp {g : G → E} (hg : BoundOp r p g) : BoundOp r q (fun x => f (g x)) where
  src := hg.src
  tgt := h.tgt
  add x y hx hy := by rw [hg.add hx hy, h.add (hg.mem hx) (hg.mem hy)]
  smul a x hx := by rw [hg.smul a hx, h.smul a (hg.mem hx)]
  op := by
    obtain ⟨_, h'⟩ := h.op
    obtain ⟨_, hg'⟩ := hg.op
    exact ⟨_, Gauge.op_comp h' hg'⟩

theorem pre (d : Drop p' p) : BoundOp p' q f := h.comp (of_drop d)

theorem post (d : Drop q q') : BoundOp p q' f := (of_drop d).comp h

theorem prod {H : Type*} [AddCommGroup H] [Module ℝ H] {s : Gauge H} {g : G → H}
    (hg : BoundOp r s g) : BoundOp (p.prod r) (q.prod s) (Prod.map f g) :=
  (h.comp (fst h.src hg.src)).pair (hg.comp (snd h.src hg.src))

theorem restrict {s : E → Prop} {t : F → Prop}
    (hp : (p.pullOn s id).Valid) (hq : (q.pullOn t id).Valid)
    (hf : ∀ x, p.mem x → s x → t (f x)) :
    BoundOp (p.pullOn s id) (q.pullOn t id) f := by
  obtain ⟨C, hC⟩ := h.op
  exact ⟨h.toLinOn.pre hp (fun _ hx => (mem_restrict.mp hx).2), hq, C, hC.1,
    fun x _ hx => ⟨hf x ⟨_, hx.2⟩ hx.1, hC.2 hx.2⟩⟩

open Ultra

theorem gbound {B : Budget} {R : Hy ℝ → Hy ℝ → Prop} [GRel R B] {x : Hy E} {a : Hy ℝ}
    (hx : GBound R p x a) : GBound R q (f x) a := by
  obtain ⟨C, _, hC⟩ := h.bound
  obtain ⟨s, hs, hs'⟩ := hx
  exact ⟨C * s, hs.mono (fun hs => hC hs), GRel.pre (B.of_bound (.const_mul C (.refl _))) hs'⟩

end BoundOp

section Weight

variable {δ : ℝ}

theorem drop_mix_left (hp : p.Valid) (hp' : p'.Valid) :
    Drop (mixG δ p p') p :=
  .of_ball (mixG_valid hp hp') hp (fun _ _ h => h.1)

theorem drop_mix_right (hp : p.Valid) (hp' : p'.Valid) (hd : 0 < δ) :
    Drop (mixG δ p p') p' :=
  ⟨mixG_valid hp hp', hp', δ⁻¹, inv_pos.mpr hd, fun _ _ h => by
    rw [← div_eq_inv_mul]
    exact ((mixG_ball_div hp' hd).mp h).2⟩

theorem Drop.to_mix (h : Drop p' p) (δ : ℝ) :
    Drop p' (mixG δ p p') where
  src := h.src
  tgt := mixG_valid h.tgt h.src
  bound := by
    obtain ⟨C, hC, hb⟩ := h.bound
    refine ⟨max C |δ|, lt_max_of_lt_left hC, fun _ _ hx =>
      ⟨h.tgt.mono (hb _ _ hx) ?_, h.src.mono (h.src.smul δ hx) ?_⟩⟩
    · exact mul_le_mul_of_nonneg_right (le_max_left ..) (h.src.nonneg hx)
    · exact mul_le_mul_of_nonneg_right (le_max_right ..) (h.src.nonneg hx)

theorem Gate.ball_mix (h : Gate p' p) (hd : |δ| ≤ 1) {b : ℝ} (hx : p' x b) :
    Render.mixG δ p p' x b :=
  ⟨h.ball hx, h.src.mono (h.src.smul δ hx) (mul_le_of_le_one_left (h.src.nonneg hx) hd)⟩

end Weight

/-! ## Neumann argument

We only use contraction by 1/2 or better. A priori bound also works
in weaker spaces, without assuming the operator defined there. -/

theorem bound_of_friction (hp : p.Valid) {e : E → E} (hx : p.mem x)
    (he : ∀ ⦃r⦄, p x r → p (e x) (1 / 2 * r)) {r : ℝ} (hy : p (x - e x) r) :
    p x (2 * r) := by
  have ha := hp.add hy (he (hp.self hx))
  rw [sub_add_cancel] at ha
  exact hp.mono (hp.self hx) (by linarith [hp.norm_le ha])

structure Friction (p : Gauge E) (e : E → E) : Prop extends LinOn p e where
  bound ⦃x : E⦄ ⦃r : ℝ⦄ : p x r → p (e x) (1 / 2 * r)

variable {e : E → E}

namespace Friction
variable (h : Friction p e)
include h

theorem op : BoundOp p p e :=
  ⟨h.toLinOn, h.src, 1 / 2, by norm_num, h.bound⟩

theorem mem (hx : p.mem x) : p.mem (e x) := h.op.mem hx

theorem injective (hs : p.Separated) (hx : p.mem x) (hy : p.mem y)
    (he : x - e x = y - e y) : x = y := by
  have ht : x - y - e (x - y) = 0 := by rw [h.sub hx hy, sub_sub_sub_comm, he, sub_self]
  apply sub_eq_zero.mp
  apply hs
  simpa only [mul_zero] using bound_of_friction h.src (h.src.sub_mem hx hy)
    (e := e) (fun _ hxy => h.bound hxy)
    (r := 0) (by rw [ht]; exact h.src.zero)

theorem surjective (hc : p.Complete) (hs : p.Separated) (hx : p.mem x) :
    ∃ y, p.mem y ∧ y - e y = x := by
  obtain ⟨r, hr⟩ := hx
  obtain ⟨y, hy, hfix⟩ := h.src.contraction hc (g := fun y => e y + x) (c := 1 / 2) (R := 2 * r)
    (by norm_num) (by norm_num)
    (by rw [h.zero, zero_add, show (1 - 1 / 2) * (2 * r) = r by ring]; exact hr)
    (fun y z _ hy hz hyz => by
      rw [add_sub_add_right_eq_sub, ← h.sub ⟨_, hy⟩ ⟨_, hz⟩]
      exact h.bound hyz)
  exact ⟨y, ⟨_, hy⟩, by rw [← sub_eq_zero, sub_sub]; exact hs hfix⟩

end Friction

structure Resolves (p : Gauge E) (e : E → E) (R : E →ₗ[ℝ] E) : Prop extends Friction p e where
  separated : p.Separated
  mem ⦃x : E⦄ : p.mem x → p.mem (R x)
  eqn ⦃x : E⦄ : p.mem x → R x - e (R x) = x

theorem Friction.resolves (h : Friction p e) (hc : p.Complete) (hs : p.Separated) :
    ∃ R, Resolves p e R := by
  choose! R hm he using fun x hx => h.surjective hc hs (x := x) hx
  have hR : LinOn p R := {
    src := h.src
    add x y hx hy := by
      have hxy := h.src.add_mem hx hy
      apply h.injective hs (hm _ hxy) (h.src.add_mem (hm _ hx) (hm _ hy))
      rw [h.add (hm _ hx) (hm _ hy), add_sub_add_comm, he _ hx, he _ hy, he _ hxy]
    smul a x hx := by
      have hax := h.src.smul_mem a hx
      apply h.injective hs (hm _ hax) (h.src.smul_mem _ (hm _ hx))
      rw [h.smul _ (hm _ hx), ← smul_sub, he _ hx, he _ hax]
  }
  obtain ⟨L, hL⟩ := hR.extension
  exact ⟨L, h, hs,
    fun _ hx => by rw [hL hx]; exact hm _ hx,
    fun _ hx => by rw [hL hx]; exact he _ hx⟩

namespace Resolves
variable {R : E →ₗ[ℝ] E} (h : Resolves p e R)
include h

theorem bound_two {r} (hx : p x r) : p (R x) (2 * r) := by
  have hx' : p.mem x := ⟨_, hx⟩
  apply bound_of_friction h.src (e := e) (h.mem hx') (fun _ h' => h.bound h')
  rwa [h.eqn hx']

theorem unique (hy : p.mem y) (he : y - e y = x) : R x = y := by
  have hx : p.mem x := he ▸ h.src.sub_mem hy (h.toFriction.mem hy)
  exact h.injective h.separated (h.mem hx) hy ((h.eqn hx).trans he.symm)

theorem comm (L : E →ₗ[ℝ] E) (hm : ∀ x, p.mem x → p.mem (L x))
    (he : ∀ x, p.mem x → e (L x) = L (e x)) (hx : p.mem x) :
    R (L x) = L (R x) := by
  apply h.unique (hm _ (h.mem hx))
  rw [he _ (h.mem hx), ← map_sub, h.eqn hx]

theorem sub_eq (hy : p.mem y) : R x - y = R (x - (y - e y)) := by
  rw [map_sub, h.unique hy rfl]

end Resolves

/-! ## Smooth near a compact family -/

variable {K : Set E}

omit [Module ℝ E] [Module ℝ F] in
theorem compact_image_around (hc : p.Compact K)
    (hm : ∀ x ∈ K, q.mem (f x))
    (ht : ∀ x ∈ K, Tendsto f (p.around x) (q.around (f x))) :
    q.Compact (f '' K) := by
  apply Gauge.compact_image_of_limits hm
  intro u hu
  obtain ⟨x, hx, hx'⟩ := hc.limit_id u hu
  exact ⟨x, hx, Gauge.tendsto_around_iff.mp ((ht _ hx).comp hx'.around)⟩

omit [Module ℝ E] in
/-- Uniformize any predicate with loose radius parameters. -/
theorem compact_uniform (hc : p.Compact K) (P : E → ℝ → ℝ → Prop)
    (h : ∀ x ∈ K, ∃ δ > 0, ∃ C : ℝ, ∀ᶠ y in p.around x, y ∈ K →
      ∀ δ' ≤ δ, ∀ C' ≥ C, P y δ' C') :
    ∃ δ > 0, ∃ C > 0, ∀ x ∈ K, P x δ C := by
  by_contra! hn
  let u : Ultrafilter ℝ := Ultrafilter.of atTop
  have ht : (u : Filter ℝ) ≤ atTop := Ultrafilter.of_le _
  have hb : ∀ᶠ t in (u : Filter ℝ), ∃ x ∈ K, ¬P x t⁻¹ t := by
    filter_upwards [ht (eventually_gt_atTop 0)] with t ht
    exact hn t⁻¹ (inv_pos.mpr ht) t ht
  obtain ⟨a, ha⟩ := eventually_iff_exists_mem.mp hb
  choose! y hy hny using ha.2
  obtain ⟨x, hx, hxy⟩ := hc.lim (u := u) (f := y) (mem_of_superset ha.1 (fun t ht => hy t ht))
  obtain ⟨δ, hδ, C, hP⟩ := h _ hx
  obtain ⟨t, hta, htP, htC, htδ⟩ :=
    (((show ∀ᶠ t in (u : Filter ℝ), t ∈ a from ha.1).and
      ((hxy.around.eventually hP).and
        (((eventually_ge_atTop C).filter_mono ht).and
         ((eventually_ge_atTop δ⁻¹).filter_mono ht))))).exists
  have htd : t⁻¹ ≤ δ := by simpa using inv_anti₀ (inv_pos.mpr hδ) htδ
  exact hny t hta (htP (hy t hta) _ htd _ htC)

theorem uniform_around (hp : p.Valid) (hc : p.Compact K) {P : E → Prop}
    (h : ∀ x ∈ K, ∀ᶠ y in p.around x, P y) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y, p (y - x) δ → P y := by
  obtain ⟨δ, hδ, _, _, hh⟩ := compact_uniform hc (fun x d _ => ∀ y, p (y - x) d → P y) (by
    intro x hx
    obtain ⟨δ, hδ, hh⟩ := hp.around_iff.mp (h _ hx)
    refine ⟨δ / 2, half_pos hδ, 0, ?_⟩
    filter_upwards [hp.around_ball (half_pos hδ)] with z hz _ δ' hδ' _ _ y hy
    apply hh
    simpa only [sub_add_sub_cancel, add_halves] using hp.add (hp.mono hy hδ') hz)
  exact ⟨δ, hδ, hh⟩

theorem compact_smooth (hp : p.Valid) (hq : q.Valid) (hc : p.Compact K) {d : ℕ}
    (hd : 1 ≤ d) (h : ∀ x ∈ K, p.SmoothNear q d f x) :
    q.Compact (f '' K) ∧
    ∃ C > (0 : ℝ), ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → ∀ ⦃r⦄,
      p (x - y) r → q (f x - f y) (C * r) := by
  have hf := compact_image_around hc (fun _ hx => (h _ hx).apply_mem)
    (fun _ hx => (h _ hx).around hd)
  obtain ⟨M, hM⟩ := hf.bound hq
  obtain ⟨δ, hδ, C, hC, hh⟩ := compact_uniform hc
    (fun y δ C => ∀ x r, r ≤ δ → p (x - y) r → q (f x - f y) (C * r)) (by
      intro z hz
      obtain ⟨δ, hδ, C, _, hC⟩ := (h z hz).lip hd
      refine ⟨δ / 2, half_pos hδ, C, ?_⟩
      filter_upwards [hp.around_ball (half_pos hδ)] with y hy _ _ hd' _ hC' x r hr hxy
      have hx : p (x - z) δ := by
        simpa only [sub_add_sub_cancel, add_halves] using hp.add (hp.mono hxy (hr.trans hd')) hy
      exact hq.mono (hC y x (hp.mono hy (half_le_self hδ.le)) hx r hxy)
        (mul_le_mul_of_nonneg_right hC' (hp.nonneg hxy)))
  refine ⟨hf, max C ((M + M) / δ), lt_max_of_lt_left hC, fun x hx y hy r hr => ?_⟩
  rcases le_total r δ with h' | h'
  · exact hq.mono (hh _ hy _ r h' hr) (mul_le_mul_of_nonneg_right (le_max_left ..) (hp.nonneg hr))
  · apply hq.mono (hq.sub (hM _ ⟨x, hx, rfl⟩) (hM _ ⟨y, hy, rfl⟩))
    exact le_trans ((div_le_iff₀ hδ).mp (le_max_right C _))
      (mul_le_mul_of_nonneg_left h' (lt_max_of_lt_left hC).le)

/-! ## Extensions -/

/-- Project onto cap stresses through order `N`. -/
def toCap (α : ℝ) (N : ℕ) : (V 4 → E) →ₗ[ℝ] V 4 → E :=
  LinearMap.id - extend α N

theorem toCap_apply (α : ℝ) (N : ℕ) (u : V 4 → E) :
    toCap α N u = u - extend α N u := rfl

variable {α a : ℝ} {k l n N : ℕ}

theorem toCap_cap (ha : α < 1) (u : V 4 → E) : Cap α (toCap α N u) :=
  cap_sub_extend _ ha

theorem toCap_dilate (ha : 0 < a) (u : V 4 → E) :
    toCap α N (dilate a u) = dilate a (toCap α N u) := by
  rw [toCap_apply, toCap_apply, extend_dilate _ ha, map_sub]

theorem continuous_toCap [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E] :
    Continuous (toCap (E := E) α N) :=
  continuous_id.sub extend_continuous

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem extend_boundOp (ha : α ∈ Ioo 0 1) (hk : k ≤ N) :
    BoundOp (cdGauge k) (cdGauge k) (extend (E := H) α N) :=
  .linear (cdGauge_valid _) (cdGauge_valid _) _ (extend_op ha hk)

theorem toCap_boundOp (ha : α ∈ Ioo 0 1) (hk : k ≤ N) :
    BoundOp (cdGauge k) (capG α (cdGauge k)) (toCap (E := H) α N) := by
  obtain ⟨C, hC, h⟩ := extend_op (E := H) ha hk
  refine .linear (cdGauge_valid _) (capG_valid (cdGauge_valid _)) _ ⟨1 + C, by positivity, ?_⟩
  intro u r hu
  rw [add_mul, one_mul]
  exact ⟨toCap_cap ha.2 _, (cdGauge_valid _).sub hu (h hu)⟩

theorem Cap.toCap_eq {u : V 4 → H} (hc : Cap α u) (ha : α ∈ Ioo 0 1)
    {k : WithTop ℕ∞} (hu : IsCd k u) :
    toCap α N u = u := by
  rw [toCap_apply, (extend_zero_iff ha hu).mpr hc, sub_zero]

namespace Gas

theorem pack_boundOp (hl : l ≠ 0) :
    BoundOp (phaseGauge l k) (cdGauge k) (pack (n := n)) := by
  obtain ⟨C, hC, h⟩ := pack_bound n k l hl
  exact .linear phaseGauge_valid (cdGauge_valid _) _ ⟨C, hC.le, fun _ _ hu => h hu⟩

theorem unpack_boundOp (hl : l ≠ 0) :
    BoundOp (cdGauge k) (phaseGauge l k) (unpack (n := n) l) := by
  obtain ⟨C, hC, h⟩ := unpack_bound n k l hl
  exact .linear (cdGauge_valid _) phaseGauge_valid _ ⟨C, hC.le, fun _ _ hu => h hu⟩

theorem continuous_pack : Continuous (pack (n := n)) := by
  refine continuous_pi fun z => ?_
  simp only [pack_apply]
  fun_prop

theorem continuous_unpack : Continuous (unpack (n := n) l) := by
  refine continuous_pi fun x => continuous_pi fun p => ?_
  simp only [unpack_apply]
  fun_prop

theorem unpack_pack_of_mem {F : Phase n} (h : (phaseGauge l k).mem F) :
    unpack l (pack F) = F :=
  let ⟨_, hF⟩ := h; unpack_pack hF.1.at_zero hF.1.profile

end Gas

/-! ## Dilation of classical scales -/

def Scales [Dilate E] (p : Gauge E) : Prop :=
  ∀ ⦃a : ℝ⦄, 0 < a → ∀ ⦃x r⦄, p x r → p (dilate a x) r

namespace Scales

section
variable [Dilate E] [Dilate F] (h : Scales p)
include h

theorem mem (ha : 0 < a) (hx : p.mem x) : p.mem (dilate a x) :=
  let ⟨_, hx'⟩ := hx; ⟨_, h ha hx'⟩

theorem prod (hq : Scales q) : Scales (p.prod q) :=
  fun _ ha _ _ h' => ⟨h ha h'.1, hq ha h'.2⟩

end

theorem capG {p : Gauge (V 4 → E)} (h : Scales p) : Scales (capG α p) :=
  fun _ ha _ _ h' => ⟨h'.1.dilate ha, h ha h'.2⟩

end Scales

theorem cdGauge_scales : Scales (cdGauge (n := n) (E := H) k) :=
  fun _ ha _ _ h => cdBall_dilate ha h

theorem Gas.phaseGauge_scales : Scales (phaseGauge (n := n) l k) :=
  fun _ ha _ _ h => PhaseBall.dilate h ha

variable {c : Mode}

theorem launchC_scales : Scales (launchC c k) :=
  fun _ ha _ _ h => ⟨fun hc => by rw [h.1 hc, map_zero], Gas.phaseGauge_scales ha h.2⟩

theorem seedC_scales : Scales (seedC c k) :=
  cdGauge_scales.prod launchC_scales

theorem dataC_scales : Scales (dataC c k) :=
  seedC_scales.prod (cdGauge_scales.capG.prod cdGauge_scales)

theorem ctrlC_scales : Scales (ctrlC c k) :=
  seedC_scales.prod (cdGauge_scales.capG.prod cdGauge_scales)

theorem forceC_scales : Scales (forceC c k) :=
  cdGauge_scales.prod cdGauge_scales.capG

/-! ## Local compactness -/

open Ultra

variable [Dilate E] [Dilate F] [TopologicalSpace E] [TopologicalSpace F]

/-- Bounded sequences admit local shadows; if every shift has zero shadow
they vanish globally (both with a step down in regularity). -/
structure LocalPair (p p' : Gauge E) : Prop where
  src : p.Valid
  tgt : p'.Valid
  extract {x : Hy E} : x ≲g[p] 1 → ∃ a, p'.mem a ∧ Near (𝓝 a) x
  vanish {x : Hy E} : x ≲g[p] 1 → (∀ i : Hy ℤ, Near (𝓝 0) (scroll i x)) → x ≺₀g[p'] 1

namespace LocalPair

variable (h : LocalPair p p')
include h

theorem prod (g : LocalPair q q') : LocalPair (p.prod q) (p'.prod q') where
  src := h.src.prod g.src
  tgt := h.tgt.prod g.tgt
  extract {x} hx := by
    obtain ⟨h₁, h₂⟩ := (h.src.evValid.prod_iff g.src.evValid).mp hx
    obtain ⟨a, ha, na⟩ := h.extract h₁
    obtain ⟨b, hb, nb⟩ := g.extract h₂
    exact ⟨(a, b), (mem_prod h.tgt g.tgt).mpr ⟨ha, hb⟩, na.tendsto.prodMk_nhds nb.tendsto⟩
  vanish hx hv := by
    obtain ⟨h₁, h₂⟩ := (h.src.evValid.prod_iff g.src.evValid).mp hx
    exact (h.tgt.evValid.prod_iff g.tgt.evValid).mpr
      ⟨h.vanish h₁ (fun i => (hv i).map continuous_fst.continuousAt),
       g.vanish h₂ (fun i => (hv i).map continuous_snd.continuousAt)⟩

theorem restrict {s : E → Prop} (hc : IsClosed {x | s x})
    (hp : (p.pullOn s id).Valid) (hp' : (p'.pullOn s id).Valid) :
    LocalPair (p.pullOn s id) (p'.pullOn s id) where
  src := hp
  tgt := hp'
  extract hx := by
    obtain ⟨hs, hx'⟩ := gbound_restrict.mp hx
    obtain ⟨a, ha, na⟩ := h.extract hx'
    exact ⟨a, mem_restrict.mpr ⟨hc.mem_of_tendsto na.tendsto hs, ha⟩, na⟩
  vanish hx hv := by
    obtain ⟨hs, hx'⟩ := gbound_restrict.mp hx
    exact gbound_restrict.mpr ⟨hs, h.vanish hx' hv⟩

theorem vanish_mul (hp : Solid p) {x : Hy E} (hx : x ≲g[p] 1) (hn : 0 < n)
    (hv : ∀ i : Hy ℤ, Near (𝓝 0) (scroll (i * n) x)) : x ≺₀g[p'] 1 := by
  have ht : Tracks n p {0} x := ⟨hx, fun i => ⟨0, rfl, hv i⟩⟩
  apply h.vanish hx
  intro i
  obtain ⟨r, _, _, rfl, hh⟩ := ht.shadow_any hp hn i
  simpa only [map_zero] using hh

theorem tendsto_loops [ContinuousSub E] (hp : Solid p) (hn : 0 < n) {a : E}
    (ha : p.mem a) (hl : Loops n a) {x : Hy E} (hx : x ≲g[p] 1)
    (hlx : Ev (Loops n x)) (ht : Near (𝓝 a) x) :
    p'.Tendsto @x uf a := by
  apply h.tgt.tendsto_uf_iff.mpr
  apply h.vanish_mul hp (h.src.evValid.sub hx (h.src.bound_const ha)) hn
  intro i
  have hd : Near (𝓝 0) (x - a) := by
    simpa only [sub_self, Near] using ht.tendsto.sub (tendsto_const_nhds (x := a))
  exact hd.tendsto.congr' (hlx.mono fun hlx => ((hlx.sub hl).scroll_mul _).symm)

end LocalPair

omit [Dilate E] in
theorem LocalPair.capG [T2Space E] {p p' : Gauge (V 4 → E)}
    (h : LocalPair p p') : LocalPair (capG α p) (capG α p') := by
  apply h.restrict _ (capG_valid h.src) (capG_valid h.tgt)
  simp only [Cap, ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply x) continuous_const

section
variable [FiniteDimensional ℝ H]

theorem compact_near {A : Type*} [TopologicalSpace A] {s : Set A}
    (hc : IsCompact s) {x : Hy A} (hx : Ev (x ∈ s)) :
    ∃ a ∈ s, Near (𝓝 a) x :=
  isCompact_iff_ultrafilter_le_nhds.mp hc (ultra.map @x) (le_principal_iff.mpr hx)

theorem cd_ascoli_ultra {f : Hy (V n → H)} (hf : f ≲g[cdGauge k] 1)
    {g : V n → H} (ht : Near (𝓝 g) f) (hl : l < k) : TendsCOn l uf @f g ({0}ᶜ) := by
  obtain ⟨C, _, hC⟩ := (cdGauge_valid _).evValid.bound_one.mp hf
  exact cd_ascoli ht (hC.mono fun h => CdBall.lower h hl)

theorem cdGauge_localPair (hl : l < k) :
    LocalPair (cdGauge (n := n) (E := H) k) (cdGauge l) where
  src := cdGauge_valid _
  tgt := cdGauge_valid _
  extract {f} hf := by
    obtain ⟨C, _, hC⟩ := (cdGauge_valid _).evValid.bound_one.mp hf
    have he : ∀ x : V n, ∃ a : H, Near (𝓝 a) (f x) := by
      intro x
      have hb : Ev (f x ∈ Metric.closedBall 0 C) := hC.mono fun h =>
        Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using CdBall.eval h x)
      obtain ⟨a, _, ha⟩ := compact_near (isCompact_closedBall ..) hb
      exact ⟨a, ha⟩
    choose g hg using he
    have ht : Near (𝓝 g) f := tendsto_pi_nhds.mpr hg
    have hz : g 0 = 0 := tendsto_nhds_unique (hg 0).tendsto
      (tendsto_const_nhds.congr' (hC.mono fun h => h.1.at_zero.symm))
    exact ⟨g, ⟨C, cdBall_of_tendsCOn (cd_ascoli_ultra hf ht hl) hz
      (hC.mono fun h => CdBall.lower h hl.le)⟩, ht⟩
  vanish {f} hf hv := by
    apply (cdGauge_valid _).evValid.little_one.mpr
    have hz : Ev (f 0 = 0) := hf.mem.mono fun h => h.choose_spec.1.at_zero
    apply (cd_small_iff_recenter hz).mpr
    intro j
    let i : Hy ℤ := fun [i : UIdx] => j i
    exact cd_ascoli_ultra (cdGauge_solid.gbound_scroll hf i) (hv i) hl

theorem cnorm_tiny_ultra {f : Hy (V n → H)} (hf : f ≲g[cdGauge k] 1)
    (ht : Near (𝓝 0) f) (hl : l < k) {x : Hy (V n)} {B : Set (V n)}
    (hB : IsCompact B) (h₀ : 0 ∉ B) (hx : Ev (x ∈ B)) :
    Near (𝓝 (0 : ℝ)) (cnorm l f x) := by
  obtain ⟨a, ha, hxa⟩ := compact_near hB hx
  have hna : a ≠ 0 := ne_of_mem_of_not_mem ha h₀
  simpa only [cnorm_zero_fun, Near] using
    tendsto_cnorm hna hxa.tendsto (cd_ascoli_ultra hf ht hl a hna)

end

theorem Gas.phaseGauge_localPair {m : ℕ} (hm : m ≠ 0) (hl : l < k) :
    LocalPair (phaseGauge (n := n) m k) (phaseGauge m l) where
  src := phaseGauge_valid
  tgt := phaseGauge_valid
  extract hf := by
    obtain ⟨a, ha, ht⟩ := (cdGauge_localPair hl).extract ((pack_boundOp hm).gbound hf)
    refine ⟨_, (unpack_boundOp hm).mem ha, ?_⟩
    exact (ht.map continuous_unpack.continuousAt).tendsto.congr'
      (hf.mem.mono fun hf => unpack_pack_of_mem hf)
  vanish {f} hf hv := by
    have hg := (cdGauge_localPair hl).vanish ((pack_boundOp hm).gbound hf)
      (fun i => by
        simpa only [map_zero, pack_scroll] using (hv i).map continuous_pack.continuousAt)
    exact ((unpack_boundOp hm).gbound hg).congr (hf.mem.mono fun hf => unpack_pack_of_mem hf)

theorem launchC_localPair (hl : l < k) :
    LocalPair (launchC c k) (launchC c l) := by
  apply (Gas.phaseGauge_localPair one_ne_zero hl).restrict _ launchC_valid launchC_valid
  rw [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_eq continuous_id continuous_const

theorem seedC_localPair (hl : l < k) :
    LocalPair (seedC c k) (seedC c l) :=
  (cdGauge_localPair hl).prod (launchC_localPair hl)

theorem ctrlC_localPair (hl : l < k) :
    LocalPair (ctrlC c k) (ctrlC c l) :=
  (seedC_localPair hl).prod ((cdGauge_localPair hl).capG.prod (cdGauge_localPair hl))

theorem dataC_localPair (hl : l < k) :
    LocalPair (dataC c k) (dataC c l) :=
  (seedC_localPair hl).prod ((cdGauge_localPair hl).capG.prod (cdGauge_localPair hl))

theorem forceC_localPair (hl : l < k) :
    LocalPair (forceC c k) (forceC c l) :=
  (cdGauge_localPair hl).prod (cdGauge_localPair hl).capG

/-- A bound on all local shadows gives a *uniform* lower-order bound. -/
def Captures (p p' : Gauge E) : Prop :=
  ∀ M : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ x : Hy E, x ≲g[p] 1 →
    (∀ i : Hy ℤ, ∃ a, p a M ∧ Near (𝓝 a) (scroll i x)) → Ev (p' x C)

namespace Captures

variable (h : Captures p p')
include h

theorem prod (g : Captures q q') (hp : p'.Valid) (hq : q'.Valid) :
    Captures (p.prod q) (p'.prod q') := by
  intro M
  obtain ⟨C, hC, h⟩ := h M
  obtain ⟨D, _, g⟩ := g M
  refine ⟨max C D, lt_max_of_lt_left hC, fun x hx hv => ?_⟩
  have h₁ := h x.1 (hx.map (.of_forall fun _ h => h.1))
    (fun i => let ⟨a, ha, na⟩ := hv i; ⟨a.1, ha.1, na.map continuous_fst.continuousAt⟩)
  have h₂ := g x.2 (hx.map (.of_forall fun _ h => h.2))
    (fun i => let ⟨a, ha, na⟩ := hv i; ⟨a.2, ha.2, na.map continuous_snd.continuousAt⟩)
  filter_upwards [h₁, h₂] with _ hx hy using
    ⟨hp.mono hx (le_max_left ..), hq.mono hy (le_max_right ..)⟩

theorem restrict (s : E → Prop) : Captures (p.pullOn s id) (p'.pullOn s id) := by
  intro M
  obtain ⟨C, hC, h⟩ := h M
  refine ⟨C, hC, fun x hx hv => ?_⟩
  obtain ⟨hs, hx'⟩ := gbound_restrict.mp hx
  exact hs.and (h x hx' (fun i => let ⟨a, ha, na⟩ := hv i; ⟨a, ha.2, na⟩))

theorem uniform (hp : Solid p) (hn : 0 < n) (hc : p.Compact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃x : Hy E⦄, Tracks n p K x → Ev (p' x C) := by
  obtain ⟨M, hM⟩ := hc.bound hp.valid
  obtain ⟨C, hC, h⟩ := h M
  exact ⟨C, hC, fun x hx => h x hx.bound fun i =>
    let ⟨r, _, a, ha, na⟩ := hx.shadow_any hp hn i
    ⟨scroll r a, hp.scroll _ (hM _ ha), na⟩⟩

end Captures

theorem cdGauge_captures [FiniteDimensional ℝ H] (hl : l < k) :
    Captures (cdGauge (n := n) (E := H) k) (cdGauge l) := by
  intro M
  let C := max 0 M + 1
  have hC : 0 < C := by unfold C; positivity
  have hm : M < C := (le_max_right ..).trans_lt (lt_add_one _)
  refine ⟨C, hC, fun f hf hv => ?_⟩
  have hb : Ev (∀ i : ℤ, ∀ x ∈ band 0 (0 + shift 1), cnorm l (scroll i f) x ≤ C) := by
    apply ev_forall.mpr
    intro i
    apply ev_forall.mpr
    intro x
    apply ev_imp.mpr
    intro hx
    obtain ⟨y, hy, hxy⟩ := compact_near (isCompact_band ..) hx
    obtain ⟨a, ha, na⟩ := hv i
    have ht := cd_ascoli_ultra (cdGauge_solid.gbound_scroll hf i) na hl
    have hy' : y ≠ 0 := hy.1
    exact (tendsto_cnorm hy' hxy.tendsto (ht y hy')).eventually
      (ge_mem_nhds (((CdBall.lower ha hl.le).bound hy').trans_lt hm))
  filter_upwards [hb, hf.mem] with _ hb hf
  have hc := (CdBall.lower hf.choose_spec hl.le).isCd
  exact cdBall_of_band (a := 0) zero_lt_one hc.at_zero hC.le fun i x hx =>
    ⟨(hc.recenter _).contDiffAt hx.1, hb _ x hx⟩

theorem Gas.phaseGauge_captures {m : ℕ} (hm : m ≠ 0) (hl : l < k) :
    Captures (phaseGauge (n := n) m k) (phaseGauge m l) := by
  intro M
  obtain ⟨A, _, hA⟩ := pack_bound n k m hm
  obtain ⟨C, hC, h⟩ := cdGauge_captures (H := ℝ) (n := n + 3) hl (A * M)
  obtain ⟨D, hD, hD'⟩ := unpack_bound n l m hm
  refine ⟨D * C, mul_pos hD hC, fun f hf hv => ?_⟩
  have hb := h (pack f) ((pack_boundOp hm).gbound hf) (fun i => by
    obtain ⟨a, ha, na⟩ := hv i
    refine ⟨pack a, hA ha, ?_⟩
    simpa only [pack_scroll] using na.map continuous_pack.continuousAt)
  filter_upwards [hb, hf.mem] with _ hb hf
  simpa only [unpack_pack_of_mem hf] using hD' hb

theorem seedC_captures (hl : l < k) :
    Captures (seedC c k) (seedC c l) :=
  (cdGauge_captures hl).prod ((Gas.phaseGauge_captures one_ne_zero hl).restrict _)
    (cdGauge_valid _) launchC_valid

theorem dataC_captures (hl : l < k) :
    Captures (dataC c k) (dataC c l) :=
  have h := capG_valid (α := c.α) (cdGauge_valid (E := EAlg.Ten ℝ) l)
  (seedC_captures hl).prod
    (((cdGauge_captures hl).restrict _).prod (cdGauge_captures hl) h (cdGauge_valid _))
    seedC_solid.valid (h.prod (cdGauge_valid _))

theorem Setup.uniform_bound {K : Set Data} (h : Setup c n k K) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃d : Hy Data⦄, NearData c n k K d →
      Ev (dataC c (baseReg c k - 1) d C) :=
  (dataC_captures (by have := h.le_baseReg; omega)).uniform dataC_solid h.hp h.compact

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render
