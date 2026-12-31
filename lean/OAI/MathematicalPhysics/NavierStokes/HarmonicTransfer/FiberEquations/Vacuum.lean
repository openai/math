module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Tube
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Basic

/-!
# Vacuum calculus

Consequences of the `Tube` and `Column` rules, working over
a chronicle page.

* Transport (`Pass`: analogous to `Pull`) and local congruence
  (`Over`).
* Calculus on base and layer graphs.
* Linear operations and local congruence for vacuum flows.
* Conservation of flux.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.FiberEquations

open Analysis.AsymptoticField

variable [Scale]
variable {X B C E : Type} [NormedCommRing B] [NormedAlgebra 𝓒 B]
  [NormedCommRing C] [NormedAlgebra 𝓒 C] [NormedCommRing E]

/-! ## Transport to another region or algebra -/

section

variable {X' B' C' E' : Type} [NormedCommRing B'] [NormedAlgebra 𝓒 B']
  [NormedCommRing C'] [NormedAlgebra 𝓒 C'] [NormedCommRing E']

/-- Read source vacuum fields on the target. Base evaluations
specified separately to avoid depending on layer fields. -/
structure Pass (c : Column X B C E) (d : Column X' B' C' E') where
  region : Set X'
  map : X' → X
  read : X' → (E →+* E')
  left : X' → (B →+* E')
  right : X' → (B' →+* E')

namespace Pass

variable {c : Column X B C E} {d : Column X' B' C' E'} (k : Pass c d)

def Base (f : B) (g : B') : Prop :=
  ∀ x ∈ k.region, k.left x f = k.right x g

def Sky (f : C) (g : C') : Prop :=
  ∀ x ∈ k.region, ∀ h : 𝓡, ‖h‖ < Column.reach →
    k.read x (c.ev (k.map x) h f) = d.ev x h g

abbrev WallRel (w : Wall B) (v : Wall B') := Wall.Rel k.Base w v

abbrev AirRel (a : Air C) (b : Air C') := Air.Rel k.Sky a b

/-- Compatibility, in particular with spatial derivatives (no
condition on time, so we can, for example, retime). -/
structure Flat : Prop where
  lift {f g} : k.Base f g → k.Sky (c.lift f) (d.lift g)
  tr {f g} : k.Sky f g → k.Base (c.tr f) (d.tr g)
  H : k.Sky c.H d.H
  dx {f g} : k.Sky f g → k.Sky (c.dx f) (d.dx g)
  da {f g} : k.Sky f g → k.Sky (c.da f) (d.da g)
  dh {f g} : k.Sky f g → k.Sky (c.dh f) (d.dh g)
  smul (z : 𝓒) {f g} : k.Base f g → k.Base (z • f) (z • g)
  cont_left (x) : Continuous (k.left x)
  cont_right (x) : Continuous (k.right x)

variable {k}

theorem Base.mul {f F g G} (h : k.Base f F) (i : k.Base g G) : k.Base (f * g) (F * G) :=
  fun x hx => ReadPair.mul (h x hx) (i x hx)

private abbrev origin (k : Pass c d) (x : X') (y : 𝓡) :=
  (k.read x).comp (c.ev (k.map x) y)

namespace Sky

theorem zero : k.Sky 0 0 := fun x _ y _ => ReadPair.zero (r := k.origin x y)

variable {f g : C} {F G : C'}

theorem add (h : k.Sky f F) (i : k.Sky g G) : k.Sky (f + g) (F + G) :=
  fun x hx y hy => ReadPair.add (r := k.origin x y) (h x hx y hy) (i x hx y hy)

theorem sub (h : k.Sky f F) (i : k.Sky g G) : k.Sky (f - g) (F - G) :=
  fun x hx y hy => ReadPair.sub (r := k.origin x y) (h x hx y hy) (i x hx y hy)

theorem mul (h : k.Sky f F) (i : k.Sky g G) : k.Sky (f * g) (F * G) :=
  fun x hx y hy => ReadPair.mul (r := k.origin x y) (h x hx y hy) (i x hx y hy)

theorem over (h : k.Sky f F) (i : k.Sky g G) {s} (hs : Set.MapsTo k.map k.region s)
    (e : c.Over s f g) : d.Over k.region F G :=
  fun x hx y hy => by rw [← h x hx y hy, ← i x hx y hy, e _ (hs hx) _ hy]

end Sky

namespace Flat

variable (r : k.Flat)
include r

variable {w : Wall B} {v : Wall B'} (hw : k.WallRel w v)
include hw

theorem radius : k.Sky ((c.wall w).r c.H) ((d.wall v).r d.H) :=
  (r.lift hw.R).add (r.H.mul (r.lift hw.nr))

theorem er : k.Sky ((c.wall w).er c.dx c.H) ((d.wall v).er d.dx d.H) :=
  (r.dx (r.lift hw.R)).add (r.H.mul (r.dx (r.lift hw.nr)))

theorem ez : k.Sky ((c.wall w).ez c.dx c.H) ((d.wall v).ez d.dx d.H) :=
  (r.dx (r.lift hw.Z)).add (r.H.mul (r.dx (r.lift hw.nz)))

variable {a : Air C} {b : Air C'} (ha : k.AirRel a b)
include ha

theorem fluxH : k.Sky (c.fluxH w a.v) (d.fluxH v b.v) :=
  (r.radius hw).mul (((r.ez hw).mul ha.r).sub ((r.er hw).mul ha.z))

theorem fluxX : k.Sky (c.fluxX w a.v) (d.fluxX v b.v) :=
  (r.radius hw).mul (((r.lift hw.nr).mul ha.z).sub ((r.lift hw.nz).mul ha.r))

theorem fluxA : k.Sky (c.fluxA w a.v) (d.fluxA v b.v) :=
  (((r.lift hw.nr).mul (r.ez hw)).sub
    ((r.lift hw.nz).mul (r.er hw))).mul ha.ang

theorem vacuum {s} (hs : Set.MapsTo k.map k.region s) (h : c.Vacuum s w a) :
    d.Vacuum k.region v b where
  gh := (r.dh ha.φ).over
    (((r.lift hw.nr).mul ha.r).add ((r.lift hw.nz).mul ha.z)) hs h.gh
  gx := (r.dx ha.φ).over
    (((r.er hw).mul ha.r).add ((r.ez hw).mul ha.z)) hs h.gx
  ga := (r.da ha.φ).over ((r.radius hw).mul ha.ang) hs h.ga
  div := (((r.dh (r.fluxH hw ha)).add (r.dx (r.fluxX hw ha))).add
    (r.da (r.fluxA hw ha))).over .zero hs h.div

omit hw ha

variable {p : B} {q : B'} (hp : k.Base p q) {f : C} {g : C'} (hf : k.Sky f g)
include hp hf

theorem term (n : ℕ) : k.Base (c.term p n f) (d.term q n g) := by
  induction n generalizing f g with
  | zero =>
    rw [Tube.term_zero, Tube.term_zero]
    exact r.tr hf
  | succ n ih =>
    rw [Tube.term_succ, Tube.term_succ, Tube.intTerm_apply, Tube.intTerm_apply]
    exact r.smul _ (hp.mul (ih (r.dh hf)))

theorem intTerm (n : ℕ) : k.Base (c.intTerm p n f) (d.intTerm q n g) := by
  rw [Tube.intTerm_apply, Tube.intTerm_apply]
  exact r.smul _ (hp.mul (r.term hp hf n))

omit hp hf in
theorem sum {f : ℕ → B} {g : ℕ → B'} {x y} (hf : HasSum f x) (hg : HasSum g y)
    (h : ∀ n, k.Base (f n) (g n)) : k.Base x y :=
  fun v hv => (hf.map (k.left v) (r.cont_left v)).unique
    ((hg.map (k.right v) (r.cont_right v)).congr_fun fun n => h n v hv)

variable [c.toTube.Sound] [d.toTube.Sound] [CompleteSpace B] [CompleteSpace B']

theorem eval (hm : ‖p‖ < Column.reach) (hn : ‖q‖ < Column.reach) :
    k.Base (c.eval p f) (d.eval q g) :=
  r.sum (c.hasSum_eval hm f) (d.hasSum_eval hn g) (r.term hp hf)

theorem prim (hm : ‖p‖ < Column.reach) (hn : ‖q‖ < Column.reach) :
    k.Base (c.prim p f) (d.prim q g) :=
  r.sum (c.hasSum_prim hm f) (d.hasSum_prim hn g) (r.intTerm hp hf)

end Flat
end Pass
end

namespace Column

variable {L : Type} [NormedCommRing L] [NormedAlgebra 𝓒 L]
  (c : Column X B C E) (p : Page X B L E)

/-! ## Layer and differentiation rules -/

theorem layer_coeff (n : ℕ) (f : C) :
    (c.layer p).coeff n f = p.lift (c.coeff n f) := by
  rw [Tube.coeff_apply, Tube.coeff_apply, map_smul]
  rfl

theorem layer_tr (f : C) : (c.layer p).tr f = p.lift (c.tr f) := rfl

section

variable [TopologicalSpace X] [NormedAlgebra 𝓒 E] [p.Sound]

instance [c.Works p] [c.toTube.Sound] : (c.layer p).Sound where
  dh_mul := c.dh_mul
  tr_mul f g := by rw [layer_tr, layer_tr, layer_tr, Tube.tr_mul, p.lift_mul]
  tr_one := by rw [layer_tr, Tube.tr_one, p.lift_one]
  norm_dh := c.norm_dh
  norm_tr f := (Works.page_norm_lift c (p := p) (c.tr f)).trans (c.norm_tr f)

theorem pairQ : (c.layer p).Pair 0 p.dq where
  deriv := p.dq_mul
  trace f := by rw [layer_tr, p.dq_lift, zero_apply, map_zero]
  comm f := by rw [zero_apply, zero_apply, map_zero]

variable [c.Works p] [c.Sound]

theorem pair (i : Axis) : c.Pair (c.D i) (p.dh i) :=
  ⟨p.dh_mul _, fun _ => (c.tr_D _ _).symm, c.D_dh _⟩

theorem pairL (i : Axis) : (c.layer p).Pair (c.D i) (p.dhL i) where
  deriv := p.dhL_mul _
  trace f := by rw [layer_tr, layer_tr, p.dhL_lift, (c.pair p i).trace]
  comm := c.D_dh _

theorem pair_dt : c.Pair c.dt p.dt := c.pair p .time
theorem pair_dtL : (c.layer p).Pair c.dt p.dtL := c.pairL p .time

theorem pair_dx : c.Pair c.dx p.dx := c.pair p .space
theorem pair_dxL : (c.layer p).Pair c.dx p.dxL := c.pairL p .space

theorem pair_da : c.Pair c.da p.da := c.pair p .angle
theorem pair_daL : (c.layer p).Pair c.da p.daL := c.pairL p .angle

variable [c.toTube.Sound] [CompleteSpace L]

theorem evalL_lift {h : L} (hh : ‖h‖ < reach) (f : B) :
    c.evalL p h (c.lift f) = p.lift f := by
  rw [(c.layer p).eval_const hh (c.dh_lift f), layer_tr, c.tr_lift]

theorem evalL_H {h : L} (hh : ‖h‖ < reach) : c.evalL p h c.H = h := by
  have hh1 : (c.layer p).dh c.H = 1 := c.dh_H
  rw [(c.layer p).eval_eq hh, layer_tr, c.tr_H, hh1, Tube.prim_one _ hh, map_zero, zero_add]

end

/-! ## Local congruence -/

section

variable {c p} {s t : Set X}

namespace Over

variable {f g k k' : C}

theorem refl : c.Over s f f := fun _ _ _ _ => rfl

theorem of_eq (h : f = g) : c.Over s f g := h ▸ refl

theorem symm (h : c.Over s f g) : c.Over s g f :=
  fun x hx y hy => (h x hx y hy).symm

theorem trans (h : c.Over s f g) (i : c.Over s g k) : c.Over s f k :=
  fun x hx y hy => (h x hx y hy).trans (i x hx y hy)

theorem left (h : c.Over s f g) (e : f = k) : c.Over s k g := e ▸ h

theorem right (h : c.Over s f g) (e : g = k) : c.Over s f k := e ▸ h

theorem mono (h : c.Over s f g) (ht : t ⊆ s) : c.Over t f g :=
  fun x hx => h x (ht hx)

theorem add (h : c.Over s f g) (i : c.Over s k k') : c.Over s (f + k) (g + k') :=
  fun x hx y hy => ReadPair.add (h x hx y hy) (i x hx y hy)

theorem sub (h : c.Over s f g) (i : c.Over s k k') : c.Over s (f - k) (g - k') :=
  fun x hx y hy => ReadPair.sub (h x hx y hy) (i x hx y hy)

theorem mul (h : c.Over s f g) (i : c.Over s k k') : c.Over s (f * k) (g * k') :=
  fun x hx y hy => ReadPair.mul (h x hx y hy) (i x hx y hy)

theorem neg (h : c.Over s f g) : c.Over s (-f) (-g) :=
  fun x hx y hy => ReadPair.neg (h x hx y hy)

theorem smul (h : c.Over s f g) (z : 𝓒) : c.Over s (z • f) (z • g) := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact refl.mul h

variable [TopologicalSpace X] [c.Works p] (h : c.Over s f g)
include h

theorem dh (hs : s ⊆ p.dom) : c.Over s (c.dh f) (c.dh g) :=
  c.over_dh hs h

theorem D (hs : p.Patch s) (i) : c.Over s (c.D i f) (c.D i g) :=
  c.over_D i hs h

theorem dt (hs : p.Patch s) : c.Over s (c.dt f) (c.dt g) := h.D hs .time
theorem dx (hs : p.Patch s) : c.Over s (c.dx f) (c.dx g) := h.D hs .space
theorem da (hs : p.Patch s) : c.Over s (c.da f) (c.da g) := h.D hs .angle

theorem tr (hs : s ⊆ p.dom) : p.Base s (c.tr f) (c.tr g) :=
  fun x hx => by
    rw [c.ev_tr (hs hx), c.ev_tr (hs hx)]
    exact h x hx 0 (norm_zero.trans_lt reach_pos)

theorem coeff (hs : s ⊆ p.dom) (n : ℕ) : p.Base s (c.coeff n f) (c.coeff n g) := by
  induction n generalizing f g with
  | zero =>
    rw [Tube.coeff_zero, Tube.coeff_zero]
    exact h.tr hs
  | succ n ih =>
    rw [Tube.coeff_succ, Tube.coeff_succ]
    exact (ih (h.dh hs)).smul _

variable [NormedAlgebra 𝓒 E] [p.Sound] [c.toTube.Sound]

theorem prim [CompleteSpace B] (hs : s ⊆ p.dom)
    {a b} (ha : ‖a‖ < reach) (hb : ‖b‖ < reach) (e : p.Base s a b) :
    p.Base s (c.prim a f) (c.prim b g) :=
  fun x hx => by
    have r := p.continuous_ev x
    rw [c.map_prim _ r ha, c.map_prim _ r hb, e x hx]
    exact tsum_congr fun n => by rw [h.coeff hs n x hx]

theorem eval [CompleteSpace B] (hs : s ⊆ p.dom)
    {a b} (ha : ‖a‖ < reach) (hb : ‖b‖ < reach) (e : p.Base s a b) :
    p.Base s (c.eval a f) (c.eval b g) := by
  rw [c.eval_eq ha, c.eval_eq hb]
  exact (h.tr hs).add ((h.dh hs).prim hs ha hb e)

theorem primL [CompleteSpace L] (hs : s ⊆ p.dom)
    {a b} (ha : ‖a‖ < reach) (hb : ‖b‖ < reach) (e : p.Layer s a b) :
    p.Layer s (c.primL p a f) (c.primL p b g) :=
  fun x hx k i y hy q hq => by
    have r := p.continuous_lev x k i y q
    rw [(c.layer p).map_prim _ r ha, (c.layer p).map_prim _ r hb, e x hx k i y hy q hq]
    exact tsum_congr fun n => by
      rw [layer_coeff, layer_coeff, (h.coeff hs n).lift hs x hx k i y hy q hq]

end Over

theorem over_lift [TopologicalSpace X] [c.Works p]
    (hs : s ⊆ p.dom) {f g} (h : p.Base s f g) : c.Over s (c.lift f) (c.lift g) :=
  fun x hx y hy => by rw [c.ev_lift (hs hx) hy, c.ev_lift (hs hx) hy, h x hx]

/-! ## Continuity across strips -/

section

variable (c) [TopologicalSpace X] [NormedAlgebra 𝓒 E] [p.Sound]

theorem joins_sum {ι : Type} {i o : ι → B} {l : ι → L} {a b d}
    (hi : HasSum i a) (hl : HasSum l b) (ho : HasSum o d)
    (h : ∀ n, p.Joins s (i n) (l n) (o n)) :
    p.Joins s a b d := by
  have ht := hi.prodMk (hl.prodMk ho)
  refine Page.joins_of_link fun x hx u v r =>
    (ht.map _ (p.continuous_site x u)).unique
      ((ht.map _ (p.continuous_site x v)).congr_fun fun n => (h n).link hx r)

variable {i l o} (hs : s ⊆ p.dom) (h : p.Joins s i l o)
include hs h

theorem joins_term (n : ℕ) (f : C) :
    p.Joins s (c.term i n f) ((c.layer p).term l n f) (c.term o n f) := by
  rw [Tube.term_apply, Tube.term_apply, Tube.term_apply, layer_coeff]
  exact (h.pow n).mul (Page.joins_lift hs _)

theorem joins_intTerm (n : ℕ) (f : C) :
    p.Joins s (c.intTerm i n f) ((c.layer p).intTerm l n f) (c.intTerm o n f) := by
  rw [Tube.intTerm_apply, Tube.intTerm_apply, Tube.intTerm_apply]
  exact (h.mul (c.joins_term hs h n f)).smul _

variable [c.toTube.Sound] [c.Works p] [CompleteSpace B] [CompleteSpace L]

theorem joins_eval (hi : ‖i‖ < reach) (hl : ‖l‖ < reach) (ho : ‖o‖ < reach) (f : C) :
    p.Joins s (c.eval i f) (c.evalL p l f) (c.eval o f) :=
  joins_sum (c.hasSum_eval hi f) ((c.layer p).hasSum_eval hl f) (c.hasSum_eval ho f)
    (fun n => c.joins_term hs h n f)

theorem joins_prim (hi : ‖i‖ < reach) (hl : ‖l‖ < reach) (ho : ‖o‖ < reach) (f : C) :
    p.Joins s (c.prim i f) (c.primL p l f) (c.prim o f) :=
  joins_sum (c.hasSum_prim hi f) ((c.layer p).hasSum_prim hl f) (c.hasSum_prim ho f)
    (fun n => c.joins_intTerm hs h n f)

end

end

/-! ## Linearity and local congruence in vacuum -/

section

variable {s t : Set X}

section Linear

variable (w : Wall B)

namespace Lin

def radial : Trip C →L[𝓒] C := .fst ..
def axial : Trip C →L[𝓒] C := (.fst ..) ∘L .snd ..
def angular : Trip C →L[𝓒] C := (.snd ..) ∘L .snd ..

def times (f : C) : C →L[𝓒] C := ContinuousLinearMap.mul 𝓒 C f

end Lin

open Lin

def normalMap : Trip C →L[𝓒] C :=
  times (c.wall w).nr ∘L radial + times (c.wall w).nz ∘L axial

def meridianMap : Trip C →L[𝓒] C :=
  times ((c.wall w).er c.dx c.H) ∘L radial + times ((c.wall w).ez c.dx c.H) ∘L axial

def angleMap : Trip C →L[𝓒] C :=
  times ((c.wall w).r c.H) ∘L angular

def fluxXMap : Trip C →L[𝓒] C :=
  times ((c.wall w).r c.H) ∘L (times (c.wall w).nr ∘L axial - times (c.wall w).nz ∘L radial)

def fluxAMap : Trip C →L[𝓒] C :=
  times ((c.wall w).g c.dx c.H) ∘L angular

def fluxHMap : Trip C →L[𝓒] C :=
  times ((c.wall w).r c.H) ∘L
    (times ((c.wall w).ez c.dx c.H) ∘L radial - times ((c.wall w).er c.dx c.H) ∘L axial)

def divMap : Trip C →L[𝓒] C :=
  c.dh ∘L c.fluxHMap w + c.dx ∘L c.fluxXMap w + c.da ∘L c.fluxAMap w

def NMap : Trip C →L[𝓒] B := c.tr ∘L c.fluxHMap w

theorem N_map : c.N w = c.NMap w := rfl

theorem vacuum_iff (a : Air C) :
    c.Vacuum s w a ↔
      c.Over s (c.dh a.1) (c.normalMap w a.2) ∧
      c.Over s (c.dx a.1) (c.meridianMap w a.2) ∧
      c.Over s (c.da a.1) (c.angleMap w a.2) ∧
      c.Over s (c.divMap w a.2) 0 :=
  ⟨fun ⟨p, q, r, s⟩ => ⟨p, q, r, s⟩, fun ⟨p, q, r, s⟩ => ⟨p, q, r, s⟩⟩

variable {c w} {a b : Air C}

theorem Vacuum.zero : c.Vacuum s w 0 := by
  simp only [vacuum_iff, Prod.fst_zero, Prod.snd_zero, map_zero]
  exact ⟨.refl, .refl, .refl, .refl⟩

theorem Vacuum.add (h : c.Vacuum s w a) (i : c.Vacuum s w b) :
    c.Vacuum s w (a + b) := by
  rw [vacuum_iff] at h i ⊢
  obtain ⟨hr, hx, ha, hd⟩ := h
  obtain ⟨ir, ix, ia, id⟩ := i
  simp only [Prod.fst_add, Prod.snd_add, map_add]
  exact ⟨hr.add ir, hx.add ix, ha.add ia, (hd.add id).right (add_zero _)⟩

theorem Vacuum.smul (h : c.Vacuum s w a) (z : 𝓒) : c.Vacuum s w (z • a) := by
  rw [vacuum_iff] at h ⊢
  obtain ⟨hr, hx, ha, hd⟩ := h
  simp only [Prod.smul_fst, Prod.smul_snd, map_smul]
  exact ⟨hr.smul z, hx.smul z, ha.smul z, (hd.smul z).right (smul_zero _)⟩

theorem Vacuum.neg (h : c.Vacuum s w a) : c.Vacuum s w (-a) :=
  neg_one_smul 𝓒 a ▸ h.smul (-1)

theorem Vacuum.sub (h : c.Vacuum s w a) (i : c.Vacuum s w b) :
    c.Vacuum s w (a - b) := by
  rw [sub_eq_add_neg]
  exact h.add i.neg

end Linear

variable {c p} {w v : Wall B} {a b d : Air C}

theorem Vacuum.mono (h : c.Vacuum s w a) (ht : t ⊆ s) :
    c.Vacuum t w a :=
  ⟨h.gh.mono ht, h.gx.mono ht, h.ga.mono ht, h.div.mono ht⟩

namespace AirEq

theorem refl : c.AirEq s a a := ⟨.refl, .refl, .refl, .refl⟩

theorem symm (h : c.AirEq s a b) : c.AirEq s b a :=
  ⟨h.φ.symm, h.r.symm, h.z.symm, h.ang.symm⟩

theorem trans (h : c.AirEq s a b) (i : c.AirEq s b d) : c.AirEq s a d :=
  ⟨h.φ.trans i.φ, h.r.trans i.r, h.z.trans i.z, h.ang.trans i.ang⟩

theorem mono (h : c.AirEq s a b) (ht : t ⊆ s) : c.AirEq t a b :=
  ⟨h.φ.mono ht, h.r.mono ht, h.z.mono ht, h.ang.mono ht⟩

variable {a' b' : Air C}

theorem add (h : c.AirEq s a b) (k : c.AirEq s a' b') : c.AirEq s (a + a') (b + b') :=
  ⟨h.φ.add k.φ, h.r.add k.r, h.z.add k.z, h.ang.add k.ang⟩

theorem add_blank (h : c.AirEq s a b) (k : c.AirEq s a' 0) : c.AirEq s (a + a') b := by
  simpa only [add_zero] using h.add k

theorem neg (h : c.AirEq s a b) : c.AirEq s (-a) (-b) :=
  ⟨h.φ.neg, h.r.neg, h.z.neg, h.ang.neg⟩

theorem sub (h : c.AirEq s a b) (k : c.AirEq s a' b') : c.AirEq s (a - a') (b - b') :=
  ⟨h.φ.sub k.φ, h.r.sub k.r, h.z.sub k.z, h.ang.sub k.ang⟩

end AirEq

variable (c p s) in
private def localPass : Pass c c :=
  ⟨s, id, fun _ => RingHom.id _, p.ev, p.ev⟩

variable [TopologicalSpace X] [NormedAlgebra 𝓒 E] [p.Sound] [c.Works p]

private theorem pass_flat (hs : p.Patch s) : (c.localPass p s).Flat where
  lift h := (over_lift (c := c) hs.sub h)
  tr h := Over.tr (c := c) h hs.sub
  H := fun _ _ _ _ => rfl
  dx h := Over.dx (c := c) h hs
  da h := Over.da (c := c) h hs
  dh h := Over.dh (c := c) h hs.sub
  smul z _ _ h := Page.Base.smul (p := p) (s := s) h z
  cont_left := p.continuous_ev
  cont_right := p.continuous_ev

theorem Vacuum.congr (hv : c.Vacuum s w a) (hs : p.Patch s) (hw : p.WallEq s w v)
    (ha : c.AirEq s a b) : c.Vacuum s v b :=
  (pass_flat (c := c) hs).vacuum hw ha (fun _ => id) hv

namespace AirEq

variable (ha : c.AirEq s a b) (hs : p.Patch s) (hw : p.WallEq s w v)
include ha hs hw

theorem fluxH : c.Over s (c.fluxH w a.v) (c.fluxH v b.v) :=
  (pass_flat (c := c) hs).fluxH hw ha

theorem fluxX : c.Over s (c.fluxX w a.v) (c.fluxX v b.v) :=
  (pass_flat (c := c) hs).fluxX hw ha

theorem fluxA : c.Over s (c.fluxA w a.v) (c.fluxA v b.v) :=
  (pass_flat (c := c) hs).fluxA hw ha

theorem N : p.Base s (c.N w a.v) (c.N v b.v) :=
  (ha.fluxH hs hw).tr hs.sub

variable [c.toTube.Sound] [CompleteSpace B]
variable {i j} (hi : ‖i‖ < reach) (hj : ‖j‖ < reach) (e : p.Base s i j)
include hi hj e

theorem K : p.Base s (c.K w i a.v) (c.K v j b.v) :=
  (ha.fluxX hs hw).prim hs.sub hi hj e

theorem G : p.Base s (c.G w i a.v) (c.G v j b.v) :=
  (ha.fluxA hs hw).prim hs.sub hi hj e

omit hw in
theorem velocity :
    p.TripBEq s (a.v.via (c.eval i)) (b.v.via (c.eval j)) :=
  ⟨ha.r.eval hs.sub hi hj e, ha.z.eval hs.sub hi hj e, ha.ang.eval hs.sub hi hj e⟩

theorem b_congr : p.Base s (c.b w i a.v) (c.b v j b.v) := by
  have hg : c.Over s ((c.wall w).normal a.v) ((c.wall v).normal b.v) :=
    ((over_lift hs.sub hw.nr).mul ha.r).add ((over_lift hs.sub hw.nz).mul ha.z)
  exact ((hg.dt hs).prim hs.sub hi hj e).neg.sub
    ((ha.velocity hs hi hj e).square.smul _)

end AirEq

theorem traces_congr [c.toTube.Sound] [CompleteSpace B] {i j : Rim B}
    (hs : p.Patch s) (hw : p.WallEq s w v)
    (hi : ‖i.h‖ < reach) (hj : ‖j.h‖ < reach) (e : p.RimEq s i j) (ha : c.AirEq s a b)
    (h : c.Traces p s w i a) : c.Traces p s v j b :=
  h.congr hs hw e (ha.φ.eval hs.sub hi hj e.h) (ha.velocity hs hi hj e.h)

end

/-! ## Conservation of flux

Vacuum flux through a graph is reference flux minus tangential
divergence of currents integrated up to the graph. Works also with
layer graphs (as needed for the impulse method).
-/

section

variable [c.toTube.Sound] [c.Sound]

private theorem tr_linear (f g : C) : c.tr (f + c.H * g) = c.tr f := by
  rw [map_add, Tube.tr_mul, tr_H, zero_mul, add_zero]

theorem tr_radius (w : Wall B) : c.tr ((c.wall w).r c.H) = w.R :=
  (c.tr_linear _ _).trans (c.tr_lift _)

variable [TopologicalSpace X] [c.Works p]

omit [c.toTube.Sound] in
private theorem tr_dx_lift (f : B) : c.tr (c.dx (c.lift f)) = p.dx f :=
  (c.tr_D (p := p) .space _).trans (congrArg _ (c.tr_lift f))

theorem tr_er (w : Wall B) : c.tr ((c.wall w).er c.dx c.H) = p.dx w.R :=
  (c.tr_linear _ _).trans (c.tr_dx_lift p _)

theorem tr_ez (w : Wall B) : c.tr ((c.wall w).ez c.dx c.H) = p.dx w.Z :=
  (c.tr_linear _ _).trans (c.tr_dx_lift p _)

end

/-- Data for graph flux calculations in both base and layer. -/
structure Graph (d : Tube L C) (l : B → L) (dx da : L →L[𝓒] L) (h : L) : Prop where
  small : ‖h‖ < reach
  lift (f) : d.eval h (c.lift f) = l f
  H : d.eval h c.H = h
  dh : d.dh = c.dh
  x : d.Pair c.dx dx
  a : d.Pair c.da da

namespace Graph

variable {c} {d : Tube L C} [CompleteSpace L] [d.Sound] {l : B → L}
  {dx da : L →L[𝓒] L} {h : L}
  (r : c.Graph d l dx da h) (w : Wall B)
include r

theorem radius :
    d.eval h ((c.wall w).r c.H) = (w.via l).r h := by
  rw [Wall.r, wall, map_add, d.eval_mul r.small, r.H]
  exact congrArg₂ (· + ·) (r.lift _) (congrArg (h * ·) (r.lift _))

omit [CompleteSpace L] [d.Sound] in
theorem nr : d.eval h (c.wall w).nr = (w.via l).nr := r.lift _
omit [CompleteSpace L] [d.Sound] in
theorem nz : d.eval h (c.wall w).nz = (w.via l).nz := r.lift _

theorem normal (v : Trip C) :
    d.eval h ((c.wall w).normal v) = (w.via l).normal (v.via (d.eval h)) := by
  rw [Wall.normal, map_add, d.eval_mul r.small, d.eval_mul r.small, r.nr, r.nz]
  rfl

theorem fluxX (v : Trip C) :
    d.eval h (c.fluxX w v) = (w.via l).fluxX h (v.via (d.eval h)) := by
  rw [Column.fluxX, Wall.fluxX, d.eval_mul r.small, r.radius, map_sub,
    d.eval_mul r.small, d.eval_mul r.small, r.nr, r.nz]
  rfl

variable [c.Sound]

theorem dx_lift (f : B) :
    d.eval h (c.dx (c.lift f)) = dx (l f) := by
  rw [← r.lift, r.x.eval r.small, r.dh, c.dh_lift, map_zero, mul_zero, add_zero]

theorem er :
    d.eval h ((c.wall w).er c.dx c.H) = (w.via l).er dx h := by
  rw [Wall.er, map_add, d.eval_mul r.small, r.H]
  exact congrArg₂ (· + ·) (r.dx_lift _) (congrArg (h * ·) (r.dx_lift _))

theorem ez :
    d.eval h ((c.wall w).ez c.dx c.H) = (w.via l).ez dx h := by
  rw [Wall.ez, map_add, d.eval_mul r.small, r.H]
  exact congrArg₂ (· + ·) (r.dx_lift _) (congrArg (h * ·) (r.dx_lift _))

theorem g :
    d.eval h ((c.wall w).g c.dx c.H) = (w.via l).g dx h := by
  rw [Wall.g, map_sub, d.eval_mul r.small, d.eval_mul r.small, r.nr, r.nz, r.er, r.ez]
  rfl

theorem fluxA (v : Trip C) :
    d.eval h (c.fluxA w v) = (w.via l).fluxA dx h (v.via (d.eval h)) := by
  rw [Column.fluxA, Wall.fluxA, d.eval_mul r.small, r.g]
  rfl

theorem fluxH (v : Trip C) :
    d.eval h (c.fluxH w v) = (w.via l).fluxH dx h (v.via (d.eval h)) := by
  rw [Column.fluxH, Wall.fluxH, d.eval_mul r.small, r.radius, map_sub,
    d.eval_mul r.small, d.eval_mul r.small, r.ez, r.er]
  rfl

theorem flux (v : Trip C) :
    (w.via l).flux dx da h (v.via (d.eval h)) =
      d.tr (c.fluxH w v) - dx (d.prim h (c.fluxX w v)) - da (d.prim h (c.fluxA w v)) +
        d.prim h (c.dh (c.fluxH w v) + c.dx (c.fluxX w v) + c.da (c.fluxA w v)) := by
  rw [Wall.flux, ← r.fluxH, ← r.fluxX, ← r.fluxA, d.eval_eq r.small, r.dh,
    r.x.prim r.small, r.a.prim r.small, map_add, map_add]
  ring

end Graph

variable [TopologicalSpace X] [NormedAlgebra 𝓒 E]
  [p.Sound] [c.toTube.Sound] [c.Sound] [c.Works p]

theorem graph [CompleteSpace B] {h : B} (hh : ‖h‖ < reach) :
    c.Graph c.toTube id p.dx p.da h :=
  ⟨hh, c.eval_lift hh, c.eval_H hh, rfl, c.pair_dx p, c.pair_da p⟩

/-- Reference flux, in the base algebra. -/
theorem N_eq [CompleteSpace B] (w : Wall B) (v : Trip C) :
    c.N w v = w.fluxH p.dx 0 (v.via c.tr) := by
  have he : c.eval 0 = c.tr := ContinuousLinearMap.ext (c.eval_zero_height)
  have r := c.graph p (norm_zero.trans_lt reach_pos)
  rw [N, ← he]
  exact r.fluxH w v

theorem graphL [CompleteSpace L] {h : L} (hh : ‖h‖ < reach) :
    c.Graph (c.layer p) p.lift p.dxL p.daL h :=
  ⟨hh, c.evalL_lift p hh, c.evalL_H p hh, rfl, c.pair_dxL p, c.pair_daL p⟩

namespace Vacuum

variable {c p} {s : Set X} {w : Wall B} {a : Air C} (hv : c.Vacuum s w a)
include hv

theorem fluxL [CompleteSpace L] (hs : s ⊆ p.dom) {h : L} (hh : ‖h‖ < reach) :
    p.Layer s ((p.wall w).flux p.dxL p.daL h (a.v.via (c.evalL p h)))
      (p.lift (c.N w a.v) - p.dxL (c.primL p h (c.fluxX w a.v)) -
        p.daL (c.primL p h (c.fluxA w a.v))) := by
  have e := hv.div.primL hs hh hh .refl
  rw [map_zero] at e
  exact (Page.Layer.of_eq ((c.graphL p hh).flux w a.v)).trans
    ((Page.Layer.refl.add e).right (add_zero _))

variable [CompleteSpace B]

theorem flux (hs : s ⊆ p.dom) {h : B} (hh : ‖h‖ < reach) :
    p.Base s (w.flux p.dx p.da h (a.v.via (c.eval h)))
      (c.N w a.v - p.dx (c.K w h a.v) - p.da (c.G w h a.v)) := by
  have e := hv.div.prim hs hh hh .refl
  rw [map_zero] at e
  exact (Page.Base.of_eq ((c.graph p hh).flux w a.v)).trans
    ((Page.Base.refl.add e).right (add_zero _))

omit [c.Sound] in
/-- Transverse reconstruction of the potential. -/
theorem potential (hs : s ⊆ p.dom) {h : B} (hh : ‖h‖ < reach) :
    p.Base s (c.eval h a.φ) (c.tr a.φ + c.prim h ((c.wall w).normal a.v)) := by
  rw [c.eval_eq hh]
  exact Page.Base.refl.add (hv.gh.prim hs hh hh .refl)

end Vacuum

end Column
end HarmonicTransfer.FiberEquations

end

end OAI.MathematicalPhysics.NavierStokes
