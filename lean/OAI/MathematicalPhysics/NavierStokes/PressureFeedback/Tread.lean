module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Flight
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Child
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Lens
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Return

/-!
# Using the slots along a path

Bookkeeping for how the intrinsic stroke evolves the leading deformation.
The jar-like slot is used in isolation here, on its own reference
frame (for the solve); it acts on the actual frame, with which the
reference need agree only on active apertures.

Also commuting sums through transmission, with nearly internal dependence on the index.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback

open Analysis.AsymptoticField Set
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise

variable [Scale]

namespace NonlinearStack

open SymbolAlgebra DifferentialLayer

/-! ## Using a slot on the actual deformation -/

variable {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} {w : World I}

variable {z : Venue I}

section
open Stroke
variable {s s' : Stroke} {ν ν' : 𝓡 → AsymptoticMatrix3} {r r' v : 𝓡 → AsymptoticVector3}
variable {D : Set 𝓡} {a : 𝓡}

theorem transport_test (h : s.Tangent D a ν r v)
    (hk : s'.k = s.k) (hf : EqOn s'.F s.F D)
    (hb : EqOn ν' ν D)
    (hr : EqOn r' r D) : s'.Tangent D a ν' r' v where
  reg := h.reg
  tan := hk.symm ▸ h.tan
  test t ht u hu := by
    rw [hr ht, G, B, hf ht, hb ht]
    exact h.test _ ht u (hk ▸ hu)

theorem transport_solver {T} (h : s.Solver D a ν T)
    (hk : s'.k = s.k) (hf : EqOn s'.F s.F D)
    (hb : EqOn ν' ν D) :
    s'.Solver D a ν' T where
  solves hr := transport_test (h.solves hr) hk hf hb (eqOn_refl ..)
  uniq hv hw := h.uniq (transport_test hv hk.symm hf.symm hb.symm (eqOn_refl ..))
    (transport_test hw hk.symm hf.symm hb.symm (eqOn_refl ..))

end

namespace SingleAngleGeometry

/-- Stroke using the actual incoming deformation, not the reference of the solver. -/
def move (u : SingleAngleGeometry w) (m : DifferentialLayer.Vec w.Sym)
    (F : DifferentialLayer.Defo w.Sym) (z : Venue I) : Stroke :=
  { u.stroke m z with F := w.pathM z F.1 }

/-- Compatibility data for use at one slot and one location. -/
structure Tread (u : SingleAngleGeometry w) (s : Score w J) (i : Slot J) (m : DifferentialLayer.Vec w.Sym)
    (F F' : DifferentialLayer.Defo w.Sym) (z : Venue I) : Prop where
  world : w.OK
  loc : z.1 ∈ w.W
  suits : u.Suits s i F
  link : F' = F + u.offset m
  active : s.Active i z → u.StrokeFacts m z
  quiet : ¬ s.Active i z → u.Quiet m z
  muted : ¬ s.Active i z → EqOn (w.pathV z (u.d ∘ m)) 0 w.U

namespace Tread

variable {u : SingleAngleGeometry w} {s : Score w J} {i : Slot J}
  {m : DifferentialLayer.Vec w.Sym} {F F' : DifferentialLayer.Defo w.Sym}
variable (h : u.Tread s i m F F' z)
include h

local notation "σ" => u.move m F z

open Stroke
variable {t : 𝓡}

theorem silent (ha : ¬ s.Active i z) : EqOn (σ).n 0 w.U :=
  fun _ => (h.quiet ha).n _

theorem still (ha : ¬ s.Active i z) (ht : t ∈ w.U) : intervalIntegral w.start t (σ).n = 0 :=
  intervalIntegral_eq_zero_of_uIcc fun _ hs => h.silent ha
    (h.world.ord.uIcc_subset h.world.start ht hs)

theorem agrees (ha : s.Active i z) : EqOn (σ).F (u.stroke m z).F w.U :=
  fun t ht => (h.suits.agree h.loc ha t ht).1

theorem agrees_rate (ha : s.Active i z) :
    EqOn (w.pathM z F.2) (w.pathM z u.F.2) w.U :=
  fun t ht => (h.suits.agree h.loc ha t ht).2

theorem solver (ha : s.Active i z) :
    (σ).Solver w.U w.start (w.pathM z F.2) (u.pathSolve z) :=
  transport_solver (h.active ha).solver (s' := σ) rfl (h.agrees ha) (h.agrees_rate ha)

theorem tangent : (σ).Tangent w.U w.start (w.pathM z F.2) (w.pathV z (u.d ∘ m)) (σ).n := by
  by_cases ha : s.Active i z
  · exact transport_test (h.active ha).n (s' := σ) rfl (h.agrees ha) (h.agrees_rate ha) (eqOn_refl ..)
  · refine ⟨h.world.pathV h.loc _, fun t ht => ?_, fun t ht x hx => ?_⟩
    · rw [h.silent ha ht]; simp
    · rw [h.muted ha ht, h.silent ha ht, h.still ha ht]; simp

theorem good (det : ∀ t ∈ w.U, (w.pathM z F.1 t).det = 1) :
    (σ).Good w.U :=
  ⟨h.world.open_U.uniqueDiffOn, h.world.ord, h.world.pathM h.loc _, det,
    h.tangent.reg, h.tangent.tan⟩

theorem child : EqOn (w.pathM z F'.1) ((σ).child w.start) w.U := by
  intro t ht
  rw [h.link, Prod.fst_add, World.pathM, A.mat_add]
  change (σ).F t + w.pathM z (u.offset m).1 t = _
  by_cases ha : s.Active i z
  · rw [((h.active ha).change t ht).1, h.agrees ha ht]
    change (u.stroke m z).F t + (_ - (u.stroke m z).F t) = _
    rw [add_sub_cancel, Stroke.child, Stroke.child, h.agrees ha ht]; rfl
  · rw [((h.quiet ha).change t ht).1, Stroke.child, H, l, h.still ha ht]; simp

theorem rate : EqOn (w.pathM z F'.2) ((σ).rate w.start (w.pathM z F.2)) w.U := by
  intro t ht
  rw [h.link, Prod.snd_add, World.pathM, A.mat_add]
  change w.pathM z F.2 t + w.pathM z (u.offset m).2 t = _
  by_cases ha : s.Active i z
  · rw [((h.active ha).change t ht).2, (h.suits.agree h.loc ha t ht).2,
      add_sub_cancel, Stroke.rate, Stroke.rate, (h.suits.agree h.loc ha t ht).2,
      Stroke.N, Stroke.N, h.agrees ha ht]; rfl
  · rw [((h.quiet ha).change t ht).2, Stroke.rate, H, l, h.still ha ht, Stroke.N, h.silent ha ht]
    simp

/-- Full pair unchanged in a blank slot. -/
theorem blank (ha : ¬ s.Active i z) (ht : t ∈ w.U) :
    w.pathF z F' t = w.pathF z F t := by
  rw [h.link]
  change w.pathF z F t + w.pathF z (u.offset m) t = _
  have c := (h.quiet ha).change t ht
  exact add_eq_left.mpr (Prod.ext c.1 c.2)

end Tread

variable {u : SingleAngleGeometry w} {s : Score w J} {i : Slot J} {m : DifferentialLayer.Vec w.Sym}

theorem Station.tread (h : u.Station s i) {F F'} (hl : Launch s i m)
    (hf : u.Suits s i F) (link : F' = F + u.offset m) (hz : z.1 ∈ w.W) :
    u.Tread s i m F F' z := by
  have muted ha t := fun ht =>
    ((h.slot hl).dormant (t := t) hz ha ht).2.1
  exact ⟨h.ok.world, hz, hf, link, fun ha => h.strokeFacts hz ha m,
    fun ha => u.quiet m h.ok.world hz (muted ha),
    fun ha _ => muted ha _⟩

theorem tread_ref (hs : s.OK) (hu : u.Good s i) (small : u.small = 0)
    (l : Launch s i m) (hz : z.1 ∈ w.W) :
    u.Tread s i m u.F (u.F + u.offset m) z :=
  Station.tread ⟨hu, hs, settles_zero small⟩ l hu.self rfl hz

end SingleAngleGeometry

/-! ## Crossing the actual slots -/

namespace Flight.Path

variable {b : Flight w J} {s : Score w J} {x : Venue I}

theorem station (h : b.Path s) (hs : s.OK) (i) : (b.cup i).Station s i :=
  ⟨h.cup i, hs, SingleAngleGeometry.settles_zero (h.zero i)⟩

theorem slot (h : b.Path s) (ok : s.OK) (i) : (b.cup i).SlotFacts s i (b.m i) :=
  (h.station ok i).slot (h.launch i)

theorem tread (h : b.Path s) (hs : s.OK) (i : Slot J) (hx : x.1 ∈ w.W) :
    (b.cup i).Tread s i (b.m i) (b.F i.castSucc) (b.F i.succ) x :=
  (h.station hs i).tread (h.launch i) (h.suits i) (h.link i) hx

theorem det_point (h : b.Path s) (hs : s.OK) (hx : x.1 ∈ w.W)
    (h₀ : ∀ t ∈ w.U, (w.pathM x (b.F 0).1 t).det = 1) (j) :
    ∀ t ∈ w.U, (w.pathM x (b.F j).1 t).det = 1 := by
  refine Fin.induction h₀ ?_ j
  intro i ih t ht
  have g := h.tread hs i hx
  rw [g.child ht]
  exact (g.good ih).child_det hs.start ht

theorem child (h : b.Path s) (ok : s.OK) (i) :
    b.F i.succ = (s.cell i).fChild (b.F i.castSucc) (b.v i) :=
  (h.link i).trans ((h.slot ok i).fits (h.suits i)).child.symm

theorem pref (h : b.Path s) (ok : s.OK) (n) : DifferentialLayer.DPred (s.stack.pref n) (b.F n) := by
  induction n using Fin.cases with
  | zero => exact (h.suits 0).pref
  | succ i =>
    rw [h.link i]
    let t := h.station ok i
    exact t.inv.addD
      (DPred.mono (h.suits i).pref fun _ f => Score.pref_mono f (Nat.le_succ _))
      (DPred.mono (h.slot ok i).offset fun _ g => g.1)

omit [Scale] in
private theorem avg_child {A : Type} [CommRing A] {c : DifferentialLayer.Cell A} (l : c.Laws)
    {F} (hf : ∀ i j, c.slow (F.1 i j)) (v) : (c.fChild F v).1.map c.avg = F.1 := by
  have e : (c.parent F).1 = F.1 := Matrix.ext fun i j => hf i j
  rw [Cell.fChild, e]
  change (F.1 * (1 + DifferentialLayer.jacobian c.b _)).map _ = _
  rw [mul_add, mul_one]
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply,
    map_add, map_sum, DifferentialLayer.jacobian_apply, l.avg_mul_left (hf _ _), l.avg_b, mul_zero,
    Finset.sum_const_zero, add_zero]
  exact hf i j

theorem mean (h : b.Path s) (ok : s.OK) (i) :
    (b.F i.succ).1.map (s.cell i).avg = (b.F i.castSucc).1 := by
  rw [h.child ok]
  exact avg_child (ok.laws i) (fun a b => ((h.suits i).pref.1 a b).1.slow) _

end Flight.Path

end NonlinearStack

/-!
## Passing sums

At a fixed stroke, instantaneous or with retarded tangent solver,
passing a joint NI sum gives the sum of the passes, with joint NI.
-/

namespace Stroke

open Matrix

variable {D : Set 𝓡} {a b e : 𝓡}
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {F : Type} {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]

/-- Jointly nearly internal decomposition into summands. -/
structure Parts (D : Set 𝓡) (a b : 𝓡) (f : 𝓡 → E) (p : 𝓡 → 𝓡 → E) : Prop where
  joint : NearlyInternalOn (fun z => p z.2 z.1) (D ×ˢ irange a b)
  eq : ∀ t ∈ D, f t = isum a b (fun j => p j t)

namespace Parts

variable {f g : 𝓡 → E} {p q : 𝓡 → 𝓡 → E}

omit [NormedSpace 𝓡 E] in
theorem slice (h : Parts D a b f p) {t} (ht : t ∈ D) :
    NearlyInternalOn (fun j => p j t) (irange a b) :=
  h.joint.comp ((NearlyInternalOn.const t).prod NearlyInternalOn.id) fun _ hj => ⟨ht, hj⟩

variable [ModelVectorSpace E E₀] [ModelVectorSpace F F₀]

theorem ni (h : Parts D a b f p) : NearlyInternalOn f D :=
  (NearlyInternalOn.isum h.joint).congr h.eq

theorem add (h : Parts D a b f p) (k : Parts D a b g q) :
    Parts D a b (fun t => f t + g t) (fun j t => p j t + q j t) :=
  ⟨h.joint.add k.joint,
    fun _ ht => by rw [h.eq _ ht, k.eq _ ht, isum_add (h.slice ht) (k.slice ht)]⟩

theorem sub (h : Parts D a b f p) (k : Parts D a b g q) :
    Parts D a b (fun t => f t - g t) (fun j t => p j t - q j t) :=
  ⟨h.joint.sub k.joint,
    fun _ ht => by rw [h.eq _ ht, k.eq _ ht, isum_sub (h.slice ht) (k.slice ht)]⟩

theorem map (h : Parts D a b f p)
    (L : 𝓡 → E → F) (hn : NearlyInternalOn (fun z => L z.1 z.2) (D ×ˢ univ))
    (hs : ∀ t u v, L t (u - v) = L t u - L t v) :
    Parts D a b (fun t => L t (f t)) (fun j t => L t (p j t)) := by
  refine ⟨hn.comp (NearlyInternalOn.id.fst.prod h.joint) fun _ hp => ⟨hp.1, trivial⟩, ?_⟩
  intro t ht
  rw [h.eq _ ht]
  exact (isum_map (h.slice ht) (hn.comp ((NearlyInternalOn.const t).prod NearlyInternalOn.id)
    fun _ _ => ⟨ht, trivial⟩) (hs t)).symm

theorem prim (h : Parts D a b f p) (hd : D.OrdConnected) (he : e ∈ D) :
    Parts D a b (fun t => intervalIntegral e t f) (fun j t => intervalIntegral e t (p j)) := by
  refine ⟨NearlyInternalOn.ci ?_ (.const _) NearlyInternalOn.id.fst, ?_⟩
  · exact h.joint.comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst.snd) fun _ hx =>
      ⟨hd.uIcc_subset he hx.1.1 hx.2, hx.1.2⟩
  intro t ht
  have hs := hd.uIcc_subset he ht
  exact (intervalIntegral_congr fun _ hx => h.eq _ (hs hx)).trans
    (intervalIntegral_isum (h.joint.mono (prod_mono hs subset_rfl)))

variable {r : 𝓡 → AsymptoticVector3} {w : 𝓡 → 𝓡 → AsymptoticVector3}

theorem mulVec (h : Parts D a b r w) {M : 𝓡 → AsymptoticMatrix3} (hM : NearlyInternalOn M D) :
    Parts D a b (fun t => M t *ᵥ r t) (fun j t => M t *ᵥ w j t) :=
  h.map (fun t u => M t *ᵥ u)
    ((hM.comp NearlyInternalOn.id.fst (fun _ hp => hp.1)).mulVec NearlyInternalOn.id.snd)
    fun _ _ _ => Matrix.mulVec_sub ..

theorem odot (h : Parts D a b r w) {u : 𝓡 → AsymptoticVector3} (hu : NearlyInternalOn u D) :
    Parts D a b (fun t => DifferentialLayer.odot (u t) (r t))
      (fun j t => DifferentialLayer.odot (u t) (w j t)) := by
  apply h.map (fun t v => DifferentialLayer.odot (u t) v)
  · have hi : NearlyInternalOn (fun z : 𝓡 × AsymptoticVector3 => u z.1) (D ×ˢ univ) :=
      hu.comp NearlyInternalOn.id.fst fun _ hp => hp.1
    exact (hi.vecMulVec NearlyInternalOn.id.snd).add (NearlyInternalOn.id.snd.vecMulVec hi)
  · intros
    simp only [DifferentialLayer.odot, Matrix.vecMulVec_sub, Matrix.sub_vecMulVec]
    abel

variable {s : Stroke} {S : 𝓡 → AsymptoticMatrix3} {P : 𝓡 → 𝓡 → AsymptoticMatrix3}

theorem byColumn (h : Parts D a b S P) {u : 𝓡 → AsymptoticVector3} (hu : NearlyInternalOn u D) :
    Parts D a b (fun t => S t *ᵥ u t) (fun j t => P j t *ᵥ u t) :=
  h.map (fun t A => A *ᵥ u t)
    (NearlyInternalOn.id.snd.mulVec (hu.comp NearlyInternalOn.id.fst fun _ hp => hp.1))
    fun _ _ _ => Matrix.sub_mulVec ..

theorem feed (h : Parts D a b S P) (hs : s.Good D) (he : e ∈ D) :
    Parts D a b (s.feed e S) (fun j => s.feed e (P j)) :=
  ((h.byColumn hs.K_reg.ni).mulVec hs.reg.ni.transpose).prim hs.ord he

theorem pass (h : Parts D a b S P) (hs : s.Good D) (he : e ∈ D) :
    Parts D a b (s.pass e S) (fun j => s.pass e (P j)) :=
  h.add ((((h.feed hs he).mulVec hs.L_reg.ni).mulVec hs.reg.ni).odot hs.N_reg.ni)

section Apron
open NonlinearStack

variable {I : Type} [Fintype I] [DecidableEq I] {W : World I} {x : Venue I}

theorem pathSolve (h : Parts W.U a b r w) (hw : W.OK) (u : SingleAngleGeometry W) (hx : x.1 ∈ W.W) :
    Parts W.U a b (u.pathSolve x r) (fun j => u.pathSolve x (w j)) := by
  have hi (M) := (hw.pathM hx M).ni
  have hL := h.mulVec (hi u.L)
  exact hL.sub ((((hL.mulVec (hi u.V)).prim hw.ord hw.start).mulVec (hi u.U)).mulVec (hi u.drift))

theorem via (h : Parts W.U a b S P) (hw : W.OK) (u : SingleAngleGeometry W) (hx : x.1 ∈ W.W)
    (hs : s.Good W.U) (he : e ∈ W.U) :
    Parts W.U a b (s.via (u.pathSolve x) e S) (fun j => s.via (u.pathSolve x) e (P j)) :=
  h.add ((((h.feed hs he).pathSolve hw u hx).mulVec hs.reg.ni).odot hs.N_reg.ni)

end Apron
end Parts
end Stroke
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
