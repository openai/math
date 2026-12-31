module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tile -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Core -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Regularity -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.BandT -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobFourierRegT -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Auer -- internal

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfPrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Packet API: regularity basics and algebra on punctured space

A `Packet` here just means a band on every annulus (plus discrete
echoing and zero extension). See `Price.lean`. We prove in particular:

* We can localize with any window, also for prices (`loc`). One can
  thus read off global symbol estimates away from the origin at the
  upper band edge (`sym`); conversely these suffice for an upper band.
* Torus band rules (e.g. high-low multiplication) lift through localization.
* We get moderate DSS Sobolev bounds and, for continuous families, joint
  continuity of derivatives. These already go through for `Reg`, i.e.
  packet-type regularity but with no required uniform band.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open scoped Accelerate FastAdditive

public section
noncomputable section
set_option autoImplicit false

open scoped Dominance
open DSS

-- Uniform hypotheses for API stability.

set_option linter.unusedSectionVars false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace Scale
open scoped Price

variable {K : Scale} {f g : ℋ (X 4 → E)}

theorem Reg.ub (hf : K.Reg f) (s : ℝ) : ∃ c : ℋ ℝ, K.Modt c ∧ Ev (DSS.Ub s f c) := /-impl-/
  First.Tile.uniformSob (f := fun i => loc χ i f) hf s

theorem Reg.cAt (hf : K.Reg f) (n : ℕ) :
    Ev (∀ x, x ≠ 0 → CAt n f x) := /-impl-/ by
  obtain ⟨_, _, h⟩ := hf.ub (n+3)
  obtain ⟨_, _, he⟩ := ub_embed 4 E (n+3) n (by push_cast; price)
  exact h.mono fun h x hx => (he h).reg x hx

theorem Reg.val (hf : K.Reg f) {x : ℋ (X 4)} (hx : Ev (x ≠ 0)) : K.Modt (f x) := /-impl-/ by
  obtain ⟨r, hr, h⟩ := hf.ub 3
  obtain ⟨c, _, he⟩ := ub_embed 4 E 3 0 (by norm_num)
  have : Ev (‖f x‖ ≤ c*r) := by
    evt [h, hx]
    exact (he h).eval hx
  dominance only [this, hr]

theorem Reg.congr (hf : K.Reg f) (he : Ev (f = g)) : K.Reg g := /-impl-/
  fun i => (hf i).congr (by evt [he]; rw [he])

theorem Reg.has_of (hf : K.Reg f) {k : ℋ ℕ} (he : Ev (DSS.Per k f)) (s : ℝ) :
    Ev (DSS.Has k s f) := /-impl-/ by
  obtain ⟨_, _, h⟩ := hf.ub s
  evt [h, he]
  exact h.has he

variable {P : ℋ Type} [∀ [Cur], TopologicalSpace P] [∀ [Cur], Nonempty P]

theorem Reg.joint {f : ℋ (P → X 4 → E)} (hf : ∀ p : ℋ P, K.Reg (f p))
    (hc : Ev (Continuous f)) (k : ℕ) :
    Ev (∀ p x, x ≠ 0 → Joint k f p x) := /-impl-/
  First.Tile.joint hf hc k

theorem RegT.joint {d : ℕ} {f : ℋ (P → X d → E)} (hf : ∀ p : ℋ P, K.RegT (f p))
    (hc : Ev (Continuous f)) (k : ℕ) :
    Ev (∀ p x, Joint k f p x) := /-impl-/ First.Tile.jointT hf hc k

end Scale

namespace First

open Stat

omit [FiniteDimensional ℝ E] in
lemma loc_sum {ι : Type*} {φ : X 4 → ℝ} (hw : Window φ) (i : ℤ)
    (s : Finset ι) (f : ι → X 4 → E) (x : X 4) :
    loc φ i (∑ j ∈ s, f j) x = ∑ j ∈ s, loc φ i (f j) x := /-impl-/ by
  simp only [Tile.loc_rep hw, patch, Finset.sum_apply, Finset.smul_sum]

omit [FiniteDimensional ℝ E] in
lemma loc_bilinear {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F →L[ℝ] G) (i : ℤ) (f : X 4 → E) (g : X 4 → F) :
    loc χ i (fun x => L (f x) (g x)) =
      fun x => L (loc χ i f x) (loc χBig i g x) := /-impl-/ by
  funext x
  simp only [Tile.loc_rep window_χ, Tile.loc_rep window_χBig, patch]
  by_cases h : χ (Torus.Fold.rep x) = 0
  · simp [h]
  · simp [Tile.Inner.one (tsupport_χ (subset_tsupport _ h))]

variable [Run]
attribute [local instance] Run.curr

namespace Packet
variable {a b a' b' : ℝ} {f g : ℋ (X 4 → E)}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

theorem reg (hf : Packet a b f) : N.Reg f := /-impl-/ fun i => (hf.band i).reg

theorem has (hf : Packet a b f) (s : ℝ) : Ev (DSS.Has per s f) := /-impl-/ hf.reg.has_of hf.echo s

theorem modt (hf : Packet a b f) (x : ℋ (X 4)) : N.Modt (f x) := /-impl-/ by
  by_cases hx : Ev (x = 0)
  · have : Ev (f x = 0) := by evt [hx, hf.zero] with hx hz; rw [hx, hz]
    dominance only [this]
  exact hf.reg.val (Ev.not_iff.mpr hx)

theorem bd (hf : Packet a b f) : ∃ c : ℝ, ∀ x : ℋ (X 4), N.Bd c (f x) := /-impl-/ Tile.uniform hf.modt

theorem loc (hf : Packet a b f) {φ : X 4 → ℝ} (hw : DSS.Window φ) (s : ℋ ℤ) :
    N.BandT a b (DSS.loc φ s f) := /-impl-/ Tile.band_loc hf.band hw s

theorem mono (hf : Packet a b f) (ha : a' ≤ a) (hb : b ≤ b') : Packet a' b' f := /-impl-/
  ⟨fun i => (hf.band i).mono ha hb, hf.echo, hf.zero⟩

theorem max_zero (hf : Packet a b f) : Packet (max a 0) b f := /-impl-/
  ⟨fun i => (hf.band i).max_zero, hf.echo, hf.zero⟩

theorem inter (hf : Packet a b f) (hf' : Packet a' b' f) : Packet (max a a') (min b b') f := /-impl-/
  ⟨fun i => (hf.band i).inter (hf'.band i), hf.echo, hf.zero⟩

theorem congr (hf : Packet a b f) (he : Ev (f = g)) : Packet a b g := /-impl-/ by
  refine ⟨fun i => (hf.band i).congr (by evt [he]; rw [he]), ?_, ?_⟩
  · evt [he, hf.echo] with he h
    rwa [← he]
  · evt [he, hf.zero] with he h
    rwa [← he]

theorem negl_of_lt (hf : Packet a b f) (h : b < a) (x : ℋ (X 4)) : N.Negl (f x) := /-impl-/ by
  by_cases hx : Ev (x = 0)
  · have : Ev (f x = 0) := by evt [hx, hf.zero] with hx hz; rw [hx, hz]
    dominance only [this]
  obtain ⟨i, hi⟩ := Tile.findInner (Ev.not_iff.mpr hx)
  refine ((hf.loc window_χBig (-i)).negl_of_lt h (Tile.dil i x)).congr ?_
  evt [hi]
  rw [hi.read, Tile.dil_neg]

theorem of_negl (hr : N.Reg f) (he : Ev (DSS.Per per f)) (hz : Ev (f 0 = 0))
    (hn : ∀ x : ℋ (X 4), N.Negl (f x)) :
    Packet a b f := /-impl-/ by
  refine ⟨fun i => Scale.BandT.zero.congr_negl (hr i) (fun x => ?_), he, hz⟩
  intro d
  have := Tile.bd_loc (fun y => hn y d) window_χ i x
  dominance only [this]

theorem of_sym (he : Ev (DSS.Per per f)) (hz : Ev (f 0 = 0)) (c : ℝ) (hb : 0 ≤ b)
    (h : ∀ x : ℋ (X 4), Ev (x ≠ 0) →
      N.g.Sym ⊤ f x (fun _ => freq ^ b / len x) (freq ^ c)) :
    Packet 0 b f := /-impl-/ ⟨Tile.of_sym hb h, he, hz⟩

theorem sym (hf : Packet a b f) {c : ℝ} (h : ∀ x : ℋ (X 4), N.Bd c (f x))
    {x : ℋ (X 4)} (hx : Ev (x ≠ 0)) :
    N.g.Sym ⊤ f x (fun _ => freq ^ b / len x) (freq ^ c) := /-impl-/ Tile.sym hf.band h hx

theorem zero_packet : Packet a b (fun _ => (0 : E)) := /-impl-/ by
  refine ⟨fun i => ?_, Ev.all fun x => rfl, Ev.all rfl⟩
  change N.BandT a b (DSS.loc χ i (0 : X 4 → E))
  simp only [window_χ.loc_zero]
  exact Scale.BandT.zero

theorem add (hf : Packet a b f) (hg : Packet a b g) : Packet a b (f + g) := /-impl-/ by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · simp only [window_χ.loc_add]
    exact (hf.band i).add (hg.band i)
  · evt [hf.echo, hg.echo] with h k
    intro x
    rw [Pi.add_apply, h, k]
    rfl
  · evt [hf.zero, hg.zero] with h k
    simp [h, k]

-- begin internal

private theorem clm_modt (hf : Packet a b f) {L : ℋ (E →L[ℝ] F)} (hL : N.Modt L) :
    Packet a b (fun x => L (f x)) := by
  refine ⟨fun i => ?_, hf.echo.mono (fun h x => congrArg L (h x)), ?_⟩
  · simp only [window_χ.loc_clm]
    exact (hf.band i).clm_modt hL
  · evt [hf.zero] with h
    simp [h]

-- end internal

theorem clm (hf : Packet a b f) (L : E →L[ℝ] F) :
    Packet a b (fun x => L (f x)) := /-impl-/
  hf.clm_modt (N.const_bd L).modt

theorem neg (hf : Packet a b f) : Packet a b (-f) := /-impl-/
  hf.clm (-(ContinuousLinearMap.id ℝ E))

theorem sub (hf : Packet a b f) (hg : Packet a b g) : Packet a b (f - g) := /-impl-/ by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem smul (hf : Packet a b f) {c : ℋ ℝ} (hc : N.Modt c) : Packet a b (c • f) := /-impl-/
  hf.clm_modt (L := c • ContinuousLinearMap.id ℝ E)
    (by dominance only [hc, N.const_bd (ContinuousLinearMap.id ℝ E)])

theorem finsetSum {ι : ℋ Type} [∀ [Cur], Nonempty ι]
    {s : ℋ (Finset ι)} {u : ℋ (ι → X 4 → E)}
    (hs : N.Modt (Nat.cast (R := ℝ) s.card))
    (h : ∀ i : ℋ ι, Ev (i ∈ s) → Packet a b (u i)) :
    Packet a b (∑ i ∈ s, u i) := /-impl-/ by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · refine (Scale.BandT.finsetSum' (f := fun j => DSS.loc χ i (u j)) hs
      (fun j hj => (h j hj).band i)).congr ?_
    exact Ev.all (funext fun x => (loc_sum window_χ i s u x).symm)
  · have : Ev (∀ j ∈ s, DSS.Per per (u j)) :=
      Ev.forall_dep.mpr fun j => Ev.imp_iff.mpr fun hj => (h j hj).echo
    evt [this]
    intro x
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j hj => this j hj x
  · have : Ev (∀ j ∈ s, u j 0 = 0) :=
      Ev.forall_dep.mpr fun j => Ev.imp_iff.mpr fun hj => (h j hj).zero
    evt [this]
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero this

lemma small_sum {ι : Type} (s : Finset ι) {u : ℋ (ι → X 4 → E)}
    (h : ∀ i, Packet a b (u i)) :
    Packet a b (∑ i ∈ s, u i) := /-impl-/ by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ _ (fun _ _ => add) zero_packet (fun i _ => h i)

theorem of_scalar (h : ∀ L : E →L[ℝ] ℂ, Packet a b (fun x => L (f x))) : Packet a b f := /-impl-/ by
  refine (small_sum (u := fun i x => Auer.incl E i (Auer.proj E i (f x)))
    Finset.univ ?_).congr ?_
  · intro i
    exact (h (Complex.ofRealCLM.comp (Auer.proj E i))).clm
      ((Auer.incl E i).comp Complex.reCLM)
  · apply Ev.all; intro; funext x
    rw [Finset.sum_apply, Auer.sum]

theorem bilin (hf : Packet a b f) {g : ℋ (X 4 → F)} (hg : Packet a' b' g)
    (L : E →L[ℝ] F →L[ℝ] G) :
    Packet 0 (max b b') (fun x => L (f x) (g x)) := /-impl-/ by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · simp only [loc_bilinear]
    exact (hf.band i).bilin (hg.loc window_χBig i) L
  · evt [hf.echo, hg.echo] with h k
    intro x
    simp only [h x, k x]
  · evt [hf.zero] with h; simp [h]

theorem bilin_low (hf : Packet a b f) {g : ℋ (X 4 → F)} (hg : Packet a' b' g)
    (h : b' < a) (L : E →L[ℝ] F →L[ℝ] G) :
    Packet a b (fun x => L (f x) (g x)) := /-impl-/ by
  refine ⟨fun i => ?_, (hf.bilin hg L).echo, (hf.bilin hg L).zero⟩
  simp only [loc_bilinear]
  exact (hf.band i).bilin_low (hg.loc window_χBig i) h L

end Packet

variable {P A B : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]
variable [∀ [Cur], Nonempty P] [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]

theorem Price.loc {a b : ℝ} {m : Mode} {e : ℝ} {f : ℋ (P → A → B → X 4 → E)}
    (hf : Price a b m e f) {φ : X 4 → ℝ} (hw : DSS.Window φ) (s : ℋ ℤ) :
    PriceT N a b m e (fun p i j => DSS.loc φ s (f p i j)) := /-impl-/
  ⟨fun p i j => (hf.packet p i j).loc hw s, Tile.tone_loc hf.tone hw s⟩

end First

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
