module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Placements
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Stable.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.AF.AFCompact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalSeed
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.RecutCost
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Insert.Glue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso

/-!
# Reversing a recut

Start with a pilot and the second marking. Data close to those induced
on the second marking still have a version of the original marking,
inducing data close to the original data. Apply the pilot's success to
these data and transfer back to the new marking. Anchors are still hot
relative to the original marking, so are still in the designated set.
The large enclosure cost persists by metric control in Smooth AF.

We also want a no-adjoint witness away from the intended surgery. We
can get this using small compactly supported perturbations of the
original data in the genericity argument. Do the change of marking
forwards once on such a perturbation; the witness survives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
@[expose] public section
noncomputable section

section
namespace Joint

open Filter Set Topology
open scoped ContDiff Matrix.Norms.Elementwise

namespace Recut
open SmoothBranching SmoothBranching.Extensions

section

/-!
## Compact slice changes can move with the solution

In chart convergence respecting the marking, suppose a second slice
is also a marking and differs only on a compact set. This second slice
transports exactly in charts on any compact, and joins seamlessly to the
original moving marking. This gives moving markings to which open tests
apply. The data there converge locally smoothly and are unchanged outside
the same compact as before.
-/

variable {X Y : Mission} {S : Set (V 3)}

def reset (X : Mission) (τ : V 3 → X.M) : Mission := ⟨X.toRegion, τ⟩

/-- Changing the slice on a compact set. -/
structure Move (X : Mission) (τ : V 3 → X.M) (S : Set (V 3)) : Prop where
  valid : X.Valid
  next : (reset X τ).Valid
  compact : IsCompact S
  eq : EqOn τ X.σ Sᶜ

variable {τ : V 3 → X.M}

lemma Move.symm (h : Move X τ S) : Move (reset X τ) X.σ S :=
  ⟨h.next, h.valid, h.compact, h.eq.symm⟩

lemma Move.of_surface [Split.API] (h : X.Valid) (hS : IsCompact S)
    (he : EqOn τ X.σ Sᶜ) (hs : ∀ x, Surface X.toRegion τ x) :
    Move X τ S :=
  ⟨h, Split.recut h (fun x => (hs x).mem) (fun x => (hs x).cd) (fun x => (hs x).pos)
     (he.eventuallyEq_of_mem hS.compl_mem_cocompact),
   hS, he⟩

lemma Move.data [SurfaceAPI] (h : Move X τ S) :
    EqOn (reset X τ).data X.data Sᶜ :=
  fun _ hx => data_eq _ (h.eq.eventuallyEq_of_mem (h.compact.isClosed.isOpen_compl.mem_nhds hx))

lemma Move.map [Split.API] [SurfaceAPI] (h : Move X τ S) (hY : Y.Valid) {f : X.M → Y.M}
    (hf : X.LocalIso Y.toRegion ∞ f) (he : f ∘ X.σ = Y.σ) :
    Move Y (f ∘ τ) S ∧ (reset Y (f ∘ τ)).data = (reset X τ).data := by
  have hs (x) : Surface X.toRegion τ x := surface_of_MG h.next x
  exact ⟨.of_surface hY h.compact (he ▸ h.eq.comp_left) (fun x => (hs x).map hf),
    funext fun x => (hs x).data_map hY.toRegular hf⟩

variable {e : V 4 → X.M} {h : V 4 → Mat 4 4}
  {Z : ℕ → Mission} {f : (i : ℕ) → V 4 → (Z i).M}
  {k : ℕ → V 4 → Mat 4 4} {a b : V 3 → V 4}

/-- Carrying open tests for the new marking, on compact pieces of the old marking. -/
def Carries (X : Mission) (τ : V 3 → X.M) (Z : ℕ → Mission) (v : (i : ℕ) → V 3 → (Z i).M) : Prop :=
  ∀ (T : Test) K, IsCompact K → MapsTo X.σ K (T.hot (reset X τ)) →
    ∀ᶠ i in atTop, MapsTo (Z i).σ K (T.hot (reset (Z i) (v i)))

lemma Frames.carry (hp : Frames X e h Z f k a) {v : (i : ℕ) → V 3 → (Z i).M}
    (hv : Frames (reset X τ) e h (fun i => reset (Z i) (v i)) f k b) :
    Carries X τ Z v := by
  intro T K hK hhot
  have ev : ∀ᶠ i in atTop, ∀ x ∈ K, f i (a x) ∈ T.hot (reset (Z i) (v i)) := by
    rw [← hp.mark] at hhot
    refine hK.eventually_all fun x hx => ?_
    exact (tendsto_fst.prodMk
      ((hp.cd.continuous.continuousAt (x := x)).tendsto.comp tendsto_snd)).eventually
      (T.stable hv _ (hhot hx))
  filter_upwards [ev, hp.marking K hK] with i hi he x hx
  rw [← he hx]
  exact hi x hx

lemma Frames.transport [Split.API] [SurfaceAPI]
    (hp : Frames X e h Z f k a) (hm : Move X τ S)
    (hc : ContDiff ℝ ∞ b) (hb : e ∘ b = τ) :
    ∃ v : (i : ℕ) → V 3 → (Z i).M, Carries X τ Z v ∧
      (∀ᶠ i in atTop, Move (Z i) (v i) S) ∧
      ∀ x, TendsCAt ∞ atTop (fun i => (reset (Z i) (v i)).data) (reset X τ).data x := by
  classical
  subst τ
  let v (i : ℕ) (x : V 3) := if x ∈ S then f i (b x) else (Z i).σ x
  have hb' : EqOn b a Sᶜ := by
    intro x hx
    exact hp.base.inj ((hm.eq hx).trans (congrFun hp.mark.symm x))
  have he (i) : EqOn (v i) (Z i).σ Sᶜ := fun _ hx => ite_eq_right hx
  have hv (K) (hK : IsCompact K) : ∀ᶠ i in atTop, EqOn (f i ∘ b) (v i) K := by
    filter_upwards [hp.marking K hK] with i hi x hx
    by_cases hs : x ∈ S
    · exact (ite_eq_left hs).symm
    rw [Function.comp_apply, hb' hs, he i hs]
    exact hi hx
  have ht := hp.toPlacements.transport hp.valid.toRegular
    (hp.eventually.mono fun i hi => hi.toRegular) hc (surface_of_MG hm.next) hv
  have hS : ∀ᶠ i in atTop, ∀ x ∈ S, Surface (Z i).toRegion (v i) x :=
    hm.compact.eventually_all fun x _ => (ht x).1
  have hm' : ∀ᶠ i in atTop, Move (Z i) (v i) S := by
    filter_upwards [hp.eventually, hS] with i hi hs
    refine .of_surface hi hm.compact (he i) fun x => ?_
    by_cases hx : x ∈ S
    · exact hs x hx
    · exact (surface_of_MG hi x).congr
        ((he i).eventuallyEq_of_mem (hm.compact.isClosed.isOpen_compl.mem_nhds hx))
  refine ⟨v, hp.carry (b := b) ?_, hm', fun x => (ht x).2⟩
  exact ⟨hp.toPlacements, hc, rfl, hv, hm.next, hm'.mono fun _ hi => hi.next⟩

end

section

/-!
## Flow between two markings, both ways in Smooth AF

For smooth local data perturbations we use stability in splitting
coordinates on any compact. We carry the second marking with its
fixed compact support, so the induced data vary in Smooth AF.
This gives a reversible *relation* between neighborhoods of the two
pilots; we need no choice of gauge giving a continuous map.
-/

variable [Split.API] [Stable.API] {X Y : Mission}

/-- Marked isometries preserve open tests. -/
lemma Test.map (T : Test) (hx : X.Valid) (hy : Y.Valid)
    {f : X.M → Y.M} (hf : X.LocalIso Y.toRegion ∞ f) (he : f ∘ X.σ = Y.σ) :
    MapsTo f (T.hot X) (T.hot Y) := by
  obtain ⟨p⟩ := Split.split hx.toDev
  -- Use the base chart from the stability theorem, applied in the trivial case.
  obtain ⟨_, _, hp⟩ := Stable.API.frames hx p (Y := fun _ => X) (.of_forall fun _ => hx)
    (fun _ _ => (Stable.API.vac hx).cd.contDiffAt.tendsCAt)
  have hf' : Frames X p.e p.lor.mat (fun _ => Y) (fun _ => f ∘ p.e) (fun _ => p.lor.mat) (tx 0) :=
    { base := hp.base
      tends := fun x => (hp.tends x).contDiffAt.tendsCAt
      patch := fun _ _ => .of_forall fun _ =>
        ⟨_, subset_univ _, hp.base.reg, hf.comp hp.base.iso⟩
      cd := hp.cd
      mark := hp.mark
      marking := fun _ _ => .of_forall fun _ x _ =>
        (congrArg f (p.mark x)).trans (congrFun he x)
      valid := hx
      eventually := .of_forall fun _ => hy }
  intro x hx'
  obtain ⟨z, rfl⟩ := hp.base.surj (T.subset hx hx')
  obtain ⟨_, hz⟩ := (T.stable hf' z hx').curry.exists
  exact hz.self_of_nhds

variable [SurfaceAPI] [AF.API]
  {τ : V 3 → X.M} {S : Set (V 3)} {p p' : AF}

omit [Split.API] in
lemma Move.exists_af (hm : Move X τ S) (hp : X.data = p.d) :
    ∃ p' : AF, (reset X τ).data = p'.d ∧ p'.m = p.m := by
  obtain ⟨p', hp', hm'⟩ :=
    p.exists_change hm.compact (Stable.API.vac hm.next) (hp ▸ hm.data)
  exact ⟨p', hp'.symm, hm'⟩

/-- Given either marking as the starting one, we can perturb its data
and get corresponding perturbations of the other, carrying open tests. -/
lemma Move.flow [Cau.DevSeed] [Cau.CBG]
    (hm : Move X τ S) (hp : X.data = p.d) (hp' : (reset X τ).data = p'.d)
    {q : ℕ → AF} (hq : Tendsto q atTop (𝓝 p)) :
    ∃ (q' : ℕ → AF) (Z : ℕ → Mission) (v : (i : ℕ) → V 3 → (Z i).M),
      Tendsto q' atTop (𝓝 p') ∧ Carries X τ Z v ∧
      ∀ᶠ i in atTop, Move (Z i) (v i) S ∧ (Z i).data = (q i).d ∧
        (reset (Z i) (v i)).data = (q' i).d := by
  have exists_z (i) : ∃ Y : Mission, Y.Valid ∧ Y.data = (q i).d := by
    obtain ⟨_, _, _, h, hd⟩ := (q i).vac.exists_mg
    exact ⟨⟨⟨_, _, _⟩, _⟩, h, hd⟩
  choose Z hz hd using exists_z
  have ht : TendsCOn ∞ atTop (fun i => (Z i).data) X.data univ := by
    rw [funext hd, hp]
    exact fun x _ => AF.tendsC hq x
  obtain ⟨s⟩ := Split.split hm.valid.toDev
  obtain ⟨_, _, hf⟩ := Stable.API.frames hm.valid s (.of_forall hz) ht
  have hc : ContDiff ℝ ∞ (s.e.symm ∘ τ) := by
    refine contDiff_iff_contDiffAt.mpr fun x => cdAt_flat_iff.mp ?_
    exact (s.cd_symm.cdAt (hm.valid.isOpen.mem_nhds (hm.next.mem x))).comp
      (M := flat 3) x (hm.next.cd x trivial)
  obtain ⟨v, hv, hmove, ht'⟩ := hf.transport hm hc (funext fun x => s.right (hm.next.mem x))
  rw [hp'] at ht'
  obtain ⟨q', hq', hd'⟩ := AF.exists_tendsto_change hm.compact hq p' (fun x _ => ht' x)
    (hmove.mono fun i hi => ⟨Stable.API.vac hi.next, hd i ▸ hi.data⟩)
  refine ⟨q', Z, v, hq', hv, ?_⟩
  filter_upwards [hmove, hd'] with i hi hi' using ⟨hi, hd i, hi'.symm⟩

end

/-! ## Reversal -/

variable [Split.API] [Stable.API] [SurfaceAPI]
  {P : ∀ X : Region, Set X.M → Prop} {T : Test}
  {p p' : AF} {X : Mission} {τ : V 3 → X.M} {K S : Set (V 3)}

/-- Success for the given marking, with K black. -/
def Anchored (P : ∀ X : Region, Set X.M → Prop) (p : AF) (K : Set (V 3)) : Prop :=
  ∃ X : Mission, X.Valid ∧ X.data = p.d ∧
    ∃ D, P X.toRegion D ∧ MapsTo X.σ K D

lemma Move.anchored [Cau.DevAPI]
    (hm : Move X τ S) (hp : X.data = p.d) (hp' : (reset X τ).data = p'.d)
    (hw : Win P p T) (hot : MapsTo τ K (T.hot X)) : Anchored P p' K := by
  obtain ⟨Y, hy, hd, D, hD, hsub⟩ := hw
  obtain ⟨f, hf, he⟩ := hy.terminal hm.valid.toDev (hp.trans hd.symm)
  obtain ⟨my, hd'⟩ := hm.map hy hf.toLocalIso he
  exact ⟨reset Y (f ∘ τ), my.next, hd'.trans hp', D, hD,
    fun _ hx => hsub (T.map hm.valid hy hf.toLocalIso he (hot hx))⟩

variable [AF.API] [Cau.DevSeed] [Cau.CBG]

lemma Move.eventually_anchored [Cau.DevAPI]
    (hm : Move X τ S) (hp : X.data = p.d) (hp' : (reset X τ).data = p'.d)
    (hw : ∀ᶠ q in 𝓝 p, Win P q T) (hK : IsCompact K) (hot : MapsTo τ K (T.hot X)) :
    ∀ᶠ q' in 𝓝 p', Anchored P q' K := by
  rw [eventually_iff_seq_eventually]
  intro q' hq'
  obtain ⟨q, Z, v, hq, hc, he⟩ := hm.symm.flow hp' hp hq'
  filter_upwards [he, hq.eventually hw, hc T K hK hot] with i hi hw hh
  exact hi.1.symm.anchored hi.2.2 hi.2.1 hw hh

variable [Insert.GenericAPI]

lemma Move.frequently_witness
    (hm : Move X τ S) (hp : X.data = p.d) (hp' : (reset X τ).data = p'.d)
    (hs : ∃ R, p.d.StaticEnd p.m R)
    {D : Set (V 3)} (hD : IsCompact D) (hw : Insert.Witness p.d D)
    (y : V 3) :
    ∃ᶠ q' in 𝓝 p', (∃ R, q'.d.StaticEnd q'.m R) ∧
      ∃ C, IsCompact C ∧ y ∉ C ∧ Insert.Witness q'.d C := by
  -- Make a new witness on original data, well outside the recutting region.
  have hS := hm.compact.insert y
  obtain ⟨c, hc⟩ := Filter.nonempty_of_mem (hD.union hS).compl_mem_cocompact
  obtain ⟨K, v, hK, hv, hvw⟩ :=
    Insert.GenericAPI.perturb p.vac hD (show c ∉ D from fun h => hc (.inl h)) hw
  obtain ⟨q, hq, hd⟩ := AF.exists_tendsto_change hK (tendsto_const_nhds (x := p)) p hv
    (.of_forall fun i => ⟨(hvw i).1, (hvw i).2.1⟩)
  obtain ⟨q', _, _, hq', _, he⟩ := hm.flow hp hp' hq
  -- Transfer static tail and witness to second data.
  apply hq'.frequently
  apply Eventually.frequently
  filter_upwards [he, hd]
  rintro i ⟨hi, hd, hd'⟩ hv
  obtain ⟨_, heq, U, hU, hw⟩ := hvw i
  rw [← hv] at heq hw
  have he' : EqOn (q' i).d (q i).d Sᶜ := hd ▸ hd' ▸ hi.data
  refine ⟨AF.static_of_compact hm.compact he' (AF.static_of_compact hK heq hs), ?_⟩
  obtain ⟨C, hC, hci, hsub⟩ := exists_compact_subset
    (hS.isClosed.isOpen_compl.inter isOpen_interior)
    (show c ∈ (insert y S)ᶜ ∩ interior U from
      ⟨fun h => hc (.inr h), mem_interior_iff_mem_nhds.mpr hU⟩)
  have hws := hw C (fun _ hx => interior_subset (hsub hx).2) ⟨_, hci⟩
  exact ⟨C, hC, fun hy => (hsub hy).1 (.inl rfl),
    hws.congr (he'.symm.mono fun _ hx h => (hsub hx).1 (.inr h))⟩

theorem reversal [Cau.DevAPI] : API := by
  constructor
  rintro P A ⟨p, X, T, hs, ⟨D, hD, hwd⟩, hx, hp, ⟨K, B, τ, hK, hB, hτ, he, hot, hcost⟩, hw⟩
  obtain ⟨S, hS, he⟩ := mem_cocompact.mp he
  have hm : Move X τ S := ⟨hx, hτ, hS, he⟩
  obtain ⟨p', hp', hm'⟩ := hm.exists_af hp
  -- Openness after reversing the recut. Cost persists.
  have ha := hm.eventually_anchored hp hp' hw hK hot
  change Cost (reset X τ).data _ _ _ at hcost
  rw [hp', ← hm'] at hcost
  have hc : ∀ᶠ q in 𝓝 p', Cost q.d K B.closed (A * q.m ^ 2) :=
    hcost.stable (fun _ _ hc => (AF.metric_lower p' hc).mono fun _ h x _ => h x)
      (tendsto_const_nhds.mul ((AF.continuous_m.tendsto p').pow 2))
  -- Take nearby data with a witness for the new pilot.
  have hf := hm.frequently_witness hp hp' hs hD hwd B.c
  obtain ⟨q, ⟨hs', hw'⟩, he'⟩ := (hf.and_eventually (eventually_eventually_nhds.mpr (hc.and ha))).exists
  exact ⟨q, hs', K, B, hK, hB, hw', he'⟩

end Recut
end Joint
end

namespace Assembly.Joint
attribute [scoped instance] BlackHoleFormation.Joint.Recut.reversal
end Assembly.Joint

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
