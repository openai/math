module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.LagTune
public import OAI.NumberTheory.Langlands.UFrame.Branch
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagFlat
import OAI.NumberTheory.Langlands.FundamentalCurve.LockTie

/-!
# Certifying Audits

We isolate the exact positive criteria (`Stereo`, `Crossfade`)
for a pickup at one endpoint trajectory to work with the
year witnesses across *all* cabins, arms and angle refinements.

In the stereo (regular) case the year pickup must preserve distances
in the limit. In the crossfade (thin) case, we ask only for preservation
on the merged part, but in a resolution-breaking sense: over almost
every middle year. And we ask pickup to actually merge the axes as
indicated by the tie.

Both cases apply without change to horizontal and vertical trajectories.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RX

open scoped Ac
open FundamentalCurve LatticeModifications Filter _root_.Topology Display Showroom WireSys Low Diagonal

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable [Serre.Available.{0}] [Brew] [Blend]
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
variable {L : T.Lock} {p : Nat.Primes}

variable {k : Fieldkit B} {d : Place.Actual k.bg p}
variable {t : Timbral d} {F : WireSys B.R.N}
variable {J : Type} [Finite J]
variable (c : Tuner L p F d.R d.emb)
variable {I : Type} (U : UFrame I) (n : I → Mark p)

local notation "P" => L.prod (Option J)

variable {K : Type} [Finite K]
variable (y : J) (e : Option K ↪ Option J) (merge : Option J → Option K)
variable (res : (L.prod (Option J)).Spec (L.prod (Option K)))

local notation "H" => L.prod (Option K)
local notation "inc" => L.reindex e


structure Binds : Prop where
  omitted (j) : j ∈ Set.range e ↔ j ≠ some y
  left : Function.LeftInverse merge e
  axes (j) {X} (x : L.unary.pred X) :
    res.sp (L.axis j x) = L.axis (merge j) x
  back {X} (x : (H).pred X) : res.sp (inc x) = x


variable {y e merge res}

omit [Wires.ExtensionKit] [GenericKit] [Serre.Available] [Brew] [Blend] in
theorem Binds.locking [B.Valid] [T.Valid] [SecondCountableTopology T.K] [HaveDiagFlat]
    (h : Binds y e merge res) : Locking inc res (L.axis (some y)) := by
  intro Z f v hall hy X x
  have q (j) {Y} (z : L.unary.pred Y) : f.sp (L.axis (e j) z) = v (L.axis j z) := by
    rw [← L.reindex_axis, hall]
  have eq : f = v.spec.comp res := by
    refine L.tie_ext e (some y) h.omitted (merge (some y)) 1 v _ _ q ?_ ?_
    · intro _ z
      have : L.shift 1 z = z := by simp [Tower.Lock.shift]
      rw [this, hy, h.axes]
    · intro j _ z
      by_cases he : j = some y
      · subst j; exact hy z
      · obtain ⟨j,rfl⟩ := (h.omitted _).mpr he
        change _ = v (res.sp _)
        rw [q, h.axes, h.left]
  rw [eq]
  rfl

structure Stereo (c : Tuner L p F d.R d.emb)
    (y : J) (U : UFrame I) (n : I → Mark p) (ls : I → J → ℤ)
    (pick : I → Pickup d.toPodium P) : Prop where
  tunes : Tuned U n pick (.id _)
  hits : Hits c y U n ls pick

variable {Θ O : Type}

structure Crossfade (c : Tuner L p F d.R d.emb)
    (y : J)
    (inject : Option K ↪ Option J)
    (project : (P).Spec H)
    (U : UFrame I) (n : I → Mark p) (ls : I → J → ℤ)
    (pick : I → Pickup d.toPodium P)
    {V : UFrame O} (b : V.Branch U) : Prop where
  pieces : ∀ᶠ o in V.f, Tuned (b.over o) n pick (L.reindex inject) ∧ Hits c y (b.over o) n ls pick
  tie {X} (x : (P).pred X) :
    Tendsto (fun i => separation (d := d) (G := P) (n i) (pick i)
      x (L.reindex inject (project.sp x))) U.f (𝓝 0)

variable {U n c}
variable {ls : I → J → ℤ} {pick : I → Pickup d.toPodium (L.prod (Option J))}
variable {V : UFrame O} {b : V.Branch U}

omit [Serre.Available] [Brew] [Blend] in
theorem Crossfade.hits (a : Crossfade c y e res U n ls pick b) :
    Hits c y U n ls pick where
  quiet j hj _ x := b.eventually_iff.2 (a.pieces.mono fun _ h => h.2.quiet j hj x)
  loud x := b.eventually_iff.2 (a.pieces.mono fun _ h => h.2.loud x)

variable [RankQuotients.{0}]

section Horiz
variable (c) [T.SecantLaws]
omit [Serre.Available] [Brew] [Blend]

theorem Tuner.stereo_lag {ws : I → J → ℤ} {σ : I → (P).Spec F}
    (lag : ∀ i, c.track.Lags 1 (ws i) (σ i))
    (esc : Lags.Escapes U ws) (wide : WideAfter U n σ)
    (off : ∀ᶠ i in U.f, ∀ j, j ≠ y → ls i j = ws i j)
    (pt : ∀ᶠ i in U.f, (n i).z.1.1 = Cyc.base p (ws i y)) :
    Stereo c y U n ls (fun i => c.ingest (σ i)) where
  tunes := c.tuned_lag (res := .id _) lag esc wide (fun _ => rfl)
  hits := by
    refine c.hits_lag (res := .id _) id (fun _ _ _ => rfl) lag ?_ pt
    filter_upwards [off] with i hi j hj
    cases j
    · rfl
    · exact hi _ (fun hh => hj (congrArg some hh))

theorem Tuner.crossfade_lag (g : Binds y e merge res)
    {ws : I → K → ℤ} {σ : I → (H).Spec F}
    (lag : ∀ i, c.track.Lags 1 (ws i) (σ i))
    (pace : ∀ᶠ o in V.f, Lags.Escapes (b.over o) ws ∧ WideAfter (b.over o) n σ)
    (off : ∀ᶠ i in U.f, ∀ j, j ≠ some y →
      j.elim 0 (ls i) = (merge j).elim 0 (ws i))
    (pt : ∀ᶠ i in U.f, (n i).z.1.1 = Cyc.base p ((merge (some y)).elim 0 (ws i))) :
    Crossfade c y e res U n ls (fun i => c.ingest ((σ i).comp res)) b where
  pieces := by
    filter_upwards [pace, b.eventually_iff.1 off, b.eventually_iff.1 pt] with o pp oo zz
    exact ⟨c.tuned_lag lag pp.1 pp.2 g.back, c.hits_lag merge g.axes lag oo zz⟩
  tie x := tendsto_const_nhds.congr fun i => (c.separation_lag g.back _ _ x).symm

end Horiz

variable [L.CanFold]
variable {S : Store.{0}} {W : ChartBook S} {M : PackOn W B.R.N}
variable {A AH : Stock B.R.N.op S} (g : Console M.op (L.prod (Option J)).op A)
variable (r : Receiver t M) (m : Mounted c r.valid) (rot : Rotates c)

include rot

theorem Stereo.audit (a : Stereo c y U n ls pick) :
    Audit r g U n (fun i => m.hatch y (ls i) _)
      (fun _ => ()) (.id _) (.id _) (fun i => r.send g _ (pick i)) :=
  r.regular g a.tunes (a.hits.aligned m rot) (L.generated _)

theorem Crossfade.audit [B.Valid] [T.Valid] [SecondCountableTopology T.K] [HaveDiagFlat]
    (j : Console M.op (H).op AH) (kn : Binds y e merge res)
    (muf : m.Muffled y U n ls)
    {age : I → Θ} (age_ok : ∀ᶠ o in V.f, ∃ θ, ∀ᶠ i in (b.over o).f, age i = θ)
    (a : Crossfade c y e res U n ls pick b) :
    Audit r g U n (fun i => m.hatch y (ls i) _)
      age (extension inc g j) (fuse inc g j res) (fun i => r.send g _ (pick i)) := by
  refine r.thin g j res (L.generated _) kn.locking V b.over (fun _ => b.eventually_iff.mpr)
    ?_ ?_
  · filter_upwards [age_ok, a.pieces] with o ho h
    exact ⟨h.left, h.right.aligned_reindex m e rot, ho⟩
  · have ok : e (merge (some y)) ≠ some y := (kn.omitted _).mp ⟨_,rfl⟩
    refine a.hits.dim m muf _ ok ?_ a.tie
    intro X x
    change inc (res.sp _) = _
    rw [kn.axes, L.reindex_axis]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
