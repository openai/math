module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Tactus.Provider
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Orchestra.Equipped.Venue
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.X.Locks
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.X.Script
public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Backlash

/-!
# Inference of recovery and locks
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Set Filter Scale Amp
open scoped NNReal ENNReal

namespace Concerto.Tactus

variable {E : Point} {C : Concerto E Amp.w} {P : Tactus C}
  {x y : ℕ} {f : C.Edge x y}

open Cascade

/-- Variant of `predicts` + `boost_zero`: can use any edge with the same
prediction power on digits; needn't have zero lag index. -/
lemma anchors (s : P.Rehearsed) (b : Band) (o : P.OK f)
    (test : ∀ {t} [Epoch t], ∃ (T : Zoom E) (F : Cascade C T seats),
      F.Flowing P ∧ ∀ {k}, P.Drive (fun _ => f) k →
        ∀ {a}, F.Match (fun _ => f) k a 0 → a = 0)
    {u u' v} (hu : u ∈ ((C.atRate b).tune x).tame)
    (hu' : u' ∈ ((C.atRate b).tune x).tame)
    (hv : v ∈ ((C.atRate b).tune y).tame)
    (h : C.Horizontal f u v) (h' : C.Horizontal f u' v) : u = u' := by
  refine (s.runs b o).determines ?_ hu hu' hv h h'
  intro r u hu h
  apply from_probe
  intro t _ k p
  obtain ⟨_,_,a,predict⟩ := test (t := t)
  have e := s.toSoft.beep a o hu (ACloud.zero _ _) h p
  have g := s.toSteady
  have c := g.covered b o p
  funext i
  have ik : (fun _ => i) ≤ᶠ[uf.f] k :=
    c.drive.tendsto.eventually (eventually_ge_atTop i)
  apply a.zero_at i (fun m => (blow_low m b hu ((b.V_le ik).trans c.root)).relax)
  intro m
  have d := e m
  rw [Resonates, blow_zero, a.digit_zero _ (g.later_fine c.drive)] at d
  rw [← a.digit_lower_blow m b hu c.root c.drive.fine ik, predict c.drive d, map_zero]

end Concerto.Tactus

namespace Capstone.X

open Concerto Gait

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {E : Point} {O : Orchestra K E} {d : Desk K}

theorem infer_anchor (q : O.Equipped d) (theory : APICall)
    (test : ∀ {t} [Epoch t], ∃ (T : Zoom E) (F : Cascade O.standard T seats),
      F.Flowing (O.tactus d) ∧
        ∀ {x y : ℕ}, x ≠ y → ∀ {l : Label K}, l.Valid → d.width y < l.e.flip.mass →
          ∀ {k}, (O.tactus d).Drive (x := x) (y := y) (fun _ => l) k →
            ∀ {a}, F.Match (x := x) (y := y) (fun _ => l) k a 0 → a = 0) :
    Anchored O d.width := by
  have s : (O.tactus d).Rehearsed := { q.prepared, q.prepared.soft theory with }
  intro x y ne l valid mass w tiny u u' v hu hu' hv h h'
  obtain ⟨b,e⟩ := Level.band tiny
  have move (x) : ((music O w).tune x).tame = ((O.standard.atRate b).tune x).tame := by
    suffices ∀ z (pos : ∀ k, 0 < z k) (_ : z = w.w),
      ((music O w).tune x).tame = ((O.rate z pos).tune x).tame from this b.v b.pos e
    rintro _ _ rfl
    rfl
  rw [move] at hu hu' hv
  refine Tactus.anchors (f := l) s b ⟨ne,valid⟩ ?_ hu hu' hv h h'
  intro t _
  obtain ⟨_,_,a,p⟩ := test (t := t)
  exact ⟨_,_,a,p ne valid mass⟩

variable {x y : ℕ} {A : Finset ℕ} {l : Label K}
  {t : ℕ → ℕ → Set (Label K)}

variable (q : O.Equipped d)
include q

/-- Backlash step activated eventually. -/
lemma back (boost : (O.tactus d).booster (x := x) (y := y) l) :
    ∀ᶠ k in atTop, O.standard.BackAt (x := x) (y := y) l k := by
  apply Tactus.probe_reflect
  intro tick _ k p
  obtain ⟨_,_,g,_⟩ := q.gives stadium
  filter_upwards [g.cost q.steady boost p] with n h
  refine ⟨?_,q.steady.stable (q.steady.boost_ok boost) _,?_⟩
  · rw [q.steady.boost_lag boost]; exact Nat.sub_le ..
  · intro u v d small cu cv hu hv _ _
    exact h u v d small cu cv hu hv

lemma caught (fast : BacklashAPI) (ready : O.standard.Ready A t)
    (boost : ∀ x ∈ A, ∃ y ∈ A, ∃ l ∈ t x y, (O.tactus d).booster (x := x) (y := y) l)
    (v : Level) :
    (music O v).Ready A t ∧ ∀ z, (music O v).Solution A t z ↔ O.standard.Solution A t z := by
  have h : O.standard.Backlash A t := by
    intro x hx
    obtain ⟨_,hy,_,m,b⟩ := boost x hx
    exact ⟨_,hy,_,m,back q b⟩
  have up := fast O.standard ready h v.gentle v.pos
  obtain ⟨_,dom⟩ := v.dominates
  exact ⟨up.ready,fun _ => ⟨up.slow,O.standard.solution_retune_of dom⟩⟩

theorem infer_catch (theory : APICall) (fast : BacklashAPI) : Catch O d.width where
  strong {_ _} ne {_} span := by
    obtain ⟨_,e,_,_,b⟩ := white_anchor O d ne span
    exact ⟨_,e,b.valid,b.lag,b.heavy.narrow,b.heavy.leaf⟩
  fast A t legal watch := by
    have r := (q.service (Tactus.provider theory)).sharp Amp.slow A legal
    apply caught q fast r
    intro x hx
    obtain ⟨_,hy,_,m,v,L,u,e⟩ := watch x hx
    exact ⟨_,hy,_,m,(legal _ _ _ m).1,⟨v,L,⟨u,e⟩⟩⟩

/-- Abstract proof for one equipped venue. -/
theorem infer_recovery (theory : APICall) (fast : BacklashAPI) : Recovery O := by
  have a := q.service (Tactus.provider theory)
  apply recovery_from_scripts a.toResult
  · intro b
    constructor
    · exact fun A => a.sharp b A
    · exact fun boost => a.predicts b boost
    · intro x y ne l s v w u z hu hz h
      exact q.shape a ne v w b hu hz h
  · intro S many t ready boost
    apply caught q fast ready
    intro x _
    have non := Finset.one_lt_card_iff_nontrivial.mp many
    obtain ⟨y,hy,ne⟩ := non.exists_ne x
    exact ⟨y,hy,boost x y ne.symm⟩
