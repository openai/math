module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Gazette.Eject
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Fork

/-!
# Desk projections of Gazette issues

At an edge with subdued faint signals, the incidence images of desk projections
form a fork through the trunk. We state it at representative stage level,
simultaneously for a fixed pair of desks; no uniformity in desks needed.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open TP
open Studio Scale
open scoped DC
open Twist
open Local Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

namespace Gazette

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {E : Point} {p : ℕ} [Fact p.Prime]
  (g : Gazette K E p) (T : Zoom E)
  {I : Type} [Fintype I]
  {J : Finset ℕ} {z x y : ℕ}

abbrev Room (I : Type) (x) := Hall p (g.box I) x

def Fare (x : ℕ) (q : Paint K) : Prop := ∃ d e, q = g.line x d e

abbrev floorX (B : g.Room I x) (k) (q) (n) := (B.Y.F (height p n)).slot k q

def desk (B : g.Room I x) (q) : g.Issue T I →ₗ[T.target.R] Wire T (g.floorX B ∅ q) :=
  (send T (fun _ => dispatch (B.veil _ ∅) _ _)).comp (g.issue T x)

/-- Incidence applied at stage to a representative of desk. -/
def atDesk (B : g.Room I x) (k) (q) (σ : g.Issue T I) (ω) :
    (g.floorX B k q (T.idx ω)).H 1 :=
  ((B.Y.F _).res (empty_subset k) _).H 1 (T.rep (g.desk T B q σ) ω)

def Seating (t : g.Medium MonoT) (z : ℕ) (B : g.Room I x) (k : Set (Paint K)) : Prop :=
  B.Lit ∧ g.Subdued T t z B k

variable {g T} {B : g.Room I x} {C : g.Room I y}
    {σ : g.Issue T I} {v : g.Medium I} {t : g.Medium MonoT}
theorem desk_line (d e) : g.desk T B (g.line x d e) σ =
    send T (B.drape g.S ∅ d e) (g.issue T x σ) := rfl


theorem Pass.atDesk (hp : (rat p).toPlace ∈ g.S)
    {k} {X : ℕ → DC E.R} {b : Cable X (g.gate I x k)} {w}
    (r : g.Pass T t z σ (send T b w)) (hb : g.Seating T t z B k) (d e : ℝ) :
    ∀ᶠ ω in T.env, ((B.drape g.S k d e (T.idx ω)).comp (b (T.idx ω))).H 1 (T.rep w ω) =
      g.atDesk T B k (g.line x d e) σ ω := by
  filter_upwards [send_edge T (r _ hb.2 d e), T.eventually (hb.1.paid hp d e),
    send_live T (B.drape g.S ∅ d e) (g.issue T x σ)] with _ v j h
  unfold Gazette.atDesk
  rw [← v, desk_line, h, ← LinearMap.comp_apply, ← DC.Hom.comp_H]
  unfold Hall.drape Hall.veil
  rw [dispatch_eq _ j,dispatch_eq _ j,Probe.veilAt_empty,← Op.cut_res]
  rfl

variable (g)

abbrev voice (v : g.Medium I) (x y a n) := (g.hatch v x y a n).whisper hush

/-- At-edge fork through the trunk, given two desks. -/
abbrev EdgeFork (B : g.Room I x) (C : g.Room I y) (v : g.Medium I) (a) (n : ℕ)
    {d d' : Paint K}
    (u : ((B.Y.F (height p n)).slot {seam x y a} d).H 1)
    (w : ((C.Y.F (height p n)).slot {seam x y a} d').H 1) :=
  Fork _ (g.vault x y n) ((B.hid _ _).comp (g.voice v x y a n)) (C.hid _ _) u w


variable {g}

theorem Matched.fork {a} (r : g.Matched T z v t σ x y a)
    (hp : (rat p).toPlace ∈ g.S)
    (hb : g.Seating T t z B {seam x y a}) (hc : g.Seating T t z C {seam x y a})
    {q₁ q₂} (fq : g.Fare x q₁) (fq2 : g.Fare y q₂) :
    ∀ᶠ ω in T.env,
      g.EdgeFork B C v a (T.idx ω) (g.atDesk T B _ q₁ σ ω) (g.atDesk T C _ q₂ σ ω) := by
  obtain ⟨d,e,rfl⟩ := fq
  obtain ⟨d',e',rfl⟩ := fq2
  obtain ⟨_,p,q⟩ := r.pair
  let k := ({seam x y a} : Set (Paint K))
  filter_upwards [p.atDesk hp hb d e, q.atDesk hp hc d' e', T.eventually (hb.1.chirp hp k d e),
    T.eventually (hc.1.chirp hp k d' e'), T.eventually (hold_toll_eventually (K := K) g.S x y),
    T.eventually (hold_eventually (K := K) g.S x y)] with ω a1 a2 b c u w
  refine ⟨_,_,?_,?_,_,a1,a2⟩
  · exact b.post (.send (g.hatch v x y a _) u)
  · have e := c.post (.lift _ k w)
    rw [Ghost.comp_id] at e
    exact e


theorem advance {D : g.Room I x} {q q'}
    (hp : (rat p).toPlace ∈ g.S) (hb : B.Lit) (hd : D.Lit) (sil : ∀ m, (D.Y.F m).Silent ∅)
    (hq : g.Fare x q) (hr : g.Fare x q')
    {f : Cable (g.floorX B ∅ q) (g.floorX D ∅ q')}
    (hf : ∀ᶠ n in uf.f, Trail B D (f n) (Ghost.id ..)) (σ : g.Issue T I) :
    ∀ᶠ ω in T.env, (f (T.idx ω)).H 1 (T.rep (g.desk T B q σ) ω) =
      T.rep (g.desk T D q' σ) ω := by
  have e : send T f (g.desk T B q σ) = g.desk T D q' σ := by
    obtain ⟨d,e,rfl⟩ := hq
    obtain ⟨d',e',rfl⟩ := hr
    rw [desk_line,desk_line]
    apply send_chain
    filter_upwards [hf,hb.chirp hp ∅ d e,hd.chirp hp ∅ d' e'] with _ t a b
    obtain ⟨_,c,h⟩ := t
    apply (c.post a).eq b (sil _)
    apply hd.through
    rw [← Ghost.assoc,h,Ghost.id_comp,hb.look_hid,hd.look_hid]
  rw [← e]
  exact (send_live T _ _).mono fun _ h => h.symm

end Gazette

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
