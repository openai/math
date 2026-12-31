module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Filigree.Iridescent

/-!
A radial station at all active donors: canopy air gives Screen for each matched column palette.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Filigree

open LatticeModifications LatticeModifications.Filigree Supply KH Orchard _root_.Filter

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {B : Backdrop} {W : WireSys B.N} {t : Tree g K B W}

open MGL

omit [GenericKit] [VelocityKit] [Serre.Available] in
private lemma couple {p} {l : g.setup.Scope p} {a} (fit : a = g.slot l)
    (x : (a.star l).String false) (y : AutoSpace g.setup.n F) :
    ∃ z : (a.star l).Pair, z.site false = ⟨x,y⟩ := by
  subst a
  refine ⟨⟨fun | false => x | true => x, y, ⟨fun _ => rfl, ?_⟩⟩, rfl⟩
  let o := (g.slot l).order false
  let A := (g.slot l).arr false
  change ∀ i j : Fin (A.word.length + 1),
      List.Perm (o.take i.val) (o.take j.val) → x.lat i = x.lat j
  have le (i : Fin (A.word.length + 1)) : i.val ≤ o.length := by
    simpa [Arrangement.word, Nat.lt_succ_iff] using i.isLt
  intro i j h
  apply congrArg
  exact Fin.ext (by simpa [List.length_take, min_eq_left (le _)] using h.length_eq)

/-- Probe any stationary mission’s center, if Batten-readable. -/
def CanopyAir (t : Tree g K B W) : Prop :=
  ∀ {f} (b : Trigger g.setup f → g.setup.Batten), (∀ r, (b r).Step) →
    ∃ τ, ∃ (φ : Broadcast g.setup B W f τ),
      ∀ (i) {y} (u : Terrain (t.scope i) y) (c : u.Center f),
        (∀ r, (b r).Reads (t.scope i) (r.path c none)) →
          ∃ D, φ.Screen (Mission.stationary (t.turn i) u) (fun _ => c) D


namespace Showroom
variable (s : Showroom t)

abbrev Targets := Fin s.map.n → MGL g.setup.n (Adele F)

structure Hits (h : s.Targets) : Prop where
  label (n) : toAuto (h n) = s.map.base n
  integral (n) (i : s.roster) :
    primePart (t.o i).p (h n) ∈ AtPrime.maxK g.setup.n F (t.o i).p

def Lights (h : s.Targets) (m : s.Pin) (X : Col → g.clock.Color) {f τ}
    (φ : Broadcast g.setup B W f τ) (i : s.roster) : Prop :=
  ∃ z : (peak (s.rise i)).Pair,
    z.string false = beamPose s.radii (t.scope i) (t := s.map) h m ∧
    z.label = s.map.base m.1 ∧
    ∃ D, φ.Screen (Mission.stationary (t.turn i) (canopy (t.scope i) s.shape X))
      (fun _ _ => z) D

omit [Serre.Available] in
theorem lights {h : s.Targets} (hit : s.Hits h) (air : CanopyAir t)
    (f : Face) (m : s.Pin) (X : Col → g.clock.Color) :
    ∃ τ, ∃ (φ : Broadcast g.setup B W f τ), ∀ i : s.roster,
      (∀ c, Iris (g := g) (t.o i).p (X c)) → s.Lights h m X φ i := by
  choose b step reads using fun r : Trigger g.setup f =>
    s.radii.reads (h m.1) m.2.1 m.2.2 (X r.col.val) r.variant r.shift r.offset
  obtain ⟨τ,φ,screen⟩ := air b step
  refine ⟨τ, φ, fun i hi => ?_⟩
  let q := peak (s.rise i)
  let x : q.String false := beamPose s.radii (t.scope i) (t := s.map) h m
  obtain ⟨z,hz⟩ := couple (s.fit i) x (toAuto (h m.1))
  change (z.site false : q.Site false) = ⟨x,_⟩ at hz
  have xz : z.string false = x := congrArg (fun w : q.Site false => w.string) hz
  have yz : z.label = _ := congrArg (fun w : q.Site false => w.label) hz
  refine ⟨z,xz,yz.trans (hit.label m.1), screen _ _ _ fun r => ?_⟩
  have hc := hi r.col.val
  change (b r).Reads (t.scope i)
    (((z.site false).offset r.offset).path
      (g.setup.dial (X r.col.val) r.variant) none r.shift)
  rw [hz]
  refine reads r _ _ (hit.integral m.1 i) ?_ ?_
  · rw [s.fit i]
    exact hc.regular.strict
  · intro j
    exact ⟨le_trans (by norm_num [FieldSetup.shutter]) (hc.regular.pos j).le, hc.shutter j⟩

end Showroom

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Filigree
