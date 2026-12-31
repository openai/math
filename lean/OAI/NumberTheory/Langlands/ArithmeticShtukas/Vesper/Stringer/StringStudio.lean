module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Cassette
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper.Motion
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajLaw

/-! Every trajectory in a string has regular frame representatives. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper.Stringer

open Display LatticeModifications Supply
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
open FieldSetup Scope
variable {v : Vesper l y} {s : ℕ} (r : v.Stringer s) (k : Bool) (o : Offset S.n F)

abbrev slot (z : v.b.End) := ((r.pair z).site k).offset o

private lemma plates :
    ∃ X : v.b.End → l.Plate (y s) k, Family v.root.ring X ∧
      ∀ z : v.b.End, ((v.point z.val).quake s).Presents (X z) ((r.slot k o z).string) ∧
        MGL.toAuto (X z).h = (r.slot k o z).label := by
  obtain ⟨z⟩ : Nonempty v.b.End := ⟨_,v.b.ae.exists.choose_spec⟩
  obtain ⟨X,g,h⟩ := r.regular.presents k
  refine ⟨fun z' => { X z' with h := (r.slot k o z).base },
    ⟨fun _ _ => rfl,g.shallow,g.tag,g.vertex,g.aux⟩,
    fun z' => ⟨⟨(h z').1.z, (h z').1.vertex, (h z').1.aux⟩, ?_⟩⟩
  exact (r.slot k o z).toAuto_base.trans
    (congrArg (fun x => (Offset.adel o)⁻¹ • x) (r.still z z').1)

lemma session [HaveTrajectory] {d : S.Dial} (hd : d.Sorted p (y s) k) (b j) :
    ∃ T, Gauss.Session (Cyc.roots v.pool) T ∧
      ∀ z, (T z).Sane ∧ (T z).Fully ((r.slot k o z).path d b j) 1 := by
  obtain ⟨X,g,h⟩ := r.plates k o
  obtain ⟨period, step, reg⟩ := l.familyLaw v.root.uniformRing g d b j
  let T z := (X z).path d b j
  have sane z : (T z).Sane := l.kinematics.sane (h z).1.realized hd.toReady b j
  refine ⟨T, ⟨v.root,period,step,
    fun u _ i j => v.root.mem_ring.mp ((reg u).val i j),
    fun u _ i j => v.root.mem_ring.mp ((reg u).inv i j), ?_⟩,
    fun z => ⟨sane z,l.kinematics.repr (h z).1 (h z).2 d b j⟩⟩
  intro z z'
  have tz := (sane z).mean.trans (sane z').mean.symm
  rw [Traj.mean,Traj.mean, show (T z).Λ = (T z').Λ from period z z'] at tz
  exact add_right_cancel tz

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper.Stringer
