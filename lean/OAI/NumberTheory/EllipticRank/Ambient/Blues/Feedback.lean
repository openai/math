module
import OAI.NumberTheory.EllipticRank.HX.ZoneImage
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Backrow
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.TwoTracks

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open NSA HX Growth ScaleSeq
open scoped Performance
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
  FQ.Input.many Performance.padWire Performance.rawWire snapshot
namespace Run
variable (z : Run)

namespace Bench
variable {z} (b : z.Bench) {S T : z.feed.sig.Wire}

/-- Normalized hearing cost at a desk. -/
@[internal] def listen (d : b.Desks) (g : z.Via b.R S) : ℝˢ :=
  ★[P:=z.p,x:=b.x](P.tOh x d g)

/-- Reading bundle zone size two ways (as itself, as sum on two copies)
 makes the doubling defect vanish in residue. -/
lemma noDoubling :
    z.heard b.x (Knobs.id _) =ₐ[z.G.v]
      ★[P:=z.p,x:=b.x](P.crowd x) := by
  have e : z.heard (z.combine b.x b.x) (Knobs.add b.R) =
      ★[P:=z.p,x:=b.x](P.crowd x) := by
    pstd
    exact congrArg (· / _) (P.prod_ent _ _ (fun a b => a + b))
  have i := z.size_image b.play (Knobs.id _)
  have j := z.size_image (b.play.combine b.play) (Knobs.add b.R)
  rw [Zone.image_id] at i
  rw [z.rc_combine b.play b.play] at j
  change (z.rc b.x ⊔ z.rc b.x).dim.val =ₐ[_] _ at j
  rw [sup_idem,e] at j
  exact i.symm.trans j

variable [z.toPlayhouse.OffBook]

/-- If a via has negligible hearing cost at a late desk, it vanishes on the pin.
 Key bridge: we'll deduce exact pin equalities via focused physical tests. -/
lemma reflect {d} (l : b.Late d) (g : z.Via b.R S)
    (low : b.listen d g ≤ₐ[z.G.v] 0) :
    b.ZeroCue g := by
  obtain ⟨T,f,n,p⟩ := l
  let k := f.pair g
  have le : z.heard b.x (Knobs.id _) + z.heard b.x k ≤
      z.heard b.x f + ★[P:=z.p,x:=b.x](P.crowd x) + b.listen d g := by
    have t := z.score
    pstd with p t
    have := t.laws
    exact Production.StepsTo.bounds p _
  have dim : ((z.rc b.x).image k).dim ≤ ((z.rc b.x).image f).dim := by
    rtrop only [z.size_image b.play f,z.size_image b.play k,le,b.noDoubling,low]
  have e : (z.rc b.x).ker k = (z.rc b.x).ker f := by
    apply Zone.eq_of_le_of_dim_ge
    · rw [Zone.le_iff]
      intro x hx
      obtain ⟨hx, hzero⟩ := Zone.mem_ker.mp hx
      rw [show z.C.act k x = (z.C.act f x).pair (z.C.act g x) from HX.act_pair ..] at hzero
      have hz := congrArg Pin.fst hzero
      exact Zone.mem_ker.mpr ⟨hx, by simpa only [Pin.fst_pair, Pin.fst_zero] using hz⟩
    · linarith only [dim, (z.rc b.x).dim_ker_add_image f, (z.rc b.x).dim_ker_add_image k]
  have m : b.a ∈ₕ (z.rc b.x).ker k :=
    e.symm ▸ Zone.mem_ker.mpr ⟨b.mem,n⟩
  have mz := (Zone.mem_ker.mp m).2
  rw [show z.C.act k b.a = (z.C.act f b.a).pair (z.C.act g b.a) from HX.act_pair ..] at mz
  have hz := congrArg Pin.snd mz
  change z.C.act g b.a = 0
  simpa only [Pin.snd_pair, Pin.snd_zero] using hz
