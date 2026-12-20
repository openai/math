module

public import OAI.NumberTheory.EllipticRank.Ambient.Acoustics.Tape
public import OAI.NumberTheory.EllipticRank.Ambient.Production
public import OAI.NumberTheory.EllipticRank.FQ.Ore

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems

namespace Production

abbrev Shape (z : Production) := Gems.Shape z.frame.g
abbrev Rim (z : Production) := z.Raw z.shard
abbrev Satchel (z : Production) := z.Duo z.shard
abbrev Ore (z : Production) := Bundle z.frame.C

/-- A raw string displayed as one rim per voice. -/
structure Panel (z : Production) (S : z.Shape) where
  T : Type
  [finite : Finite T]
  read : S.Sig ≃ₗ[z.frame.g.𝕜] (T → z.Rim.Sig)

attribute [instance] Panel.finite

abbrev soloPanel (z : Production) : z.Panel z.Rim where
  T := Unit
  read := {
    toFun := fun a _ => a
    invFun := fun f => f ()
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

abbrev piPanel (z : Production) (T : Type) [Finite T] :
    z.Panel (Gems.Shape.pi (fun _ : T => z.Rim)) where
  T := T
  read := LinearEquiv.refl _ _

namespace Panel
variable {z : Production} {S : z.Shape} (p : z.Panel S)

/-- The line. A family of songs. -/
abbrev Line := p.T → z.Song z.shard

def ear (i : p.T) : S.Hom z.Rim :=
  (LinearMap.proj i).comp p.read.toLinearMap

lemma ext {a b} (h : ∀ i, p.ear i a = p.ear i b) : a = b :=
  p.read.injective (funext h)

def record : p.Line →+ S.Label where
  toFun s i := p.read.symm (fun j => z.record (s j) i)
  map_zero' := by funext; apply p.read.injective; simp; rfl
  map_add' _ _ := by funext; apply p.read.injective; simp; rfl

@[simp] lemma record_ear (j s i) :
    p.ear j (p.record s i) = z.record (s j) i :=
  congrFun (p.read.apply_symm_apply _) j

def replay (a : S.Label) : p.Line :=
  fun j => z.replay (fun i => p.ear j (a i))

@[simp] lemma record_replay (a) : p.record (p.replay a) = a := by
  funext; apply p.ext; simp [replay]

def strut (m : z.Beam) : S.Hom S :=
  p.read.symm.toLinearMap.comp
    (LinearMap.pi fun j => (z.strut z.shard m).comp (p.ear j))

@[simp] lemma strut_ear (m i a) :
    p.ear i (p.strut m a) = z.strut z.shard m (p.ear i a) :=
  congrFun (p.read.apply_symm_apply _) i

/-- Sock shape. One satchel per panel voice. -/
abbrev Sock : z.Shape := Gems.Shape.pi fun _ : p.T => z.Satchel

/-- Pocket at a voice. -/
abbrev pocket (j : p.T) : p.Sock.Hom z.Satchel := LinearMap.proj j

/-- Spool out a line. -/
def spool (a : z.Path) : p.Sock.Hom S :=
  p.read.symm.toLinearMap.comp (LinearMap.pi fun j => (z.channel a).comp (p.pocket j))

lemma spool_ear (a j u) :
    p.ear j (p.spool a u) = z.channel a (p.pocket j u) :=
  congrFun (p.read.apply_symm_apply _) j

lemma spool_ext {c d} (h : ∀ a, p.spool a c = p.spool a d) : c = d := by
  funext j
  apply z.channel_ext
  intro a
  have e := congrArg (p.ear j) (h a)
  rw [spool_ear, spool_ear] at e
  exact e

def rewind (u : z.Path → S.Sig) : p.Sock.Sig := fun j =>
  ((z.pack _).symm (fun a => p.ear j (u (.inl a))),
   (z.pack _).symm (fun a => p.ear j (u (.inr a))))

lemma spool_rewind (a u) : p.spool a (p.rewind u) = u a := by
  apply p.ext
  intro j
  rw [spool_ear]
  cases a <;> rfl

def tape : p.Sock.Sig ≃ₗ[z.frame.g.𝕜] (z.Path → S.Sig) where
  toFun v a := p.spool a v
  invFun := p.rewind
  left_inv _ := p.spool_ext (fun a => p.spool_rewind a _)
  right_inv _ := funext (fun a => p.spool_rewind a _)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

lemma replay_spool (a) (b : p.Sock.Label) (j) :
    p.replay (fun i => p.spool a (b i)) j =
      z.album (fun i => p.pocket j (b i)) a :=
  congrArg z.replay (funext fun _ => p.spool_ear ..)

end Panel
end Production
end OAI.NumberTheory.EllipticRank.Casting
