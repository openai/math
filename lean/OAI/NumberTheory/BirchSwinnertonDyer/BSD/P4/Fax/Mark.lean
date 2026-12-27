module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Spoke
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Bind.Buffer

/-!
# Unramified ink for pulses in a fixed gauge
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 SharedCat Msg Node Tile

variable {C : Context} {W : WX C} {m : Msg} {ℓ : Nat.Primes}
  {b : m.Bind ℓ} {R : Reel W b} {n : ℕ}
variable {i j : W.I} {E : Cut Seam} {t : W.T}
open P3 Postal StampBoard
namespace Msg.Bind
variable (b)

def routeMap : Pilot b.F m.p := (results.pilot ..).some

def pilot : b.Head where
  h g := b.routeMap.h (there m.p g)
  continuous := b.routeMap.continuous.comp (continuous_id.smul continuous_const)
  right g k hk := by
    rw [← PlaceOver.stabilizer_origin,MulAction.mem_stabilizer_iff] at hk
    simp [there,mul_smul,hk]
  covers g := by
    rw [← PlaceOver.stabilizer_origin,MulAction.mem_stabilizer_iff,
      mul_smul, inv_smul_eq_iff,b.routeMap.origin]

def nib (n : ℕ) := (b.buffer n).some

abbrev pigment (n : ℕ) : Ink b.F m.p :=
  ⟨_,(b.nib n).tag,(b.nib n).lcd,(b.nib n).inertia⟩

def Mark (n : ℕ) (s) (k : b.K) :=
  (b.pigment n).Letters b.routeMap s ((b.pigment n).act k)

end Msg.Bind

def Reel.Tuned (R : Reel W b) := R.head = b.pilot

lemma Reel.Tuned.read (p : R.Tuned) {s k} (h : b.Mark n s k)
    {a g} (hg : (board s i j a).Labels g)
    {B : b.Lane} {r} (hr : B.ok r) :
    (r * m.act ℓ (R.head.path (g j) (g i)) * B.P).map (b.reduce n) =
    (r * b.run k * B.P).map (b.reduce n) := by
  obtain ⟨_,z⟩ := label hg
  obtain ⟨u,e,k⟩ := h _ z _ (mem hg) (there m.p (g j))
    (by simp [there,div_eq_mul_inv,mul_smul])
  have v : R.head.path (g j) (g i) = (ratPlace m.p).loc u.val := by
    rw [p,k]; rfl
  rw [v]
  exact (b.nib n).read B _ hr u _ e

structure Frequency (b : m.Bind ℓ) (i j : W.I) (E : Cut Seam) (t : W.T) : Prop
    extends Live i j E t where
  range : Narrow b.F E

namespace Frequency
variable (f : Frequency b i j E t)
include f

lemma drift (a) : Frequency b i j E (t + m.drift i a) :=
  ⟨f.toLive.drift m a,f.range⟩

variable {a : Cut ℝ}

lemma detect :
    Detect (R.det n) i j E a fun s => ∃ k, b.Mark n s k := by
  intro _ _ _ _ x h
  apply results.hop b.routeMap (b.pigment n) f.range a (R.det n) f.pair.ne x
  rintro s le ⟨u,hu⟩
  obtain ⟨k,rfl⟩ := (b.nib n).onto u
  exact h s le ⟨k,hu⟩

lemma zero [Subsingleton W.α] [Nonempty W.α] (x : (R.win n i t a).Val 1)
    (h : ∀ s k, s.E ≤ E → b.Mark n s k → Van x (R.clip n i j t a s)) :
    x = 0 :=
  f.toLive.van f.detect x (fun s le ex => h s _ le ex.choose_spec)

lemma cross {D u} (c : Cross b.forward E D a u) :
    Detect (R.det n) i j E a fun s =>
      ∃ k, b.Mark n s k ∧ ∃ v, v.E ≤ D ∧
        b.Mark n v (b.forward * k)⁻¹ ∧
        (R.clip n j i t u v).Up (R.clip n i j t a s) := by
  intro _ _ _ _ x h
  apply c b.routeMap (b.pigment n) (R.det n) f.pair.ne x
  rintro s le ⟨u',hu,v,vl,vk,e⟩
  obtain ⟨k,q⟩ : ∃ k, (b.pigment n).act k = u' := (b.nib n).onto u'
  subst u'
  exact h s le ⟨k,hu,v,vl,by rw [Bind.Mark,map_inv,map_mul]; exact vk,e.turn _⟩

end Frequency
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
