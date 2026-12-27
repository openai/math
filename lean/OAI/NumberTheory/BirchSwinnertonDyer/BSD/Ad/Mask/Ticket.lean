module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Mask.Rail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Mix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.RawMix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Rays
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Drift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic

/-!
# Knot tickets in stabilized Space
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Mask

open CAT H.Row World

structure Show where
  S : World
  X : Type
  A : Type
  B : Type
  [fx : Finite X]
  [nx : Nonempty X]
  [group : AddCommGroup A]
  [fa : Finite A]
  [fb : Finite B]
  [nb : Nonempty B]

attribute [instance] Show.fx Show.nx Show.group Show.fa Show.fb Show.nb

namespace Show
variable (s : Show)

abbrev F := s.S.fullReg s.X
abbrev T := s.S.fullReg s.A
abbrev G := s.S.fullReg s.B

abbrev In := s.S.Mix s.X (s.A×s.B)
abbrev Data := s.S.Sky (s.X×s.A)
abbrev Out := s.S.Mix ((s.X×s.A)×s.A) s.B
abbrev Floor := s.S.fullReg ((s.X×s.A)×s.A) * s.G

def seat (x : s.Data) : s.Out :=
  (x ⊗ₛ s.S.beacon s.A 0).fog s.B 1

def turn (n : s.X → s.A) (x : s.X) :=
  (Equiv.addRight (-n x)).prodCongr (Equiv.refl s.B)

def ticket (n : s.X → s.A) : s.In :=
  ((s.S.beacon s.X 0).fog (s.A×s.B) 1).wave (fun x => MatU.perm (s.turn n x))

def guest (n : s.X → s.A) : s.Data :=
  s.S.read (fun p => p.2 + n p.1) 0 1

local instance (i : ℕ) : AddCommGroup (s.T i) :=
  inferInstanceAs (AddCommGroup (s.S.e.Copy i → s.A))

def join : Reindex (s.F*s.T*s.T) (s.S.fullReg ((s.X×s.A)×s.A)) :=
  ((Block.join s.S.a.lam s.X s.A).mul (.refl _)).trans (Block.join _ _ _)

def route : Reindex (s.F*s.T*s.T*s.G) s.Floor :=
  ((((.assoc _ _ _ : Reindex (s.F*s.T*s.T) _).trans
      ((.refl s.F : Reindex ..).mul (.swap s.T s.T))).trans
        (Reindex.assoc _ _ _).symm).trans s.join).mul (.refl _)

def pack : Reindex (s.F * s.S.fullReg (s.A×s.B) * s.T) s.Floor :=
  let e : Reindex (s.F * s.S.fullReg (s.A×s.B)) (s.F*s.T*s.G) :=
    ((Reindex.refl _).mul (Block.join _ _ _).symm).trans (Reindex.assoc _ _ _).symm
  ((((e.mul (.refl _)).trans (.assoc _ _ _)).trans
    ((Reindex.refl _).mul (.swap _ _))).trans (Reindex.assoc _ _ _).symm).trans
      (s.join.mul (.refl _))

def checkIn (u : s.In) : s.S.Space s.Floor :=
  s.pack ◂ₛ (u.val ⊗ₛ (s.S.beacon s.A 0).space)

def shift (n : s.X → s.A) : Translation s.F s.T :=
  fun _ x j => -n (x j)

def display (n : s.X → s.A) (y : s.S.Space s.T) : s.S.Space s.Floor :=
  s.route ◂ₛ ((last (s.shift n) ◂ₛ
    ((s.S.beacon s.X 0).space ⊗ₛ (s.S.beacon s.A 0).space ⊗ₛ y)) ⊗ₛ (s.S.ghost s.B 1).val)

theorem checkIn_ticket (n : s.X → s.A) :
    s.checkIn (s.ticket n) = s.display n (s.S.ghost s.A 1).val := by
  rw [checkIn,ticket,display]
  have h := Neb.wave_pattern ((s.S.beacon s.X 0).fog (s.A×s.B) 1)
    (fun x => MatU.perm (s.turn n x))
  simp only [MatU.block_perm] at h
  rw [h.unique (.permute ..)]
  rw [Sky.fog_eq,Neb.val_ten,← ten_val_ghost,← Sky.space_def]
  dance
  intros; rfl

theorem guest_snd (n : s.X → s.A) :
    s.guest n = Equiv.prodCongrRight (fun x => Equiv.addRight (-n x)) ◂ₛ
      (s.S.beacon s.X 0 ⊗ₛ s.S.beacon s.A 1) := by
  rw [← s.S.read_snd _ _ zero_le_one, s.S.perm_read _ _ zero_le_one,guest]
  congr 1
  funext p
  simp

theorem seat_guest (n : s.X → s.A) :
    (s.seat (s.guest n)).val = s.display n (s.S.beacon s.A 1).space := by
  rw [seat,guest_snd,Sky.fog_eq,Neb.val_ten,← Sky.space_def,Sky.space_ten,Sky.space_perm,
    Sky.space_ten,display]
  dance
  intros; rfl

def φ (x : Core s.S.e (s.F*s.T*s.T)) : Core s.S.e s.Floor :=
  s.route ◂ₛ (x ⊗ₛ s.S.a.q s.G (s.S.k * 1))

def plot (n : s.X → s.A) (m : ℕ) (h : ℝ) : Core s.S.e s.Floor :=
  s.φ (knot s.S.a (s.shift n) (s.S.k * - (m : ℝ)) (s.S.k * 0) (s.S.k * 1) (s.S.k * h))

theorem roof (n : s.X → s.A) :
    s.checkIn (s.ticket n) = s.S.bare (fun m => s.plot n m 1) := by
  simp only [checkIn_ticket,display,Sky.space_def,neb_beacon,val_anchor,mast_eq,val_ghost,
    ten_bare,perm_bare]
  rfl

theorem cellar (n : s.X → s.A) :
    (s.seat (s.guest n)).val = s.S.bare (fun m => s.plot n m (-(m : ℝ))) := by
  simp only [seat_guest,display,Sky.space_def,neb_beacon,val_anchor,mast_eq,val_ghost,
    ten_bare,perm_bare]
  rfl

def stride (m : ℕ) : ℝ := s.S.k * 1 - s.S.k * - (m : ℝ)

theorem transport :
    ∃ d e : ℕ → Direction (Core s.S.e s.Floor), ∀ n : s.X → s.A,
      (s.checkIn (s.ticket n)).drift d s.stride = (s.seat (s.guest n)).val ∧
      (s.seat (s.guest n)).val.drift e s.stride = s.checkIn (s.ticket n) := by
  have i : Isometry s.φ := Isometry.of_dist_eq fun _ _ => by
    rw [φ,φ,Core.dist_perm,Core.dist_ten_right]
  have r := fun m : ℕ =>
    exchange (s.S.rated_fullReg s.X) (s.S.rated_fullReg s.A)
      (show s.S.k * - (m : ℝ) ≤ s.S.k * 0 by gcongr; simp)
      (show (s.S.k:ℝ) * 0 ≤ s.S.k * 1 by gcongr; norm_num) i
  choose d e h using r
  refine ⟨d,e,fun n => ?_⟩
  rw [roof,cellar,Space.drift_bare,Space.drift_bare]
  exact ⟨s.S.bare_congr (Filter.Eventually.of_forall fun m => (h m (s.shift n)).1),
    s.S.bare_congr (Filter.Eventually.of_forall fun m => (h m (s.shift n)).2)⟩

end Show
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Mask
