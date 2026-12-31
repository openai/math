module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Lane.Lanes

/-!
# Splitting probe lanes

Use even/odd splitting, conjugated to send the seed bank through even.
Reach the right lane behind the compression by extending motion as the
identity outside the seed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open Galley

namespace Lane

def L : ℕ ↪ ℕ := ⟨fun n => 2*n, fun _ _ (h : 2*_ = 2*_) => by omega⟩
def R : ℕ ↪ ℕ := ⟨fun n => 2*n+1, fun _ _ (h : 2*_+1 = 2*_+1) => by omega⟩

lemma halves : Disjoint (Set.range L) (Set.range R) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨n,rfl⟩ ⟨m, h⟩
  change 2*m+1=2*n at h
  omega

def rot (n : ℕ) := if n%6=3 then n-1 else if n%6=2 then n+1 else n

lemma rot_rot : Function.Involutive rot := by
  intro n
  unfold rot
  split_ifs <;> omega

lemma seat (n) : rot (M n) % 2 = 0 := by
  change rot (3*n) % 2 = 0
  unfold rot
  split_ifs <;> omega

def twist : ℕ ↪ ℕ := ⟨rot, rot_rot.injective⟩

def turn (f : ℕ ↪ ℕ) := twist.trans (f.trans twist)

lemma turn_trans (f g : ℕ ↪ ℕ) :
    turn (f.trans g) = (turn f).trans (turn g) := by
  ext n
  change rot (g (f (rot n))) = rot (g (rot (rot (f (rot n)))))
  rw [rot_rot]


lemma turn_disjoint {f g : ℕ ↪ ℕ} (h : Disjoint (Set.range f) (Set.range g)) :
    Disjoint (Set.range (turn f)) (Set.range (turn g)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨n,rfl⟩ ⟨m, e⟩
  exact Set.disjoint_left.mp h ⟨_,rfl⟩ ⟨_, twist.injective e⟩

lemma lf : ∃ k : ℕ ↪ ℕ, k.trans (turn L) = M := by
  let k n := rot (rot (M n)/2)
  have hk (n) : turn L (k n) = M n := by
    change rot (2 * rot (rot (rot (M n)/2))) = M n
    rw [rot_rot, show 2*(rot (M n)/2) = rot (M n) by have := seat n; omega, rot_rot]
  have i : Function.Injective k := fun n m h =>
    M.injective (by rw [← hk n, ← hk m, h])
  refine ⟨⟨k,i⟩, ?_⟩
  ext n
  exact hk n

lemma reach :
    ∃ h : ℕ ↪ ℕ, M.trans h = (turn R).trans M ∧
      Disjoint (Set.range ((turn L).trans M)) (Set.range h) := by
  let g := turn R
  let h n := if n%3=0 then 3*g (n/3) else n
  have i : Function.Injective h := by
    intro n m e
    unfold h at e
    split_ifs at e
    · have : n/3=m/3 := g.injective (by omega)
      omega
    all_goals omega
  refine ⟨⟨h,i⟩, ?_, ?_⟩
  · ext n
    change h (3*n) = 3 * g n
    dsimp only [h]
    rw [ite_eq_left (by omega), show 3*n/3=n by omega]


  · apply Set.disjoint_left.mpr
    rintro _ ⟨n,rfl⟩ ⟨m,e⟩
    change h m = 3 * (turn L) n at e
    unfold h at e
    split at e
    · have : g (m/3) = turn L n := by omega
      exact Set.disjoint_left.mp (turn_disjoint halves) ⟨n,rfl⟩ ⟨_,this⟩
    · omega

end Lane
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
