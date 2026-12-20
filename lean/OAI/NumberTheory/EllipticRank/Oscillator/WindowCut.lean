module
public import OAI.NumberTheory.EllipticRank.Oscillator.Relay
public import OAI.NumberTheory.RankCircuits.Jamb.Auger
public import OAI.NumberTheory.RankCircuits.Crystal.Whirl

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Cipher.Strip
open Square Igneous NSA Growth HX
set_option synthInstance.maxSize 4096

open Archive Tunnel Playbill Crystal.Deck
open scoped Rack

variable {E : EC.Env} {B : NSA.Obj.{0}}
  {S : Strip E B} {x : Packet E ⟶ᵢ B}
  {p : HPerm (Cell E)} {d q : HPerm (Packet E)}

@[internal] def tape (S : Strip E B) (x : Packet E ⟶ᵢ B)
    (p : HPerm (Cell E)) : HPerm (Packet E) :=
  ★(Classical.epsilon fun d => ∃ y, S.Reads y d ∧ Rack.Leash p x y)

lemma CanRead.tape (h : S.CanRead x p) : S.Reels x p (tape S x p) := by
  standardize with h; exact Classical.epsilon_spec h

lemma Reels.hides (h : S.Reels x p d) (a) :
    partialCodon E S.hide (d a) = partialCodon E S.hide a := by
  standardize with h; obtain ⟨_,r,_⟩ := h; exact r.1 a

lemma Reels.code (h : S.Reels x p d)
    (tb : Terse B) (ts : Terse S) (tx : Terse x) (i : Mask) :
    ∃ q : HPerm (Packet E), Terse q ∧ ∀ a, S.cell i (q a) = x a := by
  have e : ∃ q : HPerm (Packet E), ∀ a, S.cell i (q a) = x a := by
    standardize with h
    obtain ⟨_,r,k⟩ := h
    exact Rack.leash_code (Y:=fun p => S.sheet p i) (d:=d) k (r.2 i) ⟨_,0,by simp,rfl⟩
  exact ⟨★(Classical.choose e),by brief,★(Classical.choose_spec e)⟩

@[internal] def Spliced (S : Strip E B) (x : Packet E ⟶ᵢ B)
    (p : HPerm (Cell E)) (d : HPerm (Packet E)) (i : Mask)
    (q : HPerm (Packet E)) (l r : Chart E) : Prop :=
  (∀ t ρ a, x (l t ρ a) = x a) ∧ (∀ t ρ a, x (r t ρ a) = x a) ∧
    ∀ a b, S.mat i a b ≠ 0 → Filmsame r (tail d a) q = decode l (steer p b)

abbrev Twill (E : EC.Env) := Registry E ⟶ᵢ HPerm (Packet E)

def stitched {r : Rack} {u : EC.Job E} {B : Type}
    (S : r.Strip u B) (x : r.Packet u → B) (p : Equiv.Perm (r.Cell u))
    (d : Equiv.Perm (r.Packet u)) (i : r.Mask) (q : Equiv.Perm (r.Packet u))
    (L M : r.Registry u → Equiv.Perm (r.Packet u)) :=
  (∀ s a, x (L s a) = x a) ∧ (∀ s a, x (M s a) = x a) ∧
    Rack.Aligned p d (Rack.VeilShift S.step (S.shift i)) q L M

/-- Get terse charts focused on matrix edges, using `leash_align`
and veil support. -/
lemma Reels.splice (h : S.Reels x p d)
    (tb : Terse B) (ts : Terse S) (tx : Terse x)
    (td : Terse d) (tp : Terse p) (tq : Terse q)
    (i : Mask) (w : ∀ a, S.cell i (q a) = x a) :
    ∃ l r, Terse l ∧ Terse r ∧ Spliced S x p d i q l r := by
  obtain ⟨L,M,tL,tM,al⟩ :
      ∃ L M : Twill E, Terse L ∧ Terse M ∧ ★(stitched S x p d i q L M) := by
    have e : ★(∃ L M, stitched S x p d i q L M) := by
      standardize with h w
      obtain ⟨_,r,k⟩ := h
      exact Rack.leash_align (Y:=fun p => S.sheet p i) (d:=d) k (r.2 i) q w
    exact ⟨★(Classical.choose e),★(Classical.choose (Classical.choose_spec e)),by brief,by brief,
      ★(Classical.choose_spec (Classical.choose_spec e))⟩
  refine ⟨opack fun _ => L,opack fun _ => M,by brief,by brief,?_⟩
  standardize with al
  obtain ⟨pl,pm,al⟩ := al
  refine ⟨fun _ => pl,fun _ => pm,?_⟩
  intro a b m
  obtain ⟨η,v,rfl⟩ := Rack.veil_support m
  exact congrArg Prod.snd (al η v b.2)

end OAI.NumberTheory.RankCircuits.Cipher.Strip
