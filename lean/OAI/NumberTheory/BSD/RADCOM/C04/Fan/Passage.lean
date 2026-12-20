module
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Defs
public import Mathlib.Order.Filter.Basic

/-!
# Passage of fan axioms along limits

Abstracts an inf/sup relation on cuts respecting order, to handle assorted
ultralimit notions.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM
open Filter

variable {ι : Type*} {L : ι → Type*} {M : Type*}
  [∀ i, Lattice (L i)] [Lattice M]

/-- Lattice limit relation. -/
structure LatPass (l : Filter ι) (R : (∀ i, L i) → M → Prop) : Prop where
  le {x x' y y'} : R x x' → R y y' → (∀ᶠ i in l, x i ≤ y i) → x' ≤ y'
  inf {x x' y y'} : R x x' → R y y' → R (fun i => x i ⊓ y i) (x' ⊓ y')
  sup {x x' y y'} : R x x' → R y y' → R (fun i => x i ⊔ y i) (x' ⊔ y')

namespace LatPass
variable {l : Filter ι} {R : (∀ i, L i) → M → Prop}
  (p : LatPass l R) {x y u lo hi : ∀ i, L i} {x' y' u' lo' hi' : M}
  {Λ κ : Type*}
include p

lemma eq (hx : R x x') (hy : R y y') (h : ∀ᶠ i in l, x i = y i) : x' = y' :=
  (p.le hx hy (h.mono fun _ h => h.le)).antisymm (p.le hy hx (h.mono fun _ h => h.ge))

lemma rel_fmeet {s : Finset Λ} (hx : R x x') {f : ∀ i, Λ → L i} {g : Λ → M}
    (h : ∀ j ∈ s, R (fun i => f i j) (g j)) :
    R (fun i => fmeet (x i) s (f i)) (fmeet x' s g) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hx
  | @insert a s _ ih =>
    simp only [fmeet_insert]
    exact p.inf (h _ (Finset.mem_insert_self ..))
      (ih (fun _ hm => h _ (Finset.mem_insert_of_mem hm)))

lemma rel_fjoin {s : Finset Λ} (hx : R x x') {f : ∀ i, Λ → L i} {g : Λ → M}
    (h : ∀ j ∈ s, R (fun i => f i j) (g j)) :
    R (fun i => fjoin (x i) s (f i)) (fjoin x' s g) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hx
  | @insert a s _ ih =>
    simp only [fjoin_insert]
    exact p.sup (h _ (Finset.mem_insert_self ..))
      (ih (fun _ hm => h _ (Finset.mem_insert_of_mem hm)))

lemma splitsAt (hx : R x x') (hy : R y y') (hu : R u u')
    (h : ∀ᶠ i in l, SplitsAt (x i) (y i) (u i)) : SplitsAt x' y' u' where
  lower := p.le (p.inf hx hy) hu (h.mono fun _ h => h.lower)
  upper := p.le hu (p.sup hx hy) (h.mono fun _ h => h.upper)
  sup := p.eq (p.sup (p.inf hu hx) (p.inf hu hy)) hu (h.mono fun _ h => h.sup)

variable (hlo : R lo lo') (hhi : R hi hi')
include hlo hhi

lemma icc (hx : R x x') (h : ∀ᶠ i in l, x i ∈ Set.Icc (lo i) (hi i)) : x' ∈ Set.Icc lo' hi' :=
  ⟨p.le hlo hx (h.mono fun _ h => h.1), p.le hx hhi (h.mono fun _ h => h.2)⟩

lemma isComplOn (hx : R x x') (hy : R y y')
    (h : ∀ᶠ i in l, IsComplOn (lo i) (hi i) (x i) (y i)) : IsComplOn lo' hi' x' y' where
  inf := p.eq (p.inf hx hy) hlo (h.mono fun _ h => h.inf)
  sup := p.eq (p.sup hx hy) hhi (h.mono fun _ h => h.sup)

section
variable {P : ∀ i, Λ → ℝ → L i} {Q : Λ → ℝ → M} {a : ℝ}
  (hq : ∀ g b, R (fun i => P i g b) (Q g b))
include hq

omit hlo in
lemma rel_packetMeet (s) (d) :
    R (fun i => packetMeet (hi i) (P i) s d) (packetMeet hi' Q s d) :=
  p.rel_fmeet hhi (fun j _ => hq j (d j))

omit hlo in
lemma fanPair (h : FanPair hi' a Q x' y') :
    ∃ x y, R x x' ∧ R y y' ∧ ∀ i, FanPair (hi i) a (P i) (x i) (y i) := by
  obtain ⟨s,t,d,e,hd,hp,hp',ha,rfl,rfl⟩ := h
  exact ⟨_,_,p.rel_packetMeet hhi hq s d, p.rel_packetMeet hhi hq t e,
    fun _ => ⟨_,_,_,_,hd,hp,hp',ha,rfl,rfl⟩⟩

lemma fan [l.NeBot] (h : ∀ᶠ i in l, IsFan (lo i) (hi i) a (P i)) :
    IsFan lo' hi' a Q where
  le := p.le hlo hhi (h.mono fun _ h => h.le)
  pos := h.exists.choose_spec.pos
  mem g t := p.icc hlo hhi (hq g t) (h.mono fun _ h => h.mem g t)
  anti g _ _ he := p.le (hq g _) (hq g _) (h.mono fun _ h => h.anti g he)
  zero g := p.eq (hq g _) hhi (h.mono fun _ h => h.zero g)
  full g := p.eq (hq g _) hlo (h.mono fun _ h => h.full g)
  compl hc := by
    obtain ⟨_,_,hx,hy,hxy⟩ := p.fanPair hhi hq hc
    exact p.isComplOn hlo hhi hx hy (h.mono fun i h => h.compl (hxy i))

lemma fanStable (hu : R u u') (h : ∀ᶠ i in l, FanStable (lo i) (hi i) a (P i) (u i)) :
    FanStable lo' hi' a Q u' where
  mem := p.icc hlo hhi hu (h.mono fun _ h => h.mem)
  splits hc := by
    obtain ⟨_,_,hx,hy,hxy⟩ := p.fanPair hhi hq hc
    exact p.splitsAt hx hy hu (h.mono fun i h => h.splits (hxy i))

end
variable {P : ∀ i, κ → Λ → ℝ → L i} {Q : κ → Λ → ℝ → M} {a : κ → ℝ} {s : Set κ}
  (hq : ∀ j ∈ s, ∀ g b, R (fun i => P i j g b) (Q j g b))
include hq

lemma fanFam [l.NeBot] (h : ∀ᶠ i in l, IsFanFam (lo i) (hi i) s a (P i)) :
    IsFanFam lo' hi' s a Q where
  le := p.le hlo hhi (h.mono fun _ h => h.le)
  fan hj := p.fan hlo hhi (hq _ hj) (h.mono fun _ h => h.fan hj)
  stable hj hk ne g t := p.fanStable hlo hhi (hq _ hj) (hq _ hk g t)
    (h.mono fun _ h => h.stable hj hk ne g t)

lemma famStable (hu : R u u') (h : ∀ᶠ i in l, FamStable (lo i) (hi i) s a (P i) (u i)) :
    FamStable lo' hi' s a Q u' where
  mem := p.icc hlo hhi hu (h.mono fun _ h => h.mem)
  stable hj := p.fanStable hlo hhi (hq _ hj) hu (h.mono fun _ h => h.stable hj)

end LatPass
end OAI.NumberTheory.BSD.RADCOM
