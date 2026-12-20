module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Ladder
import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Drop.Light

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Enlarge

open OAI.NumberTheory.HeckeWeil G AR C02 Mark Layout Exp Web Lat Loose
open scoped Classical

variable {F : Frame} [Copies F] {τ : Type} {D : τ → Slots}
  {A B C A' B' C' : F} {L M : Layout τ}
  {W : Web (Mark.frame F τ)}
  {σ : Type 1} {S : Signals F} {r : σ → Meter S τ} {k : Fixed r}


variable [Full F] {g : Grove r D} {a : σ} {X Y : Exp.frame F D}
local notation "𝓔" => Exp.frame F D

namespace Gray
variable (s : Gray g a)

lemma injective : Function.Injective (s.e.see (X := X)) :=
  (Isometry.of_dist_eq s.e.dist_see).injective

lemma see_le {x y : s.V X} : s.e.see x ≤ s.e.see y ↔ x ≤ y := by
  rw [← sup_eq_right, ← s.see_sup, s.injective.eq_iff, sup_eq_right]

lemma see_sups (I : Slots) (x : I → s.V X) :
    s.e.see (Finset.univ.sup' Finset.univ_nonempty x) =
      Finset.univ.sup' Finset.univ_nonempty (fun i => s.e.see (x i)) :=
  map_finset_sup' (SupHom.mk s.e.see s.see_sup) _ _

lemma see_left (A B : F) (x : s.V (plain D A ▣ plain D B ▣ X)) :
    s.e.see (((𝓔).assoc ..)⁻¹ᵍ ▷ᵍ x) =
      (rowOnly (F.assoc A B X.phys) X.lay)⁻¹ᵍ ▷ᵍ s.e.see x := by
  symm
  rw [inv_act_eq_iff]
  erw [← s.e.see_assoc, act_inv]


lemma see_repped (I J : Slots) (x : s.V ((𝓔).copy J ▣ X)) :
    s.e.see (Sep.repped I J x) =
      (looseCell (r a).W (face X)).stack I J (fun _ => s.e.see x) := by
  rw [Sep.repped, act_seq]
  erw [s.e.see_front (F.fuse I J), s.see_left (F.copy I) (F.copy J), s.see_stack]
  rw [← act_seq]
  rfl

lemma displ_eq {d : ℕ} [NeZero d] (x : s.V ((𝓔).copy (Sep.slots d) ▣ X))
    (n : ℕ) [NeZero n] (h : Sep.Mixer n d) :
    Sep.displ x n h = looseDispl (X := face X) (s.e.see x) n h := by
  dsimp only [Sep.displ]
  rw [← s.e.dist_see, s.see_mix, s.see_repped]
  rfl

end Gray

namespace Dial

variable (k : Fixed r) (s : ∀ a, Gray g a)

/-- Use all suitable signals. -/
structure Var (X : 𝓔) where
  play (a : σ) : ℝ → (s a).V X
  fee : ℝ
  sound : Sound play
  split (v : ℝ) (_ : 0 < v) :
    Shadow k (v * fee) (fun t a => (s a).reveal (play a (t*v)))

def sigs : Signals 𝓔 := ⟨Var k s, Var.fee⟩

def run (a) : Run (sigs k s) (s a).V := fun x => Var.play x a

def rooms (a : σ) : Room (sigs k s) where
  W := (s a).V
  play := run k s a


lemma clear : Clear (rooms k s) where
  zero a {_} x := (Var.sound x).zero a
  ray a {_} x := (Var.sound x).ray a
  speed {_} x := (Var.sound x).speed
  len_eq a b {_} x := (Var.sound x).len_eq a b
  tails {_} x := (Var.sound x).tails

lemma up_sound {p : ∀ a, ℝ → base (r a).W A} (hp : Sound p) :
    Sound (fun a t => (s a).e.up (p a t)) where
  zero a := by rw [hp.zero, Promote.up_zero]
  ray a := by
    intro u v hu hv
    rw [Promote.dist_up, Promote.dist_up]
    exact hp.ray a hu hv
  speed := by
    obtain ⟨c,h⟩ := hp.speed
    exact ⟨c, fun a => by rw [size, ← (s a).e.up_zero, Promote.dist_up]; exact h a⟩
  len_eq a b := by simpa only [Promote.len_up] using hp.len_eq a b
  tails ε hε := by
    obtain ⟨c,hc,h⟩ := hp.tails ε hε
    refine ⟨c,hc,fun a => ?_⟩
    unfold clip anchor
    rw [← (s a).e.up_zero, ← Promote.up_shift, ← Promote.up_shift]
    simp only [← Promote.up_inf, ← Promote.up_sup, Promote.dist_up]
    exact h a


def seed (h : Clear (fun a => (r a).room)) (x : S.Var A) : Var k s (plain D A) where
  play a t := (s a).e.up ((r a).play x t)
  fee := S.cost x
  sound := up_sound s (h.sound x)
  split v hv := by
    simp only [Gray.reveal_up]
    exact Shadow.hat k g _ (.var x v hv)

def exp (h : Clear (fun a => (r a).room)) : Expansion r (rooms k s) where
  exhibit a := (s a).e
  put := seed k s h
  cost _ := rfl
  play _ _ _ _ := rfl


lemma glow [Nonempty σ] {X : 𝓔} [Subsingleton X.lay.idx]
    (tiny : Tiny X.spine)
    {z : ℝ → Family r (face X)}
    (zero : z 0 = g.apex X)
    (fixed : ∀ t, k.has (z t)) (ray : ∀ a, IsRay (fun t => z t a))
    (cap : ∀ a (t : ℝ), 0 ≤ t →
      shift (z 0 a) (-20*t) ≤ z t a ∧ z t a ≤ shift (z 0 a) (20*t))
    (lit : Literal k z) :
    ∃ x : Var k s X, x.fee = 0 ∧ (∀ a t, (s a).e.see (x.play a t) = z t a) ∧
      ∀ a (t : ℝ), 0 ≤ t → InCap (-20*t) (20*t) (x.play a t) := by
  choose p hp using (fun a t => (s a).see_full X (z t a))
  have b (a t) (ht : 0 ≤ t) : InCap (-20*t) (20*t) (p a t) := by
    unfold InCap anchor
    rw [← (s a).see_le, ← (s a).see_le (x := p a t), hp]
    simp only [Gray.see_shift, Gray.see_zero, ← zero]
    exact cap a t ht
  refine ⟨⟨p,0,?_,?_⟩, rfl, hp, b⟩
  · constructor
    · intro a
      apply (s a).injective
      rw [hp, (s a).see_zero, zero]
    · intro a u v hu hv
      simp only [← (s a).e.dist_see, hp]
      exact ray a hu hv
    · obtain ⟨a₀⟩ := ‹Nonempty σ›
      refine ⟨dist (z 1 a₀) (z 0 a₀), fun a => ?_⟩
      rw [size, ← (s a).e.dist_see, hp, (s a).see_zero, ← zero]
      exact (k.dist_eq (fixed _) (fixed _) a a₀).le
    · intro a c
      rw [(s a).see_len, (s c).see_len, hp, hp, ← zero,
        k.len_eq (fixed 1) a c, k.len_eq (fixed 0) a c]
    · intro ε hε
      refine ⟨20,by norm_num,fun a => ?_⟩
      have h : InCap (-20) 20 (p a 1) := by simpa using b a 1 zero_le_one
      rw [h.clip_eq, dist_self]
      exact hε.le
  · intro v hv
    simp only [mul_zero, Gray.reveal, hp]
    exact Shadow.literal tiny ((lit.accel hv).act _)

lemma sep [Nonempty σ] (D₀ : ℕ → ℕ)
    (h : ∀ q : Sep.Request, D₀ q.p ≤ q.D →
      ∃ t, Nonempty (Sprout k q (g.apex (twig F D t)))) :
    RoomSep D₀ (rooms k s) := by
  intro q hq
  obtain ⟨t,⟨p⟩⟩ := h q hq
  let X := twig F D t
  let I := Sep.slots q.D
  let Y := (𝓔).copy I ▣ X
  have tiny : Tiny Y.spine := (Tiny.copy F I).prod (.unit F)
  have : Subsingleton Y.lay.idx := inferInstanceAs (Subsingleton Unit)
  have e (i) : p.z i 0 = g.apex Y := by
    funext a
    rw [p.zero]
    have w := (s a).see_stack I (fun _ => (0 : (s a).V X))
    simp only [stack_zero, Gray.see_zero] at w
    exact w.symm
  choose x fee see cap using fun i =>
    glow k s tiny (e i) (p.fixed i) (p.ray i) (p.bound i) (p.literal i)
  refine ⟨X,p.names,x,fun i => (fee i).le, ?_⟩
  intro a v hv hv'
  let j : p.names := Classical.choice inferInstance
  refine ⟨(cap j a v hv.le).1.trans
      (Finset.le_sup' (fun i => (x i).play a v) (Finset.mem_univ j)),
    Finset.sup'_le _ _ (fun i _ => (cap i a v hv.le).2), ?_⟩
  change Sep.Meets q (fun n _ g => Sep.displ (A := X)
    (Finset.univ.sup' Finset.univ_nonempty (fun i => (x i).play a v)) n g / v)
  simp only [(s a).displ_eq,(s a).see_sups,see]
  exact p.separates a v hv hv'


end Dial

public theorem provideTransfer : Transfer where
  extend := by
    intro F _ _ S τ α _ σ _ D₀ req r pt h k hr p g fixed calibrate s recipes
    let _ := h.center
    refine ⟨⟨p.D, Dial.sigs k s, Dial.rooms k s, Dial.exp k s h.clear,
      fun a => (s a).center, fun a => (s a).windows, Dial.clear k s,
      Dial.sep k s D₀ ?_, ?_⟩⟩
    · intro q hq
      obtain ⟨t,rfl⟩ := h.covers q hq
      refine ⟨t,?_⟩
      rw [calibrate]
      exact ⟨p.sprout t hq⟩
    · intro Δ c hd hc
      exact recipes.compares (p := Dial.run k s)
        (fun x => Dial.Var.split x) h.clear fixed hd (hr Δ c hd hc)

end OAI.NumberTheory.BSD.RADCOM.Enlarge
