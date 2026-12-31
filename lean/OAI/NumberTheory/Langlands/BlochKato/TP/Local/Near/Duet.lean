module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near.Twin
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Clock
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near.Duo
import OAI.NumberTheory.Langlands.BlochKato.TP.Tower.Hom.Double

/-!
# Duets

Two-axis cap actions on sections; regularity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near

open Local Studio

open Function DC
variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {p : ℕ} [Fact p.Prime]
variable {F : Fabric R D} {S T : List (ℝ →+o D)} {e e' : ℝ →+o D}
variable {C C' : Set D} {d d' : D} {a : ℝ}
local notation:max "Γ" v:arg => DC.Hom.cycles v 0
variable {ι : Type*} {n : ι → Pin →+o D} (k : Clock p F n) {x y : ι}
local notation:max "τ" x:arg => timer p (n x)

def lamp (x) (s : F.CapSeen (τ x) S C d) :=
  (End.cyclesRing _ 0).comp ((k.lit x).capAct s)

lemma link (x) (s : F.CapSeen (τ x) S C d) (s' : F.CapSeen (τ x) T C' d')
    (i : F.CapTo S C d T C' d') (f v) :
    Γ i.map (lamp k x s f v) = lamp k x s' f (Γ i.map v) :=
  Subtype.ext ((k.lit x).cap_nat s s' i f v)

def duet (x y) (s : F.CapSeen (τ x) S C d) (t : F.CapSeen (τ y) S C d) :
    Duo p R ((F.cap S C d).cycles 0) where
  x := lamp k x s
  y := lamp k y t
  comm f g := (Lit.Comm.cap (k.comm x y) s t f g).map (End.cyclesRing _ 0)

lemma duet_flip (x y) (s : F.CapSeen (τ x) S C d) (t : F.CapSeen (τ y) S C d) :
    (duet k x y s t).flip = duet k y x t s := rfl

omit [IsOrderedAddMonoid D] in
lemma Plan.seen (h : Plan e e' S) : F.CapSeen e S C d :=
  F.capSeen_of_mem h.mem

/-- Single-axis lamp. -/
abbrev solo (x) (C) (d) :=
  lamp k x (show F.CapSeen (τ x) [τ x] C d from F.capSeen_of_mem (by simp))

/-- Mix action. -/
abbrev score (L : Plan (τ x) (τ y) S) (d) :=
  duet (S := S) (C := ∅) (d := d) k x y L.seen L.flip.seen


/-- If an edge restriction sees zero, so does the corresponding cut. -/
lemma Pay.reduce (q : Pay F e e' d') (h : Plan e e' S)
    {v : (F.cap S ∅ d).cycles 0}
    (zero : Γ (q.edge h).map v = 0) :
    (F.capRes S (Set.subset_insert d' ∅) d).f v = 0 := by
  have rev : F.CapTo [e] {d'} d S (insert d' ∅) d := by simpa using
    (more (C := {d'}) (d := d) F h.sub)
  have z : (q.edge (d := d) h).map.f v = 0 := congrArg Subtype.val zero
  exact ((q.edge h).map_trans rev v).symm.trans (by rw [z,map_zero])

namespace Twin
variable (g : Twin F (timer p (n x)) (timer p (n y))) (L : Plan (timer p (n x)) (timer p (n y)) S)
variable {f z : Light p} {m : ℕ} (dust : Dusty F (p^m))

include g dust

private lemma reg_dst (fast : Light.Fast f a) (ne : ∀ r, Light.red z r ≠ 0) (d' : D) :
    let A := score k L (d' - τ x (m*a))
    ∀ v, A.y z v ∈ LinearMap.range (A.x f) → v ∈ LinearMap.range (A.x f) := by
  intro A
  have ha := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) fast.nonneg
  let u := τ x (m*a)
  have q := g.flip.pay ha
  have cut := q.edge (d := d') L.flip
  have j := F.capUpTo S ∅ (sub_le_self d' q.nn)
  have short := q.short L.flip (sub_le_self d' q.nn)
  let B := score k L d'
  refine Tower.Hom.regular_of_tail (Γ j.map) _ _ (B.x f) (B.y z)
    (link k x L.seen L.seen j f) (link k y L.flip.seen L.flip.seen j z)
    (B.xy f z) ?_
    ((g.front L).mono (k.speed x) dust fast.ne) (short.cycles_injective _) ?_
  · intro v
    exact (g.front L).fast (k.speed x) dust fast
      (q.reduce L.flip ((short.exact_cycles _ _).2 ⟨v,rfl⟩))
  · intro v hv
    apply (short.exact_cycles 0 v).1
    have mono : Injective (solo k y {u} d' z) :=
      (Front.unary (g.reg' _ ha)).mono (k.speed y) dust ne
    apply mono
    rw [map_zero]
    exact (link k y L.flip.seen _ cut z v).symm.trans ((short.exact_cycles _ _).2 hv)

lemma regular (fast : Light.Fast f a) (ne : ∀ r, Light.red z r ≠ 0) :
    let A := score k L d
    ∀ v, A.y z v ∈ LinearMap.range (A.x f) → v ∈ LinearMap.range (A.x f) := by
  rw [← add_sub_cancel_right d (τ x (m*a))]
  exact g.reg_dst k L dust fast ne (d + τ x (m*a))

end Twin

lemma head_zero (ha : 0 ≤ a) {v : (F.cap [e] C d).cycles 0}
    (z : Γ (F.capEval [e] C d a ha) v = 0) :
    (F.capRes [e] (Set.subset_insert (e a) C) d).f v = 0 := by
  have hv : (F.capEval [e] C d a ha).f v = 0 := congrArg Subtype.val z
  have j : F.To (panes [e] C a) d (insert (e a) C) d := .refl ..
  rw [F.capRes_eq _ _ ha j, hv, map_zero, map_zero]

structure Clears (m : ℕ) (a : ℝ) (f : Light p) (I : Gap p) : Prop where
  ne (r) : Light.red f r ≠ 0
  fits : ∀ r ∈ I.zone, (m:ℝ) * (r.h * tv (Light.red f r)) ≤ a

lemma Twin.upper (g : Twin F (τ x) (τ y)) (L : Plan (τ x) (τ y) S)
    {m : ℕ} (dust : Dusty F (p^m)) (ha : 0 ≤ a) {b} (hb : 0 ≤ b)
    (van : (F.cap S ∅ (d - τ y b)).Van 1)
    {f z : Light p} {I J : Gap p} (hx : Clears m a f I) (hy : Clears m b z J)
    (v : (F.cap S ∅ d).cycles 0)
    (hv : Γ (F.capEval [τ x] _ d a ha) (Γ ((g.pay hb).edge L).map v) = 0) :
    (score k L d).mask I J v ∈ (score k L d).hole f z := by
  let D := score k L d
  let P := solo k x {τ y b} d
  have cut := (g.pay hb).edge L (d := d)
  have lk (f) (v) : Γ cut.map (D.x f v) = P f (Γ cut.map v) := link ..
  have mem : P I.zone.ind (Γ cut.map v) ∈ LinearMap.range (P f) :=
    (Front.unary (g.reg _ hb)).image (k.speed x) dust hx.ne I.zone ha hx.fits (head_zero ha hv)
  obtain ⟨w,eq⟩ := mem
  obtain ⟨w,rfl⟩ := ((g.pay hb).sections L (sub_le_self _ (g.pay hb).nn) van).surj w
  have eq' : Γ cut.map (D.x I.zone.ind v - D.x f w) = 0 := by
    rw [map_sub,lk,lk,eq,sub_self]
  have mem : D.y J.zone.ind (D.x I.zone.ind v - D.x f w) ∈ LinearMap.range (D.y z) :=
    (g.flip.front L.flip).image (k.speed y) dust hy.ne J.zone hb hy.fits ((g.pay hb).reduce L eq')
  rw [map_sub, ← D.xy, ← D.xy] at mem
  change D.x I.zone.ind (D.y J.zone.ind v) ∈ D.hole _ _
  rw [← sub_add_cancel (D.x _ _) (D.x f (D.y J.zone.ind w))]
  exact Submodule.add_mem _ (Submodule.mem_sup_right mem) (D.hole_left _)


/-- Intertwining both lamps. -/
structure Link {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (A : Duo p R M) (B : Duo p R N) (u : M →ₗ[R] N) : Prop where
  x (f v) : u (A.x f v) = B.x f (u v)
  y (f v) : u (A.y f v) = B.y f (u v)

namespace Link
variable {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    {A : Duo p R M} {B : Duo p R N} {u : M →ₗ[R] N} (h : Link A B u)
    {f g : Light p}
include h

lemma hole {v} : v ∈ A.hole f g → u v ∈ B.hole f g :=
  A.hole_map (v := v) B u (h.x f) (h.y g)

lemma iff (epi : Surjective u) (kill : ∀ v, u v = 0 → v ∈ A.hole f g) (v) :
    u v ∈ B.hole f g ↔ v ∈ A.hole f g :=
  A.hole_map_iff B u (h.x f) (h.y g) epi kill v

lemma mask (I J : Gap p) (v) : u (A.mask I J v) = B.mask I J (u v) :=
  (h.x _ _).trans (congrArg _ (h.y _ _))

end Link

lemma duet_link (s : F.CapSeen (τ x) S C d) (t : F.CapSeen (τ y) S C d)
    (s' : F.CapSeen (τ x) T C' d') (t' : F.CapSeen (τ y) T C' d')
    (j : F.CapTo S C d T C' d') :
    Link (duet k x y s t) (duet k x y s' t') (Γ j.map) :=
  ⟨link k x s s' j,link k y t t' j⟩

def lit (x) (s : F.Seen (τ x) C d) :=
  (End.cyclesRing _ 0).comp ((k.lit x).act s)

def duo (x y) (s : F.Seen (τ x) C d) (t : F.Seen (τ y) C d) :
    Duo p R ((F.slot C d).cycles 0) where
  x := lit k x s
  y := lit k y t
  comm f g := (k.comm x y s t f g).map (End.cyclesRing _ 0)

lemma lit_link (x) (s : F.Seen (τ x) C d) (s' : F.Seen (τ x) C' d')
    (le : d ≤ d') (j : F.To C d C' d') (f v) :
    Γ j.map (lit k x s f v) = lit k x s' f (Γ j.map v) :=
  Subtype.ext ((k.lit x).natural _ _ le j f v)

lemma lamp_eval (x) (s : F.CapSeen (τ x) S C d) (ha : 0 ≤ a) (f v) :
    Γ (F.capEval S C d a ha) (lamp k x s f v) =
      lit k x (s a ha) f (Γ (F.capEval S C d a ha) v) :=
  Subtype.ext ((k.lit x).capAct_eval ..)

lemma duet_eval (s : F.CapSeen (τ x) S C d) (t : F.CapSeen (τ y) S C d) (ha : 0 ≤ a) :
    Link (duet k x y s t) (duo k x y (s _ ha) (t _ ha)) (Γ (F.capEval S C d a ha)) :=
  ⟨lamp_eval k x s ha,lamp_eval k y t ha⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near
