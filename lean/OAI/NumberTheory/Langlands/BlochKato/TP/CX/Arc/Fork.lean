module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Sash
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Drape

/-!
# Edge classes with a common trunk witness and specified projected ghosts
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open OAI.NumberTheory.Langlands.BlochKato.TP
open Studio Scale
open scoped DC
open Twist
open Local Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R]
  {F G H Y : Fabric R (Paint K)} {k : Set (Paint K)} {a b c d : Paint K}

/-- Two edge classes come from the same trunk class, with specified ghosts. -/
def Fork (F : Fabric R (Paint K)) (a : Paint K)
    (g : Ghost hush F G k) (h : Ghost hush F H k)
    (x : (G.slot k b).H 1) (y : (H.slot k c).H 1) : Prop :=
  ∃ f₁ f₂, Chirp (Subset.refl k) f₁ g ∧ Chirp (Subset.refl k) f₂ h ∧
    ∃ z : (F.slot k a).H 1, f₁.H 1 z = x ∧ f₂.H 1 z = y

variable {g : Ghost hush F G k} {h : Ghost hush F H k}
    {x : (G.slot k b).H 1} {y : (H.slot k c).H 1}

/-- Paid equality of two routes as seen from trunk. -/
def Route (g : Ghost hush F G k) (h : Ghost hush F H k)
    (r : G.slot k b ⟶d Y.slot k d) (s : H.slot k c ⟶d Y.slot k d) : Prop :=
  Y.Silent k ∧ ∃ j l, Chirp (Subset.refl k) r j ∧ Chirp (Subset.refl k) s l ∧ j.comp g = l.comp h

variable {r : G.slot k b ⟶d Y.slot k d} {s : H.slot k c ⟶d Y.slot k d}


theorem Route.square {f₁ : F.slot k a ⟶d G.slot k b} {f₂ : F.slot k a ⟶d H.slot k c}
    (t : Route g h r s) (u : Chirp (Subset.refl k) f₁ g) (v : Chirp (Subset.refl k) f₂ h) :
    r.comp f₁ = s.comp f₂ := by
  obtain ⟨sil,_,_,a,b,e⟩ := t
  exact (a.post u).eq (b.post v) sil e

theorem Fork.eq (p : Fork F a g h x y) (t : Route g h r s) : r.H 1 x = s.H 1 y := by
  obtain ⟨_,_,u,v,_,rfl,rfl⟩ := p
  rw [← LinearMap.comp_apply, ← DC.Hom.comp_H, t.square u v,
    DC.Hom.comp_H,LinearMap.comp_apply]

theorem Fork.across {S} {r : Welt.Map (sash S G k b) (sash S Y k d)}
    {s : Welt.Map (sash S H k c) (sash S Y k d)}
    (p : Fork F a g h x y) (hr : Smooth r) (hs : Smooth s)
    (t : Route g h r.body s.body) (hot : (F.cap S k a).Van 1) :
    Welt.Across r s x y := by
  obtain ⟨_,_,u,v,z,rfl,rfl⟩ := p
  obtain ⟨m,hv,rfl⟩ := u.smooth S
  obtain ⟨n,hz,rfl⟩ := v.smooth S
  exact Welt.across_diag r s m n ((hr.comp hv).ext (hs.comp hz) (t.square u v)) hot z


variable {p : ℕ} [Fact p.Prime] {X : Warp R (Paint K)} {i j ℓ m : ℕ}

/-- A paid slot map following a given ghost on the base. -/
def Trail (B : Hall p X i) (C : Hall p X j) (f : (B.Y.F m).slot k a ⟶d (C.Y.F m).slot k b)
    (v : Ghost hush (X.F m) (X.F m) k) : Prop :=
  ∃ u, Chirp (Subset.refl k) f u ∧ (C.look m k).comp u = v.comp (B.look m k)

variable {B : Hall p X i} {C : Hall p X j} {D : Hall p X ℓ}
  {v w : Ghost hush (X.F m) (X.F m) k}

theorem Trail.comp {f : (B.Y.F m).slot k a ⟶d (C.Y.F m).slot k b}
    {g : (C.Y.F m).slot k b ⟶d (D.Y.F m).slot k c}
    (s : Trail C D g w) (r : Trail B C f v) :
    Trail B D (g.comp f) (w.comp v) := by
  obtain ⟨_,a,b⟩ := r
  obtain ⟨_,h,j⟩ := s
  exact ⟨_,h.post a, by rw [← Ghost.assoc,j,Ghost.assoc,b,Ghost.assoc]⟩

theorem Trail.up (B : Hall p X i) (m k) (e : a ≤ b) :
    Trail B B ((B.Y.F m).up k e) (Ghost.id ..) :=
  ⟨_,.up ..,by simp⟩


theorem Trail.id (B : Hall p X i) (m k a) :
    Trail B B ((B.Y.F m).slot k a).id (Ghost.id ..) := by
  rw [show ((B.Y.F m).slot k a).id = (B.Y.F m).up k (le_refl a) from
    DC.Hom.ext_apply fun _ => (Fabric.up_self ..).symm]
  exact .up ..

theorem Route.follow {f : (B.Y.F m).slot k a ⟶d (D.Y.F m).slot k c}
    {g : (C.Y.F m).slot k b ⟶d (D.Y.F m).slot k c}
    (hb : B.Lit) (hc : C.Lit) (hd : D.Lit) (sil : (D.Y.F m).Silent k)
    (r : Trail B D f (Ghost.id ..)) (s : Trail C D g v) :
    Route ((B.hid m k).comp v) (C.hid m k) f g := by
  obtain ⟨_,a,b⟩ := r
  obtain ⟨_,h,j⟩ := s
  refine ⟨sil,_,_,a,h,hd.through ?_⟩
  rw [← Ghost.assoc,b,Ghost.id_comp, ← Ghost.assoc,hb.look_hid,Ghost.id_comp,
    ← Ghost.assoc,j,Ghost.assoc,hc.look_hid,Ghost.comp_id]


end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
