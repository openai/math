module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.RushHour
import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Triangle

/-!
# Horizontal edge induction
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {W : Type} {L : Ac.{0}} [Tensor L]

variable {H : Gov g W L} {q : Fuel} {d e : District g W I}
variable {x y z : Palette g.clock U} {n : ℕ} {A : Face} {i j : H.Pad U}

variable [Serre.Available.{0}] {D : Depot L}

namespace Gov

open _root_.CategoryTheory Travel

variable {a b c : H.Stop U}

/-- Platform at a fixed tempo. -/
structure Here (H : Gov g W L) (d : District g W I) (n : ℕ) (t : Tempo U)
    (x : Palette g.clock U) (i : H.Pad U) : Prop extends H.At d n x i where
  time : i.tempo = t

variable {t : Tempo U}

omit [Serre.Available] in
lemma Here.valid (hi : H.Here d n t x i) : t.Valid := by
  rw [← hi.time]
  exact hi.apt.in_time

omit [Serre.Available] in
lemma Here.sync (hi : H.Here d n t x i) (hj : H.Here d n t y j) :
    i.tempo = j.tempo := hi.time.trans hj.time.symm

namespace RushHour

variable [Theme.GrowLaw] (h : H.RushHour D U q d)
include h

lemma here_exists (hx : d.Pal n x) (ht : t.Valid) :
    ∃ i, H.Here d n t x i := by
  obtain ⟨i, a, e⟩ := h.at_exists hx ht
  exact ⟨i, a, e⟩

lemma there (Q : Palette g.clock U → H.Pad U → Palette g.clock U → H.Pad U → Prop)
    (edge : ∀ {x y i j}, H.Here d n t x i → H.Here d n t y j →
      x ≤ y → Q x i y j)
    (symm : ∀ {x y i j}, H.Here d n t x i → H.Here d n t y j →
      Q x i y j → Q y j x i)
    (trans : ∀ {x y z i j k}, H.Here d n t x i → H.Here d n t y j → H.Here d n t z k →
      Q x i y j → Q y j z k → Q x i z k)
    (hi : H.Here d n t x i) (hj : H.Here d n t y j) :
    Q x i y j := by
  classical
  obtain ⟨a, b, ha, r, -⟩ := (h.valid n).valid.joined {x,y} (by simp) (by
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact And.intro hi.pal hj.pal)
  obtain ⟨k, hk⟩ := h.here_exists ha hi.valid
  have visit : ∀ {z l}, z ∈ ({x, y} : Finset _) → H.Here d n t z l → Q z l a k := by
    intro z l hz hl
    obtain ⟨p, w, g⟩ := r z hz
    obtain ⟨m, hm⟩ := h.here_exists p hi.valid
    exact trans hl hm hk (edge hl hm w) (symm hk hm (edge hk hm g))
  exact trans hi hk hj (visit (by simp) hi) (symm hj hk (visit (by simp) hj))

end RushHour
end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
