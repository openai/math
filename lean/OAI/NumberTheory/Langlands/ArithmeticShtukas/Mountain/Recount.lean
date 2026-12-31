module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Shipment
public import OAI.NumberTheory.Langlands.BUP.Map
public import OAI.NumberTheory.Langlands.BUP
import OAI.NumberTheory.Langlands.BUP.Tempo
import OAI.NumberTheory.Langlands.UltraFunctional

/-!
# Sending bulk wages

Naturality for simple carrier (`id`). Wage shipments use this for
workspace growth.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open DG CategoryTheory Filter

variable {V I : Type} {W : Set V} {U : UFrame I}
    {C : I → DGCat.{0}} [∀ i, Stable (C i)]
    {K : BUP U C} {x : V → K.cat.Obj → ℂ}
    {p : ∀ i, V → (C i).Obj → ℂ}

namespace Recounts

variable {D : I → DGCat.{0}} [∀ i, Stable (D i)]
    {L : BUP U D} {y : V → L.cat.Obj → ℂ}
    {q : ∀ i, V → (D i).Obj → ℂ}

lemma send [BUP.Law] [U.CI] {f : ∀ i, C i ⟶ D i} {r : ℝ}
    {P : ∀ i, Price (C i).triCat} {Q : ∀ i, Price (D i).triCat}
    (h : Recounts K W x p) (j : Recounts L W y q)
    (m : K.MatchesNow P) (n : L.MatchesNow Q)
    (g : ∀ᶠ i in U.f, (f i).Shows (P i) (Q i) r)
    {w} (hw : w ∈ W) (e : ∀ᶠ i in U.f, ∀ a, p i w a = q i w ((f i).obj a)) (v) :
    x w v = y w ((K.send L id f).obj v) := by
  obtain ⟨z, ⟨a⟩⟩ := m.valid.exists_rep v
  have admits := m.admits n tendsto_id (DSeries.times_of_shows_const g).moves.choose_spec
  let z' : L.pre.Obj := ⟨_, admits.bulk _ z.2⟩
  have via := m.via_times n tendsto_id (DSeries.times_of_shows_const g)
  let b := (via.obj z z' (fun _ => ⟨Iso.refl _⟩)).some.symm ≪≫ (K.send L id f).h.mapIso a
  exact tendsto_nhds_unique
    ((h.wage' hw a).congr' (e.mono fun _ i => i _))
    (j.wage' hw b)

end Recounts

namespace Pliant

variable {A B : DGCat.{0}} [Stable B]

lemma mk {e : A ⟶ B} {x : V → A.Obj → ℂ} {y : V → B.Obj → ℂ}
    (charge : ∀ w ∈ W, IsCharge (C := B.triCat) (y w))
    (u : ∀ w ∈ W, ∀ a, x w a = y w (e.obj a)) : Pliant W e x :=
  fun _ hw _ _ i => (u _ hw _).trans (((charge _ hw).iso i).trans (u _ hw _).symm)

lemma square {A' B' : DGCat.{0}} {f : A' ⟶ A} {g : B' ⟶ B}
    {d : A' ⟶ B'} {e : A ⟶ B}
    {x : A.Obj → ℂ} {y : B.Obj → ℂ}
    (charge : IsCharge (C := B.triCat) y)
    (s : CommSq f d e g)
    (u : ∀ a, x a = y (e.obj a)) (a) :
    x (f.obj a) = y (g.obj (d.obj a)) := by
  rw [u]
  apply charge.iso
  refine (f.objComp e a).symm ≪≫ ?_
  rw [s.w]
  exact d.objComp g a

end Pliant

open Topology

lemma Recounts.take [BUP.Law] [U.CI] [SeminormedAddCommGroup V] [NormedSpace ℂ V]
    {P : ∀ i, Price (C i).triCat} {r}
    (m : K.MatchesNow P) (h : ∀ᶠ i in U.f, Stipend (P i) W r (p i)) :
    Recounts K W (fun w => K.take (p · w)) p := by
  let goal (w : V) (f : K.cat.triCat → ℂ) : Prop :=
    IsCharge f ∧ ∀ X : K.pre.Obj, Tendsto (fun i => p i w (X.val i)) U.f (𝓝 (f (K.ob X)))
  have u (w) (hw : w ∈ W) : goal w (K.take (p · w)) := by
    have d : K.Descends (p · w) :=
      m.descends (k := r * ‖w‖) (h.mono fun _ y => y.charge hw) (h.mono fun _ y => y.bound hw)
    exact Classical.epsilon_spec (p := goal w) ⟨_, d.isCharge, d.tendsto⟩
  exact ⟨fun hw => (u _ hw).1, fun hw => (u _ hw).2⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
