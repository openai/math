module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Stacking
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Album.Scan
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Atlas

/-!
# Album instantiates the algebraic wiring rules
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Album

open Filter _root_.Matrix EN Probability.Langlands.Cov

variable {I κ m n k v : Type} {q : Filter I}
  {W : I → Type} [∀ i, CommRing (W i)] [∀ i, Finite (W i)]
  {E : κ → Type} {B : Album W E} {G : I → Geo finiteKit} {r : ℝ}
  [Fintype m] [Fintype n] [Fintype k] [Fintype v]
  {S : Stack E m}

variable (hB : B.Sound q G r) (hr : WordRate q G r W)
include hB

lemma sat_hot_id [DecidableEq m] (S : Stack E m) :
    SatHot (B.j S) (fun _ => Port.std) 1 (1 : Matrix m m ℂ) := by
  rw [satHot_iff]
  intro a _ x s _
  simp only [Pi.one_apply,heat_unit,hB.full,logVol_hot,on_one.rank]
  exact le_of_eq (by ring)

lemma sat_cold_id [DecidableEq m] (S : Stack E m) :
    SatCold (B.j S) (fun _ => Port.std) 1 (1 : Matrix m m ℂ) := by
  rw [satCold_iff]
  intro a _ x s _
  simp only [Pi.one_apply,cool_unit,hB.full,logVol_cold,on_one.rank]
  exact le_of_eq (by ring)

variable [q.NeBot]
include hr

lemma Warm.stack {A : ∀ i, Matrix n m (W i)} {M} (h : B.Warm q S A M)
    {D : ∀ i, Matrix k m (W i)} {N} (h' : B.Warm q S D N)
    (hAD : ∀ᶠ i in q, On (fromRows (A i) (D i))) (hMN : On (fromRows M N)) :
    B.Warm q S (fun i => fromRows (A i) (D i)) (fromRows M N) := by
  classical
  exact warm hB hr hAD hMN ((h.sat hB hr).stack (h'.sat hB hr) (hB.law _) hr
    h.complex h'.complex hAD hMN)

lemma Icy.stack {A : ∀ i, Matrix m n (W i)} {M} (h : B.Icy q S A M)
    {D : ∀ i, Matrix m k (W i)} {N} (h' : B.Icy q S D N)
    (hAD : ∀ᶠ i in q, Into (fromCols (A i) (D i))) (hMN : Into (fromCols M N)) :
    B.Icy q S (fun i => fromCols (A i) (D i)) (fromCols M N) := by
  classical
  exact icy hB hr hAD hMN ((h.sat hB hr).stack (h'.sat hB hr) (hB.law _) hr
    h.complex h'.complex hAD hMN)

lemma dual
    {A : ∀ i, Matrix n m (W i)} {D : ∀ i, Matrix m k (W i)}
    {M : Matrix n m ℂ} {N : Matrix m k ℂ}
    (hAD : ∀ᶠ i in q, Complement (A i) (D i)) (hMN : Complement M N) :
    B.Warm q S A M ↔ B.Icy q S D N := by
  classical
  exact ⟨fun h => icy hB hr (hAD.mono fun _ hi => hi.into) hMN.into
    ((h.sat hB hr).to_cold (hB.law _) hr hAD hMN (sat_cold_id hB S)),
    fun h => warm hB hr (hAD.mono fun _ hi => hi.onto) hMN.onto
    ((h.sat hB hr).to_hot (hB.law _) hr hAD hMN (sat_hot_id hB S))⟩

def atlas : Atlas q W E where
  Hot := Warm q B
  Cold := Icy q B
  dual := dual hB hr
  hot S := warm hB hr (.of_forall fun _ => on_one) on_one (sat_hot_id hB S)
  hot_congr h e := Warm.congr hB hr h e
  hot_stack h h' := Warm.stack hB hr h h'
  hot_pad := warm_pad hB hr
  hot_reindex := Warm.perm hB hr
  cold S := icy hB hr (.of_forall fun _ => into_one) into_one (sat_cold_id hB S)
  cold_congr h e := Icy.congr hB hr h e
  cold_stack h h' := Icy.stack hB hr h h'
  cold_pad := icy_pad hB hr
  cold_reindex := Icy.perm hB hr

variable {T : Stack E n}

lemma link_wire [DecidableEq m] [DecidableEq n] {A M} :
    (atlas hB hr).Link S T A M ↔ B.Wire S T A M := by
  rw [Atlas.link_def]
  exact ⟨Warm.sat hB hr, warm hB hr (.of_forall fun _ => on_graph _) (on_graph _)⟩

lemma warm_right [DecidableEq n] (S : Stack E m) (T : Stack E n) :
    B.Warm q (S.sum T) (fun _ => fromCols 0 1) (fromCols 0 (1 : Matrix n n ℂ)) :=
  (atlas hB hr).hot_comm (((atlas hB hr).hot_pad S).mp ((atlas hB hr).hot T))

lemma icy_right [DecidableEq n] (S : Stack E m) (T : Stack E n) :
    B.Icy q (S.sum T) (fun _ => fromRows 0 1) (fromRows 0 (1 : Matrix n n ℂ)) :=
  (atlas hB hr).cold_comm (((atlas hB hr).cold_pad S).mp ((atlas hB hr).cold T))

lemma link_warm [DecidableEq n] {A M} (h : (atlas hB hr).Link S T A M) :
    B.Warm q (S.sum T) (fun i => graph (A i)) (graph M) :=
  (Atlas.link_def _).mp h

lemma link_icy [DecidableEq n] {A M} (h : (atlas hB hr).Link T S A M) :
    B.Icy q (S.sum T) (fun i => fromRows (A i) 1) (fromRows M 1) :=
  (atlas hB hr).cold_comm ((Atlas.link_col _).mp h)

end OAI.NumberTheory.Langlands.BlochKato.Cal.Album
