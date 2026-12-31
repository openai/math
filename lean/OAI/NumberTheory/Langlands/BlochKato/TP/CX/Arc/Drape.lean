module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Hall
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp.CoOp

/-!
# Projection and single-level cables

All cables are totalized even when costs are not paid; `dispatch`
rounds down to zero. Intended use is always after prices compare.
A `Drop` is restoration into nominal from a negative hall; a
`Raise` placement into a positive hall.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open TP
open Studio Scale
open scoped DC
open Twist
open Local Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {E : Point} {p : ℕ} [Fact p.Prime]
  {X Y : Warp E.R (Paint K)} {x : ℕ}
  {U : Finset ℕ} {k : Set (Paint K)}
  {S : Finset (Place ℚ)}

abbrev Mouth (p : ℕ) (X : Warp E.R (Paint K)) (S : Finset (Place ℚ)) (x : ℕ)
    (k : Set (Paint K)) (n : ℕ) :=
  (X.F (height p n)).slot k (slip S x n)

abbrev Layer (p : ℕ) (X : Warp E.R (Paint K)) (S : Finset (Place ℚ)) (x : ℕ)
    (k : Set (Paint K)) (d e : ℝ) (n : ℕ) :=
  (X.F (height p n)).slot k (slipway S x d e)

namespace Hall

variable (h : Hall p X x)

def drape (S) (k) (d e : ℝ) :
    Cable (Mouth p X S x k) (Layer p h.Y S x k d e) :=
  fun n => dispatch (h.veil _ k) (slip S x n) _

def Drop (a : h.Y.CoOp X ∅ 0) : Prop :=
  ∀ m, (a.op m).whisper hush = h.look m ∅

def Raise (a : X.CoOp h.Y ∅ 0) : Prop :=
  ∀ m, (a.op m).whisper hush = h.hid m ∅


variable {h}

theorem Lit.chirp (hh : h.Lit) (hp : (rat p).toPlace ∈ S) (k) (d e : ℝ) :
    ∀ᶠ n in uf.f, Chirp (Subset.refl k) (h.drape S k d e n) (h.hid _ k) :=
  (hh.paid hp d e).mono fun _ j => Chirp.send _ j

theorem Drop.cut {a} (ha : h.Drop a) (k m) :
    ((a.cut (empty_subset k)).op m).whisper hush = h.look m k := by
  rw [Warp.CoOp.cut_op,Ghost.whisper_cut,ha m,Hall.look_cut]

theorem Raise.cut {a} (ha : h.Raise a) (k m) :
    ((a.cut (empty_subset k)).op m).whisper hush = h.hid m k := by
  rw [Warp.CoOp.cut_op,Ghost.whisper_cut,ha m,Hall.hid_cut]

end Hall

def tap (p : ℕ) (a : X.CoOp Y ∅ 0) (S) (x : ℕ) (k) (d e) :
    Cable (Layer p X S x k d e) (Layer p Y S x k d e) :=
  fun _ => ((a.cut (empty_subset k)).op _).diag _

theorem Hall.Drop.chirp {h : Hall p X x} {a} (ha : h.Drop a) (S k d e n) :
    Chirp (Subset.refl k) (tap p a S x k d e n) (h.look _ k) := by
  rw [← ha.cut]
  exact Chirp.diag ..


def page (p : ℕ) (a : X.CoOp Y ∅ 0) (S) (x : ℕ) (k) (d) {e e'} (he : e' ≤ e) :
    Cable (Layer p X S x k d e) (Layer p Y S x k d e') :=
  fun _ => ((a.cut (empty_subset k)).op _).map
    ((add_zero _).le.trans (slipway_le S x le_rfl he))

theorem Hall.Raise.chirp {h : Hall p X x} {a} (ha : h.Raise a)
    (S k d) {e e'} (he : e' ≤ e) (n) :
    Chirp (Subset.refl k) (page p a S x k d he n) (h.hid _ k) := by
  rw [← ha.cut]
  exact Chirp.map ..

def caulk (p : ℕ) (X : Warp E.R (Paint K)) (S) (x : ℕ) (k) (d e) :
    Cable (Mouth p X S x k) (Layer p X S x k d e) :=
  fun _ => sendUp ..

variable {h : Hall p X x} (T : Zoom E)

theorem Hall.Drop.tap_drape {a} (ha : h.Drop a) (hh : h.Lit)
    (sil : ∀ m, (X.F m).Silent k)
    (hp : (rat p).toPlace ∈ S) (d e) (w) :
    send T (tap p a S x k d e) (send T (h.drape S k d e) w)
      = send T (caulk p X S x k d e) w := by
  apply send_chain
  filter_upwards [hh.chirp hp k d e, slip_eventually (K := K) S x d e] with n b j
  exact ((ha.chirp ..).post b).eq (.lift _ _ j) (sil _) (hh.look_hid ..)


theorem Hall.Raise.page_caulk {a} (ha : h.Raise a) (hh : h.Lit)
    (sil : ∀ m, (h.Y.F m).Silent k)
    (hp : (rat p).toPlace ∈ S) (d) {e e'} (he : e' ≤ e) (w) :
    send T (page p a S x k d he) (send T (caulk p X S x k d e) w)
      = send T (h.drape S k d e') w := by
  apply send_chain
  filter_upwards [hh.chirp hp k d e', slip_eventually (K := K) S x d e] with n b j
  exact ((ha.chirp ..).post (.lift _ _ j)).eq b (sil _) (Ghost.comp_id _)

theorem Hall.Lit.ease (hh : h.Lit) (hp : (rat p).toPlace ∈ S)
    {d d' e e' : ℝ} (hd : d ≤ d') (he : e ≤ e') (k) :
    ∃ a : Wire T (Layer p h.Y S x k d' e') →ₗ[T.target.R] Wire T (Layer p h.Y S x k d e),
      ∀ w, a (send T (h.drape S k d' e') w) = send T (h.drape S k d e) w := by
  refine ⟨send T fun _ => (h.Y.F _).up k (slipway_le S x hd he), fun w => send_chain T _ _ _ ?_ w⟩
  filter_upwards [hh.paid hp d e, hh.paid hp d' e'] with n i j
  unfold Hall.drape
  rw [dispatch_eq _ i, dispatch_eq _ j]
  exact (h.veil _ _).post ..


end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
