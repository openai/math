module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Spell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Calyx
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.PlumeOps

/-!
# Picking packets in pairs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
open Plate Module Filter Ad.Door Common.TruncPath ExtQ
open scoped TensorProduct Topology

variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {J I : Type} [Fintype I] {n : ℕ}
variable {X : Rzn V} {v w : J → ℂ ⊗[ℚ] V}

namespace Packet

variable (P : Packet X n v w)

def note (j : J) : Scroll V :=
  fun i => (P.cols j).sp.hits ((P.cols j).S.far i)

def sing (s : I → J) : Scroll V := fun i => ⨆ k, P.note (s k) i

omit [Fintype I] in
lemma sing_upper (s : I → J) : P.sing s ≤ X.F :=
  fun i ↦ iSup_le (fun k ↦ (P.cols (s k)).upper i)

lemma sing_spell (s : I → J)
    (e : Basis I ℂ (ℂ ⊗[ℚ] V)) (he : ∀ k, v (s k) = e k) :
    Spell n X.leaf (P.sing s) where
  top := by
    -- Full cusp image at step -n by limits of columns, which
    -- lie in the pipe ranges already at actual flags.
    let q := Quill.id
    have (k : I) : e k ∈ Calyx.tip (fun _ ↦ P.sing s (-(n:ℤ))) := by
      rw [← he]
      let C := P.cols (s k)
      refine ⟨_, ?_, C.tendsto q⟩
      filter_upwards [q.loc_high.eventually C.reads] with τ hτ
      have hk : C.sp.hits (C.S.far (-(n:ℤ))) ≤ P.sing s (-(n:ℤ)) :=
        le_iSup (fun k ↦ P.note (s k) (-(n:ℤ))) k
      apply hk
      rw [C.top]
      apply C.sp.hits_mono (le_top (a := C.S.near (q.loc τ) n))
      rw [hτ.1]
      exact Submodule.mem_span_singleton_self _
    exact (Calyx.top_of_tip e _ this).exists.choose_spec
  bot := by simp [sing, note, Column.bot, Pipe.hits_bot]
  call := by
    classical
    intro b hb
    choose r hr _ using fun k =>
      (P.one (s k)).shifted (P.cols (s k)).sp Quill.id hb
    exact ⟨_, _, _, Program.join r, fun i ↦ by simp only [Program.far_join, hr]; rfl⟩

lemma duet (j k : J) (h : j ≠ k) {b : ℤ} (hb : |b| ≤ ((2*n : ℕ):ℤ)) :
    ∃ r : Program P.L P.t P.a ((X.leaf.tensor X.leaf).twist b),
      ∀ i, r.far i = overlay (P.note j) (P.note k) (i+b) := by
  let c := P.cols j
  let d := P.cols k
  obtain ⟨r, hr, _⟩ := (P.two j k h).shifted
    ((Pipe.unknot c.S d.S).thenPipe (c.sp.tensor d.sp)) Quill.id hb
  refine ⟨r, fun i => ?_⟩
  rw [hr, Pipe.hits_thenPipe, Pipe.hits_unknot_far,
    Pipe.hits_tensor _ _ c.S.far_antitone d.S.far_antitone]
  rfl

lemma sing_chord (s t : I → J) (hne : ∀ i j, s i ≠ t j)
    (e : Basis I ℂ (ℂ ⊗[ℚ] V))
    (hs : ∀ k, v (s k) = e k) (ht : ∀ k, v (t k) = e k) :
    Chord n X.leaf (P.sing s) (P.sing t) where
  left := P.sing_spell s e hs
  right := P.sing_spell t e ht
  call := by
    classical
    intro b hb
    choose r hr using fun k : I × I => P.duet _ _ (hne k.1 k.2) hb
    refine ⟨_, _, _, Program.join r, fun i => ?_⟩
    simp only [Program.far_join, hr]
    exact (overlay_join (P.note ∘ s) (P.note ∘ t) _).symm

end Packet

lemma Ripe.chord (h : Ripe X) :
    ∃ n F G, Chord n X.leaf F G ∧ F ≤ X.F ∧ G ≤ X.F := by
  classical
  have : ∃ (J : Type) (_ : Fintype J) (e : Basis J ℂ (ℂ ⊗[ℚ] V)), ∀ j, e j ∈ X.D := by
    have := X.finite
    have h := X.form.span.ge
    have := Module.Finite.finite_basis (Basis.ofSpan h)
    exact ⟨_, Fintype.ofFinite _, Basis.ofSpan h, fun j ↦ Basis.ofSpan_subset h ⟨j, rfl⟩⟩
  obtain ⟨J, _, e, he⟩ := this
  obtain ⟨_, n, _, hn⟩ := h
  let v (p : Bool × J) := e p.2
  obtain ⟨P⟩ := hn _ v v (fun p => he p.2) (fun p => he p.2) (fun p => e.ne_zero p.2)
  exact ⟨_, _, _,
    P.sing_chord (Prod.mk false) (Prod.mk true) (by simp) e (fun _ => rfl) (fun _ => rfl),
    P.sing_upper _, P.sing_upper _⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
