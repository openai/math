module

public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Inner.Core
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Extend
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Inner.Sensor
import OAI.NumberTheory.RankCircuits.WCompiler

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk.Inner

open Filter OAI.NumberTheory.RankCircuits Spectrum Momentum MeasureTheory
open scoped RealInnerProductSpace Pointwise

variable {S : Scene} {F : Frame S} {p : Nat.Primes}
variable {α : Type} [Finite α] [Nonempty α]


open Real (exp)
open Topology
variable {K : Type} [Field K] {v : K →+* Cp p}
variable {J : Type} {l : Filter J} {c : J → Config S K α}
variable {β : Type} {port : α → β} {w : World S p β}

private lemma norm_probe (w : World S p β) (f : β → Ainf p)
    {U : Set F.M} (h : IsCell U) (n i) :
    w.N ((WLabel.sensorWord p F U h n i).map f) =
      ‖W.ghost i (W.D^[n] (w.proj F U f))‖ := by
  rw [← w.N_map,World.N,WLabel.eval_word]
  simp only [w.proj_map, Function.id_comp]
  rfl

variable (see : SeesWorst v l c port w)
include see

lemma cell_persist {U} (h : Away U) {f : β → Ainf p} {k b}
    (deep : W.Deep k b (w.proj F U f)) {a} (ha : a < b) :
    Gets l (fun j => raw v (c j)) (cell F 0 (f ∘ port) k U a) := by
  obtain ⟨i,hi⟩ := W.exists_bound p b
  have lt : (p.val : ℝ)^i * a < p.val ^ i * b :=
    mul_lt_mul_of_pos_left ha (W.qpow_pos ..)
  let z n := (WLabel.sensorWord p F U h.cell n i).map f
  have eventually : ∀ᶠ j in l, ∀ n ∈ Finset.range k,
      Virtual.worst v (c j) 0 0 ((z n).map port) < exp (-(p.val ^ i * a)) := by
    refine (eventually_all_finset _).mpr fun n hn => (see.conv (z n)).eventually (gt_mem_nhds ?_)
    rw [norm_probe]
    exact ((W.deep_ghost hi).mp deep n (Finset.mem_range.mp hn)).trans_lt
      (Real.exp_lt_exp.mpr (neg_lt_neg lt))
  apply Gets.of_free
  filter_upwards [see.valid,eventually] with j hc hz
  let s : Sat (Store.root (raw v (c j))) := Classical.ofNonempty
  apply earth_cell s h (hc.2.comp f)
  -- Probe in the model composed with the port.
  have g : W.Deep k a (((earth s 0).map port).proj F U f) := by
    refine (W.deep_ghost (lt.le.trans hi)).mpr fun n hn => ?_
    rw [← norm_probe _ _ h.cell, World.N_map]
    exact ((earth_theory s).le 0 _).trans (hz n (Finset.mem_range.mpr hn)).le
  rw [World.proj_map] at g
  exact g

lemma packet_digit [CellAPI] (F : Frame S) (f : β → Ainf p) (k : ℕ)
    {h : F.M → ℝ} (legal : Licit h) (b : ℝ)
    (deep : ∀ᵐ q ∂Λ F.M, 0 < h q → h q ≤ b ∧
      ∃ V ∈ 𝓝 q, ∀ U ⊆ V, IsCell U → 0 ∉ U → W.Deep k b (w.proj F U f)) :
    Gets l (fun j => raw v (c j)) (digit F 0 (f ∘ port) k h) := by
  have stampGet : Gets l (fun j => raw v (c j)) (stamp S p (F.site 0) (f ∘ port)) :=
    Gets.of_free (see.valid.mono fun _ h => raw_free (by
      have : F.site 0 = 0 := by simp
      rw [this]; exact h.2.comp f))
  apply Gets.close
  intro ε hε
  obtain ⟨xs,hx,paid⟩ := digit_exhaust F 0 (f ∘ port) k legal
    (fun d => Gets l (fun j => raw v (c j)) (cell F 0 (f ∘ port) k d.U d.a)) (by
      filter_upwards [deep,ae_ne_zero] with q hq hne a ha hlt
      obtain ⟨hle,V,hV,deepV⟩ := hq (ha.trans hlt)
      obtain ⟨U,hU,hqU,hsub⟩ := exists_away_nhds hne hV
      exact ⟨⟨U,hU.cell,hU.not_zero,a⟩,
        cell_persist see hU (deepV _ hsub hU.cell hU.not_zero) (hlt.trans_le hle), hqU,le_rfl⟩)
    hε
  refine ⟨_, ?_,paid⟩
  clear paid
  induction xs with
  | nil => simpa [simple] using stampGet
  | cons d xs ih =>
    rw [simple_cons]
    obtain ⟨g,h⟩ := List.forall_mem_cons.mp hx
    exact g.add (ih h)

omit see
theorem legacy [CellAPI] : LegacyAPI where
  digit see := packet_digit see

end OAI.NumberTheory.BSD.RADCOM.Dusk.Inner
