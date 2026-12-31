module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Mesh.Fast
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Harness
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Mesh.Pocket
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.BlipOps

/-!
# Sandwich

Mesh membership is squeezed between the ground predicate
at two comparable tolerances. No slack needed for endpoint
rounds, only for chamber error.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Mesh

open scoped Echo.High

open Studio Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {D : Cadre K} {dye : D.Pigment} {B : Braid D dye} {T : TanShift D.E}
  {m : ℕ} [NeZero m]

local notation "R" => rim B.bass T

variable {J : Type} [Fintype J] (s : Signal K) (r : Echo.Radar K J)

local notation "c" => Echo.Radar.comb r s.p s.e
local notation "σ" => Echo.Radar.sample r s.p s.e
local notation "q" => Echo.factor s.p

variable (B T m)

abbrev held (gain : ℕ) (tol cost : ℝ) :=
  Harness T (B.bass s.a) (B.bass s.b) gain tol (s.beam r dye m cost)

local notation "mesh" => Rim.Mesh R s m q c σ

variable {B T m s r} (g : Ground B T m) (pay : Roomy s)

include g pay

lemma upper (gain : ℕ) (tol : ℝ) {cost : ℝ} (hc : 1 ≤ cost) :
    mesh gain tol cost ⊆ held B T m s r gain tol ((B.C:ℝ)^5 * cost) := by
  rintro ⟨x,y⟩ ⟨a,b,A,F,h⟩
  choose v V using fun j => (A j).1
  choose w W using fun j => (F j).1
  change ∀ j, mint B T (v j) = a j at V
  change ∀ j, mint B T (w j) = b j at W
  obtain rfl := (funext V).symm
  obtain rfl := (funext W).symm
  refine ⟨v,w,fun j => (A j).2,fun j => (F j).2,?_⟩
  unfold Signal.beam
  refine eventually_all.mpr fun i => ?_
  obtain ⟨_,⟨e,rfl⟩,eh,f⟩ := h i
  have h := (fastening g pay i (tab B T m (v i)) (fun j => tab B T m (w j)) (tab B T m e)).mp f
  have low := T.mem_cset.mp ((B.bass s.v).lat_backward T (x := e) hc eh)
  rw [B.bass_C] at low
  have ch : (1:ℝ) ≤ B.C := by exact_mod_cast one_le_two.trans B.two_le
  filter_upwards [h,low] with ω h low
  exact ⟨_,(B.bass_ok s.v).proj m (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ch) hc) low,h⟩

lemma lower (gain : ℕ) (tol : ℝ) {cost slot : ℝ} (hc : 1 ≤ slot)
    (le : (B.C:ℝ)^3 * slot ≤ cost) :
    held B T m s r gain tol slot ⊆ mesh gain tol cost := by
  rintro ⟨x,y⟩ ⟨a,b,A,F,h⟩
  refine ⟨fun i => mint B T (a i),fun i => mint B T (b i),
    fun i => ⟨mint_L ..,A i⟩, fun i => ⟨mint_L ..,F i⟩, fun i => ?_⟩
  let X := (D.M (.pair m)).carrier
  let V := D.tower s.v
  let π : V.Full →ₗ[D.E.R] X := (D.X _ s.v).subtype.comp (V.proj m)
  let S := {p : (X × (J → X)) × V.Full | p.2 ∈ (B.bass s.v).ball slot ∧
    Echo.Blip r D (.pair m) s.x s.y s.p s.e s.g s.w s.v i p.1.1 p.1.2 (π p.2)}
  have stab : D.E.Stable S := by
    rintro t p ⟨e,h⟩
    refine ⟨(B.bass s.v).stable hc t e,?_⟩
    simp only [Prod.smul_snd]
    rw [D.E.equivar_linearMap π t]
    exact Echo.Blip.act h t
  have hp := (tab B T m (a i)).pocket.pair (Pocket.pi fun j => (tab B T m (b j)).pocket)
  obtain ⟨_,⟨e,rp⟩,p⟩ := hp.solve S stab (h.mono fun ω k => by
    obtain ⟨ε,l,u⟩ := k i
    obtain ⟨e,he,rfl⟩ := ((B.bass_ok s.v).image m hc).symm.subset l
    exact ⟨e,he,u⟩)
  refine ⟨mint B T e,mint_L ..,?_,?_⟩
  · refine (B.bass s.v).disk_mono T (by rw [B.bass_C]; exact le)
      ((B.bass s.v).lat_forward T hc (T.mem_cset.mpr ?_))
    filter_upwards [rp,p] with ω r k
    rw [r]
    exact k.1
  · refine (fastening g pay i (tab B T m (a i)) (fun j => tab B T m (b j)) (tab B T m e)).mpr ?_
    filter_upwards [rp,p] with ω r k
    rw [← r] at k
    exact k.2

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Mesh
