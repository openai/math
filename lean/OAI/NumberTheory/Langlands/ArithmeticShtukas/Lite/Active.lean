module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Pad
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Leg
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Knob
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Bid.Reading
import OAI.NumberTheory.Langlands.MassBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Funds
import OAI.NumberTheory.Langlands.BenchFare

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite
noncomputable section

open _root_.CategoryTheory

open SSP

open LatticeModifications Lab

/-- Uniformly convert funding at base into a strictly positive cap
(and funding) at the chosen interior price. -/
theorem reserve [Price.InitialAPI] {ι : Type} {L : Lab ι} {z : ι → ℂ}
    (d : ℕ) (hz : z ∈ L.tube) (M : ℝ) :
    ∃ K > 0, ∀ A : Venue L, A.P.Bench d → ∀ w : A.C.triCat → ℂ,
      IsCharge w → A.Funds L.base M w →
      (A.P.price z).Capped w K ∧ A.Funds z K w := by
  obtain ⟨s, ps, hs⟩ := (mem_tube.mp hz).exists_fitsC (L.base - z)
  have p : 0 < |M| + 1 := by positivity
  set K := (|M| + 1) * Real.exp (6 * d * (1 + s))
  have pos : 0 < K := mul_pos p (Real.exp_pos _)
  refine ⟨K, pos, fun A b w c m => ?_⟩
  have cap : (A.P.price z).Capped w K := by
    refine ⟨c, pos.le, fun X => (m X).trans ?_⟩
    rw [b.fare_eq L.base_mem, Price.fare_m]
    dsimp [K]
    rw [mul_assoc]
    exact mul_le_mul (by linarith [le_abs_self M])
      (b.mass_cost hz L.base_mem ps.le hs X)
      ((A.P.price _).mass_nonneg _) p.le
  refine ⟨cap, fun X => ?_⟩
  rw [b.fare_eq hz, Price.fare_m]
  exact cap.bound X

variable {Λ : Type} [Finite Λ]

theorem loud_gap {E : Type} (P : Panel Λ E) {K a ε : ℝ} (c : P.Capped K)
    {x y : Λ → E} (g : Pair.Gap P.price (P.column x) ε)
    (h : Pair.Gap P.price (P.column y) ε)
    (w : a ≤ ‖P.read x - P.read y‖) (s : 4*K*ε ≤ a) :
    ∃ z, (P.score z).Loud (a/4) := by
  have : ∃ z, a/2 ≤ ‖P.read z‖ ∧ Pair.Gap P.price (P.column z) ε := by
    by_cases l : a/2 ≤ ‖P.read x‖
    · exact ⟨x, l, g⟩
    · exact ⟨y, by linarith [norm_sub_le (P.read x) (P.read y)], h⟩
  obtain ⟨z, l, _, m⟩ := this
  refine ⟨z, Bid.loud_of c z ?_⟩
  have b : P.price.mass (P.price.piece (1/2) (3/4) (P.cone z)) ≤ ε :=
    (P.price.monotone_mass_lower _ (show (3 : ℝ)/4 ≤ 7/8 by norm_num)).trans m
  linarith [mul_le_mul_of_nonneg_left b c.nn]

open scoped Ac

set_option autoImplicit true in
set_option backward.isDefEq.respectTransparency.types false in
omit [Finite Λ] in
theorem action_unique (P : Panel Λ E) [Ring E] (source : E →+* Mor P.W P.W)
    (plays : ∀ x, source x = P.play x)
    (tick : ∀ x i, ∃! y, source x ≫ₐ P.u i = P.u i ≫ₐ y) :
    Nonempty P.Action := by
  choose t ht ut using tick
  let target (i) : E →+* Mor (P.J i) (P.J i) := {
    toFun := (t · i)
    map_zero' := (ut 0 i _ (by simp)).symm
    map_one' := (ut 1 i _ (by simp [Mor.one_def])).symm
    map_add' := fun x y => (ut _ i _ (by
      dsimp
      rw [map_add, Mor.add_seq, Mor.seq_add, ht, ht])).symm
    map_mul' := fun x y => (ut _ i _ (by
      dsimp
      rw [map_mul, Mor.mul_def, Mor.mul_def, Mor.seq_assoc, ht,
        ← Mor.seq_assoc, ht, Mor.seq_assoc])).symm }
  exact ⟨⟨source, target, ht, plays⟩⟩

open LatticeModifications Supply Emission

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {c : Seal.Mode}
variable {I : Type} {S : Theme I} {U : UFrame I} {x : Years K S}
variable {g : Face} {m : S.Records}

variable (X : Dish Λ x U c g m) (P : Price (Room x U c g m).C.triCat)
    (w : (Room x U c g m).C.triCat → ℂ)

/-- Plays with note input. -/
def notePanel : Panel Λ (Arch.Note x) :=
  X.panel P w (Arch.chant x U c g m)

/-- Panel with year shelf input. -/
def server {E : Type} (k : Arch.Knob x E) : Panel Λ (I → E) :=
  (notePanel X P w).rekey k.note

/-- UV output clause, warm spoke action. -/
def Adjusts : Prop :=
  ∀ (a : Arch.Note x) (i : Λ), ∃! z, Arch.chant x U c g m a ≫ X.u i = X.u i ≫ z

variable {E : Type} {k : Arch.Knob x E}

lemma server_score (f : Λ → I → E) :
    (server X P w k).score f = measure P w (today X (k.note ∘ f)) := rfl

/-- Aero award, asked via Note-panel syntax. -/
def Clef (a ε : ℝ) : Prop :=
  let t := notePanel X P w
  ∃ u v, Pair.Gap P (t.column u) ε ∧ Pair.Gap P (t.column v) ε ∧
    a ≤ ‖t.read u - t.read v‖

variable {X P w} [Ring E] [Arch.ServiceAPI]

theorem active {p s} (h : x.Grown U p s g m) (hk : k.Full)
    (l : Adjusts X) {K a δ : ℝ} (cap : P.Capped w K)
    (ha : 0 < a) (hδ : 4*K*δ ≤ 1)
    (clef : Clef X P w a (δ*a)) :
    (server X P w k).Active K (a/4) := by
  refine ⟨cap, ?_, ?_⟩
  · exact action_unique _ (k.ring (Arch.ServiceAPI.works c h) hk)
      (fun _ => rfl) (fun f => l (k.note f))
  · obtain ⟨u, v, gu, gv, g⟩ := clef
    obtain ⟨b, hb⟩ := loud_gap (notePanel X P w) cap gu gv g
      (by rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right hδ ha.le).trans_eq (one_mul _))
    choose f e using (fun i => hk.surj (b i))
    have : k.note ∘ f = b := funext e
    rw [← this] at hb
    exact ⟨f, hb⟩
