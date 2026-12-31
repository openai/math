module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.WatchOps
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Screen
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Rel

/-!
# Feeding a watch
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications Period

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {Λ : Period ι} {α : Type*}

namespace Watch

lemma combine {A : α → Lab finiteKit} (z : ∀ a, Watch Λ (A a))
    (R : α → ℝ) (h : ∀ a, (z a).Bound (R a)) (I : Finset α) :
    ∃ (C : Lab finiteKit) (x : Watch Λ C), x.Bound (∑ a ∈ I, R a) ∧ ∀ a ∈ I, (z a).Grows x := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨.ofFinite Unit, ⟨fun _ => 0⟩, fun _ => ?_, by simp⟩
    simp [phys]
  | @insert a I ha ih =>
    obtain ⟨_,x,b,g⟩ := ih
    rw [Finset.sum_insert ha]
    refine ⟨_, (z a).join x, (h a).join b, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact grows_join ..
    · exact (g i hi).trans (grows_join' ..)

def single (y : Λ.rat) : Watch Λ (.ofFinite Bool) :=
  ⟨fun b => if (b : Bool) then y else 0⟩

lemma bits [Fintype α] (g : α → Λ.rat) (gen : AddSubgroup.closure (Set.range g) = ⊤) :
    ∃ (C : Lab finiteKit) (z : Watch Λ C), z.Bits ∧ z.Bound (∑ j, ‖Λ.phys (g j)‖) := by
  have b (y : Λ.rat) : (single y).Bound ‖Λ.phys y‖ := by
    rintro (_|_) <;> simp [single, phys]
  obtain ⟨C,z,hz,h⟩ := combine (fun j => single (g j)) _ (fun j => b (g j)) Finset.univ
  refine ⟨C,z,top_unique ((le_of_eq gen.symm).trans (AddSubgroup.closure_mono ?_)),hz⟩
  rintro _ ⟨j,rfl⟩
  exact (h j (Finset.mem_univ _)).bit ⟨Bool.not,Bool.not_not,by rintro (_|_) <;> simp [single]⟩

variable {p : ℕ} [Fact p.Prime]

/-- Local digit as homomorphism from the lattice. -/
def localDigit (Λ : Period ι) (b : GL ι ℚ_[p]) : Λ.rat →+ Rel (Λ.fin p) b :=
  (digit _ _).toAddMonoidHom.comp
    (((place ℚ_[p]).toAddMonoidHom.comp Λ.rat.subtype).codRestrict
      _ (fun x => x.property p))

lemma localDigit_zero (b : GL ι ℚ_[p]) (x : Λ.rat) :
    localDigit Λ b x = 0 ↔ x.val ∈ (Λ.atP b).rat := by
  rw [localDigit, AddMonoidHom.comp_apply]
  refine digit_eq_zero.trans ?_
  change place _ x.val ∈ lat b ↔ _
  constructor
  · intro h q _
    obtain rfl|ne := eq_or_ne q p
    · rwa [fin_atP]
    · rw [fin_atP_of_ne _ _ ne]
      exact x.property q
  · exact fun h => by simpa using h p

lemma reps {b : GL ι ℚ_[p]} (onto : Function.Surjective (localDigit Λ b))
    (le : lat b ≤ lat (Λ.fin p)) {R : ℝ} (net : (Λ.atP b).Net R) :
    ∃ z : Watch Λ (.ofFinite (Rel (Λ.fin p) b)),
      (∀ d, z.view b d = d) ∧ z.Bound R := by
  have rat : (Λ.atP b).rat ≤ Λ.rat := by
    intro x hx q _
    have h := hx q
    obtain rfl|ne := eq_or_ne q p
    · exact le (by simpa using h)
    · rwa [fin_atP_of_ne _ _ ne] at h
  have ex (d : Rel (Λ.fin p) b) : ∃ y : Λ.rat, localDigit Λ b y = d ∧ ‖Λ.phys y‖ ≤ R := by
    obtain ⟨x,rfl⟩ := onto d
    obtain ⟨y,hy,h⟩ := net (Λ.phys x)
    exact ⟨x - ⟨y,rat hy⟩, by rw [map_sub, (localDigit_zero (Λ := Λ) b ⟨y,rat hy⟩).mpr hy, sub_zero],
      by simpa [dist_eq_norm] using h⟩
  choose f hf h using ex
  exact ⟨⟨f⟩,hf,h⟩

lemma even_reps {b : GL ι ℚ_[p]} {z : Watch Λ (.ofFinite (Rel (Λ.fin p) b))}
    (h : ∀ d, z.view b d = d) : z.Even b := fun d =>
  ⟨Equiv.addRight d, fun x => by rw [h, h]; rfl⟩

end Watch

namespace Scene
variable {κ E : Type} [Fintype κ] [Field E] [NumberField E] [IsGalois ℚ E]
  {s : Scene ι E κ} {M : ℝ}

lemma Fit.wide (h : s.Fit M)
    (onto : ∀ {p : ℕ} [Fact p.Prime] (b : GL ι ℚ_[p]),
      Function.Surjective (Watch.localDigit s.Λ b)) :
    ∃ (A : Lab finiteKit) (z : Watch s.Λ A), s.WideAt z 1 ∧
      z.Bound (M + (Fintype.card Gal(E/ℚ) : ℝ) ^ 2 * M) := by
  have one (i : Gal(E/ℚ) × Gal(E/ℚ)) :
      ∃ (A : Lab finiteKit) (z : Watch s.Λ A), z.Bound M ∧
      ∃ (p : Nat.Primes) (v : AbovePrime E p), v.val.arFrob ℚ = i.2 ∧
        (s.recolor i.1).MonitorAt z 1 v := by
    obtain ⟨p,v,b,good,frob,large,net⟩ := h.monitors i.1 i.2
    have good' : (s.recolor i.1).Good v := good.change _
    obtain ⟨z,id,bound⟩ := Watch.reps (onto b) ((large.screen zero_le_one).le good') net
    exact ⟨_,z,bound,p,v,frob,good',b,large,Watch.even_reps id⟩
  choose A z bound monitor using one
  obtain ⟨_,x,hx,grows⟩ := Watch.combine z _ bound Finset.univ
  obtain ⟨_,g,hg,b⟩ := h.gens
  obtain ⟨_,y,bits,hy⟩ := Watch.bits g hg
  refine ⟨_,y.join x,fun σ => ⟨bits.mono (y.grows_join x), fun τ => ?_⟩, (hy.mono b).join ?_⟩
  · obtain ⟨p,v,frob,hm⟩ := monitor (σ,τ)
    exact ⟨p,v,frob,hm.mono ((grows _ (Finset.mem_univ _)).trans (y.grows_join' x))⟩
  · simpa [sq] using hx

end Scene
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
