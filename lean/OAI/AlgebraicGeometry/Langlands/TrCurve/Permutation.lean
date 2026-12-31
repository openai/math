module

public import OAI.AlgebraicGeometry.Langlands.TrCurve.Clock.Twist
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Monodromy

/-!
Adic permutation systems and twisting by deck transformations.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.TrCurve
open EtaleTheory CategoryTheory NumberTheory.Langlands.AG.Space Filter Topology

variable {S : Site} {X Y : Spc} {p : S.Pt X} {I : Type 1} [Finite I]

section
variable (h : S.PathBase X) (C : Carousel p I) (ℓ : ℕ) [Fact ℓ.Prime]


def packetStep (n : ℕ) :
    (C.packet h (Tower.scalar ℓ |>.obj (n+1))).Hom (C.packet h (Tower.scalar ℓ |>.obj n)) :=
  haveI := Tower.finiteLevels_scalar ℓ n
  haveI := Tower.finiteLevels_scalar ℓ (n+1)
  (C.functions _).map (C.functions _) h
    (.mk' (fun x i => (Tower.scalar ℓ).step n (x i))
      (fun _ _ => funext fun _ => map_add ..))
    (fun _ _ => rfl)

def Permutation : Adic ℓ S X where
  obj n := C.packet h (Tower.scalar ℓ |>.obj n)
  step := packetStep h C ℓ
  killed n := by
    intro q x
    exact funext fun i => (Tower.scalar ℓ).killed n _

lemma permutation_lisse (n) : ((Permutation h C ℓ).obj n).FinLisse :=
  haveI := Tower.finiteLevels_scalar ℓ n
  C.lisse h _

lemma permutation_loop (a : Loop p) (n) (x) (i) :
    (a.map (permutation_lisse h C ℓ n) x : I → (Tower.scalar ℓ).obj n) i =
      x ((C.act a)⁻¹ i) :=
  haveI := Tower.finiteLevels_scalar ℓ n
  congrFun ((C.functions _).loop h a x) _

/-- Endomorphism by a commuting permutation, sending the column at i
to the column at `g i`. -/
def deck (g : Equiv.Perm I) (hg : ∀ γ, Commute (C.act γ) g) :
    (Permutation h C ℓ).Hom (Permutation h C ℓ) where
  app n :=
    haveI := Tower.finiteLevels_scalar ℓ n
    (C.functions _).map (C.functions _) h (.mk' (fun x i => x (g⁻¹ i)) (fun _ _ => rfl))
      (fun γ x => funext fun i => congrArg (fun t : Equiv.Perm I => x (t⁻¹ i)) (hg γ).eq)
  comm _ := by ext; rfl

end

/-- Degree characters for a clock. -/
def Clock.Arithmetic (c : Clock S Y) : Prop :=
  ∀ m : ℕ, [NeZero m] → ∃ π : Loop c.p → ZMod m,
    π c.turn.journey = 1 ∧ (∀ γ δ, π (γ*δ) = π γ + π δ) ∧ IsOpen {γ | π γ = 0}

variable {f : X ⟶ Y} {c : Clock S Y}

/-- Twisting by a deck endomorphism gives another permutation system. -/
theorem twist_permutation (hc : c.Arithmetic) (h : S.PathBase X)
    (hp : S.PathBase (pb f c.p.x)) (z : S.Pt (pb f c.p.x))
    (C : Carousel (z.map (pb.fst f c.p.x)) I) (g : Equiv.Perm I)
    (hg : ∀ γ, Commute (C.act γ) g) (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ D : Carousel (z.map (pb.fst f c.p.x)) I,
      Nonempty (c.Twist f (Permutation h C ℓ) (deck h C ℓ g hg) (Permutation h D ℓ)) := by
  have : NeZero (orderOf g) := ⟨(orderOf_pos g).ne'⟩
  obtain ⟨π,hπ,hadd,hopen⟩ := hc (orderOf g)
  have π1 : π 1 = 0 := by simpa using (hadd 1 1).symm
  let D : Carousel (z.map (pb.fst f c.p.x)) I :=
    { act :=
        { toFun := fun γ => g ^ (π (c.back z γ)).val * C.act γ
          map_one' := by simp [π1]
          map_mul' := fun γ δ => by
            rw [map_mul, hadd, ZMod.val_add, pow_mod_orderOf, pow_add, map_mul,
              mul_assoc, mul_assoc, ((hg γ).pow_right _).left_comm] }
      trivial := by
        have e0 : ∀ᶠ γ in 𝓝 1, π (c.back z γ) = 0 :=
          (c.continuous_back z).continuousAt (hopen.mem_nhds (by simp [π1]))
        filter_upwards [e0,C.trivial] with γ e e'
        simp [e, e'] }
  have d (γ) : D.act γ = g ^ (π (c.back z γ)).val * C.act γ := rfl
  refine ⟨D, Clock.twist (z := z) hp (permutation_lisse h C ℓ) (permutation_lisse h D ℓ)
    _ (Tower.id _) (fun _ => Function.bijective_id) ?_ ?_⟩
  · intro γ hγ n u
    funext i
    exact (permutation_loop h D ℓ γ n u i).trans (by
      erw [d, hγ, π1, ZMod.val_zero, pow_zero, one_mul]
      exact (permutation_loop h C ℓ γ n u i).symm)
  · intro γ hγ n u
    funext i
    exact (permutation_loop h D ℓ γ n u i).trans (by
      erw [d, hγ, hπ, ZMod.val_one_eq_one_mod, pow_mod_orderOf, pow_one]
      exact (permutation_loop h C ℓ γ n u (g⁻¹ i)).symm)

end OAI.AlgebraicGeometry.Langlands.TrCurve
