module
public import OAI.NumberTheory.EllipticRank.SAM.Ink
public import OAI.NumberTheory.EllipticRank.SAM.Fill
public import OAI.NumberTheory.RankCircuits.NSA.IPredSum

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
open Mask IPred Flag
open scoped Classical
variable {A I : NSA.Obj.{0}}

namespace Screen

/-- Pairing flag against mask indicator; supermodular set function. -/
def mass (s : Screen A V) (F : V.Flag) (p : IPred A) := F.moment (s.atSet p)
@[legal] theorem legal_mass (s : Screen A V) : Legal s.mass := by unfold mass; legal

variable (s : Screen A V)
variable {F : V.Flag} {p q : IPred A}

theorem mass_mono (h : F.Within 0 1) (l : ∀ a, a ∈ p → a ∈ q) :
    s.mass F p ≤ s.mass F q := moment_mono h (s.mono l)

theorem mass_none (F) (l : ∀ a, a ∉ p) : s.mass F p = 0 := by
  rw [mass,s.none l,moment_bot]

theorem mass_nonneg (h : F.Within 0 1) (p) : 0 ≤ s.mass F p := moment_nonneg h _

theorem mass_all (F) (l : ∀ a, a ∈ p) : s.mass F p = F.tr := by
  rw [mass,s.all l,moment_top]

@[internal]
def count (e : I ⟶ᵢ IPred A) (t : IPred I) : A ⟶ᵢ fixed ℕ :=
  ★(fun a => Nat.card {i // t i ∧ e i a})

variable [G.Small I]

/-- Pair against overlap-count flags, using pairing superadditivity,
to pay for the individual masses. -/
theorem overlap (h : F.Within 0 1) (e : I ⟶ᵢ IPred A) (p : IPred A)
    (b : ℝˢ) (z : 0 ≤ b) (m : G.Mod b)
    (bound : ∀ a, (count e fullP a : ℝˢ) ≤ if a ∈ p then b else 0) :
    Scale.sum (fun i => s.mass F (e i)) ≤ G.res b * s.mass F p := by
  have := G.small_hFinite I
  let X t := s.ink (hcard I) (count e t)
    (fun a => by standardize with this; exact Nat.card_le_card_of_injective _ Subtype.val_injective)
    1 (G.small_mod I) G.mod_one
  have w t : s.Paint (fun a => count e t a) (X t) :=
    (s.paint_ink ..).congr fun _ => one_mul _
  have r : X emptyP = 0 := (w _).eq s.paint_zero (by standardize; simp)
  have k := ipred_ge_sum (fun t => (X t).pair F) (fun i => s.mass F (e i))
    (fun t i l => by
      rw [mass, ←Sub.pair_flag]
      apply (pair_superadd ..).trans
      apply le_of_eq; congr 1
      refine ((w _).add (s.paint_flag _)).eq (w _) ?_
      intro a
      split_ifs with ha
      · standardize with ha l this
        let := Fintype.ofFinite I
        simp only [Nat.card_eq_fintype_card,Fintype.card_subtype]
        have q : Finset.univ.filter (fun j => (j=i ∨ t j) ∧ e j a) =
            insert i (Finset.univ.filter (fun j => t j ∧ e j a)) := by
          ext; simp; grind
        rw [q]; simp [l]

      · standardize with ha
        simp only [add_zero]
        have q : (fun j => (j=i ∨ t j) ∧ e j a) = (fun j => t j ∧ e j a) := by
          funext; grind
        rw [q])
  rw [r,zero_pair,zero_add] at k
  apply k.trans
  rw [mass,←Sub.pair_flag,show G.res b = max (G.res b) 0 by rtrop,
    ←scale_pair _ _ _ m,pair_comm _ F,pair_comm _ F]
  exact pair_mono h ((w _).mono ((s.paint_flag p).scale z m)
    (fun a => by simpa using bound a))

theorem packing (h : F.Within 0 1) (e : I → IPred A) (p : IPred A)
    (keep : ∀ i a, a ∈ e i → a ∈ p)
    (disj : ∀ i j a, a ∈ e i → a ∈ e j → i = j)
    (l : Legal e := by legal) :
    Scale.sum (fun i => s.mass F (e i)) ≤ s.mass F p := by
  obtain ⟨e,rfl⟩ := l.internal
  suffices _ ≤ G.res 1 * s.mass F p by simpa using this
  refine s.overlap h e p _ zero_le_one G.mod_one fun a => ?_
  split_ifs with ha
  · have := G.small_hFinite I
    standardize with disj this
    let := Fintype.ofFinite I
    simp
    exact Fintype.card_le_one_iff_subsingleton.mpr (by
      refine ⟨fun i j => ?_⟩
      exact Subtype.ext (disj i j _ i.property j.property))
  · standardize with keep ha
    simp [show ∀ i, ¬e i a by grind]

/-- Coverage controls mean mass on complement by overlap. -/
theorem blackouts [HFinite I] [Nonempty I] (h : F.Within 0 1) (e : I ⟶ᵢ IPred A) (p : IPred A)
    (b : ℝˢ) (z : 0 ≤ b) (m : b ≤ 1)
    (cover : ∀ a, a ∈ p → b ≤ Rig.freq e a) :
    ravg (fun i => s.mass F (p ∩ₚ ¬ₚ(e i))) ≤ (1-G.res b) * s.mass F p := by
  have mcard := G.small_mod I
  have := G.small_hFinite I
  rw [ravg, rexpect_unif (by legal), div_le_iff₀' (Scale.small_card_pos G I)]
  rw [←mul_assoc, show G.res (hcard I) * (1-G.res b) = G.res ((hcard I : ℝˢ)*(1-b)) by
    rw [Scale.res_mul mcard (by trop), Scale.res_sub G.mod_one (by trop),Scale.res_one]]
  let w : I ⟶ᵢ IPred A := ★(fun i a => p a ∧ ¬e i a)
  have ew : ∀ i, p ∩ₚ ¬ₚ(e i) = w i := by standardize; intros; rfl
  simp only [ew]
  refine s.overlap h w p _ (by xrtrop +cash) (by rtrop) fun a => ?_
  have n := (inferInstance : Nonempty I)
  split_ifs with ha
  · specialize cover a ha
    standardize with cover ha this n
    let := Fintype.ofFinite I
    rw [le_div_iff₀ (by exact_mod_cast Nat.card_pos (α:=I))] at cover
    simp [ha,Fintype.card_subtype_compl] at *
    rw [Nat.cast_sub (Fintype.card_subtype_le _)]
    linarith
  · standardize with ha; simp [ha]

end Screen
end OAI.NumberTheory.EllipticRank.SAM
