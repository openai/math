module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Couple
public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Cells
public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Exhaust

/-!
# Profile realization of finite coupling hypotheses
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09


namespace Coupling
open OAI.NumberTheory.HeckeWeil.AR CellTools Filter
open scoped Topology Classical

/-- A block with profile slots, embedded cylindrically in a product. -/
structure Side (L : Type*) [ValLat L] (G : QGroup) where
  host : L
  cyl : L → L
  join : ∀ ⦃X Y⦄, X ≤ host → Y ≤ host → cyl (X ⊔ Y) = cyl X ⊔ cyl Y
  good : L → Prop
  on : ∀ ⦃X⦄, good X → X ≤ host
  nonneg : ∀ X : L, 0 ≤ len X
  K : Profile G → L
  zero : K 0 = host
  inter : ∀ P Q, K (P ⊔ Q) = K P ⊓ K Q
  cost : ∃ c : ℝ, ∀ ⦃P Q : Profile G⦄, P ≤ Q → gap (K P) (K Q) ≤ c * dist P Q
  good_inf : ∀ ⦃X⦄, good X → ∀ P, good (X ⊓ K P)
  generic : ∀ ⦃X⦄, good X → ∀ P : Profile G,
    Tendsto (fun z => gap X (K (P.rt z))) (early G)
      (𝓝 (⨆ z, gap X (K (P.rt z))))

namespace Side

variable {L : Type*} [ValLat L] {G : QGroup}

variable (A B : Side L G)

lemma anti : Antitone A.K := by
  intro P Q h
  have t := A.inter P Q
  rw [sup_eq_right.mpr h] at t
  exact (le_of_eq t).trans inf_le_left

lemma k_on (P : Profile G) : A.K P ≤ A.host :=
  (A.anti (show 0 ≤ P from P.nonneg)).trans_eq A.zero

def flank (P : Profile G) : Flank L where
  host := A.host
  cyl := A.cyl
  join := A.join
  good := A.good
  on := A.on
  nonneg := A.nonneg
  Index := Z G
  early := CellTools.early G
  neBot := inferInstance
  slot z := A.K (P.rt z)
  slot_on _ := A.k_on _
  good_slot _ h _ := A.good_inf h _
  loss X := ⨆ z, gap X (A.K (P.rt z))
  tends _ h := A.generic h P
  sup_loss := by
    intro X _ z
    refine le_ciSup (f := fun z => gap X (A.K (P.rt z))) ⟨len X, ?_⟩ z
    rintro _ ⟨u,rfl⟩
    change gap X _ ≤ len X
    rw [gap_eq]
    exact sub_le_self _ (A.nonneg _)

/-- Construct a recursive budget using a mass exhaustion rule.
`F` is the slot already imposed. -/
lemma budget (P : Profile G) (U : L) (w : ℝ)
    (hex : ∀ Q : Profile G, w ≤ Q.mass → len (U ⊓ A.K Q) ≤ 0)
    (n : ℕ) (X : ℕ → L) (F : Profile G) (hx : ∀ i, X i ≤ U ⊓ A.K F)
    (hn : w ≤ F.mass + n * P.mass) :
    (A.flank P).Budget n X := by
  induction n generalizing X F with
  | zero =>
    rw [Flank.Budget]
    intro i
    simp only [Nat.cast_zero, zero_mul, add_zero] at hn
    exact le_antisymm ((len_mono (hx i)).trans (hex F hn)) (A.nonneg _)
  | succ n ih =>
    rw [Flank.Budget]
    change ∀ᶠ z in early G, (A.flank P).Budget n (fun i => X i ⊓ A.K (P.rt z))
    filter_upwards [eventually_mass_sup F P] with z hz
    refine ih _ (F ⊔ P.rt z) (fun i => ?_) ?_
    · rw [A.inter, ← inf_assoc]
      exact inf_le_inf (hx i) le_rfl
    · rw [hz]
      rw [Nat.cast_succ] at hn
      linarith only [hn]

private lemma choose_small {P : Profile G} (hl : P.Lsc) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Profile G, Q.CompactlyBelow P ∧
      ∀ z, gap (A.K (Q.rt z)) (A.K (P.rt z)) < ε := by
  obtain ⟨c,hc⟩ := A.cost
  obtain ⟨g,hg⟩ := hl.exhaust
  have t : Tendsto (fun n => c * dist (g n) P) atTop (𝓝 0) := by
    simpa using (hg.tendsto.dist (tendsto_const_nhds (x := P))).const_mul c
  obtain ⟨n,hn⟩ := (t.eventually (gt_mem_nhds hε)).exists
  refine ⟨_,hg.below n,fun z => ?_⟩
  refine (hc (Profile.rt_mono (hg.below n).le z)).trans_lt ?_
  rw [Profile.dist_rt]
  exact hn

/-- Rectangle-with-increment rule, increment on the left. -/
def Rectangle (D : L) (P : Profile G) : Prop :=
  ∀ X X' Y : Profile G, X ≤ X' → P.Rect (X'-X) Y →
    D ⊓ A.cyl (A.K X) ≤ A.cyl (A.K X') ⊔ B.cyl (B.K Y)

lemma refinable (D : L) {P : Profile G} (hl : P.Lsc) (hr : A.Rectangle B D P) :
    Refinable (A.flank P.rev) (B.flank P) D := by
  intro d V hv ε hε
  obtain ⟨Q,hq,small⟩ := B.choose_small hl (half_pos hε)
  obtain ⟨δ,hδ,rect⟩ := hq.thin_rect hl
  obtain ⟨n,g,g0,gn,gm,_,_,thin⟩ :=
    Profile.layerable_lsc.chain Profile.lsc_zero hl.rev P.rev.nonneg hδ
  let k i := (B.flank P).loss (V i)
  have good : ∀ᶠ z in early G, ∀ i : Fin d, k i - ε ≤ gap (V i) (B.K (Q.rt z)) := by
    refine eventually_all.mpr fun i => ?_
    have t : Tendsto (fun z => gap (V i) (B.K (P.rt z))) (early G) (𝓝 (k i)) :=
      B.generic (hv i) P
    filter_upwards [t.eventually (lt_mem_nhds (sub_lt_self (k i) (half_pos hε)))] with z hz
    change k i - ε/2 < gap (V i) (B.K (P.rt z)) at hz
    linarith only [hz, small z, gap_triangle (V i) (B.K (Q.rt z)) (B.K (P.rt z))]
  let f (z : Z G) (j : ℕ) := A.K ((g j).rt z)
  have steps : ∀ᶠ z in early G, ∀ j : Fin n,
      f z (j+1 : ℕ) ≤ f z j ∧
        ∃ T ≤ B.host, D ⊓ A.cyl (f z j) ≤ A.cyl (f z (j+1 : ℕ)) ⊔ B.cyl T ∧
          (∀ i < d, k i - ε ≤ gap (V i) T) := by
    refine eventually_all.mpr fun j => ?_
    obtain ⟨x,-,hx,-⟩ := thin j j.2
    filter_upwards [(tendsto_early_const_mul x).eventually good] with z hz
    have le := Profile.rt_mono (gm (Nat.le_succ (j:ℕ))) z
    refine ⟨A.anti le, _, B.k_on (Q.rt (x*z)), hr _ _ _ le ?_, fun i hi => hz ⟨i,hi⟩⟩
    exact rect (hx.rt z)
  exact steps.mono fun z hz =>
    ⟨n, f z, by change f z 0 = A.host; simp [f,g0,A.zero],
      by unfold f; rw [gn]; rfl, fun j hj => hz ⟨j,hj⟩⟩

lemma coupled (D : L) {P : Profile G} (hl : P.Lsc)
    (hr : A.Rectangle B D P) (hr' : B.Rectangle A D P.rev)
    (hgap : ∀ ⦃X Y S T⦄, X ≤ A.host → Y ≤ B.host → S ≤ A.host → T ≤ B.host →
      gap (A.cyl X ⊓ B.cyl Y) (A.cyl S ⊔ B.cyl T) = gap X S * gap Y T) :
    Coupled (A.flank P.rev) (B.flank P) D where
  rect := hgap
  left := A.refinable B D hl hr
  right := by simpa using B.refinable A D hl.rev hr'

end Side
end Coupling
end OAI.NumberTheory.BSD.RADCOM.C09
