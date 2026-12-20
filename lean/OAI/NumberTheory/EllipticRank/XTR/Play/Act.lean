module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Numbers

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
open Gain Tally

omit [Deep G] in
theorem slide (g : HPerm Ω) (X Y : (room Ω pos).Ray) :
    (X.pull g).pair Y = X.pair (Y.pull g⁻¹) := by
  rw [← Ray.pull_pair g X,← Ray.pull_mul,inv_mul_cancel,Ray.pull_self]

omit [Deep G] in
theorem pull_mild {p : G.R} {X : (room Ω pos).Ray} (h : X.Mild p) (g : HPerm Ω) :
    (X.pull g).Mild p := by rwa [Ray.Mild,Ray.pull_energy]

variable {g : HPerm Ω}

theorem bank_perm (p : HPerm Bank) (f : Bank → G.R) (l : Legal f := by legal) :
    Scale.sum (fun i => f (p i)) = Scale.sum f := by
  have := ravg_reindex p (by legal) (HEquiv.equiv p).bijective l
  rw [Deck.bank_avg _ (by legal),Deck.bank_avg _ l] at this
  exact mul_left_cancel₀ (by rtrop) this

/-- Matching under a sample permutation: sums match if atoms match up
to permutation. As in `Fold`, test against both sums (cross lower bound,
self additive), using pullback identity for pairings. -/
theorem spin_score {F : Bay (room Ω pos) (peak G)}
    {X Y} {a b : Bank → (room Ω pos).Ray}
    (x : F.Score a X) (y : F.Score b Y) (p : HPerm Bank)
    (h : ∀ i, (a (p i)).pull g ≈ᵣ[peak G] b i) :
    X.pull g ≈ᵣ[peak G] Y := by
  have la : Legal a := x.legal
  have lb : Legal b := y.legal
  have c := x.card
  have eq (Z : (room Ω pos).Ray) (z : Z.Mild (peak G)) :
      Scale.sum (fun i => (a i).pair (Z.pull g⁻¹)) =ₐ[peak G] Scale.sum (fun i => (b i).pair Z) := by
    rw [← bank_perm p (fun i => (a i).pair (Z.pull g⁻¹))]
    focus_sum; intro i; rw [← slide]; exact (h i).pair_l z
  have m := pull_mild x.cal.mild g
  have ex := eq _ m
  simp only [←Ray.pull_mul,mul_inv_cancel,Ray.pull_self] at ex
  have formula := (X.pull g).d2_formula Y
  rw [Ray.pull_energy] at formula; unfold Ray.energy at formula
  trop only [formula,ex,eq Y y.cal.mild,x.eq x.cal,y.eq y.cal,x.le (pull_mild y.cal.mild g⁻¹),
    y.le m,slide g X Y,Y.pair_comm (X.pull g)]

namespace Deck
variable {d : Deck (room Ω pos)} {u v : Pairing}

/-- Singleton wave match. -/
def Spot (d : Deck (room Ω pos)) (g : HPerm Ω) (u v : Pairing) :=
  ∀ s, (d.x u s).pull g ≈ᵣ[peak G] d.x v s

theorem Spot.a (e : d.Spot g u v) (c s) :
    (d.a u c s).pull g ≈ᵣ[peak G] d.a v c s := by
  unfold Deck.a; rw [Ray.bend_pull]; exact (e _).bendZ (dial_tame _ _) ((d.x_wave ..).fst.pull _) (d.x_wave ..).fst

theorem Spot.X (e : d.Spot g u v) (s) :
    (d.X u s).pull g ≈ᵣ[peak G] d.X v s := by
  unfold Deck.X; rw [Gain.pull]; exact cool.near (e s)

theorem Spot.Wind (e : d.Spot g u v) (s) :
    (d.Wind u s).pull g ≈ᵣ[peak G] d.Wind v s := by
  unfold Deck.Wind; rw [Gain.pull]; exact dry.near (e.a variance s)

/-- Covariance of programs under permutation symmetry. -/
theorem Plays.spin (a : d.Plays) (b b' : Bit) (q q' : Page) (s) (p : HPerm Bank)
    (x : ∀ i, d.Spot g (ipair b (p i)) (ipair b' i)) (matchup : ∀ i, q (p i) = q' i) :
    (d.path b q s N).pull g ≈ᵣ[peak G] d.path b' q' s N := by
  refine spin_score (a.score ..) (a.score ..) p ?_
  intro i; unfold atom; rw [matchup]; exact (x i).a _ _

/-- If past matched, prefix unchanged. -/
theorem Plays.hold (a : d.Plays) (b q s) {j} (lt : j ≤ N)
    (x : ∀ i, hval i < j → d.Spot g (ipair b i) (ipair b i)) :
    (d.path b q s j).pull g ≈ᵣ[peak G] d.path b q s j := by
  refine spin_score (a.score_at _ _ _ lt) (a.score_at _ _ _ lt) 1 ?_
  intro i; rw [HPerm.one_apply]; unfold Fold.mask; split
  · exact (x i (by assumption)).a _ _
  · rw [Ray.zero_pull]

/-- Exchangeability of both sides jointly. -/
def Even (d : Deck (room Ω pos)) :=
  ∀ p : HPerm Pairing, ∃ g, ∀ u, d.Spot g (p u) u

/-- Live side only. -/
def Free (d : Deck (room Ω pos)) :=
  ∀ p : HPerm Bank, ∃ g, ∀ i, d.Spot g (ipair live (p i)) (ipair live i)

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
