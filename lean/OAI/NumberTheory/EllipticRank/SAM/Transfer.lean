module
public import OAI.NumberTheory.EllipticRank.SAM.Pivot

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open Barrier
open scoped Clock
variable {c : Clock G}

/-- Concave scores tolerating perturbations below every inverse power of S. -/
structure Elastic (c : Clock G) (f : V.Flag → G.R) : Prop where
  mid (X Y) : (f X + f Y) / 2 ≤ f (X.mid Y)
  near {X Y : V.Flag} : X.d Y ^ 2 ≺ₐ[G.res c.S] 1 → f X =ₐ[c.d] f Y

/-- Work penalty contraction. -/
def factor (c : Clock G) := 32 * G.res (Mix.rate ^ c.L)

theorem factor_props (c : Clock G) :
    0 < factor c ∧ factor c ≺ 1 ∧
    1 ≼ₐ[c.d] factor c ∧ c.d ≼ₐ[(factor c)⁻¹] 1 := by
  have p : 0 < Mix.rate := by unfold Mix.rate; norm_num
  have l : 1 ≼ Mix.rate := by unfold Mix.rate; trop
  have r : Mix.rate < 1 := by unfold Mix.rate; norm_num
  have g : 1 ≼ 1-Mix.rate := by unfold Mix.rate; trop
  have g1 := decay_mod c p l r g (n:=c.L) (by trop)
  have g2 := decay_gap c p l r g
  unfold factor
  trop

variable {I J A : NSA.Obj.{0}}
variable [Testable I] [Testable J] [Testable A] [Nonempty I] [Nonempty J] [Nonempty A]

omit [Testable J] [Nonempty J] in
theorem Mix.free {n : ℕˢ} {p : Driver n I J} {j₀ : J}
    {F : I → V.Flag} {Y : ℕˢ → Deck n J → I → V.Flag}
    (m : Mix c j₀ p F Y) (e : n = c.L) (lF : Legal F)
    (f : I → V.Flag → G.R) (lf : Legal f) (h : ∀ i, Elastic c (f i))
    (x : Deck n J)
    (inv : ∀ t, t < n → ∀ i,
      f (p t (Deck.cap j₀ x t) (Deck.get j₀ x t) i) = f i) :
    ravg (fun i => f i (F i)) ≤ₐ[c.d] ravg (fun i => f i (Y n x i)) := by
  have ly : Legal Y := m.lic
  have w := cost m (by rw [e]; trop)
    (fun i X => -f i X) (by legal)
    (fun i X Z => by linarith only [(h i).mid X Z])
    x (fun _ l _ => by funext; rw [inv _ l])
  have r : ravg (fun i => f i (Y 0 x i)) =ₐ[c.d] ravg (fun i => f i (F i)) := by
    focus_sum; intro i; exact (h i).near (m.sharp x i e)
  have a t :
      ravg (fun i => -f i (Y t x i)) = -ravg (fun i => f i (Y t x i)) := by
    focus_sum; intro; rfl
  rw [a,a] at w; trop only [r,w]

local notation "Q" => ((2 : ℕˢ)^c.L)

/-- Suppose every child has at most negligible mean mismatch cost P when
tested diagonally on its walk.
Then varying the flag across the walk rewards only a discounted
mismatch penalty, paid against distance to any fixed baseline. -/
theorem transfer
    [c.Fast] [Testable (Trail Q J)] [Testable (SplitDeck c.L J A)]
    (p : Net I J) (ex : Expands c.d V p) (vol : V.dim ≼ₐ[c.d] 1)
    (F : Seed Q I J A → V.Flag) (lF : Legal F) (v : ∀ z, (F z).Within 0 1)
    (S : V.Flag → G.R) (lS : Legal S) (hS : Elastic c S)
    (E P : I → V.Flag → G.R) (lE : Legal E) (lP : Legal P)
    (hP : ∀ i, Elastic c (fun X => -P i X))
    (diag : ∀ s : HFin Q,
      ravg (fun z => P (vertex p (hval s) z) (F z)) ≤ₐ[c.d] 0)
    (weak : ∀ i (X Y : V.Flag), E i X ≤ 8 * X.d Y ^ 2 + 8 * P i Y)
    (b K : G.R) (kn : 0 ≤ K) (km : K ≼ₐ[c.d] 1)
    (bound : ∀ X : V.Flag, X.Within 0 1 →
      (∀ g, (∀ z, Holds g (F z)) → Holds g X) →
      S X ≤ₐ[c.d] b + K * ravg (fun i => E i X))
    (o : V.Flag) :
    ravg (fun z => S (F z)) ≤ₐ[c.d] b + (factor c * K) * ravg (fun z => o.d (F z)^2) := by
  let s : Ticket Q J A := Classical.ofNonempty
  obtain ⟨Y,m⟩ := Mix.run c (by trop) s (drive p c.L) F lF v vol
  have ly : Legal Y := m.lic
  have scatter := Mix.shrink m
    (fun t _ x => by rw [drive_eq]; exact mild p ex _)
    (by trop) lF vol
  have main (x : SplitDeck c.L J A) :
      ravg (fun z => S (F z)) ≤ₐ[c.d] b + K * (8 * variance (Y c.L x)) := by
    apply (Mix.free m rfl lF (fun _ => S) (by legal) (fun _ => hS) x
      (fun _ _ _ => rfl)).trans
    let a : Seed Q I J A ⟶ᵢ I := vertex p (hval (hit x))
    have ha : Balanced a := balanced ..
    have pay : ravg (fun z => P (a z) (Y c.L x z)) ≤ₐ[c.d] 0 := by
      have u := Mix.free m rfl lF (fun z X => -P (a z) X) (by legal)
        (fun _ => hP _) x (fun t l z => by unfold a; rw [keep _ _ _ l])
      have neg (B : Seed Q I J A → V.Flag) (lB : Legal B) :
          ravg (fun z => -P (a z) (B z)) = -ravg (fun z => P (a z) (B z)) := by
        focus_sum; intro; rfl
      rw [neg _ lF,neg _ (by legal)] at u
      have h : ravg (fun z => P (a z) (F z)) ≤ₐ[c.d] 0 := diag _
      trop only [u,h]
    unfold variance
    focus_sum; intro z
    apply (bound _ (m.within _ x z) (fun _ h => m.holds h _ _ _)).trans
    have e : ravg (fun i => E i (Y c.L x z)) ≤ₐ[c.d]
        8 * ravg (fun t => (Y c.L x z).d (Y c.L x t)^2) := by
      rw [←ha.reindex _]
      have h :
          ravg (fun t => E (a t) (Y c.L x z)) ≤
          8 * ravg (fun t => (Y c.L x z).d (Y c.L x t)^2) +
          8 * ravg (fun t => P (a t) (Y c.L x t)) := by
        focus_sum; intro; exact weak ..
      trop only [h,pay]
    trop only [e.mul_left_nonneg kn km]
  have v0 : variance F ≤ 4 * ravg (fun z => o.d (F z)^2) := by
    have u z : ravg (fun t => (F z).d (F t) ^ 2) ≤
        2 * o.d (F z) ^ 2 + 2 * ravg (fun t => o.d (F t)^2) := by
      focus_sum; intro; rw [o.d_comm (F z)]; exact d_sq_tri ..
    have v : variance F ≤ ravg (fun z =>
        2 * o.d (F z) ^ 2 + 2 * ravg (fun t => o.d (F t)^2)) := by
      unfold variance; focus_sum; intro; exact u _
    rw [ravg_add (by legal) (by legal),ravg_const,ravg_mul _ (by legal)] at v
    linarith only [v]

  have a :
      ravg (fun z => S (F z)) ≤ₐ[c.d]
      b + K * (8 * ravg (fun x => variance (Y c.L x))) := by
    rw [←ravg_const (I:=SplitDeck c.L J A) (ravg (fun z => S (F z)))]
    focus_sum; intro; exact main _
  have pos := (factor_props c).1
  unfold factor at *
  have v1 := mul_le_mul_of_nonneg_left v0
    (show 0 ≤ G.res (Mix.rate^c.L) by trop only [pos])
  have l := (scatter.trans (AlmostLE.of_le v1)).mul_left_nonneg kn km
  rw [mul_left_comm K] at a
  rw [show (32 * G.res (Mix.rate^c.L) * K) * ravg (fun z => o.d (F z)^2) =
    8 * (K * (G.res (Mix.rate^c.L) * (4 * ravg (fun z => o.d (F z)^2)))) by ring]
  trop only [a,l]

end OAI.NumberTheory.EllipticRank.SAM
