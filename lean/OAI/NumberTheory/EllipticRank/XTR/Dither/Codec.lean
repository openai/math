module
public import OAI.NumberTheory.EllipticRank.XTR.Dither.Fix

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Dither
open NSA Growth Tally HX HX.Obj Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

variable {t : Tilt G}

variable {Ω : NSA.Obj.{0}}

/-- Transport from random sectors in V to a fixed amplified sector,
as a natural transformation on raw V cuts. -/
structure Codec (t : Tilt G) [HFinite Ω] [Nonempty Ω]
    (S : Ω → V.Sector) (δ : G.R) where
  out : (t.Deck V).Sector
  push : (Ω → V.Sub) → t.Hand Ω → out.obj.Sub
  legal_push : Legal push
  mono {X Y} (lX : Legal X) (lY : Legal Y) (h : ∀ o, X o ≤ Y o) (x) : push X x ≤ push Y x
  natural (X : Ω → V.Sub) (g : Ω → Ω) (x y : t.Hand Ω)
      (h : ∀ i, g (x i) = y i) : push (fun o => X (g o)) x = push X y
  n : G.R
  many : t.M ≤ n
  few : n ≤ 2*t.M
  size :
    |out.obj.dim - n * ravg (fun o => (S o).obj.dim)| ≤ δ
  upper {X Y} (lX : Legal X) (lY : Legal Y) :
    ravg (fun x => (push X x).leak (push Y x)) ≤ n * ravg (fun o => (X o).leak (Y o))
  lower {X Y} (lX : Legal X) (lY : Legal Y)
      (bX : ∀ o, (S o).lo ≤ X o ∧ X o ≤ (S o).hi)
      (bY : ∀ o, (S o).lo ≤ Y o ∧ Y o ≤ (S o).hi) :
    n * ravg (fun o => (X o).leak (Y o)) ≤ ravg (fun x => (push X x).leak (push Y x)) + δ

variable {S P : Ω → V.Sector} (lP : Legal P) (y : t.Key Ω)
variable {X Y : Ω → V.Sub}

/-- The output sector: pad columns get P sector;
bottom on source columns. -/
def pad (lP : Legal P) (y : t.Key Ω) : (t.Deck V).Sector where
  lo := Sub.pi fun i => if src (y i) then ⊥ else lo P (isnd (y i))
  hi := Sub.pi fun i => if src (y i) then ⊥ else hi P (isnd (y i))
  le := Sub.pi_mono (by intro; split_ifs; exact le_rfl; exact Sector.le _)

theorem pad_le (lX : Legal X) (x : t.Hand Ω) :
    (pad lP y).lo ≤ joinDeal y X (lo P) x :=
  Sub.pi_mono (by intro; split_ifs; exact bot_le; exact le_rfl)

theorem pad_sup (lX : Legal X) (x : t.Hand Ω) :
    joinDeal y X (lo P) x ⊔ (pad lP y).hi = joinDeal y X (hi P) x := by
  unfold joinDeal pad; dsimp
  rw [← Sub.pi_sup]
  congr 1; funext i
  split_ifs
  · simp
  · exact sup_eq_right.mpr (Sector.le _)

theorem pad_dim (lX : Legal X) (x : t.Hand Ω) :
    (pad lP y).obj.dim =
      (joinDeal y X (hi P) x).dim - (joinDeal y X (lo P) x).dim := by
  rw [Sector.dim_obj]
  unfold joinDeal pad; dsimp
  simp (disch := licit) only [Sub.dim_pi]
  focus_sum; intro; split_ifs
  · simp
  · rfl

include lP

theorem join_mono (lY : Legal Y) (h : ∀ o, X o ≤ Y o) (x : t.Hand Ω) :
    joinDeal y X (lo P) x ≤ joinDeal y Y (lo P) x :=
  Sub.pi_mono (by intro; split_ifs; exact h _; exact le_rfl)

variable [HFinite Ω] [Testable Ω] [Nonempty Ω] [Testable (t.Hand Ω)]

theorem join_leak (lX : Legal X) (lY : Legal Y) :
    ravg (fun x => (joinDeal y X (lo P) x).leak (joinDeal y Y (lo P) x)) =
      copies y * ravg (fun o => (X o).leak (Y o)) := by
  unfold joinDeal copies
  simp (disch := licit) only [Sub.leak_pi]
  focus_sum +swap [Scale.sum (I := t.Col)]
  intro i
  by_cases h : src (y i)
  · simpa [h] using ravg_coord i (fun o => (X o).leak (Y o)) (by legal)
  · simp [h]

theorem encode (lS : Legal S) (A : t.Mat) (many : t.M ≤ copies y)
    (δ) (h : ravg (damage S P A y) ≤ δ) :
    Nonempty (Codec t S δ) := by
  let f := fold V A
  let s := pad lP y
  have ll : Legal (lo S) := by legal
  have lh : Legal (hi S) := by legal
  refine ⟨⟨s, fun X x => send f s (joinDeal y X (lo P) x), by legal, ?_, ?_,
    copies y, many, copies_bound y, ?_, ?_, ?_⟩⟩
  · intro X Y lX lY g x; exact send_mono _ _ (join_mono lP y lY g x)
  · intro X g x z e; simp [joinDeal,e]
  · apply le_trans _ h
    have e (o) : (S o).obj.dim = (hi S o).leak (lo S o) := by
      rw [Sub.leak,inf_eq_right.mpr (S o).le,Sector.dim_obj]
    simp_rw [e]
    rw [← join_leak lP y lh ll]
    have g (x) : |s.obj.dim - (joinDeal y (hi S) (lo P) x).leak (joinDeal y (lo S) (lo P) x)|
        ≤ damage S P A y x := by
      have l := join_mono lP y (X := lo S) lh (fun o => (S o).le) x
      unfold s damage
      rw [pad_dim lP y ll x, Sub.leak, inf_eq_right.mpr l]
      trop only [(cost_bounds (fold V A) (joinDeal y (lo S) (hi P) x)).2.2,
        (cost_bounds (fold V A) (joinDeal y (hi S) (lo P) x)).2.2]
    rw [abs_le]
    constructor
    · focus_sum; exact fun x => (abs_le.mp (g x)).1
    · focus_sum; exact fun x => (abs_le.mp (g x)).2
  · intro X Y lX lY
    rw [← join_leak lP y lX lY]
    focus_sum
    exact fun x => leak_send ..
  · intro X Y lX lY bx by'
    rw [← join_leak lP y lX lY]
    refine le_trans ?_ (add_le_add le_rfl h)
    focus_sum; intro x
    unfold damage
    rw [← pad_sup lP y ll]
    exact leak_send_lower f s
      (join_mono lP y lh (fun o => (bx o).2) x)
      (join_mono lP y lh (fun o => (by' o).2) x)
      (join_mono lP y lX (fun o => (bx o).1) x)
      (join_mono lP y lY (fun o => (by' o).1) x)
      (pad_le lP y ll x)

theorem codec [Testable (t.Key Ω)] [Testable (t.Hand (Draw Ω))] [Testable t.Mat]
    (lS : Legal S) (ε)
    (s : Stable (deal (hi S) (lo P)) ε)
    (p : Stable (deal (lo S) (hi P)) ε) :
    Nonempty (Codec t S (4*(8*t.B*V.dim + 10*t.M*ε))) := by
  obtain ⟨A,y,m,h⟩ := freeze (t := t) S P lS lP s p
  exact encode lP y lS A m _ h

end OAI.NumberTheory.RankCircuits.XTR.Dither
