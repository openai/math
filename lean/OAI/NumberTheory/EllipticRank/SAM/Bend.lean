module
public import OAI.NumberTheory.EllipticRank.SAM.Paint
public import OAI.NumberTheory.EllipticRank.SAM.Lead
public import OAI.NumberTheory.RankCircuits.NSA.Step

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
open Flag

variable {A : NSA.Obj.{0}} {s : Screen A V}

/-- In the common apartment, write P move, M return, Z next test P+W.
A pairing against step W after return is bounded below by
the forward pairing difference before return, up to a squared-norm fee. -/
theorem slope_bound {P M Z W : V.Flag} {p z w : A → ℝˢ}
    (pp : s.Paint p P) (pm : s.Paint (fun a => -p a) M)
    (pz : s.Paint z Z) (pw : s.Paint w W)
    (e : ∀ a, z a = p a + w a) (F : V.Flag) :
    F.pair Z - F.pair P - F.norm^2/2 ≤ (ringBack P M F).pair W := by
  let Y := ringBack P M F
  have i : F.pair Z ≤ Y.pair Z := pp.improves pm (by simp) pz _
  have b : - F.pair P - (F.norm^2 - Y.norm^2)/2 ≤ Y.pair M :=
    (pp.axis pm (by simp)).rebate F
  rw [←(pz.add pm).eq pw (fun a => by rw [e]; ring)]
  apply le_trans _ (pair_add Y _ _)
  linarith only [i,b,sq_nonneg Y.norm]

/-- Choose a random interior measurement along a long segment in the
step direction. On average its axial return has controlled width
in that direction. -/
theorem bend (F : V.Flag) {n : ℕˢ} [G.Small (HFin n)] [Nonempty (HFin n)]
    (z : ℕˢ → A → ℝˢ)
    (P M : ℕˢ → V.Flag)
    (lP : Legal P) (lM : Legal M)
    (pp : ∀ i, i ≤ n+1 → s.Paint (z i) (P i))
    (pm : ∀ i, i ≤ n+1 → s.Paint (fun a => -z i a) (M i))
    {w : A → ℝˢ} {U D : V.Flag}
    (pu : s.Paint w U) (pd : s.Paint (fun a => -w a) D)
    (step : ∀ i, i ≤ n → ∀ a, z (i+1) a = z i a + w a) :
    ravg (fun i : HFin n => width U D
      (ringBack (P (hval i+1)) (M (hval i+1)) F)) ≤
    F.norm^2 + width U D F / G.res n := by
  let q i := F.pair (P i) - F.pair (P (i+1))
  have d : q n - q 0 ≤ width U D F := by
    have t := pair_add F (P n) U
    have b := pair_add F (P (0+1)) D
    rw [((pp _ (by standardize; omega)).add pu).eq (pp (n+1) le_rfl)
      (fun a => (step _ le_rfl a).symm)] at t
    rw [((pp _ (by standardize; omega)).add pd).eq (pp 0 (by standardize; omega))
      (fun a => by rw [step _ (by standardize; omega)]; ring)] at b
    unfold q width
    linarith only [t,b]

  have lq : Legal q := by unfold q; legal
  have pos := G.small_card_pos (HFin n)
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [←sum_eq_mul_ravg _,mul_add]
  have e : G.res n = G.res (hcard (HFin n)) := by simp
  rw [e, mul_div_cancel₀ _ pos.ne']
  apply le_trans _ (add_le_add le_rfl d)
  rw [←lq.sum_step n,←Scale.sum_const]
  focus_sum; intro i
  have hi : hval i + 1 ≤ n+1 := by standardize; omega
  have b := slope_bound (pp _ hi) (pm _ hi) (pp _ (by standardize; omega)) pu
    (step _ (by standardize; omega)) F
  have c := slope_bound (pp _ hi) (pm _ hi) (pp (hval i) (by standardize; omega)) pd
    (fun a => by rw [step _ (by standardize; omega)]; ring) F
  unfold q width
  linarith only [b,c]

theorem width_scale {u : ℝˢ} (p : 0 ≤ u) (m : G.Mod u) (P M X : V.Flag) :
    width (P.scale u m) (M.scale u m) X = G.res u * width P M X := by
  unfold width
  rw [pair_comm X,pair_comm X,scale_pair,scale_pair,pair_comm P,pair_comm M,
    max_eq_left (by rtrop)]
  ring

end OAI.NumberTheory.EllipticRank.SAM
