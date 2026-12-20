module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Ore
public import OAI.NumberTheory.EllipticRank.FQ.Mill

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

variable {c : z.sig.Wire}
variable (x : Batch a) (y : z.Ore b) (test : z.Ω ⟶ᵢ z.Map (prod a b) c) (S : ℝˢ)

abbrev slip (F : Frame) {a b c : Shape F.g} (y : Bundle F.C b)
    (test : F.roll.Ω → (a.prod b).Hom c) (S : ℝ) : Inv.Coupon F.C F.roll :=
  ⟨_,_,y,fun _ => _,test,S⟩

@[internal] def charge : Oracle.Read :=
  ★[F := z.f](fun w => (slip F y test S).ask F.C.offer (F.reader.table w) x)

/-- Ask reads average of image lengths. -/
theorem charge_reads [sm : z.G.Small z.Ω] (h : x.Ready) (k : z.Fine y) :
    Reads z Oracle.master (charge x y test S)
      (z.meanRoll fun i => (((x.zone h).prod (ingot y)).image (test i)).dim) := by
  have := sm.finite
  rw [ingot_eq k, ← Batch.zone_pair]
  let r := opack fun i => ((x.pair (stockpile y)).scan (test i)).one.reader
  let d : ℝˢ := hcard z.Ω
  have pd : 1 ≤ d := by standardize; exact_mod_cast Nat.card_pos
  have md : z.G.Mod d := sm.mod
  rw [show charge x y test S = d⁻¹ • sumRead r from ?_]
  · rw [Input.meanRoll,div_eq_inv_mul,← Scale.res_inv md (by trop)]
    refine Reads.mul (reads_sum _ (fun i => ?_)) (by trop)
    rw [opack_apply (by legal)]
    exact (Batch.sale_record ..).reads
  · fqstd
    funext w; simp [Inv.Coupon.ask]
    rw [Finset.expect_eq_sum_div_card,div_eq_inv_mul, Finset.card_univ]
    congr 1; congr 1
    · ext; simp
    funext i
    exact ((Block.Same.tap (x.prodView (prim F y)) 1 (liftHom (test i))
      (fun u j => test i (u.1 j,u.2 j)) (fun _ _ => Iff.rfl)).cost (v:=none)
        (F.reader.blanket w).toInvariant).symm

@[internal] def jackpot :=
  z.L • x.stage.rateRead - (2 * z.L) • charge x y test S - (1+z.d) • x.wallet

open Inv.Palette.Trade

theorem cash_on (h : x.Ready) (accept : z.Accept y test S) :
    On z fun w => jackpot x y test S w ≤ S + (1+z.d) * slack a := by
  unfold On
  have pos : 0 < 1+z.d := by trop
  std_named [F := z.f,a := a.val,g := h.good] with accept pos
  let c := slip F y test S
  refine ⟨.trade (.cash c accept x g),trivial,?_⟩
  intro w t
  change Honest _ _ _ at t
  rw [Honest,show vol (.cash c accept x g) = a.vol from x.vol.symm] at t
  simp only [payoff,input,output,SlotList.total_nil,mul_zero,zero_add] at t
  replace t := (div_le_iff₀ pos).mp t
  let p := F.reader.table w
  change _ - S ≤ _ at t
  change F.s.L * x.l.total p.rkey - 2 * F.s.L * c.ask F.C.offer p x -
    (1+F.s.disc) * x.l.total (F.reader.fee w) ≤ S + (1+F.s.disc) * F.s.slack a.vol
  unfold p; linarith

variable {y test S}

/-- Thus coupon bound for all cold zones by Cash ticket. -/
theorem cash [z.G.Small z.Ω] (k : z.Fine y) (accept : z.Accept y test S) (U : (C z).Zone a) :
    (lip z * U.dim - 2 * lip z *
      (z.meanRoll fun i => ((U.prod (ingot y)).image (test i)).dim) -
      (1+disc z)*ht U).val ≤ₐ[z.G.v] S := by
  obtain ⟨x,h,rfl⟩ := rep U
  have e : z.G.res (2*z.L) = 2 * lip z := by
    rw [Scale.res_mul (by trop) (by trop)]; simp [lip]
  have d : z.G.res (1+z.d) = 1 + disc z := by
    rw [Scale.res_add (by trop) (by trop)]; simp [disc]
  rw [← e, ← d]
  refine reads_cap (r:=jackpot x y test S)
    ((((Batch.dim_reads ..).mul (by trop)).sub ((charge_reads _ _ _ _ h k).mul (by trop))).sub
      ((x.ht_reads h).mul (by trop))) (cash_on _ _ _ _ h accept) ?_
  intro w g
  unfold slack at g; trop
