module
public import OAI.NumberTheory.BSD.RADCOM.C13.Trial.Run
import OAI.NumberTheory.BSD.RADCOM.C13.Trial.Center
import OAI.NumberTheory.BSD.RADCOM.C13.Trial.Fees
import OAI.NumberTheory.BSD.RADCOM.Cat.Meets.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor

/-!
# Shipping

Through the deck, conservation and amplification price tests at
the center; through the end isomorphism and matching, this prices
the desired loom tests.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Trial
open Translation Mix Cones Cube

namespace Run
variable [EvalTheory] {r : Route} {B : Box} {ta tw : ℚ} {e L : ℝ}
    (x : Run r B ta tw e L)
open Sheet

include x

variable {f : ℝ}

/-- Shift a fee bound via conserved degrees. -/
lemma center {F : Pen r.T r.D.C}
    (deg : Amp.Conserved r.mkrs ta tw (fun u => r.D.d (F.obj u)))
    (rank : r.D.r (F.obj r.ctr) = r.D.r (F.obj r.pin))
    {X} (cut : Amp.Conserved r.mkrs ta tw (F.cutDeg X))
    (reg : r.D.Reg (F.obj r.ctr) (X r.ctr))
    (le : F.qdeg X r.pin ≤ f * r.D.r (F.obj r.pin)) :
    CostLE (F.obj r.ctr) (X r.ctr) f := by
  have cons (g) (h : Amp.Conserved r.mkrs ta tw g) : g r.ctr = g r.pin :=
    h (fun _ => x.v) (fun _ => x.z) _
  refine ⟨reg, ?_⟩
  change r.D.d _ - F.cutDeg X r.ctr ≤ _
  rw [cons (fun u => r.D.d (F.obj u)) deg, cons (F.cutDeg X) cut, rank]
  exact le

lemma single [Boxing] [Receiving] {τ}
    (h : CostLE (r.token B r.w r.A) (r.bid B e L r.w r.A τ) f) :
    CostLE (r.aim.obj B B.mass) (cone r.p r.aim B e L τ) f := by
  obtain ⟨X,hx⟩ := Boxing.pack x x.v x.z h.reg
  have pin : CostLE (x.F₀.obj r.pin) (X r.pin) f := by
    rw [Route.pin, x.diag_obj x.v x.z, hx.eq x.v x.z]
    exact cost_pad h r.neutral r.rank
  have ctr := x.center (F := x.F₀) x.panel.ambient.conserved x.rank_ctr
    hx.conserved (hx.reg x.ctr_mem) pin.le
  exact cost_map ctr x.ender_on x.ender_iso (Receiving.move x hx)

/-- F with spectator. -/
abbrev withSp (S) := x.F₀.tensR S

variable {S : r.D.C.Ob} (hn : r.D.Neutral S) (hr : 0 < r.D.r S)

include hn hr in
lemma background : Amp.Background r.mkrs (x.withSp S) ta tw B.nuLo (B.mass * r.D.r S) := by
  refine (x.stable.ready.spectator hn).background
    (mul_pos (B.mass_pos.mpr x.height) hr) ?_
  intro a c ha hc
  change r.D.r (x.F₀.obj (r.mkrs.diag a c) * S) = _
  rw [r.D.r_mul, x.rank_diag ha hc]
  ring

variable {a c : ℚ}
    (size : (ta : ℝ) ≤ 2 * r.A / B.nuLo)
    (choice : Amp.Choice r.d B.nuLo r.w r.A a c)
    (ha : ta < a) (hc : tw < c)

include hn hr size choice ha hc in
lemma compare {N}
    (h : Amp.Joint r.mkrs (x.withSp S) ta tw N)
    (diag : CostLE ((x.withSp S).obj (r.diag a c)) (N (r.diag a c)) f) :
    CostLE ((x.withSp S).obj r.ctr) (N r.ctr) (2*f) := by
  have bg := x.background hn hr
  have cons : Amp.Conserved r.mkrs ta tw ((x.withSp S).cutDeg N) :=
    (x.stable.ready.spectator hn).joint h
  refine x.center bg.conserved ?_ cons ?_ ?_
  · change r.D.r (x.F₀.obj _ * S) = r.D.r (x.F₀.obj _ * S)
    rw [r.D.r_mul, r.D.r_mul, x.rank_ctr]
  · have m : r.ctr ∈ (x.withSp S).dom := x.ctr_mem
    obtain ⟨ι, _, Y, prim, eq⟩ := h
    rw [eq _ m]
    exact pred_meets_finite (bg.bun m).reg_full (fun i _ hu => hu.inf ((prim i).reg m))
  · have pos {a c : ℚ} (ha : ta < a) (hc : tw < c) :
        0 < r.D.r ((x.withSp S).obj (r.diag a c)) := by
      rw [Route.diag, Marks.tail, bg.rank (fun _ => ha) (fun _ => hc)]
      exact mul_pos (mul_pos bg.pos (Finset.prod_pos fun _ _ => Rat.cast_pos.mpr (x.vpos ha)))
        (Finset.prod_pos fun _ _ => Rat.cast_pos.mpr (x.zpos hc))
    exact (div_le_iff₀ (pos x.v x.z)).mp ((choice.compare bg size x.z h cons).trans
      (mul_le_mul_of_nonneg_left ((div_le_iff₀ (pos ha hc)).mpr diag.le) zero_le_two))

variable {ι : Type}
    {τ : ι → ℕ → r.T.E.dyadic} {K : ι → r.D.G.Cut}

include hn hr size choice ha hc

lemma compound [Boxing] [Receiving] [Finite ι]
    (hk : ∀ i, r.D.Reg S (K i))
    (reg : ∀ i, r.D.Reg (r.token B a c) (r.bid B e L a c (τ i)))
    (cost : CostLE (r.token B a c * S) (lot (r.token B a c) S (r.bid B e L a c ∘ τ) K) f) :
    CostLE (r.aim.obj B B.mass * S)
      (lot (r.aim.obj B B.mass) S (cone r.p r.aim B e L ∘ τ) K) (2*f) := by
  choose X hx using fun i => Boxing.pack x ha hc (reg i)
  let N u := lot (x.F₀.obj u) S (fun i => X i u) K
  have joint : Amp.Joint r.mkrs (x.withSp S) ta tw N := by
    refine ⟨ι, inferInstance, _, fun i =>
      x.stable.ready.primary hn (hk i) (hx i).toPrimary, ?_⟩
    intro u _
    have eq : (x.withSp S).gen.full u = (r.D.η.ob (x.F₀.obj u) * r.D.η.ob S).full := by
      rwₒ [← Map.ob_mul]
      rfl
    rw [eq]
    rfl
  refine lot_map (fun i => ((hx i).reg x.ctr_mem).le) (fun i => (hk i).le)
    x.ender_on x.ender_iso (fun i => Receiving.move x (hx i))
    (x.compare hn hr size choice ha hc joint ?_)
  change CostLE (x.F₀.obj _ * S) (lot (x.F₀.obj _) ..) f
  rw [x.diag_obj ha hc]
  exact lot_pad (fun i => (reg i).le) (fun i => (hk i).le)
    r.neutral r.rank (fun i => (hx i).eq ha hc) cost

variable {u : Finset ι}

omit x hn hr size choice ha hc in
lemma join_eq_lot {A} {l : Loom r.D r.T.E.dyadic}
    (eq : r.D.η.ob A = r.D.η.ob (l.obj B B.mass)) :
    join r.p l B e L S u τ K =
      lot A S (cone r.p l B e L ∘ (fun i : u => τ i)) (fun i => K i) := by
  rw [lot, eq]
  refine eq_of_forall_le_iff fun _ => ?_
  rw [join, Loom.pairedTest, le_meets_iff]
  rw [le_fmeet_iff, Subtype.forall]
  rfl

lemma amplify [Boxing] [Receiving]
    (hk : ∀ i ∈ u, r.D.Reg S (K i))
    (reg : ∀ i ∈ u, r.D.Reg (r.token B a c) (r.bid B e L a c (τ i)))
    (cost : CostLE (r.token B a c * S) (join (Λ := r.T.E.dyadic) r.p (r.src a c) B e L S u τ K) f) :
    CostLE (r.aim.obj B B.mass * S) (join r.p r.aim B e L S u τ K) (2*f) := by
  rw [join_eq_lot (x.token_gen ha)] at cost
  rw [join_eq_lot rfl]
  exact x.compound hn hr size choice ha hc (fun i => hk _ i.2) (fun i => reg _ i.2) cost

end Run

public theorem shipping [Deal] [Grade] [RFTransport] [Boxing] [Receiving] :
    Shipping := by
  constructor
  intro _ r
  constructor
  · intro B ta tw e L ht safe v z τ f
    obtain ⟨x⟩ := Run.start (r := r) safe ht v z
    exact x.single
  · intro B ta tw e L ht safe v z size a c choice ha hc S ι u τ K f hn hr
    obtain ⟨x⟩ := Run.start (r := r) safe ht v z
    exact x.amplify hn hr size choice ha hc

end OAI.NumberTheory.BSD.RADCOM.C13.Trial
