module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Bowl
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.LiftHit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Cup.Taste

/-! Hot hits force splitting and echo eligibility on entire sectors. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool

open ArithmeticIntersections FundamentalCurve Tower GlobalLanglandsGroup Pulse
variable [HaveRestoration]
variable {B : Base} [B.Valid] [B.R.GroupingKit]
variable {T : Tower B} [T.Valid]

variable [Absorption T.K] [HasPicard T.K] [Picard T.K] [ScopeAPI T] [Hushing T]
variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {S : Finset Nat.Primes}

local notation "ι" => ZF.subtype T.K g.i
local notation "V" => veil g.E S
local notation "π" => picard T.K g.i

variable {d : District g.split S} {q : LieQuotient T.K} {c : Cup q.G}

theorem Bowl.slosh (H : Bowl d q c) (P : PlaceTower) (hs : g.S₀ ⊆ S) :
    c.Sloshes (T.motion q) (TimeGroup.map q.proj ∘ ι)
      (d.request (fun a => (π a)⁻¹) (fun a => a.1.toAdd)) := by
  let p := TimeGroup.map q.proj
  let r := p.comp (ι)
  constructor
  · intro t
    exact ⟨(Multiplicative.ofAdd (max d.start t), 1), le_max_left .., le_max_right ..⟩
  refine ⟨S, ?_⟩
  rintro b a i hi ⟨hp,e,pick,he⟩
  obtain ⟨z,pz,iff,veil_z⟩ := lift_hit P hs q i hi hp e pick
  have hot : p (ι a / z / ι b) ∈ c.hot := by rw [map_div,map_div,pz]; exact he
  obtain ⟨w,hw,near⟩ := H.near _ hot
  let x := (w * b)⁻¹ * a
  have hx : ι x = z := by
    unfold x
    rw [map_mul,map_inv,map_mul,hw]
    rw [div_mul_cancel, inv_div, div_mul_cancel]
  have ww : w = a / x / b := by
    unfold x
    rw [div_mul_eq_div_div_swap,div_self',one_div,inv_inv,mul_div_cancel_right]
  have split := iff.mp ⟨_,hx⟩
  have vh := veil_z _ hx
  constructor
  · refine ⟨hp,?_⟩
    intro e' pick'
    obtain ⟨z',pz',iff',veil_z'⟩ := lift_hit P hs q i hi hp e' pick'
    obtain ⟨x',hx'⟩ := iff'.mpr split
    let y := a / x' / b
    have hym : π (y/w) ∈ V := by
      have eq : π (y/w) = (π x / pin i) / (π x' / pin i) := by
        rw [ww]
        simp only [y, map_div]
        rw [div_div_div_cancel_right, div_div_div_cancel_left, div_div_div_cancel_right]
      rw [eq]
      exact (V).div_mem vh (veil_z' x' hx')
    rw [← hw] at hot
    have hot' : r (y/w) * r w ∈ c.hot := H.stable _ hym _ hot
    rw [← map_mul,div_mul_cancel] at hot'
    unfold y at hot'
    rw [map_div,map_div, show r x' = _ from (congrArg p hx').trans pz'] at hot'
    exact hot'
  · change d.Claim _ _ b a i (c.due (r a) i)
    refine ⟨hi,split,?_,?_,c.due_pos _ _,?_⟩
    · change pin i * (π a)⁻¹ / (π b)⁻¹ ∈ _
      have eq : pin i * (π a)⁻¹ / (π b)⁻¹ = (π x / pin i)⁻¹ * (π w)⁻¹ := by
        rw [ww,map_div,map_div]
        suffices ∀ (G : Type) [CommGroup G] (n a b x : G),
          n * a⁻¹ / b⁻¹ = (x/n)⁻¹ * (a/x/b)⁻¹ from this _ _ _ _ _
        intro G _ n a b x
        rw [inv_div, inv_div, div_div_eq_mul_div, div_mul_div_comm]
        rw [div_inv_eq_mul, mul_comm x a, ← mul_assoc n b x, mul_div_mul_right_eq_div]
        rw [div_eq_mul_inv, mul_right_comm]
      rw [eq]
      exact near.2 _ ((V).inv_mem vh)
    · have px : x.1.toAdd = period i := congrArg (fun t => t.1.toAdd) ((congrArg p hx).trans pz)
      have n := near.1
      rw [ww] at n
      change |a.1.toAdd - x.1.toAdd - b.1.toAdd| < _ at n
      rw [add_comm,← px,← sub_sub]; exact n.le
    · change Real.exp a.1.toAdd * c.fill * deltaPrime i.1 ≤ _
      have le : c.fill ≤ d.span := c.slack.le.trans_eq H.span
      apply le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left le (Real.exp_pos _).le)
        (deltaPrime_positive _).le)
      have e : Real.exp (period i) = i.1.val := Real.exp_log (by exact_mod_cast i.1.prop.pos)
      rw [Real.exp_sub, e, deltaPrime]
      change _ * (period i / _) ≤ d.span * (Real.exp a.1.toAdd / _) * period i
      exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool
