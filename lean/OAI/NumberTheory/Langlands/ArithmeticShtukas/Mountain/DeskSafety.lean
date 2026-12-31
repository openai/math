module

public import OAI.NumberTheory.Langlands.Orders
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.TravelKit.Travel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Roll.Bag
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Rocket

/-!
# Smoke secures every licensed lot on sold days
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

set_option autoImplicit false
open LatticeModifications Clearance Iris Sweep Stitch Emission Supply Latitude Cache PIT Stereo
open Filter _root_.Topology

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I : Type} {U : UFrame I} {A : Theme I}
  {c : Crew K A} {m : A.Records}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {t : Twin} {o : Thermo t} {b : Bid} {D : Domain S.clock}
  {V : Set (Offset S.n F)}

omit [Serre.Available] in
private lemma launch {M : Type} {X Y : Dial} {n : ℕ} [DG.RoofLaw]
    (k : Kite M X Y) (p : k.x.Rod n) (t y : ℚ) (w : M) (b : k.v.Packet) (a r : ℝ)
    (L : Lotron n M X Y) (e : L.line = k.cable p b w t y a r)
    (s : L.S w = k.rack.SAt (k.x.wave p t)) (v : X.C.Obj) :
    IsoArrow ((tap n Y.C L.line.t).map (L.line.β v)) (DG.atV ((L.S w).cash w) v) := by
  rw [e,s]
  exact rocket k p t v w

namespace Thermo

omit [Serre.Available] in
private lemma proportional {w : S.clock.Panel → ℝ} {τ : Task (Worth.Mask S)}
    (p : τ.Priced S) (ω : Worth.Mask S) (wpos : 0 < (Offset.Haar S.n F S.b).real ω) :
    ({τ with mask := ω} : Task (Worth.Mask S)).rate S 0 w * (Offset.Haar S.n F S.b).real ω =
    τ.rate S 0 w * (Offset.Haar S.n F S.b).real τ.mask := by
  simp only [Task.rate, Worth.mass, inf_idem, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ wpos.ne', inv_mul_cancel₀ (Worth.self_pos.mp p.2).ne']

variable [TravelKit] {r : Roll S c.years U m} {w : S.clock.Panel → ℝ} {k : Knapsack}

open _root_.CategoryTheory

lemma Afloat.safe
    (afloat : o.Afloat S c U m (r.bids w) (o.card.meter D))
    (smoke : o.Smoke c U m (r.bids w) D b)
    (ord : Ordered D o.card) (pos : 0 < S.clock.totalDim) (fit : k.Sound)
    (power : ∀ τ : Task (Worth.Mask S), τ.Priced S →
      ((o.desk c U m (r.bids w) D b V).parcel o (k.perch c U t m)).Powered τ
        (o.card.meter D)) :
    ((o.desk c U m (r.bids w) D b V).spot o (k.perch c U t m)).Safe := by
  refine ⟨⟨ord.meter pos, ord.bulletin pos⟩, ?_⟩
  let d := o.desk c U m (r.bids w) D b V
  let u := k.perch c U t m
  rintro τ ξ h _ _ ⟨l, px, py, q, sat, tuned, rfl, rfl⟩
  have p : τ.Priced S := h.1.1
  have high : o.High τ (d.y τ) := add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (b.bar_lt _).le p.1.1.le)
  have a := afloat τ p
  have g := a.alpine.base a.right.access k fit
  have e := Permit.of_license a.alpine.toLicense fit.toFits
  have door := smoke k fit τ (d.y τ) ξ h.2
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, power τ p⟩
  · intro ω _ _
    let i := {τ with mask := ω}
    exact mem_S (g := r.bids w i) (show o.Satellite u i l from sat)
      ((d.kite o u i l).x.tuned px τ.label)
  · exact mem_T (g := r.bids w τ) high sat tuned
  · exact g.showing.taut (R := d.badge) (y := d.y τ) (q := py)
      e (a.right k fit) sat high door tuned px q
  · exact fun ω _ => proportional (w := w) p ω
  · exact fun v => ⟨Iso.refl _, Iso.refl _, (Category.comp_id _).trans (Category.id_comp _).symm⟩
  · exact launch (d.kite o u τ l) px τ.label (d.y τ) τ.mask py τ.a (d.grant τ).rate
      (d.lot o u τ l px py) rfl rfl

end Thermo

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
