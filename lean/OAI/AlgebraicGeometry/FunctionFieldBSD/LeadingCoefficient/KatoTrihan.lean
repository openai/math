module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Arithmetic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Package
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LeadingCoefficient.TwistTheory
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.KT
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Special
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.CrystalSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.ComparisonStatement
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.UVSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.ModelSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Spec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.OverconvergentLifts.Package
import OAI.AlgebraicGeometry.FunctionFieldBSD.DworkTrace.Determinants
import OAI.AlgebraicGeometry.FunctionFieldBSD.LeadingCoefficient.BirchSwinnertonDyer

/-!
# KT over the prime-field punctured line

Combines tame and wild determinant computations with the
Selmer arithmetic readout to deduce the precise incomplete
BSD formula from one-primary finiteness.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Index

open Filter _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence La

variable {p : ℕ} [Fact p.Prime] {L : PolyFrac ℚ}

private abbrev wildEvent (f : Family (Line.win p)) (L : PolyFrac ℚ)
    {g : ℕ} (b : f.A.TanBasis (Fin g)) (H : ℕ) :=
  ∀ᶠ m in atTop, Score (f.deep b (H*m^2)).frame p m
    (padicValRat p (L.eval (1+p^m)) + (((2*(H*m^2)-1)*g : ℕ):ℤ))

private lemma wild [Crystal.Theory] [Lift.ModelExists] [Lift.UVExists]
    [Depth.TailPackage] [FFPoly.CrystalTrace] [Syn.Comparison]
    (f : Family (Line.win p)) (h : IsL p f.A L) :
    ∃ g, ∃ b : f.A.TanBasis (Fin g), ∃ H, 0 < H ∧ wildEvent f L b H := by
  have : IsPrincipalIdealRing (G p) := G_principal _
  obtain ⟨U⟩ := Lift.UVExists.nonempty f.dual.left
  obtain ⟨m⟩ := Lift.ModelExists.pair Fact.out (GW.wc p) (GW.regular p) (GW.dagFinite p)
    (reduction_rGW p) f.dual U
  obtain ⟨C,cmp⟩ := Syn.Comparison.compare f.dual m.C
  obtain ⟨T,tail⟩ := Depth.TailPackage.tail f m.C
  have moment : TeichMoment L (m.C.V (.id _) (σGW p)) := by
    intro d pos _
    rw [h _ pos]
    exact FFPoly.CrystalTrace.traceSum_eq m _ _ (GaloisField.card p d pos.ne')
  have dw := dwork (P:=m.C.P (.id _) (σGW p)) rfl moment
  obtain ⟨H,large,d⟩ := ((eventually_gt_atTop (max C T)).and dw).exists
  refine ⟨U.n, m.C.aBasis, H, by omega, ?_⟩
  filter_upwards [d] with n test
  exact test _ fun k pos le => cmp _ pos _ (Nat.mul_le_mul (by omega) le) _
    (tail _ pos _ (Nat.mul_le_mul (by omega) le))

variable {f : Family (Line.win p)} {g H : ℕ} {b : f.A.TanBasis (Fin g)}

private lemma allPrimes [Elle.TwistTheory] (h : IsL p f.A L) (w : wildEvent f L b H)
    (ℓ : ℕ) [Fact ℓ.Prime] :
    ∀ᶠ m in atTop, Depth.Good f b (H*m^2) →
      Score (f.deep b (H*m^2)).frame ℓ m
        (padicValRat ℓ (L.eval (1+ℓ^m)) +
          padicValRat ℓ ((p:ℚ)^((2*(H*m^2)-1)*g))) := by
  by_cases ne : ℓ = p
  · subst ℓ
    filter_upwards [w] with m s using fun _ => by
      rw [padicValRat.pow,padicValRat.self (Fact.out : p.Prime).one_lt,mul_one]
      exact s
  have cop := (Nat.coprime_primes Fact.out Fact.out).mpr ne
  have v : padicValRat ℓ (p:ℚ) = 0 := by
    have : ¬ℓ ∣ p := (Nat.Prime.coprime_iff_not_dvd (Fact.out : ℓ.Prime)).mp cop
    simp [padicValNat.eq_zero_of_not_dvd this]
  filter_upwards [Elle.TwistTheory.length p ℓ ne _ f.dual.left _ h,
    eventually_gt_atTop 0] with m pass pos
  intro gd
  have bij := fun v => gd.geo_bij v ℓ cop
  rw [padicValRat.pow,v,mul_zero,add_zero, show (1+(ℓ:ℚ)^m) = probe ℓ m by simp [probe]]
  exact tame_score (Elle.TwistTheory.tame p ℓ ne _ f.dual.left _ bij) pos (pass _ bij)

private abbrev vol (f : Family (Line.win p)) :=
  (Line.B p).volume f.N.G (Line.ends p)

public instance [Crystal.Theory] [Lift.ModelExists] [Lift.UVExists]
    [Depth.TailPackage] [FFPoly.CrystalTrace] [Syn.Comparison]
    [Sel.Arithmetic] [Depth.Package] [Elle.TwistTheory]
    [ShaOpen] [GmSign] [GmRational] : GmKT where
  holds p _ f := by
    intro one fg fg' h ht d reg hd
    obtain ⟨r,x,y,hx,hy,det⟩ := reg
    change d = |rawDet h x y| at det
    have nz : rawDet h x y ≠ 0 := abs_pos.mp (hd.trans_eq det)
    obtain ⟨L,hl⟩ := GmRational.rational p f
    obtain ⟨R,a,lead⟩ := L.exists_lead
    have ha := GmSign.positive p f.dual.left hl lead
    obtain ⟨g,b,H,hH,w⟩ := wild f hl
    have deep : ∀ᶠ m in atTop, Depth.Good f b (H*m^2) := by
      obtain ⟨j,hj⟩ := eventually_atTop.mp (Depth.Package.eventual f b fg)
      filter_upwards [eventually_ge_atTop j] with m hm
      exact hj _ (hm.trans ((Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_left _ hH)))
    have hv : 0 < vol f := by
      obtain ⟨m,gd⟩ := deep.exists
      have := gd.fin
      exact pos_of_mul_pos_left (gd.card ▸ Nat.cast_pos.mpr Nat.card_pos) (by positivity)
    obtain ⟨rank,fin,value⟩ := conclude (r:=r) (R:=R) f.Aη.ratPt f.Dη.ratPt
      (ShaOpen.torsion _ _) one ha hd hv (by
        intro ℓ hp
        have : Fact ℓ.Prime := ⟨hp⟩
        filter_upwards [allPrimes hl w ℓ,deep,Depth.Package.kills f b ℓ H hH,
          lead.padic_rat ℓ] with m test gd kill val
        obtain ⟨s⟩ := Sel.Arithmetic.obtain_package f ht fg' _ gd.sound gd.near gd.torsFree
        have := s.tf
        have := gd.fin
        rw [det,val_abs]
        refine readScore h x y hx hy nz s.inc s.loc s.delta s.out
          s.inj s.ex₁ s.ex₂ s.ex₃ s.surj kill (s.high _ (by decide)) s.good
          s.dual s.splits ?_ (test gd) ?_
        · intro z v
          obtain ⟨_,e,t⟩ := s.pairing z v
          rw [e]
          exact (t _).trans (Circ.frac_intCast ..)
        · rw [val.2, len_eq ℓ (f.deep b _).Q, gd.card,
            padicValRat.mul hv.ne' (pow_ne_zero _ (NeZero.ne _))]
          unfold vol
          ring)
    refine ⟨fin,L,hl,?_⟩
    rw [hx.finrank,Fintype.card_fin, ← rank, ← show a = f.leading d from value]
    exact lead

end OAI.AlgebraicGeometry.FunctionFieldBSD.Index
