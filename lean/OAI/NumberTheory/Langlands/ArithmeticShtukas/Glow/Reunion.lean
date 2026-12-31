module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Mirror
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day.Fair
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Voltage
import OAI.NumberTheory.Langlands.DG.AtV

/-!
# Criterion for going on tour

Use a moving cube-operation with controlled pace across
the closed tube, and loan against a fee large enough that
a loan on this fee suffices to pay a given script.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory DG LatticeModifications

variable {J : Type} {u : UFrame J}
    {a b : J → DGCat.{0}} [∀ j, Stable (a j)] [∀ j, Stable (b j)]
    (K : BUP u a) (L : BUP u b)

/-- Witness objectwise that an enhancement is performing
the expected operations. -/
def Carries (f : ∀ j, Enh (a j) (b j)) (F : Enh K.cat L.cat) :=
  ∀ x : K.pre.Obj, ∃ y : L.pre.Obj,
    Nonempty (L.ob y ≅ F.ob (K.ob x)) ∧
    ∀ j, Nonempty (y.1 j ≅ (f j).ob (x.1 j))

lemma carries {f : ∀ j, Enh (a j) (b j)} {F}
    (h : K.Via L id (fun j => DMap.mk (f j)) (DMap.mk F)) :
    Carries K L f F := by
  obtain ⟨g,t,s⟩ := h
  intro x
  refine ⟨g.obj x, ⟨(DMap.objMk L.q _).symm ≪≫ (DMap.objComp g _ x).symm ≪≫ ?_⟩,
    fun j => ⟨((L.eval j).hArr.app _).symm ≪≫ (DMap.objComp g _ x).symm ≪≫ ?_⟩⟩

  · change (g ≫ L.promote).obj x ≅ _
    rw [s]
    exact DMap.objComp _ _ _ ≪≫ DMap.objMk F _ ≪≫ F.h.mapIso (DMap.objMk K.q x)
  · change (g ≫ L.small j).obj x ≅ _
    rw [t]
    exact DMap.objComp _ _ _ ≪≫ DMap.objMk (f j) _ ≪≫ (f j).h.mapIso ((K.eval j).hArr.app x)


omit [∀ j, Stable (a j)] [∀ j, Stable (b j)] in
private lemma falls {A B : DGCat.{0}} {F G : Enh A B} (e : F ≅ G)
    {x y} (f : x ⟶ y) (z : G.h.map f = 0) : F.h.map f = 0 := by
  rw [← cancel_mono (isoV e y).hom, Limits.zero_comp]
  exact (atV_nat e.hom f).trans (by rw [z, Limits.comp_zero])

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

end

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory DG LatticeModifications Cube Cache PIT Wall Emission Supply Rees Peak Lab

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x}


namespace Festival
variable {K : Type} (t : d.Festival p q K)

/-- Work on deferred representations. -/
def Ferry (F : Enh (d.paid p) (d.paid q)) (W : Enh t.src.C t.tgt.C) :=
  Carries (d.stand p t.a) (d.stand q t.b) (fun _ => F) W

/-- A fee is big enough to pay off any loan with a covered stationary creditor. -/
def Square (u : ℚ≥0) :=
  ∀ {B : Enh (d.paid p) (d.paid q)}, Flight 0 B →
    ∀ (F : Enh (d.paid p) (d.paid q)),
      (∀ X, (d.mintmark q (u • t.e)).Loan (F.ob X) (B.ob X)) →
      ∀ {W}, t.Ferry F W → t.Refund W


variable {t} [Teller.AngleLaw] [BookLaw]

private lemma release {F W} (h : t.Ferry F W) {m}
    (g : ∀ X, Freed m (F.ob X)) :
    t.Released m W := by
  intro X
  obtain ⟨x,⟨e⟩⟩ := (t.twin.lhs.stand t.a).verdier.essSurj.mem_essImage X
  obtain ⟨y,⟨i⟩,l⟩ := h x
  refine ⟨y,⟨i ≪≫ W.h.mapIso e⟩, fun j v => ?_⟩
  exact falls (l j).some _ (g _ _)


variable {n : ℕ} {w : Col → ℚ} {u : ℚ≥0}
    {R : Footage (Vtx n) (d.paid p) (d.paid q)}
    [Price.InitialAPI]

def Mileage (t : d.Festival p q K) (w : Col → ℚ) :=
  ∀ {i : ℕ} {F : Enh (d.paid p) (d.paid q)}, Flight (i • w) F →
    ∃ y, Pace d.Q.dir.old (d.home p t.a) (d.home q t.b) y (DMap.mk F)

set_option backward.isDefEq.lazyProjDelta false

private theorem reunion (g : Tour w t.e u R)
    (m : t.Mileage w) (s : t.Square u) :
    ∃ y, ∃ (G : Footage (Vtx n) t.src.C t.tgt.C), ReelTour (stills (frames R)) y G ∧
      t.Released (d.punch q t.e (n*u)) (G.ob (Die.weight n)) ∧
      t.Refund (G.ob (Die.weight n)) := by
  choose y hy using (fun i => m (g.flight i))
  have l := t.twin.lhs.license t.a
  obtain ⟨_,l'⟩ := l.bound
  obtain ⟨_,r'⟩ := (t.twin.rhs.license t.b).bound
  obtain ⟨G,b⟩ := Glow.motor _ l' r' l.safe R hy
  have f : t.Ferry (R.ob (Die.weight n)) (G.ob (Die.weight n)) :=
    carries _ _ (b.via _)
  exact ⟨y,G,⟨b.fleet,b.relay⟩, release f g.release,
    s (by simpa only [Die.level_zero,zero_smul] using g.flight ⊥) _ g.advance f⟩


omit [BookLaw] [Price.InitialAPI]

variable [MintLaw] [PackLaw] [Test.PushLaw] [ReliefAPI]
    [Forge.DialLaw] [Test.RFLaw] [RoofLaw]
    [DayLaw] [SealLaw] [Shuttle.TicketLaw] [CoinLaw]
    [Teller.DepositLaw] [CastLaw] [Sweep.FadeAPI] [Probe.FundingAPI]

theorem stop (v : d.Vessel p q n w (u • t.e.val))
    (m : t.Mileage w) (s : t.Square u)
    (a : Still (d.tester p)) (b : Still (d.tester q)) (shine : Shine) :
    t.goal := by
  obtain ⟨R,g,⟨j⟩⟩ := v.tour t.e u a b
  obtain ⟨_,_,h,l,r⟩ := reunion g m s
  exact finale v shine j rfl h l r

variable [Forge.WheelLaw]

/-- It suffices to substantiate a positive fee.
Mileages are only needed along multiples of the boosted ray. -/
theorem festival (s : ∃ u, 0 < u ∧ t.Square u)
    (m : ∀ a : ℚ, t.Mileage (a • d.boost))
    (a : Still (d.tester p)) (b : Still (d.tester q)) (shine : Shine) :
    t.goal := by
  obtain ⟨u,c,s⟩ := s
  obtain ⟨k,_,l⟩ := t.pitch
  have f := t.twin.lhs.window.toPosted.ledger.live_smul
    (by exact_mod_cast c : 0 < (u : ℚ)) l
  rw [smul_smul] at f
  exact stop (t.twin.vessel f le_rfl).some (m _) s a b shine

end Festival
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day


namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open DG LatticeModifications Wall PIT Emission Supply Rees Peak

theorem liberty_criterion (h : ∀ [Serre.Available.{0}] {I : Type} {A : Ac.{0}}
      [Tensor A] {T : Theme I} {x : Years A T} {r : Roster} {S : Wall.Shape r}
      {d : Day S x} {p q : Pass x} {K : Type} (t : d.Festival p q K),
      d.F.Nonempty → t.goal) : Liberty where
  detect d p q _ booth stock k g j c n w l r s e a b sp ne pos sat u i v f bank bond spark := by
    obtain ⟨_,_,⟨lhs⟩⟩ := u.invoice
    obtain ⟨_,_,⟨rhs⟩⟩ := v.invoice
    exact h ⟨⟨a,b,sp⟩,_,_,_,_,_,booth,stock,k,g,j,c,pos,sat,n,w,l,r,
      lhs,rhs,i,f,bank,s,e,bond,spark⟩ ne

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow
