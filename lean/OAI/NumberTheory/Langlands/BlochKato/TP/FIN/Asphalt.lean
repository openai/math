module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Pass
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.FINBench
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Coat

/-! The FIN fork geometry provides eligible, properly priced moves. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Filter Studio CMP ENV

/-! ### Edge spacing and cutoffs -/

lemma Board.Ready.cLarge {b : Board} (n : b.Ready) : 1024 ≤ b.C := by
  have : 1024 ≤ 100 / b.τ := by
    rw [le_div_iff₀ n.pos]
    linarith [n.small]
  linarith [n.high,n.triple_lt_C]

lemma Board.Nimble.airmail {b : Board} {p} (n : b.Nimble p)
    (K : Type) [Group K] [TopologicalSpace K]
    {J : Finset ℕ} (j : J.card = 4) (e : Edge J) :
    ∃ c r, (b.ribbon K e).Sash (c-0.06) (c+0.06) r := by
  have g := n.toFine.sash j e K
  refine ⟨(b.start e + b.stop e)/2,b.maxRoot,
    g.nonneg,by linarith,g.thick,?_,g.le,?_⟩
  · linarith [Real.one_sub_inv_le_log_of_pos (show 0 < (2:ℝ) by norm_num)]
  intro z hz
  obtain ⟨u,v⟩ := g.span z hz
  constructor <;> linarith [n.span e, Real.log_le_sub_one_of_pos
    (show 0 < (2:ℝ) by norm_num)]

/-! ### Paid moves -/

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {X : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {U : Shader p I} {T : ENV.Staff X I}


def Sturdy (T : ENV.Staff X I) : Prop :=
  ∀ x A C m, ((T.patch x A C).F m).Chord ∧
    ∃ t : Bed (Pole K) (Seam K) ℝ, ((T.patch x A C).F m).Loom t (shortRoad K)

lemma oars_fare (x y : ℕ) (d d') : Oars x y (fare K x y d d') :=
  Oars.left.neg.sub Oars.right.neg

lemma drip_tariff (S c x b) :
    drip K x (blanket S (c*b)) = tariff K S c x b := by
  simp only [blanket,tariff,map_sum,drip_single]

namespace Board

/-- In particular enables movement across the full edge. -/
def Priced (b : Board) (O : ENV.Coat U T) (J : Finset ℕ) (S : Finset VPlace) (d d' : Holes) : Prop :=
  ∀ e : Edge J, O.Price S e.x e.y (b.ribbon K e) b.B b.C b.C b.C
    (b.start e) (b.stop e) b.maxRoot (fare K e.x e.y d d')

variable {b : Board} {J : Finset ℕ} {S : Finset VPlace}


lemma Pass.price (O : ENV.Coat U T) {d d'} (h : b.Pass K J S O.c d d')
    (n : b.Fine) (j : J.card = 4) (s : Sturdy T)
    (e : Edge J) {E} (u : Seam.Sash E (b.start e) (b.stop e) b.maxRoot) :
    O.Price S e.x e.y E b.B b.C b.C b.C
      (b.start e) (b.stop e) b.maxRoot (fare K e.x e.y d d') := by
  refine ⟨e.val_ne,u,n.maxRoot_pos,.inl ⟨rfl,n.lift_max j e,n.lift_B j e,n.lift_C j e⟩,
    oars_fare ..,fun m => ?_⟩
  obtain ⟨f,t,l⟩ := s e.x b.B b.C m
  rw [← drip_tariff]
  exact h.grant e f l u

lemma Pass.priced (O : ENV.Coat U T) {d d'} (h : b.Pass K J S O.c d d')
    (n : b.Fine) (j : J.card = 4) (s : Sturdy T) :
    b.Priced O J S d d' :=
  fun e => h.price O n j s e (n.sash j e K)

theorem Nimble.asphalt (n : b.Nimble p) (O : ENV.Coat U T) (j : J.card = 4)
    (a : arch ∈ S) (s : Sturdy T) :
    ∀ᶠ D in atTop, Access ⟨J,S,b,D⟩ (b.Priced O J S) (4*p) := by
  apply Tickets.access _ a
  · have := (Fact.out : p.Prime).one_lt
    exact_mod_cast (by omega : 1 ≤ 4*p)
  · exact (n.passes K j S O.c).mono (fun _ _ h => h.priced O n.toFine j s)

end Board

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
