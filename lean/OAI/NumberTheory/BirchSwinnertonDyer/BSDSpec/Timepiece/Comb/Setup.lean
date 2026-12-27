module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Bank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Calculus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Weft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Level
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Twist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Pull

/-!
# Setup for recovery; changing charts and matching scalars
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Timepiece.Comb

open scoped Classical
open Fur

namespace Twist

variable {p : Nat.Primes} {A : Type*} [Ring A] [Calculus A] {G : Grid A}

section
variable {E : Enamel p} (T : Twist E G)

lemma restrict_turnLeft (P : G.Pair) (g : E.J) {m n : Fur E} (h : ∀ τ, m (g * τ) ≤ n τ) :
    (T.slot P m).Restricts (T.slot (T.turnLeft P g) n) := by
  let m' : Fur E := ⟨m.toLocallyConstant.comap ⟨fun τ => g * τ, by fun_prop⟩,
    fun τ => m.zero_le _⟩
  have e := (T.slot_turnLeft P g (m := m) (n := m') (fun _ => rfl)).1
  rw [Slot.Restricts, ← e, mul_assoc, T.shrink _ m' n h]

lemma detect (P : G.Pair) (m : Fur E) (bd : ∀ τ, m τ ≤ depth p) (H : E.Level)
    {x y : LM Bool A}
    (h : ∀ τ : E.J, 0 < m τ →
      (T.prim H (T.turnLeft P τ)).rep * x = (T.prim H (T.turnLeft P τ)).rep * y) :
    (T.slot P m).rep * x = (T.slot P m).rep * y := by
  let q : E.J → E.J ⧸ H.toSubgroup := QuotientGroup.mk
  let D := {i // ∃ τ, 0 < m τ ∧ q τ = i}
  let := Fintype.ofFinite D
  have c (i : D) : IsClopen {σ | q σ = i.val} :=
    isClopen_discrete {i.val} |>.preimage QuotientGroup.continuous_mk
  let b (i : D) := m.cut (c i)
  have f (i : D) (σ) : b i σ = if q σ = i.val then m σ else 0 := by simp [b, cut_apply]
  obtain ⟨S⟩ := T.split P m b (by
    intro σ
    constructor
    · rcases (m.zero_le σ).eq_or_lt with e|e
      · simp [f, ← e]
      · rw [Fintype.sum_eq_single (⟨q σ, σ, e, rfl⟩ : D), f, _root_.ite_eq_left rfl]
        intro j hj
        rw [f, _root_.ite_eq_right (fun h => hj (Subtype.ext h.symm))]
    · intro i j hi hj
      rw [f] at hi hj
      apply Subtype.ext
      grind)
  rw [← S.surjective, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← S.input i, mul_assoc, mul_assoc]
  obtain ⟨τ, ht, ei⟩ := i.property
  have e' : (T.slot P (b i)).Restricts (T.prim H (T.turnLeft P τ)) :=
    T.restrict_turnLeft P τ (n := coupon H (E.h H)) (fun σ => by
      rw [f]
      split
      · rename_i hi
        have hs : σ ∈ H := by
          have hx := QuotientGroup.eq.mp (ei.trans hi.symm)
          rwa [inv_mul_cancel_left] at hx
        rw [coupon_prim H σ, _root_.ite_eq_left hs]
        exact bd _
      · exact (coupon ..).zero_le _)
  unfold Slot.Restricts at e'
  rw [← e', mul_assoc, h τ ht, mul_assoc]

lemma joint (H K : E.Level) (P : G.Pair) {x y : LM Bool A}
    (h : ∀ τ : E.J, τ ∈ H →
      (T.prim K (T.turnLeft P τ)).rep * x = (T.prim K (T.turnLeft P τ)).rep * y) :
    (T.prim H P).rep * x = (T.prim H P).rep * y :=
  T.detect P (coupon H (E.h H)) (fun τ => by
    rw [coupon_prim H τ]
    split
    · exact le_rfl
    · exact (ratchet_depth_pos p).le) K
    (fun τ ht => h τ (coupon_support ht).1)

lemma agrees_small (f : G.Chart → E.T →+* LM Unit A) (hf : T.Action f)
    (P : G.Pair) (m : Fur E) (a b : E.T) (bd : ∀ τ, m τ ≤ depth p)
    (H : E.Level) (hb : b ∈ E.layer H) (ha : ∀ τ, 0 < m τ → E.gal τ • b = a) :
    T.Agrees f P m a b := by
  refine T.detect _ _ bd H (fun τ ht => ?_)
  have hk : E.k τ = 0 := by unfold Enamel.k; rw [((E.inertia _).mp τ.prop).1]; rfl
  have e := hf.chart (P.atChart false) τ b
  have h : E.twist τ b = a := by simp [Enamel.twist, hk, ha τ ht]
  rw [h] at e
  rw [← e]
  exact hf.horizontal (T.turnLeft P τ) H _ b (coupon_prim H) hb

end


open BSD BSD.P3 WeilGroup P3.Timepiece Common.Hodge

variable (T : Twist (enamel p) G)

def swing (g : WeilGroup p) (m : Fur (enamel p)) : Fur (enamel p) where
  toFun σ := (p : ℝ) ^ g.deg * m (Hub.adj g σ)
  nonneg σ := mul_nonneg (by positivity) (m.zero_le _)
  isLocallyConstant := (m.lc.comp_continuous (Hub.continuous_adj g)).comp _

lemma slot_swing (P : G.Pair) (g : WeilGroup p) (m : Fur (enamel p)) :
    (T.slot P m).Restricts (T.slot (T.turnBoth P g) (swing g m)) ∧
    (T.slot (T.turnBoth P g) (swing g m)).Restricts (T.slot P m) := by
  refine T.relabel P (T.turnBoth P g) m (swing g m) g g rfl rfl rfl ?_ ?_
  · rw [inv_mul_cancel]
    exact one_mem _
  · intro τ σ h
    have e : Hub.adj g σ = τ := Subtype.ext (by rw [Hub.adj_val, h]; group)
    exact congrArg (fun i => (p : ℝ) ^ g.deg * m i) e


lemma prim_turnBoth (P : G.Pair) (g : WeilGroup p) (h : g.deg ≤ 0) (H : Hub.Level p) :
    (T.prim (Hub.turn g H) P).Restricts (T.prim H (T.turnBoth P g)) := by
  let m := coupon (E := enamel p) (Hub.turn g H) ((enamel p).h (Hub.turn g H))
  have e := (T.slot_swing P g m).1
  have s : (T.slot (T.turnBoth P g) (swing g m)).Restricts
      (T.prim H (T.turnBoth P g)) :=
    T.shrink _ (swing g m) (coupon H ((enamel p).h H)) (by
      intro τ
      change (p : ℝ) ^ g.deg * coupon (E := enamel p) _ _ (Hub.adj g τ) ≤ _
      rw [coupon_prim _ _, coupon_prim _ _]
      have hm : Hub.adj g τ ∈ Hub.turn g H ↔ τ ∈ H := Hub.adj_mem_turn
      split
      · rename_i ht
        rw [_root_.ite_eq_left (hm.mp ht)]
        exact mul_le_of_le_one_left (ratchet_depth_pos p).le
          (zpow_le_one_of_nonpos₀ (by exact_mod_cast p.prop.one_lt.le) h)
      · rename_i ht
        rw [_root_.ite_eq_right (mt hm.mpr ht), mul_zero])
  change (T.slot P m).rep * _ = (T.slot P m).rep
  rw [← e, mul_assoc, s]


include T in
lemma tiny {ε : ℝ} (h : 0 < ε) : ∃ k : G.Kind, G.size k < ε := by
  obtain ⟨k⟩ := T.inhabited
  have hp : (1 : ℝ) < p := by exact_mod_cast p.prop.one_lt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (G.size k / ε) hp
  obtain ⟨g, hg⟩ := WeilGroup.deg_surjective (p := p) (-n)
  refine ⟨T.move k g, ?_⟩
  rw [T.size, show (enamel p).k g = -n from hg, zpow_neg, zpow_natCast]
  have hp' := pow_pos (zero_lt_one.trans hp) n
  simpa [inv_mul_lt_iff₀ hp'] using (div_lt_iff₀ h).mp hn

private lemma swing_label (g : WeilGroup p) (σ : Cyc.J p) (x : Tilt p) :
    Hub.wind g (gal σ.val • x) = gal (Hub.adj g σ).val • Hub.wind g x := by
  rw [Hub.wind_apply, Hub.wind_apply, Hub.smul_frobenius_zpow,
    Hub.adj_val, map_mul, map_inv, map_mul, mul_smul, inv_smul_smul, mul_smul]


lemma matching (f : G.Chart → Tilt p →+* LM Unit A) (hf : T.Action f)
    (P : G.Pair) (m : Fur (enamel p)) (n : ℤ) (a b : Tilt p)
    (bd : ∀ τ, m τ ≤ depth p * (p : ℝ) ^ n)
    (hb : ∃ x ∈ Hub.L p, ((frobeniusEquiv (Tilt p) p) ^ n) x = b)
    (ha : ∀ τ, 0 < m τ → gal τ.val • b = a) :
    T.Agrees f P m a b := by
  obtain ⟨g, hg⟩ := deg_surjective (p := p) (-n)
  obtain ⟨a', rfl⟩ := (Hub.wind g).surjective a
  obtain ⟨b', hb', rfl⟩ : ∃ b' ∈ Hub.L p, Hub.wind g b' = b := by
    obtain ⟨x, hx, rfl⟩ := hb
    refine ⟨_, (Hub.cyclotomic p).sepStable (gal g)⁻¹ hx, ?_⟩
    change Hub.wind g ((gal g)⁻¹ • x) = _
    rw [Hub.wind_apply, smul_inv_smul, hg, neg_neg]
  obtain ⟨H, hH⟩ := Hub.exists_stage hb'
  have hp : (0 : ℝ) < p := by exact_mod_cast p.prop.pos
  have d' : ∀ τ, swing g m τ ≤ depth p := by
    intro τ
    change (p : ℝ) ^ g.deg * m _ ≤ _
    rw [hg, zpow_neg, inv_mul_le_iff₀ (by positivity), mul_comm]
    exact bd _
  have h' : ∀ τ : Cyc.J p, 0 < swing g m τ → gal τ.val • b' = a' := by
    intro τ ht
    apply (Hub.wind g).injective
    rw [swing_label]
    exact ha _ (pos_of_mul_pos_right ht (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ g.deg))
  have ch (i) (x) :
      f (P.atChart i) (Hub.wind g x) = f ((T.turnBoth P g).atChart i) x :=
    (hf.chart _ g x).symm
  have h := T.agrees_small f hf (T.turnBoth P g) (swing g m) a' b' d' H hH h'
  unfold Agrees at h ⊢
  rw [ch, ch, ← (T.slot_swing P g m).1, mul_assoc, h, mul_assoc]

end Twist
end BSDSpec.Timepiece.Comb

/-! ## Setup for scalar recovery -/

namespace BSDSpec.Timepiece.Comb

open CategoryTheory Limits BSD.SharedCat
open BSD BSD.P3 P3.Timepiece

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X : C}

structure Polished (p : Nat.Primes) (G : Grid (End X)) extends Tick (enamel p) len G where
  pos : 0 < len X
  killed : ((p : ℕ) : End X) = 0
  verdict : Verdict len p G
  concentrated : Excellent len p toTick.base (phase p (depth p))

end BSDSpec.Timepiece.Comb

end OAI.NumberTheory.BirchSwinnertonDyer
