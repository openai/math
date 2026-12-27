module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Zephyr.Zephyr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Topology

/-!
# Reduced sheaves of sets
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr

open CategoryTheory Limits Opposite Probe
open BSDSpec.Zephyr hiding Pre
open BSDSpec.Laurent
open scoped ENNReal

def atm (P : Probe.{0}) : Atmos P.C := ⟨P.k.silent, P.loss⟩

lemma topology (P : Probe.{0}) : (atm P).Topology P.top := by
  intro U S
  -- As in P3.Spec.BaseSite
  rw [mem_top]
  constructor
  · intro h
    exact ⟨@h.silent, fun _ f => (h.res f).cost_zero⟩
  · rintro ⟨sil, free⟩
    refine ⟨fun {_} => sil _, fun f => nonpos_iff_eq_zero.mp ?_⟩
    calc
      _ ≤ cost (fun g => S (g ≫ f)) :=
        cost_mono (fun _ h _ a => S.downward_closed h a)
      _ = 0 := free _ f

def hush {P : Probe.{0}} (U V : P.C) : U ⟶ V :=
  P.k.exit U ≫ (P.k.nonempty_hom _ _).some

lemma silent_hush {P : Probe.{0}} (U V : P.C) : P.k.silent (hush U V) :=
  P.k.silent_pre _ (P.k.silent_src _ P.k.quiet_term)

/-- Reduced sheaf. -/
structure Glow (P : Probe.{0}) extends P.Pre where
  sheaf : toPre.IsSheaf
  red (U) : P.k.quiet U → Nonempty (Unique (val U))

namespace Glow
variable {P : Probe.{0}} (X : Glow P) {U V : P.C}

instance : CoeFun (Glow P) (fun _ => P.C → Type) := ⟨fun X => X.val⟩

def base (U : P.C) : X U :=
  X.res (P.k.exit U) (X.red _ P.k.quiet_term).some.default

@[simp] lemma res_base (a : V ⟶ U) : X.res a (X.base U) = X.base V := by
  rw [base, ← X.res_comp, Kit.comp_exit, base]

lemma eq_quiet (h : P.k.quiet U) (x y : X U) : x = y :=
  letI := (X.red _ h).some
  Subsingleton.elim _ _

lemma res_silent {a : V ⟶ U} (h : P.k.silent a) (x : X U) :
    X.res a x = X.base V := by
  obtain ⟨Q, hQ, b, c, rfl⟩ := P.k.silent_factors h
  rw [X.res_comp, X.eq_quiet hQ (X.res c x) (X.base Q), X.res_base]

def heat (x : X U) : ℝ≥0∞ := cost (fun f => X.res f x = X.base _)
def entropy : ℝ≥0∞ := ⨆ U, ⨆ x : X U, X.heat x

lemma heat_le (x : X U) : X.heat x ≤ X.entropy :=
  le_iSup_of_le _ (le_iSup _ x)

lemma entropy_le {r} (h : ∀ U (x : X U), X.heat x ≤ r) : X.entropy ≤ r :=
  iSup_le fun _ => iSup_le (h _)

lemma entropy_add_le {r s} (h : ∀ U (x : X U), X.heat x + r ≤ s) : X.entropy + r ≤ s := by
  have : Nonempty P.C := ⟨P.k.term⟩
  rw [entropy, ENNReal.iSup_add]
  refine iSup_le fun U => ?_
  have : Nonempty (X U) := ⟨X.base U⟩
  rw [ENNReal.iSup_add]
  exact iSup_le (h _)

lemma cool (x : X U) (p : ∀ {V}, (V ⟶ U) → Prop) (r : ℝ≥0∞)
    (h : ∀ {V} (f : V ⟶ U), p f → X.heat (X.res f x) ≤ r) :
    X.heat x ≤ cost p + r :=
  cost_bind _ fun _ hp => by simpa [heat] using h _ hp

lemma cool_loc (x : X U) {r} (h : Loc (fun f => X.heat (X.res f x) ≤ r)) :
    X.heat x ≤ r := by
  simpa only [h.cost_zero, zero_add] using X.cool x (fun f => X.heat (X.res f x) ≤ r) r (fun _ => id)

abbrev Hom (X Y : Glow P) := X.toPre.Hom Y.toPre

variable {X} {Y Z : Glow P}

@[simp] lemma map_base (f : X.Hom Y) : f (X.base U) = Y.base U := by
  rw [← X.res_base (hush U U), ← f.natural]
  exact Y.res_silent (silent_hush ..) _

def constant (X Y : Glow P) : X.Hom Y :=
  ⟨fun _ => Y.base _, fun _ _ => Y.res_base _⟩

lemma heat_sub (f : X.Hom Y) (inj : ∀ V, Function.Injective (f.app (U := V)))
    (x : X U) : X.heat x = Y.heat (f x) := by
  unfold heat
  apply congrArg cost
  ext V a
  rw [f.natural, ← map_base f, (inj _).eq_iff]

lemma entropy_sub (f : X.Hom Y) (inj : ∀ V, Function.Injective (f.app (U := V))) :
    X.entropy ≤ Y.entropy := X.entropy_le (fun _ x => by
  rw [heat_sub f inj]
  exact Y.heat_le _)

/-- Fiber inequality for reduced set sheaves. -/
lemma fiber (f : X.Hom Y) (k : Z.Hom X)
    (lift : ∀ V (x : X V), f x = Y.base V → ∃ z, k z = x) (x : X U) :
    X.heat x ≤ Y.heat (f x) + Z.entropy := by
  apply X.cool
  intro V a ha
  obtain ⟨z, e⟩ := lift V (X.res a x) (by rwa [← f.natural])
  rw [← e]
  exact le_trans (cost_mono fun _ h => by rw [k.natural, h, map_base]) (Z.heat_le z)

/-- Product rule (as in Probe.Capacity, simplified here). -/
lemma pair (f : Z.Hom X) (g : Z.Hom Y)
    (cart : ∀ U, Function.Bijective (fun z : Z U => (f z, g z))) :
    Z.entropy = X.entropy + Y.entropy := by
  apply le_antisymm
  · refine Z.entropy_le fun U z => le_trans ?_ (add_le_add (X.heat_le (f z)) le_rfl)
    apply Z.cool
    intro V a ha
    rw [f.natural] at ha
    refine le_trans ?_ (Y.heat_le (g (Z.res a z)))
    apply cost_mono
    intro W b hb
    rw [g.natural] at hb
    apply (cart _).1
    dsimp only
    rw [hb, ← f.natural, ha, X.res_base, map_base, map_base]
  · refine X.entropy_add_le fun U x => ?_
    rw [add_comm]
    refine Y.entropy_add_le fun V y => ?_
    rw [add_comm]
    obtain ⟨z, e⟩ := (cart (P.k.prod U V)).2 (X.res P.k.fst x, Y.res P.k.snd y)
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    refine le_trans ?_ (Z.heat_le z)
    refine le_cost fun a ha => ?_
    have eq : P.k.pair (a ≫ P.k.fst) (a ≫ P.k.snd) = a :=
      P.k.prod_ext (P.k.pair_fst ..) (P.k.pair_snd ..)
    rw [← eq, P.loss_pair]
    apply add_le_add <;> apply cost_le
    · rw [X.res_comp, ← e1, f.natural, ha, map_base]
    · rw [Y.res_comp, Y.res_comp, ← e2, g.natural, ha, map_base, Y.res_base]

variable (X)

def ofLight (X : BSDSpec.Zephyr.Pre P.C) (h : (atm P).Light P.top X) : Glow P where
  toPre := Pre.ofPresheaf X
  sheaf := (Pre.isSheaf_iff _).mpr h.1
  red := h.2

lemma light : (atm P).Light P.top X.presheaf :=
  ⟨X.isSheaf_iff.mp X.sheaf, X.red⟩

lemma isZero_iff (x : X U) : (atm P).IsZero X.presheaf x ↔ x = X.base U := by
  change (∀ f : U ⟶ U, P.k.silent f → X.res f x = x) ↔ _
  constructor
  · intro h
    exact (h _ (silent_hush ..)).symm.trans (X.res_silent (silent_hush ..) x)
  · rintro rfl f _
    exact X.res_base f

lemma entropy_eq : (atm P).entropy X.presheaf = X.entropy := by
  unfold Atmos.entropy
  simp_rw [isZero_iff]
  rfl

lemma finite (h : X.entropy < ∞) : (atm P).Finite P.top X.presheaf :=
  ⟨X.light, X.entropy_eq.trans_lt h⟩

end Glow

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr
