module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Flare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Principal

/-!
# Integral boundary band

Any q, coefficient prime ℓ. The band at cutoff 0, depth 0 through β.
The test below on a local lift reads the band directly, by exhibiting
the desired jets at each precision.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gilt
open _root_.CategoryTheory CategoryTheory Limits Category SharedCat Shore P2 Log Subobject

variable {R : Realization} (X : Shore R) (p q : Nat.Primes)
variable {β : ℝ} (hβ : 0 ≤ β)

abbrev oval := ((X.beach p q 0 0 : Subobject _) : R.sat.RAb)

/-- Our target: depth [0,β) at cutoff 0. -/
abbrev band (hβ : 0 ≤ β) := cokernel (ofLE _ _ (X.beach_anti p q 0 hβ))

abbrev sheer (hβ : 0 ≤ β) : oval X p q ⟶ band X p q hβ :=
  cokernel.π _

def brim : X.floe p 0 0 ⟶ oval X p q :=
  (X.beach p q 0 0).factorThru (X.flarp p q 0 0) (by simpa using X.flare_depth p q 0 0)

@[reassoc]
lemma brim_arrow : brim X p q ≫ (X.beach p q 0 0).arrow = X.flarp p q 0 0 :=
  factorThru_arrow ..

abbrev rim (hβ : 0 ≤ β) : X.floe p 0 0 ⟶ band X p q hβ :=
  brim X p q ≫ sheer X p q hβ

variable {Z : R.sat.RAb}

lemma sheer_zero {f : Z ⟶ oval X p q}
    (h : (X.beach p q 0 β).Factors (f ≫ (X.beach p q 0 0).arrow)) :
    f ≫ sheer X p q hβ = 0 := by
  have hf : (X.beach p q 0 β).factorThru _ h ≫ ofLE _ _ (X.beach_anti p q 0 hβ) = f := by
    rw [← cancel_mono (X.beach p q 0 0).arrow,assoc,ofLE_arrow,factorThru_arrow]
  rw [← hf,assoc,sheer,cokernel.condition,comp_zero]

abbrev chunk (β) := (X.floorBand 0 q).B 0 β

abbrev rawTop (β) : X.Γ 0 0 ⟶ (heart R).obj (chunk X q β) :=
  X.residue 0 0 q (k := 0) β (by simp)

abbrev lip (β) := (surfaced R p).map (rawTop X q β)

lemma rim_via : ∃ f, lip X p q β ≫ f = rim X p q hβ := by
  let a := slot 0 q β
  have ba : Below a 0 := slot.ge (.refl 0) (by simpa)
  have prop {b} (e : slot 0 q 0 = b) (k : Below a b) (d : 0 ≤ -b (.finite q)) :
      Wide.Splits (X.raise (le_refl 0) k) (X.residue 0 b q β d) := by
    cases e
    exact X.slot_splits 0 _ _ hβ
  have z : slot 0 q 0 = 0 := by
    ext v
    by_cases l : v = .finite q
    · rw [l]; simp
    exact Wide.anchor.away l
  let s := (prop z ba (by simp)).some.map (surfaced R p)
  apply s.ses.cokernel
  rw [rim, ← assoc]
  apply sheer_zero
  rw [assoc, brim_arrow, X.raise_flare]
  simpa only [a, slot.same, neg_neg] using X.flare_depth p q 0 a


abbrev foil (n) := ((X.test p n).X 0).band (.finite q)

/-- Local jet reading of a band. No compatibility required between
jet witnesses except through the given images. -/
def Reads (y : Z ⟶ oval X p q)
    (col : ∀ n, Z ⟶ (sampleAt R p n).obj (chunk X q β)) : Prop :=
  ∀ n, ∃ u : Z ⟶ (foil X p q n).J 0,
    u ≫ (foil X p q n).jetπ 0 β = col n ∧
    u ≫ (foil X p q n).jetι 0 ≫ (X.waveι p (.finite q) 0).app n =
      y ≫ (X.beach p q 0 0).arrow ≫ limit.π _ n

private lemma lift {n} (u : Z ⟶ (foil X p q n).J 0)
    (hu : u ≫ (foil X p q n).jetπ 0 β = 0) :
    ∃ z, z ≫ (foil X p q n).jetInc hβ = u :=
  ⟨_, ((foil X p q n).jet_exact hβ).lift_f u hu⟩

variable {X p q} in
lemma Reads.unique {col : ∀ n, Z ⟶ (sampleAt R p n).obj (chunk X q β)}
    {y y' : Z ⟶ oval X p q}
    (h : Reads X p q y col) (h' : Reads X p q y' col) :
    y ≫ sheer X p q hβ = y' ≫ sheer X p q hβ := by
  rw [← sub_eq_zero,← Preadditive.sub_comp]
  apply sheer_zero
  rw [X.factors_beach]
  intro n
  obtain ⟨u, eu, ru⟩ := h n
  obtain ⟨v, ev, rv⟩ := h' n
  obtain ⟨z, ez⟩ := lift X p q hβ (u-v) (by rw [Preadditive.sub_comp, eu, ev, sub_self])
  rw [assoc, Preadditive.sub_comp, ← ru, ← rv, ← Preadditive.sub_comp, ← ez, assoc,
      Wide.Band.jetInc_ι_assoc]
  apply factors_of_factors_right
  rw [← image_le_iff, image_comp, ← Wide.Band.depth_eq_image]
  exact le_rfl

include hβ in
/--
Lift any power column of the finite band to `floe` so its local
expansion also reads the column in jets at each precision.
-/
lemma lift_band (g : Z ⟶ (power R p).obj (chunk X q β)) :
    ∃ a, a ≫ lip X p q β = g ≫ (opening R p).hom.app _ ∧
      Reads X p q (a ≫ brim X p q) (fun n => g ≫ sampleπ p _ n) := by
  obtain ⟨z,h⟩ := vent.high X 0 (a := slot 0 q β)
  let b := vent (slot 0 q 0) z
  have hb : (X.X 0).High b := h.mono (vent.bump 0 q hβ).le
  have ba : Below b 0 := vent.le.trans (slot.ge (.refl 0) (by simp))
  have dep : 0 ≤ -b (.finite q) := (vent.depth ..).le
  let read := (X.X 0).read (.finite q) β hb dep
  obtain ⟨g', hg⟩ : ∃ g', g' ≫ (power R p).map read = g := by
    let s := (X.sea 0).frame.bump' h (vent.bump 0 q hβ) (vent.depth ..) (vent.depth ..)
    exact ⟨g ≫ (power R p).map s.s, by
      rw [assoc,← Functor.map_comp]
      dsimp only [read]
      rw [s.s_p,(power R p).map_id,comp_id]⟩
  subst g
  refine ⟨g' ≫ X.flot p 0 hb ba, ?_, fun n => ?_⟩
  · erw [assoc, flot, assoc, assoc, lip, rawTop, ← Functor.map_comp, X.embed_residue,
      (opening R p).hom.naturality]
    rfl
  let system := (X.test p n).X 0
  refine ⟨g' ≫ sampleπ p _ n ≫ system.jetRead _ hb dep, ?_, ?_⟩
  · dsimp only
    erw [assoc,assoc, Wide.jetRead_π, assoc, sample_natural]
    rfl
  · erw [assoc,assoc,← assoc (system.jetRead ..),← Wide.intoTotal_expand,
         assoc (system.intoTotal ..), assoc, brim_arrow_assoc,assoc, X.flot_flare]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gilt
