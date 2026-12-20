module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Field
public import OAI.NumberTheory.BSD.RADCOM.C02.Fan.Base
public import OAI.NumberTheory.BSD.RADCOM.C02.Flight.Landing
public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Sigma

@[expose] public noncomputable section

open Filter Topology OAI.NumberTheory.RankCircuits

namespace OAI.NumberTheory.BSD.RADCOM.CT
open OAI.NumberTheory.HeckeWeil.T Stamp TPM

/-- Deck and price samples. `kern` is for common cold values
(agreement proved separately). -/
structure Camp (F : NF) (M : Tape.WeightPlan) (A : Finset Nat.Primes) where
  deck : Deck Fan.E
  board : Board deck F
  table : Table board ut
  kern : Price Site (Tariff.cold ℚ)
  price (i : ℕ) (v : Tape.Local F A) (n : ℕ) (p : board.Packet (.fin v.val)) :
    Price Site (tariff v.val.1 M i n p.1)
  landing (i : ℕ) (v : Tape.Local F A) (n : ℕ) (p : board.Packet (.fin v.val)) :
    Panel.Landing p.2 (hd := roomUnit_pos M i n) (price i v n p)

lemma rate_fast : Tendsto (fun i => rate (i+1) / rate i) atTop (𝓝 0) := by
  simp_rw [rate, ← Real.exp_sub]
  refine Real.tendsto_exp_atBot.comp ?_
  apply tendsto_atBot_mono (f := fun i : ℕ => -(i : ℝ))
  · intro i
    push_cast
    linarith
  · exact tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop

lemma rate_le_one (i : ℕ) : rate i ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

namespace Camp
variable {F M A} (c : Camp F M A)

abbrev Sample (v : Tape.Local F A) := TPM.Sample c.board ut (.fin v.val)

abbrev Watch (v : Tape.Local F A) :=
  Typical Tape.U (fun _ => c.table.mean (.fin v.val))

@[instance_reducible] def rhythm : C02.Rhythm (Tape.localWeight F A) where
  wt_pos v := Tape.weight_pos F v
  rate := rate
  pos := rate_pos
  fast := rate_fast
  Sample _ v := c.Watch v
  mean _ _ := (Typical.disintegration ..).choose

lemma disintegration (i : ℕ) (v : Tape.Local F A)
    (g : (Σ _ : ℕ, c.Sample v) → ℝ) (hg : Controlled Tape.U g) :
    Tendsto (fun n => (c.table.mean (.fin v.val)).avg (fun p => g ⟨n,p⟩))
      Tape.limFilter
      (𝓝 ((c.rhythm.mean i v).avg (fun j => limUnder j.f.toFilter g))) :=
  (Typical.disintegration ..).choose_spec g hg

abbrev pair (i : ℕ) (v : Tape.Local F A) (n : ℕ) (p : c.board.Packet (.fin v.val))
    (k : ℕ) : (world F M A i v).setup.Pair :=
  ⟨⟨⟨n,p.1⟩,k⟩, c.price i v n p⟩

def spec (i : ℕ) (v : Tape.Local F A) (j : c.Watch v) :
    Spec (world F M A i v).setup where
  u := j.f.bind fun b => b.2.f.bind fun p => uk.map (c.pair i v b.1 p)
  map := by
    apply Ultrafilter.coe_le_coe.mp
    intro S hS
    change ∀ᶠ b in j.f.toFilter, ∀ᶠ p in b.2.f.toFilter,
      ∀ᶠ k in uk, (⟨⟨b.1,p.1⟩,k⟩ : Coord) ∈ S
    have hs := eventually_ui (P := (· ∈ S)) |>.mp hS
    filter_upwards [j.tendsto_u.eventually hs] with b hb
    exact hb.filter_mono (congrArg Ultrafilter.toFilter b.2.fst).le

abbrev venue {τ : Type} (D : Decor τ) : Venue c.rhythm Coord D where
  w := world F M A
  spec := c.spec
  cold g := (D.quote c.kern g).unbotD 0

lemma eventually_spec (i : ℕ) (v : Tape.Local F A) (j : c.Watch v)
    (P : (world F M A i v).setup.Pair → Prop) :
    (∀ᶠ q in (c.spec i v j).u.toFilter, P q) ↔
      ∀ᶠ b in j.f.toFilter, ∀ᶠ p in b.2.f.toFilter, ∀ᶠ k in uk, P (c.pair i v b.1 p k) :=
  Iff.rfl

lemma eventually_spec_of_all (i : ℕ) (v : Tape.Local F A) (j : c.Watch v)
    (P : (world F M A i v).setup.Pair → Prop)
    (h : ∀ᶠ n in Tape.limFilter, ∀ s : c.Sample v,
      ∀ᶠ p in s.f.toFilter, ∀ᶠ k in uk, P (c.pair i v n p k)) :
    ∀ᶠ q in (c.spec i v j).u.toFilter, P q :=
  (c.eventually_spec ..).mpr ((j.tendsto_u.eventually h).mono fun b hb => hb b.2)

/-- Same as `(c.venue D).outer`, independent of decorations. -/
abbrev outer (i : ℕ) (v : Tape.Local F A) (j : c.rhythm.outer.Sample i v) :
    Spec (world F M A i v).setup :=
  Spec.mix j.val (fun p => c.spec i v p.2)

lemma eventually_outer (i : ℕ) (v : Tape.Local F A) (j : c.rhythm.outer.Sample i v)
    (P : (world F M A i v).setup.Pair → Prop)
    (h : ∀ᶠ n in Tape.limFilter, ∀ s : c.Sample v,
      ∀ᶠ p in s.f.toFilter, ∀ᶠ k in uk, P (c.pair i v n p k)) :
    ∀ᶠ q in (c.outer i v j).u.toFilter, P q := by
  change ∀ᶠ p in j.val.toFilter, ∀ᶠ q in (c.spec i v p.2).u.toFilter, P q
  exact Eventually.of_forall fun p => c.eventually_spec_of_all i v p.2 P h

end Camp
end OAI.NumberTheory.BSD.RADCOM.CT
