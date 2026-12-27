module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.EpochBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Active
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PrefixDefs

/-!
# The family budget

Strict exponential geometry at the parameter. Used for PCat delay estimates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
open BSD.Bound

/-- Family budget. Rate measures depth, roof measures time. -/
structure Bgt (I : Type) where
  u : I → ℝ
  rate : I → ℝ
  roof : I → ℝ
  one_le_rate (i) : 1 ≤ rate i
  one_le_roof (i) : 1 ≤ roof i
  rate_bound : ExpLin u rate
  roof_bound : Lin u roof

variable {I J : Type}

/-- Epoch PCat base, support on the given zone. -/
@[instance_reducible]
def Epoch.base (e : Epoch) (s : Finset ℝ) (b : Bgt I) : PBase e.R.W.arch I where
  u := b.u
  rate := b.rate
  roof := b.roof
  one_le_rate := b.one_le_rate
  one_le_roof := b.one_le_roof
  moderate_rate := b.rate_bound.moderate
  poly_roof := b.roof_bound.poly
  S _ := e.RS s
  closed _ := e.RS_closed s

namespace Bgt

@[instance_reducible]
def basic (u : I → ℝ) : Bgt I where
  u := u
  rate _ := 1
  roof _ := 1
  one_le_rate _ := le_rfl
  one_le_roof _ := le_rfl
  rate_bound := ExpLin.const _ _
  roof_bound := Lin.const _ _

abbrev spark := basic (fun _ : Unit => 0)

abbrev plasma := basic Motion.Place.cost

variable (b : Bgt I)

lemma rate_pos (i) : 0 < b.rate i := zero_lt_one.trans_le (b.one_le_rate _)

lemma roof_pos (i) : 0 < b.roof i := zero_lt_one.trans_le (b.one_le_roof _)



/-- Pull at a possibly increased parameter. -/
@[instance_reducible]
def pullTo (r : J → I) (u : J → ℝ) (hu : Lin u (fun j => b.u (r j))) : Bgt J where
  u := u
  rate j := b.rate (r j)
  roof j := b.roof (r j)
  one_le_rate _ := b.one_le_rate _
  one_le_roof _ := b.one_le_roof _
  rate_bound := (b.rate_bound.comp r).mono hu
  roof_bound := (b.roof_bound.comp r).mono hu

abbrev pull (r : J → I) : Bgt J :=
  b.pullTo r _ (Lin.refl _)

/-- Change of budget along a map of indices. -/
structure Change (b : Bgt I) (c : Bgt J) (r : J → I) : Prop where
  param : Lin c.u (fun j => b.u (r j))
  rate : ∃ K, 0 < K ∧ ∀ j, b.rate (r j) ≤ K * c.rate j
  roof : ∃ K, 0 < K ∧ ∀ j, b.roof (r j) ≤ K * c.roof j

lemma change_pullTo (r : J → I) (u : J → ℝ) (hu : Lin u (fun j => b.u (r j))) :
    b.Change (b.pullTo r u hu) r :=
  ⟨hu, ⟨1, zero_lt_one, fun _ => (one_mul _).ge⟩, ⟨1, zero_lt_one, fun _ => (one_mul _).ge⟩⟩

lemma change_pull (r : J → I) : b.Change (b.pull r) r :=
  b.change_pullTo ..

lemma change_id : b.Change b id := b.change_pull id

variable {b} {c : Bgt J} {r : J → I}


lemma Change.trans {K : Type} {d : Bgt K} {s : K → J}
    (h : b.Change c r) (g : c.Change d s) :
    b.Change d (fun k => r (s k)) := by
  refine ⟨g.param.trans (h.param.comp s), ?_, ?_⟩
  · obtain ⟨L,hL,h₁⟩ := h.rate
    obtain ⟨M,hM,h₂⟩ := g.rate
    exact ⟨_,mul_pos hL hM, fun k => (h₁ _).trans
      ((mul_le_mul_of_nonneg_left (h₂ _) hL.le).trans (mul_assoc ..).ge)⟩
  · obtain ⟨L,hL,h₁⟩ := h.roof
    obtain ⟨M,hM,h₂⟩ := g.roof
    exact ⟨_,mul_pos hL hM, fun k => (h₁ _).trans
      ((mul_le_mul_of_nonneg_left (h₂ _) hL.le).trans (mul_assoc ..).ge)⟩

lemma change_basic (u : I → ℝ) (h : Lin c.u (fun j => u (r j))) :
    (basic u).Change c r :=
  ⟨h, ⟨1, zero_lt_one, fun _ => (c.one_le_rate _).trans (one_mul _).ge⟩,
      ⟨1, zero_lt_one, fun _ => (c.one_le_roof _).trans (one_mul _).ge⟩⟩

lemma Change.can (h : b.Change c r) (e : Epoch) (s : Finset ℝ) :
    (e.base s b).CanReindex (e.base s c) r :=
  ⟨h.param.poly, fun _ => le_rfl, h.rate.imp (fun _ ht => ht.2), h.roof.imp (fun _ ht => ht.2)⟩


lemma change_point (b : Bgt I) (i : I) : b.Change spark (fun _ => i) :=
  ⟨Lin.const ..,
    ⟨_, b.rate_pos i, fun _ => (mul_one _).ge⟩,
    ⟨_, b.roof_pos i, fun _ => (mul_one _).ge⟩⟩

instance (e : Epoch) (s : Finset ℝ) (u : I → ℝ) :
    (e.base s (basic u)).Simple := ⟨⟨1, fun _ => le_rfl⟩, ⟨1, fun _ => le_rfl⟩⟩

/-- Two docking regimes for qualitative stars. -/
def Orb (b : Bgt I) (k : I → Docking) : Prop :=
  (∃ k₀, k = fun _ => k₀) ∨
  ∃ p : I → Motion.Place, Lin b.u (fun i => (p i).cost) ∧ k = fun i => Docking.plate (p i)

lemma orb_const (b : Bgt I) (k₀) : b.Orb (fun _ => k₀) := .inl ⟨_,rfl⟩

lemma orb_plasma : plasma.Orb Docking.plate := .inr ⟨id, Lin.refl _, rfl⟩

variable {k : I → Docking}

lemma Orb.reindex (h : b.Orb k) (hr : b.Change c r) : c.Orb (fun j => k (r j)) := by
  rcases h with ⟨k,rfl⟩ | ⟨p,hp,rfl⟩
  · exact orb_const _ _
  · exact .inr ⟨_, (hp.comp r).mono hr.param, rfl⟩

lemma Orb.logLen (h : b.Orb k) (x : ℝ) : Lin b.u (fun i => (k i).logLen x) := by

  rcases h with ⟨k,rfl⟩ | ⟨p,hp,rfl⟩
  · exact Lin.const ..
  · exact hp.of_le fun i => (p i).abs_logLen.le.trans (le_abs_self _)

lemma Orb.scale (h : b.Orb k) (x : ℝ) : ExpLin b.u (fun i => (k i).scale x) := by
  simpa only [Docking.exp_logLen] using (h.logLen x).exp

end Bgt
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
