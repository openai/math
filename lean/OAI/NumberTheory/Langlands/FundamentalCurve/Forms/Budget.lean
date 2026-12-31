module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Charges
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Short
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.EllPointBasic

/-!
# Bills

Paper 2 fc:fm:bill, and variant fc:standard:unit-bill.
One `Budget` (with valid cost catalog) can certify a whole billed list, ordinary
or relative. It specifies uniform bounds, a finite set of bill atoms, and a cost
for dominance. Allowing boundedly many atoms drawn from a finite set is equivalent
to allowing finite partition of the list. This formulation needs no reference
to a particular indexing set, convenient in particular for billed tails.

Unit bills ask in addition for a special witness trivializing by unit coordinates
and pricing each ratio by a single catalog pair. Such witnesses by themselves
as in fc:standard:unit-bill already allow giving the ordinary certificates too
(by the sum inequality over the ratios, costs adjusted by bounded arity). `UnitCost`
doesn't partition by masks explicitly: across a list we can make additional finite
partitions to fix the finitely many mask choices for each ratio.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open CategoryTheory

variable {k : Type} [Field k] [Points k]

/-- Uniform budget for bills. -/
@[ext]
structure Budget (R : CommAlgCat.{0} k) where
  cost : Cost R
  atoms : Set (Σ n, BillAtom k n)
  finite : atoms.Finite
  bound : ℝ
  nonneg : 0 ≤ bound
  length : ℕ

namespace Budget

variable {R S R' S' : CommAlgCat.{0} k}

/-- Power priced by catalog witnesses. -/
def Power (c : Cost R) (f : R ⟶ S) (v : S) (t : ℝ) : Prop :=
  ∃ (a b : R) (p : ℝ) (e : ℕ), (a, p) ∈ c.entries ∧ (b, p) ∈ c.entries ∧
    IsUnit (f b) ∧ 0 < e ∧ f a = f b * v ^ e ∧ p / (e : ℝ) ≤ c.bound * t

/-- Witness with normalized unit coordinates. -/
def UnitCost (c : Cost R) {n : ℕ} (a : BillAtom k n) (f : R ⟶ S) (p : Phi S) (t : ℝ) : Prop :=
  ∃ u, a.Coord (𝟙 S) p u ∧ u none = 1 ∧
    ∀ i : Fin n, IsUnit (u (some i)) ∧ Power c f (u (some i)) t

/-- Witnesses paying the coordinates of an atom. -/
structure CoordCost (c : Cost R) {n : ℕ} (a : BillAtom k n) (f : R ⟶ S)
    (d : Deco S) (p : Phi S) (t : ℝ) : Prop where
  cov : ∃ u, ∃ h : a.Coord d.mer p u,
    c.Covers (f ≫ d.mer) (Trop.of_tuple k u h.spans) t
  unitCost : d.unitBills → UnitCost c a f p t

/-- Allowed summand. -/
def Allows (b : Budget R) (f : R ⟶ S) (d : Deco S) (t : ℝ) (p : Phi S) : Prop :=
  ∃ (n : ℕ) (a : BillAtom k n) (z : LCQ S) (m : ℕ) (p' : Phi S),
    ⟨n, a⟩ ∈ b.atoms ∧ ‖z‖ ≤ b.bound ∧ 0 < m ∧ CoordCost b.cost a f d p' ((m * t)^2) ∧
    p = z • ((m : ℚ)⁻¹ • p')

/-- Payment at nonnegative tolerance t. -/
def Pays (b : Budget R) (f : R ⟶ S) (d : Deco S) (p : Phi S) (t : ℝ) : Prop :=
  0 ≤ t ∧ Short (b.Allows f d t) b.length p

/-- Valid budget. -/
def Valid (b : Budget R) (d : Deco R) : Prop := b.cost.Valid d

/-- Base change. -/
def map (b : Budget R) (g : R ⟶ R') : Budget R' :=
  ⟨b.cost.map g, b.atoms, b.finite, b.bound, b.nonneg, b.length⟩

instance : PartialOrder (Budget R) where
  le b b' := b.cost ≤ b'.cost ∧ b.atoms ⊆ b'.atoms ∧ b.bound ≤ b'.bound ∧ b.length ≤ b'.length
  le_refl _ := ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h j :=
    ⟨h.1.trans j.1, h.2.1.trans j.2.1, h.2.2.1.trans j.2.2.1, h.2.2.2.trans j.2.2.2⟩
  le_antisymm _ _ h j := Budget.ext (le_antisymm h.1 j.1) (le_antisymm h.2.1 j.2.1)
    (le_antisymm h.2.2.1 j.2.2.1) (le_antisymm h.2.2.2 j.2.2.2)

instance : OrderBot (Budget R) where
  bot := ⟨⊥, ∅, Set.finite_empty, 0, le_rfl, 0⟩
  bot_le b := ⟨bot_le, Set.empty_subset _, b.nonneg, Nat.zero_le _⟩

/-- Combined budget for a sum. -/
def merge (b b' : Budget R) : Budget R :=
  ⟨b.cost ⊔ b'.cost, b.atoms ∪ b'.atoms, b.finite.union b'.finite,
    max b.bound b'.bound, b.nonneg.trans (le_max_left ..), b.length + b'.length⟩

theorem le_merge_left (b b' : Budget R) : b ≤ b.merge b' :=
  ⟨le_sup_left, Set.subset_union_left, le_max_left .., Nat.le_add_right ..⟩

theorem le_merge_right (b b' : Budget R) : b' ≤ b.merge b' :=
  ⟨le_sup_right, Set.subset_union_right, le_max_right .., Nat.le_add_left ..⟩

/-- Scale the bound. -/
def scale (b : Budget R) (r : ℝ) : Budget R :=
  { b with bound := |r| * b.bound, nonneg := mul_nonneg (abs_nonneg _) b.nonneg }

/-- Rotate. -/
def turn (b : Budget R) : Budget R :=
  { b with
    atoms := (fun p => ⟨p.1, p.2.turn⟩) '' b.atoms
    finite := b.finite.image _ }

variable {b b' : Budget R}

theorem valid_bot (d : Deco R) : (⊥ : Budget R).Valid d := Cost.valid_bot d

section
variable {d : Deco R}

theorem Valid.map (hb : b.Valid d) {d' : Deco R'} {g : R ⟶ R'} (hg : d.Hom d' g) :
    (b.map g).Valid d' := Cost.Valid.map hb hg

theorem Valid.merge (hb : b.Valid d) (hb' : b'.Valid d) :
    (b.merge b').Valid d := Cost.Valid.sup hb hb'

theorem Valid.scale (hb : b.Valid d) (r) : (b.scale r).Valid d := hb
theorem Valid.turn (hb : b.Valid d) : b.turn.Valid d := hb
end

@[simp]
theorem map_id (b : Budget R) : b.map (𝟙 R) = b :=
  Budget.ext b.cost.map_id rfl rfl rfl

theorem map_comp (b : Budget R) (g : R ⟶ R') (j : R' ⟶ S') :
    (b.map g).map j = b.map (g ≫ j) :=
  Budget.ext (b.cost.map_comp g j) rfl rfl rfl

theorem map_mono (g : R ⟶ R') : Monotone (fun b : Budget R => b.map g) :=
  fun _ _ h => ⟨Cost.map_mono g h.1, h.2⟩

variable {f : R ⟶ S} {f' : R' ⟶ S'} {d : Deco S} {d' : Deco S'}
variable {c c' : Cost R} {n : ℕ} {a : BillAtom k n} {t t' : ℝ}
variable {p p' : Phi S} {v : S}

theorem CoordCost.mono (h : CoordCost c a f d p t) (hc : c ≤ c') (ht : t ≤ t') :
    CoordCost c' a f d p t' where
  cov := by
    obtain ⟨_, hcoord, hcov⟩ := h.cov
    exact ⟨_, hcoord, (hcov.mono hc).le le_rfl ht⟩
  unitCost hh := by
    obtain ⟨_, _, hcov⟩ := h.cov
    obtain ⟨_, hu, h1, hpow⟩ := h.unitCost hh
    refine ⟨_, hu, h1, fun i => ?_⟩
    obtain ⟨hv, _, _, _, _, hx, hy, hy', he, eqn, hcost⟩ := hpow i
    exact ⟨hv, _, _, _, _, hc.1 hx, hc.1 hy, hy', he, eqn,
      hcost.trans (mul_le_mul hc.2 ht hcov.1 c'.nonneg)⟩

theorem Allows.mono (h : b.Allows f d t p) (hb : b ≤ b') (ht : 0 ≤ t) (htt : t ≤ t') :
    b'.Allows f d t' p := by
  obtain ⟨_, _, _, _, _, ha, hz, hm, hp, eqn⟩ := h
  refine ⟨_, _, _, _, _, hb.2.1 ha, hz.trans hb.2.2.1, hm, hp.mono hb.1 ?_, eqn⟩
  exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) ht)
    (mul_le_mul_of_nonneg_left htt (Nat.cast_nonneg _)) _

theorem Pays.mono (h : b.Pays f d p t) (hb : b ≤ b') : b'.Pays f d p t :=
  ⟨h.1, (h.2.mono fun _ hx => hx.mono hb h.1 le_rfl).weaken hb.2.2.2⟩

theorem Pays.le (h : b.Pays f d p t) (ht : t ≤ t') : b.Pays f d p t' :=
  ⟨h.1.trans ht, h.2.mono fun _ hx => hx.mono le_rfl h.1 ht⟩

theorem Pays.zero (ht : 0 ≤ t) : b.Pays f d 0 t := ⟨ht, .zero⟩

theorem Pays.add (h : b.Pays f d p t) (h' : b'.Pays f d p' t) :
    (b.merge b').Pays f d (p + p') t :=
  ⟨h.1, (h.2.mono fun _ hx => hx.mono (le_merge_left b b') h.1 le_rfl).add
    (h'.2.mono fun _ hx => hx.mono (le_merge_right b b') h'.1 le_rfl)⟩

variable {g : R ⟶ R'} {j : S ⟶ S'}

omit [Points k] in
theorem Power.map (h : Power c f v t) (comm : f ≫ j = g ≫ f') :
    Power (c.map g) f' (j v) t := by
  have com x : j.hom (f x) = f' (g x) := congrArg (fun z : R ⟶ S' => z x) comm
  obtain ⟨x, y, p, e, hx, hy, hy', he, eqn, hcost⟩ := h
  refine ⟨g x, g y, p, e, ⟨_, hx, rfl⟩, ⟨_, hy, rfl⟩, ?_, he, ?_, hcost⟩
  · rw [← com]; exact hy'.map _
  · rw [← com, ← com, eqn, map_mul, map_pow]

theorem CoordCost.map (h : CoordCost c a f d p t)
    (comm : f ≫ j = g ≫ f') (hj : d.Hom d' j) :
    CoordCost (c.map g) a f' d' (Phi.map j p) t where
  cov := by
    obtain ⟨_, hcoord, hcov⟩ := h.cov
    refine ⟨_, hcoord.map j hj.merMap hj.mer_merMap, ?_⟩
    have com : (f ≫ d.mer) ≫ hj.merMap = g ≫ f' ≫ d'.mer := by
      rw [Category.assoc, hj.mer_merMap, ← Category.assoc, comm, Category.assoc]
    simpa only [Trop.map_of_tuple] using! hcov.map _ _ com
  unitCost h' := by
    obtain ⟨u, hcoord, h1, hpow⟩ := h.unitCost (hj.unitBills h')
    refine ⟨_, hcoord.push j, ?_, fun i => ⟨(hpow i).1.map j.hom, (hpow i).2.map comm⟩⟩
    exact (congrArg _ h1).trans (map_one j.hom)

theorem Allows.map (h : b.Allows f d t p)
    (comm : f ≫ j = g ≫ f') (hj : d.Hom d' j) :
    (b.map g).Allows f' d' t (Phi.map j p) := by
  obtain ⟨_, _, _, _, _, ha, hz, hm, hp, rfl⟩ := h
  rw [Phi.map_lcq_smul, map_smul]
  exact ⟨_, _, _, _, _, ha, (LCQ.norm_map_le ..).trans hz, hm, hp.map comm hj, rfl⟩

theorem Pays.map (h : b.Pays f d p t)
    (comm : f ≫ j = g ≫ f') (hj : d.Hom d' j) :
    (b.map g).Pays f' d' (Phi.map j p) t :=
  ⟨h.1, h.2.map _ (fun _ hx => hx.map comm hj)⟩

theorem Pays.post (h : b.Pays f d p t) (hj : d.Hom d' j) :
    b.Pays (f ≫ j) d' (Phi.map j p) t := by
  rw [← b.map_id]
  exact h.map rfl hj

theorem Pays.neg (h : b.Pays f d p t) : b.Pays f d (-p) t := by
  refine ⟨h.1, h.2.map (-AddMonoidHom.id (Phi S)) ?_⟩
  rintro _ ⟨_, _, z, _, _, ha, hz, hm, hp, rfl⟩
  exact ⟨_, _, -z, _, _, ha, by rwa [norm_neg], hm, hp, (neg_smul ..).symm⟩

theorem Allows.scale (h : b.Allows f d t p) (x : LCQ S) {r : ℝ} (hx : ‖x‖ ≤ r) :
    (b.scale r).Allows f d t (x • p) := by
  obtain ⟨_, _, z, _, _, ha, hz, hm, hp, rfl⟩ := h
  refine ⟨_, _, x * z, _, _, ha, ?_, hm, hp, (mul_smul ..).symm⟩
  exact (norm_mul_le ..).trans
    (mul_le_mul (hx.trans (le_abs_self r)) hz (norm_nonneg _) (abs_nonneg _))

theorem Pays.scale (h : b.Pays f d p t) (x : LCQ S) {r : ℝ} (hx : ‖x‖ ≤ r) :
    (b.scale r).Pays f d (x • p) t :=
  ⟨h.1, h.2.map (DistribSMul.toAddMonoidHom (Phi S) x)
    fun _ hh => hh.scale x hx⟩

theorem CoordCost.turn (h : CoordCost c a f d p t) :
    CoordCost c a.turn f d (Phi.i p) t where
  cov := by
    obtain ⟨_, hcoord, hcov⟩ := h.cov
    exact ⟨_, hcoord.turn, hcov⟩
  unitCost h' := by
    obtain ⟨_, hcoord, h1, hpow⟩ := h.unitCost h'
    exact ⟨_, hcoord.turn, h1, hpow⟩

theorem Allows.turn (h : b.Allows f d t p) : b.turn.Allows f d t (Phi.i p) := by
  obtain ⟨_, a, _, _, _, ha, hz, hm, hp, rfl⟩ := h
  rw [Phi.i_lcq_smul, map_smul]
  exact ⟨_, a.turn, _, _, _, ⟨_, ha, rfl⟩, hz, hm, hp.turn, rfl⟩

theorem Pays.turn (h : b.Pays f d p t) : b.turn.Pays f d (Phi.i p) t :=
  ⟨h.1, h.2.map Phi.i fun _ hh => hh.turn⟩

end Budget
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
