module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Blades
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Painting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Silence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol.Bridge.BridgeMasks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.DivTable.Estimates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth

/-!
# Letters on one bridge

A letter is an ordered product of three jet masks. These operators

* admit the fee times 3;
* sum to one;
* admit a cheaper fee after aggregating along fibers to a dividing level;
* are silent where a close but different companion is present.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns

open Interp Common P2 Classical

local notation "Ω" => AlgebraicClosure ℚ

/-- Boolean restriction (insensitive to choice of decidability). -/
def keep {A : Type*} [Zero A] (p : Prop) (a : A) : A := if p then a else 0

variable {A : Type*} [Zero A] {p : Prop}

lemma keep_yes (h : p) (a : A) : keep p a = a := _root_.ite_eq_left h

lemma keep_no (h : ¬ p) (a : A) : keep p a = 0 := _root_.ite_eq_right h

/-- Level and scale for the jet masks. -/
structure Round where
  n : ℕ+
  w : ℚ
  pos : 0 < w

def Round.lower (r : Round) (m : ℕ+) : Round := { r with n := m }

/-- One leg: bridge with logarithms. -/
structure Leg (Y : GS ℚ) where
  δ : Y.pts Ω
  G : GBridge Y δ
  arc : Arc Y δ

namespace Leg

variable {Y : GS ℚ} (L : Leg Y) (r : Round)

abbrev B := L.G.B

abbrev arena := L.B.bridge r.n r.w r.pos

abbrev Index (e : Entry) := L.B.Index e r.n
abbrev Good (s : Bool) := (L.arena r).E s

abbrev Letter := Σ s, (L.Good r s) × (L.Index r .last)

variable (R : Realization) (x : ℝ)

def player : (L.arena r).Player R x := ⟨0⟩

abbrev fee := (L.arena r).fee

def price := L.fee r + L.fee r + L.fee r


lemma nonneg : 0 ≤ L.price r :=
  let h := (L.arena r).fee_nonneg
  add_nonneg (add_nonneg h h) h

variable [R.World]

def op : L.Letter r → Op (R.sWire x)
  | ⟨s, i, j⟩ => let p := L.player r R x; p.a s i.val * p.b j * p.c s

lemma sum_op : ∑ l, L.op r R x l = 1 := by
  rw [Fintype.sum_sigma]
  simp_rw [Fintype.sum_prod_type]
  exact (L.player r R x).sum_a_b_c

lemma admits (l) : (L.op r R x l).Admits (L.price r) :=
  let p := L.player r R x
  ((p.a_admits ..).mul (p.b_admits ..)).mul (p.c_admits ..)

/-- Division point. -/
def point : L.Letter r → Y.pts Ω
  | ⟨_, i, j⟩ => L.G.div.divPoint j - L.G.div.divPoint i.val

variable {a : Shape} (M : OneMotive Y a)

section
variable [Y.IsSemiAV]

def shade : L.Letter r → Sector (M.shape → ℤ)
  | ⟨_, i, j⟩ => L.arc.index M L.G j - L.arc.index M L.G i.val

lemma tracks (l) : Tracks M L.arc r.n (L.point r l) (L.shade r M l) :=
  (L.arc.tracks_last M L.G _).sub (L.arc.tracks_first M L.G _ l.2.1.property)

end

variable {m : ℕ+} (h : (m : ℕ) ∣ r.n)

def downGood {s} (i : L.Good r s) : L.Good (r.lower m) s :=
  ⟨DivTable.Index.down h i.val, i.property⟩

def downIndex {e} (i : L.Index r e) : L.Index (r.lower m) e :=
  DivTable.Index.down h i

def down : L.Letter r → L.Letter (r.lower m)
  | ⟨s,i,j⟩ => ⟨s,L.downGood r h i,L.downIndex r h j⟩

lemma point_down : ∀ l,
    L.point (r.lower m) (L.down r h l) = ((r.n : ℕ) / m) • L.point r l := by
  rintro ⟨s,i,j⟩
  change L.G.div.divPoint (DivTable.Index.down h j) -
    L.G.div.divPoint (DivTable.Index.down h i.val) =
    ((r.n : ℕ) / m) • (L.G.div.divPoint j - L.G.div.divPoint i.val)
  rw [Division.divPoint_down, Division.divPoint_down, smul_sub]

abbrev table (e) := (L.B.table e).table L.B.S r.n r.w

lemma admits_down {e} (s : Set (L.Index (r.lower m) e)) :
    (R.mask x (L.player r R x).slot (L.table r e) (L.downIndex r h ⁻¹' s)).Admits
      (L.fee (r.lower m)) :=
  R.mask_admits_of_pays x _ (L.player r R x).fit
    ⟨(L.B.admissible r.n r.w r.pos e).valid,(L.arena (r.lower m)).fee_nonneg,
      L.B.affordable_down _ _ r.pos _ h _⟩

include h in
lemma c_down (s : Bool) : ((L.player r R x).c s).Admits (L.fee (r.lower m)) :=
  L.admits_down r R x h (e := .middle) {i | L.B.select i.base = s}

lemma a_down (s) (a : L.Good (r.lower m) s) :
    (∑ i, keep (L.downGood r h i = a) ((L.player r R x).a s i.val)).Admits
      (L.fee (r.lower m)) := by
  let p := L.player r R x
  let q : L.Index r (.first s) → Bool := fun i => decide (L.downIndex r h i = a.val)
  have set : {i | q i} = L.downIndex r h ⁻¹' {a.val} := by ext; simp [q]
  suffices ∑ i, keep (L.downGood r h i = a) (p.a s i.val) =
      ∑ i, ((q i).toNat : ℤ) • p.a s i by
    erw [this,p.bit_a s q,set]
    exact L.admits_down r R x h _
  refine Fintype.sum_of_injective (fun i : L.Good r s => i.val) Subtype.val_injective _ _ ?_ ?_
  · intro i hi
    have : L.downIndex r h i ≠ a.val := fun he =>
      hi ⟨⟨i, show L.downIndex r h i ∈ _ from he.symm ▸ a.property⟩,rfl⟩
    simp [q,this]
  · intro i
    have he : L.downIndex r h i.val = a.val ↔ L.downGood r h i = a :=
      ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
    by_cases hi : L.downGood r h i = a <;> simp [q,he,keep,hi]

lemma b_down (b : L.Index (r.lower m) .last) :
    (∑ j, keep (L.downIndex r h j = b) ((L.player r R x).b j)).Admits
      (L.fee (r.lower m)) := by
  let p := L.player r R x
  let q : L.Index r .last → Bool := fun j => decide (L.downIndex r h j = b)
  have set : {i | q i} = L.downIndex r h ⁻¹' {b} := by ext; simp [q]
  suffices ∑ j, keep (L.downIndex r h j = b) (p.b j) = ∑ j, ((q j).toNat : ℤ) • p.b j by
    erw [this,p.bit_b q,set]
    exact L.admits_down r R x h _
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : L.downIndex r h j = b <;> simp [q,keep,hj]

lemma bucket (l : L.Letter (r.lower m)) :
    (∑ j, keep (L.down r h j = l) (L.op r R x j)).Admits (L.price (r.lower m)) := by
  obtain ⟨s,a,b⟩ := l
  rw [Fintype.sum_sigma,Fintype.sum_eq_single s]
  swap
  · intro u hu
    exact Finset.sum_eq_zero fun _ _ => keep_no (fun he => hu (congrArg Sigma.fst he)) _
  have ha := L.a_down r R x h s a
  have hb := L.b_down r R x h b
  have hc := L.c_down r R x h s
  refine Eq.mpr (congrArg (fun x : Op (R.sWire _) => x.Admits (L.price (r.lower m))) ?_)
    ((ha.mul hb).mul hc)
  rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : L.downGood r h i = a <;> by_cases hj : L.downIndex r h j = b <;>
    simp [down,op,keep,hi,hj]

variable (v : Place ℚ) (d : ℝ)

/-- The letter has a better companion at z. -/
def Cut (z : AbsPlace) : L.Letter r → Prop
  | ⟨s,i,j⟩ =>
    ∃ k, k ≠ j ∧ (L.table r (.first s)).Collides z.abs i.val
      ((L.table r .last).pt k) ((L.table r .last).dep k) d

/-- Assign a clopen "death" zone to each letter. -/
structure Clash where
  dead : L.Letter r → Zone v
  cut (l y) : y ∈ dead l → L.Cut r d y.val l

lemma silent (D : L.Clash r v d) (l) : Silent d (L.price r)
    (scalar _ (flag (D.dead l)) * fixed v (L.op r R x l)) := by
  obtain ⟨s,i,j⟩ := l
  let U := D.dead ⟨s,i,j⟩
  let p := L.player r R x
  have hc := Paid.fixed v (p.c_admits s)
  change Silent d (L.price r)
    (scalar _ (flag U) * fixed v (p.a s i.val * p.b j * p.c s))
  rw [map_mul, ← mul_assoc]
  refine Silent.mul ⟨(Paid.fixed v ((p.a_admits ..).mul (p.b_admits ..))).weight _,?_⟩ hc
  intro _ S T hm hd
  have ha := (L.arena r).admA s
  have hb := (L.arena r).admB
  refine (R.mask_collision x p.slot p.fit ha hb hm ?_).2
  intro y _
  rw [scalar_mul]
  by_cases h : y ∈ U
  · rw [flag_in h,one_smul]
    refine ⟨{i.val},{j},rfl,?_⟩
    rintro _ rfl
    obtain ⟨k,ne,hk⟩ := D.cut _ y h
    exact ⟨k,ne,hk.mono (hd y)⟩
  · exact ⟨∅,∅,by rw [flag_out h, zero_smul, R.mask_empty x p.slot p.fit ha.valid, zero_mul],
      fun _ hi => hi.elim⟩

private lemma cut_of_close (hd : 0 ≤ d)
    {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsAlgClosed K] [Algebra ℚ K]
    [RegularField K]
    (z : AbsPlace) (σ : Ω →ₐ[ℚ] K) (hz : ∀ x, ‖σ x‖ = z.abs x)
    (hw : ∀ e, (L.B.table e).Windows L.B.S r.n σ.toRingHom L.B.M (L.B.cost r.n (.inl z)))
    {H : ℝ} {P : Y.pts K → Prop} (hc : L.G.Close σ z r.n H P)
    (hH : constant L.B.M * (L.B.cost r.n (.inl z) + d / r.w) < H)
    (l) (bad : ¬ P (Y.mapPts σ (L.point r l))) :
    L.Cut r d z l := by
  obtain ⟨s,i,j⟩ := l
  obtain ⟨k,hk,hp⟩ := hc s i.val i.property
  refine ⟨k,?_,?_⟩
  · rintro rfl; exact bad hp
  · exact ((hw _).criteria L.B.branch (L.B.paired _) r.pos _ hz).collision
      hk (L.B.lt _ _ _ i.property) hd hH

/-- The strength H for collision criteria, when we know the
cost at focus is ≤ c. -/
def Strong (c H : ℝ) : Prop :=
  constant L.B.M * (c + d / r.w) < H

lemma strong_mono {c H b : ℝ} (h : L.Strong r d c H) (hb : b ≤ c) :
    L.Strong r d b H :=
  lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (add_le_add_left hb _) (constant_pos _).le)
    h

lemma cut_arch [Y.IsSemiAV] (hd : 0 ≤ d)
    (z : AbsPlace) (hz : z.base = .infinite ratInf)
    (γ : ArchSector) (hγ : ∀ x, ‖γ.emb x‖ = z.abs x)
    {c H : ℝ} (hc : L.G.ArchFocus γ.emb (L.arc.z γ) c H)
    (h : L.Strong r d c H)
    (l) (bad : L.shade r M l γ ≠ 0) :
    L.Cut r d z l := by
  obtain ⟨hb,hh⟩ := hc.2 z hγ
  rw [← L.G.B.cost_arch r.n z hz] at hb
  refine L.cut_of_close r d hd z γ.emb hγ
    (fun e => (L.B.windows e _).arch _ _ hγ) (hh _) (L.strong_mono r d h hb) l ?_
  obtain ⟨s,i,j⟩ := l
  intro hp
  apply bad
  change L.arc.index M L.G j γ - L.arc.index M L.G i.val γ = 0
  rw [Arc.index_apply, Arc.index_apply, L.arc.label_hit _ _ _ i.property hp, sub_self]

lemma cost_unit (z : AbsPlace) (hu : z.abs r.n = 1) :
    L.B.cost r.n (.inl z) = L.B.b (.inl z) := by
  rw [Stand.cost, levelCost, Pole.add_apply, Pole.smul_apply, Pole.negPart_apply,
    Pole.growth_inl, hu, Real.log_one]
  simp

lemma cut_fin (hd : 0 ≤ d)
    {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsAlgClosed K] [Algebra ℚ K]
    (z : AbsPlace) (σ : Ω →ₐ[ℚ] K) (hz : ∀ x, ‖σ x‖ = z.abs x)
    (hu : ‖((r.n : ℕ) : K)‖ = 1)
    {c H : ℝ} {U : Set (Y.pts K)} (hc : L.G.FinFocus σ U c H)
    (h : L.Strong r d c H)
    (l) (bad : Y.mapPts σ (L.point r l) ∉ U) :
    L.Cut r d z l := by
  obtain ⟨hb,hh⟩ := hc z hz
  have hu' : z.abs r.n = 1 := by rw [← hz,map_natCast]; exact hu
  change L.B.b _ ≤ c at hb
  rw [← L.cost_unit r z hu'] at hb
  exact L.cut_of_close r d hd z σ hz
    (fun e => (L.B.windows e _).finite _ _ hz) (hh _ hu) (L.strong_mono r d h hb) l bad

end Leg
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns
