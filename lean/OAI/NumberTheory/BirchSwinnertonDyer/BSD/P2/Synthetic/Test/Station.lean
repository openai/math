module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Test.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Metric

/-!
# Rank completeness

Operators on finite blocks; extension by identities; one ambient test.
Given compatible views, we have support rings and rank completeness.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Synthetic.Test
open _root_.CategoryTheory CategoryTheory Limits SharedCat MonoidalCategory Log

attribute [local instance 2000] Preorder.smallCategory

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C]
  [MonoidalCategory C] [TensorExact C]
variable {W : Wire C} {f : ℝ} {A I J K : Type}

attribute [-simp] End.one_def End.mul_def

variable [SymmetricCategory C]
section
variable [Finite I] [Finite J] [Finite K]

omit [Length C]

abbrev take (W : Wire C) (i : I ↪ J) :
    power W J ≅ power W I ⊗ power W (tensorPi.Rest i) :=
  tensorPi.take i (fun _ => W.obj Pole.H)

/-- Extension by identities. -/
def inflate (i : I ↪ J) (x : End (power W I)) : End (power W J) :=
  End.coeEnd ((take W i).hom ≫ x.coeHom ▷ _ ≫ (take W i).inv)

@[reassoc] lemma inflate_take (i : I ↪ J) (x : End (power W I)) :
    (inflate i x).coeHom ≫ (take W i).hom = (take W i).hom ≫ x.coeHom ▷ _ := by
  simp [inflate]

lemma inflate_take_post (i : I ↪ J) (x : End (power W I)) {X : C}
    (g : power W (tensorPi.Rest i) ⟶ X) :
    (inflate i x).coeHom ≫ (take W i).hom ≫ _ ◁ g =
      ((take W i).hom ≫ _ ◁ g) ≫ x.coeHom ▷ _ := by
  rw [inflate_take_assoc, Category.assoc, whisker_exchange]

lemma inflate_trans (i : I ↪ J) (j : J ↪ K) (x : End (power W I)) :
    inflate (i.trans j) x = inflate j (inflate i x) := by
  let g := tensorPi.restTransIso i j (fun _ => W.obj Pole.H)
  apply End.coeHom_injective
  rw [← cancel_mono ((take W (i.trans j)).hom ≫ _ ◁ g.hom), inflate_take_post]
  erw [← tensorPi.take_trans]
  rw [inflate_take_assoc]
  rw [Category.assoc, Category.assoc]
  erw [← comp_whiskerRight_assoc, inflate_take, comp_whiskerRight_assoc (take W i).hom,
    associator_naturality_left]
  rfl

abbrev byTwo (W : Wire C) (e : (I ⊕ J) ≃ K) : power W K ≅ power W I ⊗ power W J :=
  tensorPi.byTwo e (fun _ => W.obj Pole.H)

variable (e : (I ⊕ J) ≃ K) (x : End (power W I)) (y : End (power W J))

@[reassoc]
lemma inflate_byTwo_l :
    (inflate (lhs e) x).coeHom ≫ (byTwo W e).hom = (byTwo W e).hom ≫ x.coeHom ▷ _ := by
  erw [tensorPi.byTwo_eq]
  exact inflate_take_post ..

@[reassoc]
lemma inflate_byTwo_r :
    (inflate (rhs e) y).coeHom ≫ (byTwo W e).hom = (byTwo W e).hom ≫ _ ◁ y.coeHom := by
  rw [← cancel_mono (β_ _ _).hom, Category.assoc, Category.assoc,
    BraidedCategory.braiding_naturality_right, ← Category.assoc (byTwo W e).hom]
  erw [tensorPi.byTwo_braiding]
  exact inflate_byTwo_l ((Equiv.sumComm _ _).trans e) ..

lemma join_eq :
    join e x y = inflate (lhs e) x * inflate (rhs e) y := by
  apply End.coeHom_injective
  rw [End.coeHom_mul]
  change (byTwo W e).hom ≫ _ ≫ (byTwo W e).inv = _
  rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc, inflate_byTwo_l,
    inflate_byTwo_r_assoc, tensorHom_def']
  rfl

lemma inflate_comm :
    Commute (inflate (lhs e) x) (inflate (rhs e) y) := by
  apply End.coeHom_injective
  rw [End.coeHom_mul, End.coeHom_mul, ← cancel_mono (byTwo W e).hom, Category.assoc,
    Category.assoc, inflate_byTwo_l, inflate_byTwo_r, inflate_byTwo_l_assoc,
    inflate_byTwo_r_assoc, whisker_exchange]
end

variable [Finite I] [Finite J] [Finite K]

lemma Keeps.inflate' {x : End (power W I)} (hx : Keeps x) (i : I ↪ J) :
    Keeps (inflate i x) := by
  intro u
  let r : tensorPi.Rest i → J := Subtype.val
  let b : coeff u ≅ coeff (u ∘ i) ⊗ coeff (u ∘ r) :=
    tensorPi.take i (fun j => (u j).wire.obj Pole.H)
  obtain ⟨y, hy⟩ := hx (u ∘ i)
  have hb : mixInc u _ ≫ (take W i).hom =
      b.hom ≫ (mixInc (u ∘ i) _ ⊗ₘ mixInc (u ∘ r) _) :=
    tensorPi.take_naturality i (fun j => (u j).inc.app Pole.H)
  refine ⟨End.coeEnd (b.hom ≫ y.coeHom ▷ _ ≫ b.inv), ?_⟩
  rw [← cancel_mono (take W i).hom, Category.assoc, inflate_take,
    ← Category.assoc, hb, Category.assoc, Category.assoc, hb,
    End.coeHom_coeEnd, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← tensorHom_id, ← tensorHom_id y.coeHom, tensorHom_comp_tensorHom, hy,
    tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]

/-- The finite-support operator ring. -/
def operators (W : Wire C) (I : Type) [Finite I] : Subring (End (power W I)) where
  carrier := {x | Keeps x}
  zero_mem' := fun _ => ⟨0, by simp⟩
  one_mem' := fun _ => ⟨1, by simp⟩
  mul_mem' hx hy u := by
    obtain ⟨a, ha⟩ := hx u
    obtain ⟨b, hb⟩ := hy u
    exact ⟨a * b, by rw [End.coeHom_mul, End.coeHom_mul, ← Category.assoc, hb,
      Category.assoc, ha, Category.assoc]⟩
  add_mem' hx hy u := by
    obtain ⟨a, ha⟩ := hx u
    obtain ⟨b, hb⟩ := hy u
    exact ⟨a + b, by simp [Preadditive.comp_add, Preadditive.add_comp, ha, hb]⟩
  neg_mem' hx u := by
    obtain ⟨a, ha⟩ := hx u
    exact ⟨-a, by simp [ha]⟩

variable {D : Type*} [Category* D] [Abelian D] [Length D] {B : Box A Pole.H ⥤ D}

/-- Spectator functors and coherent actions. -/
structure Station (W : Wire C) (f : ℝ) (B : Box A Pole.H ⥤ D) where
  view {I : Type} [Finite I] (k : I ↪ A) : View W f B k
  coh {I J : Type} [Finite I] [Finite J] (i : I ↪ J) (k : J ↪ A) (x : End (power W I)) :
    (view k).emb (inflate i x) = (view (i.trans k)).emb x

namespace Station

variable (s : Station W f B)

lemma join_emb (e : (I ⊕ J) ≃ K) (k : K ↪ A) (x y) :
    (s.view k).emb (join e x y) =
      (s.view ((lhs e).trans k)).emb x * (s.view ((rhs e).trans k)).emb y := by
  rw [join_eq, map_mul, coh, coh]

lemma commute {i : I ↪ A} {j : J ↪ A} (hd : Disjoint (Set.range i) (Set.range j)) (x y) :
    Commute ((s.view i).emb x) ((s.view j).emb y) := by
  let k : I ⊕ J ↪ A :=
    ⟨Sum.elim i j, Sum.elim_injective.mpr ⟨i.injective, j.injective,
      fun u v e => Set.disjoint_left.mp hd ⟨u, rfl⟩ ⟨v, e.symm⟩⟩⟩
  have h := (inflate_comm (.refl _) x y).map (s.view k).emb
  rw [coh, coh] at h
  exact h

def gens (S : Set A) : Set (End (B.obj Box.base)) :=
  {a | ∃ (I : Type) (_ : Finite I) (k : I ↪ A), Set.range k ⊆ S ∧
    ∃ x, Keeps x ∧ (s.view k).emb x = a}

/-- Use the subring generated by finite-support operators. -/
def support : Support A (End (B.obj Box.base)) where
  atSet S := Subring.closure (s.gens S)
  mono _ _ h := Subring.closure_mono (by
    rintro a ⟨I, f, k, hk, x⟩
    exact ⟨I, f, k, hk.trans h, x⟩)
  commute {S T} h a ha b hb := by
    have h₁ : Subring.closure (s.gens S) ≤ Subring.centralizer (s.gens T) := by
      rw [Subring.closure_le]
      rintro _ ⟨I, _, i, hi, x, _, rfl⟩ _ ⟨J, _, j, hj, y, _, rfl⟩
      exact s.commute (h.symm.mono hj hi) y x
    have h₂ : Subring.closure (s.gens T) ≤ Subring.centralizer {a} := by
      rw [Subring.closure_le]
      rintro y hy _ rfl
      exact (h₁ ha y hy).symm
    exact h₂ hb a rfl

lemma mem (k : I ↪ A) (a) :
    a ∈ s.support (Set.range k) ↔ ∃ x, Keeps x ∧ (s.view k).emb x = a := by
  refine ⟨?_, fun h => Subring.subset_closure
    (show a ∈ s.gens (Set.range k) from ⟨I, inferInstance, k, le_rfl, h⟩)⟩
  suffices Subring.closure (s.gens (Set.range k)) ≤ (operators W I).map (s.view k).emb from
    fun h => this h
  rw [Subring.closure_le]
  rintro _ ⟨J, _, j, hj, x, hx, rfl⟩
  choose r hr using fun u => hj (Set.mem_range_self u)
  let i : J ↪ I := ⟨r, fun u v e => j.injective (by rw [← hr, ← hr, e])⟩
  have hi : i.trans k = j := DFunLike.ext _ _ hr
  exact ⟨inflate i x, hx.inflate' i, by rw [coh, hi]⟩

end Station

end BSD.P2.Synthetic.Test

/-! ## Completeness -/

namespace BSD.P2.Synthetic.Test
open _root_.CategoryTheory CategoryTheory Limits SharedCat MonoidalCategory Log

attribute [local instance 2000] Preorder.smallCategory

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C]
  [MonoidalCategory C] [TensorExact C]
variable {W : Wire C} {f : ℝ} {A I J K : Type}

open Filter Topology
open scoped RankMetric

variable {D : Type*} [Category* D] [Abelian D] [Length D] {B : Box A Pole.H ⥤ D}
variable [Finite I]

lemma keeps_closed :
    IsClosed {x : power W I ⟶ power W I | Keeps (End.coeEnd x)} := by
  unfold Keeps
  rw [_root_.Set.ofPred_forall]
  refine isClosed_iInter fun u => ?_
  let m := mixInc u (ref I)
  have e (x : power W I ⟶ power W I) :
      (∃ y : End (coeff u), m ≫ (End.coeEnd x).coeHom = y.coeHom ≫ m) ↔
        (m ≫ x) ≫ cokernel.π m = 0 := by
    rw [End.coeHom_coeEnd]
    constructor
    · rintro ⟨y, hy⟩
      rw [hy, Category.assoc, cokernel.condition, comp_zero]
    · exact fun h => ⟨End.coeEnd _, (Abelian.monoLift_comp m _ h).symm⟩
  rw [show {x | _} = _ from Set.ext e]
  exact isClosed_eq ((RankMetric.lipschitzWith_post _).continuous.comp
    (RankMetric.lipschitzWith_pre m).continuous) continuous_const

namespace View

variable {k : I ↪ A} (v : View W f B k)

lemma rk_emb (x) :
    rk (v.emb x).coeHom = (f ^ Nat.card I)⁻¹ * rk x.coeHom := by
  rw [v.emb_map, rk_epi_comp, rk_comp_mono]
  exact ((Length.std D).rk_map v.F x.coeHom).trans (v.len_eq _)

abbrev send (x : power W I ⟶ power W I) := (v.emb (End.coeEnd x)).coeHom

lemma dist_send (x y) :
    dist (v.send x) (v.send y) = (f ^ Nat.card I)⁻¹ * dist x y := by
  rw [send, send, dist_eq_rk, ← End.coeHom_sub, ← map_sub, rk_emb, dist_eq_rk]
  rfl

lemma closed_send [Length.Complete C] (hf : 0 < f) : IsClosedEmbedding v.send := by
  have hp : 0 < f ^ Nat.card I := pow_pos hf _
  have ha : AntilipschitzWith (NNReal.mk _ hp.le) v.send := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    rw [v.dist_send, NNReal.coe_mk, mul_inv_cancel_left₀ hp.ne']
  have hl : LipschitzWith (NNReal.mk _ (inv_nonneg.mpr hp.le)) v.send :=
    LipschitzWith.of_dist_le_mul fun x y => (v.dist_send x y).le
  exact ha.isClosedEmbedding hl.uniformContinuous

end View

namespace Station

variable (B)

lemma regular (h : len (B.obj Box.base) = 1) : (lab B).Regular := by
  apply SensorSystem.regular_action
  · change ENNReal.ofReal (len _) = _
    rw [h, ENNReal.ofReal_one]
  · intro f hz
    change ENNReal.ofReal (rk f.coeHom) = 0 at hz
    rw [ENNReal.ofReal_eq_zero] at hz
    exact (rk_eq_zero _).mp (le_antisymm hz (rk_nonneg _))

variable {B} {r : Rank (End (B.obj Box.base))}

lemma measured (h : (lab B).Measures r) (f) :
    r.scalar f = rk f.coeHom := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (r.scalar_nonneg _) (rk_nonneg _)]
  exact (h.action_scalar f).symm

lemma complete [Length.Complete D] (h : (lab B).Measures r) : Complete (coarse _) r := by
  intro ι b x _tame hd
  suffices ∀ i, ∃ z, Tendsto (fun j => r.scalar (x (i, j) - z)) atTop (𝓝 0) by
    choose z hz using this
    exact ⟨z, trivial, hz⟩
  intro i
  have hr : Real.exp (-Bound.scale (b.T i)) < 1 := by
    rw [Real.exp_lt_one_iff, neg_lt_zero]
    apply Bound.scale_pos
  have hs : CauchySeq (fun j => (x (i, j)).coeHom) := by
    refine cauchySeq_of_le_geometric _ 1 hr fun j => ?_
    rw [dist_comm, dist_eq_rk, one_mul, ← Real.exp_nat_mul, mul_comm,
      ← End.coeHom_sub, ← measured h]
    apply hd
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hs
  refine ⟨End.coeEnd z, ?_⟩
  simp only [measured h]
  exact tendsto_iff_rk.mp hz

variable [SymmetricCategory C] [Length.Complete C] (s : Station W f B)

lemma closed_range (k : I ↪ A) (hf : 0 < f) (h : (lab B).Measures r) :
    r.Closed (s.support (Set.range k)) := by
  intro x g hg ht
  have hgx : Tendsto (fun n => (g n).coeHom) atTop (𝓝 x.coeHom) := by
    simp only [measured h] at ht
    exact tendsto_iff_rk.mpr ht
  have hc := ((s.view k).closed_send hf).isClosedMap _ keeps_closed
  apply (s.mem k x).mpr
  exact hc.mem_of_tendsto hgx (Eventually.of_forall (fun n => (s.mem k _).mp (hg n)))

variable [Length.Complete D]

lemma sound (hf : 0 < f) (hb : len (B.obj Box.base) = 1) :
    ∃ r, (lab B).Sound (coarse _) s.support r := by
  have g := regular B hb
  refine ⟨g.rank, ⟨fun _ _ => rfl, fun _ => ?_, g.measures, complete g.measures, ?_⟩⟩
  · let : HasFiniteBiproducts D := Abelian.hasFiniteBiproducts
    exact (len_iso (Raw.frame (RingHom.id _) _).unitIso).trans hb
  · intro S hS
    have : Finite S := hS
    let k : S ↪ A := ⟨Subtype.val, Subtype.val_injective⟩
    rw [← show Set.range k = S from Subtype.range_val]
    exact s.closed_range k hf g.measures

def bench (hf : 0 < f) (hb : len (B.obj Box.base) = 1) : Proofbench W f B where
  view := s.view
  inj k := ((s.view k).closed_send hf).injective
  compat := s.join_emb
  M := s.support
  mem := s.mem
  sound := s.sound hf hb

end Station

end BSD.P2.Synthetic.Test

end OAI.NumberTheory.BirchSwinnertonDyer
