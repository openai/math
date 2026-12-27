module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Packing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Band
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Germ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Letters
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Spectator
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.MatP.KronP
public import Mathlib.Topology.Algebra.Order.Field
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.Len


/-!
## Families of source and target categories
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Motion.Entries

variable {I : Type*} {C : I → Type*} [∀ i, Category* (C i)]
variable {X Y : ∀ i, C i}

lemma iso (f : X ⟶ Y) (h : ∀ i, IsIso (f i)) : IsIso f :=
  ⟨⟨fun i => inv (f i), funext fun _ => IsIso.hom_inv_id _, funext fun _ => IsIso.inv_hom_id _⟩⟩

lemma mono (f : X ⟶ Y) (h : ∀ i, Mono (f i)) : Mono f := (Pi.mono_iff f).mpr h

lemma epi (f : X ⟶ Y) (h : ∀ i, Epi (f i)) : Epi f := (Pi.epi_iff f).mpr h

lemma mono_at (f : X ⟶ Y) [hf : Mono f] (i : I) : Mono (f i) := (Pi.mono_iff f).mp hf i

lemma epi_at (f : X ⟶ Y) [hf : Epi f] (i : I) : Epi (f i) := (Pi.epi_iff f).mp hf i

end BSD.P4.Motion.Entries

namespace BSD.P4.Motion

open Entries Filter
open BSD.SharedCat

variable {I : Type*} {C : Type*} [Category* C] [Abelian C]

variable (C I) in
structure Scale where
  rank : Len C ℝ
  fine : Filter I
  weight : I → ℝ
  nonneg (i) : 0 ≤ weight i

namespace Scale

variable (s : Scale I C)

def tiny : ObjectProperty (I → C) := fun X =>
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in s.fine, s.rank (X i) ≤ s.weight i * ε

open scoped ZeroObject

instance : s.tiny.IsSerreClass where
  exists_zero := by
    obtain ⟨Z, hz⟩ := HasZeroObject.zero (C := I → C)
    refine ⟨Z, hz, fun _ h => Eventually.of_forall fun i => ?_⟩
    have : s.rank (Z i) = 0 := s.rank.len_of_isZero ((Pi.eval _ i).map_isZero hz)
    exact this.le.trans (mul_nonneg (s.nonneg _) h.le)
  prop_of_mono f _ h _ e := (h _ e).mono fun i hi =>
    (s.rank.len_le_of_mono ((Pi.eval _ i).map f)).trans hi
  prop_of_epi f _ h _ e := (h _ e).mono fun i hi =>
    (s.rank.len_le_of_epi ((Pi.eval _ i).map f)).trans hi
  prop_X₂_of_shortExact {T} h h₁ h₃ _ e := by
    filter_upwards [h₁ _ (half_pos e), h₃ _ (half_pos e)] with i hi₁ hi₃
    have eq : s.rank (T.X₂ i) = _ := s.rank.len_shortExact (h.map_of_exact (Pi.eval _ i))
    rw [eq]
    exact (add_le_add hi₁ hi₃).trans_eq (by rw [← mul_add, add_halves])

abbrev dense := s.tiny.epiModSerre

variable {X Y : I → C}

lemma dense_iff (f : X ⟶ Y) : s.dense f ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in s.fine, s.rank (cokernel (f i)) ≤ s.weight i * ε := by
  have h (i : I) : s.rank ((cokernel f) i) = s.rank (cokernel (f i)) :=
    s.rank.len_iso (PreservesCokernel.iso (Pi.eval _ i) f)
  change s.tiny (cokernel f) ↔ _
  simp only [tiny, h]

lemma dense_iff_of_mono (f : X ⟶ Y) [Mono f] : s.dense f ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in s.fine, s.rank (Y i) ≤ s.rank (X i) + s.weight i * ε := by
  have := mono_at f
  simp only [s.dense_iff, ← s.rank.len_add_len_cokernel (f _), add_le_add_iff_left]

lemma dense_of_eventually_epi (f : X ⟶ Y) (h : ∀ᶠ i in s.fine, Epi (f i)) : s.dense f :=
  (s.dense_iff f).mpr fun _ e => h.mono fun i _ =>
    (s.rank.len_of_isZero (isZero_cokernel_of_epi _)).le.trans (mul_nonneg (s.nonneg i) e.le)

end Scale

variable {J : Type*} {D : J → Type*} [∀ j, Category* (D j)] [∀ j, Preadditive (D j)]
  (r : J → I) (F : ∀ j, C ⥤ D j)

/-- Taking source instances to slices. -/
def scatter : (I → C) ⥤ (∀ j, D j) where
  obj X j := (F j).obj (X (r j))
  map g j := (F j).map (g (r j))
  map_id _ := funext fun j => (F j).map_id _
  map_comp _ _ := funext fun j => (F j).map_comp ..

instance [∀ j, (F j).Additive] : (scatter r F).Additive where
  map_add := by intros; exact funext fun j => (F j).map_add ..

instance [∀ j, (F j).PreservesEpimorphisms] : (scatter r F).PreservesEpimorphisms where
  preserves f _ := Entries.epi _ fun j =>
    inferInstanceAs (Epi ((F j).map ((Pi.eval _ (r j)).map f)))

variable (s : Scale I C) [∀ j, (F j).Additive] [∀ j, (F j).PreservesEpimorphisms]

namespace Germ

variable {X : I → C} {Y : ∀ j, D j}

lemma total_eventually {f g : (scatter r F).obj X ⟶ Y}
    (h : ∀ᶠ j in comap r s.fine, f j = g j) :
    total s.tiny (scatter r F) f = total s.tiny (scatter r F) g := by
  classical
  obtain ⟨t, ht, hfg⟩ := h

  let k : X ⟶ X := fun i => if i ∈ t then 𝟙 _ else 0
  have hk : s.dense k := s.dense_of_eventually_epi k (by
    filter_upwards [ht] with i hi
    rw [show k i = _ from _root_.ite_eq_left hi]
    infer_instance)
  apply pre_cancel hk
  rw [pre_total, pre_total]
  congr 1
  ext j
  change (F j).map (k (r j)) ≫ f j = (F j).map (k (r j)) ≫ g j
  by_cases e : r j ∈ t
  · rw [show f j = g j from hfg e]
  · rw [show k (r j) = _ from _root_.ite_eq_right e, (F j).map_zero, zero_comp, zero_comp]

variable {Z : ∀ j, D j}

lemma post_cancel_eventually {p : Y ⟶ Z} (h : ∀ᶠ j in comap r s.fine, Mono (p j)) :
    Function.Injective (post (S := s.tiny) (H := scatter r F) (X := X) p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨a, f, hf⟩ := local_total x
  have h₀ := congrArg (pre a.i) hx
  rw [pre_post, hf, post_total, map_zero] at h₀
  obtain ⟨b, hb⟩ := total_zero _ h₀
  apply pre_cancel a.dense
  apply pre_cancel b.dense
  rw [hf, pre_total, map_zero, map_zero, ← map_zero (total ..)]
  apply total_eventually
  rw [← Category.assoc] at hb
  exact h.mono fun j _ => (cancel_mono (p j)).mp
    (congr_fun (hb.trans (zero_comp (f := p)).symm) j)

variable {X' : I → C}

/-- Commutativity test using a dense-source and loosened-target sandwich.
This will be used for equivariance of global coefficient operations:
the upper-right comparison sends the target motion to a total germ, and
the lower-left restriction sees a total germ for the source. -/
lemma sandwich {x : Germ s.tiny (scatter r F) X Y} {y : Germ s.tiny (scatter r F) X' Z}
    {U : I → C} {V : ∀ j, D j} {i : U ⟶ X} {p : Z ⟶ V} (f : X ⟶ X') (g : Y ⟶ Z)
    (hi : s.dense i) (hp : ∀ᶠ j in comap r s.fine, Mono (p j))
    {a : (scatter r F).obj U ⟶ Y} {b : (scatter r F).obj X' ⟶ V}
    (hx : pre i x = total s.tiny (scatter r F) a)
    (hy : post p y = total s.tiny (scatter r F) b)
    (h : ∀ᶠ j in comap r s.fine,
      a j ≫ g j ≫ p j = (F j).map (i (r j) ≫ f (r j)) ≫ b j) :
    post g x = pre f y := by
  apply pre_cancel hi
  apply post_cancel_eventually _ _ _ hp
  rw [pre_post, ← post_comp, hx, post_total, ← pre_comp, ← pre_post, hy, pre_total]
  exact total_eventually _ _ _ h

end Germ
end BSD.P4.Motion

end


@[expose] public section

open _root_.CategoryTheory CategoryTheory Limits Filter Topology
open BSD.SharedCat BSD.P3.Global

attribute [local instance] Abelian.hasFiniteBiproducts

namespace BSD.P4.Motion

noncomputable section

open Entries

universe w v' m

variable {C : Type*} [Category* C] [Abelian C]
variable {R : Type*} [Ring R]

-- Universes independent; action target category vs mask test index set
structure Masks (W : C) where
  Test : Type m
  band : Test → P3.Mask.Band
  active : Test → ℝ → Prop
  a : Test → Action.{w, v'} W
  slope (t) : (a t).slope = (band t).slope.lo

def Masks.Recovers {W : C} (M : Masks W) (bin : Binary W) : Prop :=
  ∀ (A : Finset ℝ) (δ : ℝ), 0 < δ → ∀ (B : ℕ), 0 < B → ∀ X Y : Subobject W,
    (∀ t, (∀ i ∈ A, M.active t i) → (M.band t).Thin δ → (1 / 2) ^ B ≤ (M.band t).slope.lo →
      (M.a t).Sends X Y) → bin B X Y

structure Request (d : Type) where
  q : Cell d
  δ : ℝ

def Request.fine {d : Type} : Filter (Request d) := comap δ (𝓝[>] 0)

def reqScale (r : Len C ℝ) (d : Type) [Fintype d] : Scale (Request d) C where
  rank := r
  fine := Request.fine
  weight i := i.q.vol
  nonneg i := i.q.vol_pos.le

abbrev Ground (R : Type*) [Ring R] (d : Type) := Cell d → MatP R

abbrev groundAt (X : RObj R C) {d : Type} (q : Cell d) : Ground R d ⥤ C :=
  Pi.eval _ q ⋙ X.evalP

def groundUnit (R : Type*) [Ring R] (d : Type) : Ground R d := fun _ => MatP.unit R

structure Near {d : Type} (axis : d → ℝ) (b : P3.Mask.Band) (src : Request d) (tgt : Cell d) :
    Prop where
  endpoints {θ} (hθ : θ ∈ b.slope) (i) {c} (l : (b.center (axis i)).l ≤ c)
      (r : c ≤ (b.center (axis i)).r) :
    |tgt.lo i - (θ * src.q.lo i + (1 - θ) * c)| ≤ src.δ * θ * src.q.side ∧
      |tgt.hi i - (θ * src.q.hi i + (1 - θ) * c)| ≤ src.δ * θ * src.q.side

structure Station (W : RObj R C) (M : Masks W.X) (r : Len C ℝ) (d : Type) where
  axis : d → ℝ

namespace Station

variable {W : RObj R C} {M : Masks W.X} {r : Len C ℝ} {d : Type}
  (s : Station W M r d)

structure Move where
  t : M.Test
  src : Request d
  tgt : Cell d
  active (i) : M.active t (s.axis i)
  near : Near s.axis (M.band t) src tgt

abbrev Move.a {s : Station W M r d} (j : s.Move) : Action W.X := M.a j.t

abbrev D := ∀ j : s.Move, j.a.D

abbrev H : (Request d → C) ⥤ s.D :=
  scatter Move.src fun j => j.a.F

def L (_s : Station W M r d) : Ground R d ⥤ (Request d → C) where
  obj X i := W.evalP.obj (X i.q)
  map f i := W.evalP.map (f i.q)
  map_id _ := funext fun _ => W.evalP.map_id _
  map_comp _ _ := funext fun _ => W.evalP.map_comp ..

instance : s.L.Additive where
  map_add := by intros; exact funext fun _ => W.evalP.map_add ..

def R' : Ground R d ⥤ s.D where
  obj X j := j.a.F.obj (W.evalP.obj (X j.tgt))
  map f j := j.a.F.map (W.evalP.map (f j.tgt))
  map_id _ := funext fun j => (W.evalP ⋙ j.a.F).map_id _
  map_comp _ _ := funext fun j => (W.evalP ⋙ j.a.F).map_comp ..

instance : s.R'.Additive where
  map_add := by intros; exact funext fun j => (W.evalP ⋙ j.a.F).map_add ..

variable [Fintype d]

@[instance_reducible]
def T : Bimod (Ground R d) :=
  Germ.bimod (reqScale r d).tiny s.H s.L s.R'

abbrev Mobile := s.T.Mobile

abbrev eval (X : RObj R C) (q : Cell d) : s.Mobile ⥤ C :=
  s.T.forget ⋙ groundAt X q

def anchorMap :
    s.H.obj (s.L.obj (groundUnit R d)) ⟶ s.R'.obj (groundUnit R d) :=
  fun j => j.a.F.map W.evalPUnit.hom ≫ j.a.f ≫ j.a.F.map W.evalPUnit.inv

/-- Constant reference, acting by total motion. -/
def anchor : s.Mobile where
  obj := groundUnit R d
  act := Germ.total _ _ s.anchorMap

abbrev fine : Filter s.Move := comap Move.src Request.fine

end Station

end
end BSD.P4.Motion

end

/-!
## Ratio by exact cell multiplicities

This is obtained in bounded derived categories by placement, and then
carried to homology for packet comparison.
-/

@[expose] public section

open _root_.CategoryTheory CategoryTheory Limits
open BSD.P3.Global

namespace BSD.P4.Motion

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasFiniteBiproducts C] [HasFiniteBiproducts D] {d : Type} [Fintype d]

def Ratio (q : Cell d) (X Y : C) : Prop :=
  ∀ m n : ℕ, 0 < n → q.side = m / (n : ℝ) →
    Nonempty ((⨁ fun _ : Fin (n ^ Fintype.card d) => X) ≅
      ⨁ fun _ : Fin (m ^ Fintype.card d) => Y)

namespace Ratio

variable {q : Cell d} {X Y : C}

lemma iso {X' Y' : C} (h : Ratio q X Y) (e : X ≅ X') (f : Y ≅ Y') :
    Ratio q X' Y' :=
  fun m n hn t => ⟨biproduct.mapIso (fun _ => e.symm) ≪≫
    (h m n hn t).some ≪≫ biproduct.mapIso fun _ => f⟩

lemma map (F : C ⥤ D) [F.Additive] (h : Ratio q X Y) :
    Ratio q (F.obj X) (F.obj Y) :=
  fun m n hn t => ⟨(F.mapBiproduct (fun _ => X)).symm ≪≫
    F.mapIso (h m n hn t).some ≪≫ F.mapBiproduct (fun _ => Y)⟩

lemma of_map (F : C ⥤ D) [F.Additive] [F.Full] [F.Faithful]
    (h : Ratio q (F.obj X) (F.obj Y)) : Ratio q X Y :=
  fun m n hn t => ⟨F.preimageIso (F.mapBiproduct (fun _ => X) ≪≫
    (h m n hn t).some ≪≫ (F.mapBiproduct (fun _ => Y)).symm)⟩

private lemma multiples (h : Ratio q X Y) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J),
      0 < Fintype.card I ∧ q.vol * Fintype.card I = Fintype.card J ∧
      Nonempty ((⨁ fun _ : I => X) ≅ ⨁ fun _ : J => Y) := by
  obtain ⟨m, n, _, hn, e⟩ := q.rat
  refine ⟨_, _, inferInstance, inferInstance, ?_, ?_, h m n hn e⟩
  · rw [Fintype.card_fin]; exact pow_pos hn _
  rw [Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, Cell.vol,
    ← mul_pow, e, div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne']

open BSD.SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped ENNReal

variable {A : Type*} [Category* A] [Abelian A] {X Y : A}

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.copies {R : Type*} [AddCommMonoid R] [PartialOrder R]
    (L : Len A R) (X : A) (I : Type) [Fintype I] :
    L (⨁ fun _ : I => X) = Fintype.card I • L X := by simp [L.len_biproduct]

lemma len (h : Ratio q X Y) (L : Len A ℝ) : L X = q.vol * L Y := by
  obtain ⟨I, J, _, _, hI, e, ⟨i⟩⟩ := h.multiples
  have t := L.len_iso i
  rw [L.copies, L.copies, nsmul_eq_mul, nsmul_eq_mul, ← e,
    mul_comm q.vol, mul_assoc] at t
  exact mul_left_cancel₀ (Nat.cast_pos.mpr hI).ne' t

lemma enn (h : Ratio q X Y) (L : Len A ℝ≥0∞) :
    (L X).toReal = q.vol * (L Y).toReal := by
  obtain ⟨I, J, _, _, hI, e, ⟨i⟩⟩ := h.multiples
  have t := congrArg ENNReal.toReal (L.len_iso i)
  rw [L.copies, L.copies, nsmul_eq_mul, nsmul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ← e,
    mul_comm q.vol, mul_assoc] at t
  exact mul_left_cancel₀ (Nat.cast_pos.mpr hI).ne' t

end Ratio

end BSD.P4.Motion

end

/-!
## Input to packing: a packet plan
-/

@[expose] public section

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat BSD.P3.Global
open scoped ENNReal

attribute [local instance] Abelian.hasFiniteBiproducts

namespace BSD.P4.Motion

noncomputable section

open Entries

variable {C : Type*} [Category* C] [Abelian C] {R : Type*} [Ring R]
  {W : RObj R C} {M : Masks W.X} {r : Len C ℝ}
  {d : Type} [Fintype d] (s : Station W M r d)

/-- Can separate two cubes while preserving all the cuts. -/
def MasksApart {X : Ground R d} (i : X ⟶ groundUnit R d) : Prop :=
  ∀ {q t}, q.Apart t →
    ∃ e : MatP.unit R ⟶ MatP.unit R,
      i q ≫ e = i q ∧ i t ≫ e = 0 ∧ ∀ x, ∃ g, i x ≫ e = g ≫ i x

/-- The mobile cut and palette. -/
structure PrintKit extends Kit s.T.forget where
  read : w ⟶ s.anchor
  split : Infl s.T.forget read
  sep : MasksApart read.1
  scale : ∀ X, palette X → ∃ β, ∀ q : Cell d,
    r (W.evalP.obj (X q)) = q.vol * β

/-- Through the specified degree, a balanced packet witnessing the
placement comparison to the nominal probe cohomology `H`. We need
only the piece at the degree in question. -/
def PrintKit.Measures {s : Station W M r d} (k : PrintKit s) (H : RObj R C → C) : Prop :=
  ∃ S : ShortComplex s.Mobile, k.toKit.balanced S.X₂ ∧ k.toKit.balanced S.X₃ ∧
    ∀ (U : RObj R C) (q : Cell d), Ratio q (S.map (s.eval U q)).homology (H U)

variable {I : Type} (σ : Supports I R)

abbrev external {a b : Set I} (h : Disjoint a b) (X : MatP (σ.R a)) (Y : MatP (σ.R b)) :
    MatP R :=
  MatP.prod (σ.R a).subtype (σ.R b).subtype (fun x y => σ.commute h x.2 y.2) X Y

variable {σ} (S : System σ) (W M r)

structure Plan (j : ℤ) where
  d : Type
  [fin : Fintype d]
  site (B : Block I) : Station (σ.on B.s W) M r d
  printKit (B : Block I) : PrintKit (site B)
  measures (B) : (printKit B).Measures (S.H B j).obj

  external (A B : Block I) (h : Disjoint A.s B.s) (q : Cell d) :
    ∀ X Y, (printKit A).palette X → (printKit B).palette Y →
      r (W.evalP.obj (external σ h (X q) (Y q))) =
        r ((σ.on A.s W).evalP.obj (X q)) * r ((σ.on B.s W).evalP.obj (Y q))

attribute [instance] Plan.fin

end
end BSD.P4.Motion

end
end OAI.NumberTheory.BirchSwinnertonDyer
