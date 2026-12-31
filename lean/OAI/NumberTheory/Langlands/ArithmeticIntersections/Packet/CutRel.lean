module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut
public import OAI.NumberTheory.Langlands.RawPP.Box
import OAI.NumberTheory.Langlands.RawPP.Model.RelModel

/-!
# Relations in the untyped array

Everything lives in `Cut S`. Membership is definitionally as expected,
useful for chasing. Rewrites `place_*` allow calculating using typed PP.
Addition is pointwise (add outputs on each input).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
open Pt

namespace Cut

variable {S : PP Mat} {a b c : Mat} (e : Frame a) (f : Frame b) (g : Frame c)

theorem pair_mem_place (r : S.pred (bip a b)) (x y : Pt S) :
    pair x y ∈ place (e.pair f) r ↔
      ∃ u v, S.model.mem r (S.model.pair u v) ∧ e.pack u = x ∧ f.pack v = y := by
  rw [mem_place, S.model.exists_bip]
  simp only [Frame.pack_pair, pair_inj]

theorem pair_mem_place_left (r : S.pred (bip a b)) (u) (y : Pt S) :
    pair (e.pack u) y ∈ place (e.pair f) r ↔
      ∃ v, S.model.mem r (S.model.pair u v) ∧ f.pack v = y := by
  simp [pair_mem_place]

theorem pair_mem_place_right (r : S.pred (bip a b)) (x : Pt S) (v) :
    pair x (f.pack v) ∈ place (e.pair f) r ↔
      ∃ u, S.model.mem r (S.model.pair u v) ∧ e.pack u = x := by
  simp [pair_mem_place]

theorem mem_place_seq (r : S.pred (bip a b)) (t : S.pred (bip b c)) (p : Pt S) :
    p ∈ place (e.pair g) (S.seq r t) ↔
      ∃ y, pair p.fst y ∈ place (e.pair f) r ∧ pair y p.snd ∈ place (f.pair g) t := by
  cases p using pair_induction with
  | _ x z =>
    rw [pair_mem_place, fst_pair, snd_pair]
    simp only [S.model.pair_mem_seq]
    constructor
    · rintro ⟨u, w, ⟨v, hr, ht⟩, rfl, rfl⟩
      refine ⟨f.pack v, ?_, ?_⟩
      · exact ⟨_, hr, Frame.pack_pair ..⟩
      · exact ⟨_, ht, Frame.pack_pair ..⟩
    · rintro ⟨y, hR, hT⟩
      obtain ⟨u, v, hr, rfl, rfl⟩ := (pair_mem_place ..).mp hR
      obtain ⟨w, ht, rfl⟩ := (pair_mem_place_left ..).mp hT
      exact ⟨_, _, ⟨v, hr, ht⟩, rfl, rfl⟩

/-- Relational composition, diagram order (first R then T). -/
def seq (R T : Cut S) : Cut S :=
  of (fun p => ∃ y, pair p.fst y ∈ R ∧ pair y p.snd ∈ T) (by
    classical
    obtain ⟨K, ⟨r, rfl⟩, t, rfl⟩ := (R.ev_pair.and T.ev_pair).exists
    exact valid_of_place _ _ (mem_place_seq _ _ _ r t))

end Cut

scoped infixr:80 " ≫ₖ " => Cut.seq

namespace Cut

variable {S : PP Mat} {a b c : Mat} (e : Frame a) (f : Frame b) (g : Frame c)

variable {R T X Y : Cut S} {p x y z : Pt S}

theorem mem_seq :
    p ∈ R ≫ₖ T ↔ ∃ y, pair p.fst y ∈ R ∧ pair y p.snd ∈ T := Iff.rfl

theorem pair_mem_seq :
    pair x z ∈ R ≫ₖ T ↔ ∃ y, pair x y ∈ R ∧ pair y z ∈ T := Iff.rfl

theorem place_seq (r : S.pred (bip a b)) (t : S.pred (bip b c)) :
    place (e.pair g) (S.seq r t) = place (e.pair f) r ≫ₖ place (f.pair g) t := by
  exact ext (mem_place_seq e f g r t)

theorem mem_place_prod (u : S.pred a) (v : S.pred b) (p) :
    p ∈ place (e.pair f) (S.prod u v) ↔ p.fst ∈ place e u ∧ p.snd ∈ place f v := by
  cases p using pair_induction
  rw [pair_mem_place]
  simp only [S.model.pair_mem_prod, fst_pair, snd_pair, mem_place]
  simp only [and_and_and_comm (b := S.model.mem v _), exists_and_left]
  rw [exists_and_right]

/-- Direct product. -/
def prod (X Y : Cut S) : Cut S :=
  of (fun p => p.fst ∈ X ∧ p.snd ∈ Y) (by
    obtain ⟨a, e, u, rfl⟩ := X.exists_place
    obtain ⟨b, f, v, rfl⟩ := Y.exists_place
    exact valid_of_place _ _ (mem_place_prod e f u v))

@[simp] theorem mem_prod : p ∈ X.prod Y ↔ p.fst ∈ X ∧ p.snd ∈ Y := Iff.rfl

theorem pair_mem_prod : pair x y ∈ X.prod Y ↔ x ∈ X ∧ y ∈ Y := Iff.rfl

theorem place_prod (u : S.pred a) (v : S.pred b) :
    place (e.pair f) (S.prod u v) = (place e u).prod (place f v) :=
  ext (mem_place_prod e f u v)

theorem mem_place_image (r : S.pred (bip a b)) (u : S.pred a) (y) :
    y ∈ place f (S.image r u) ↔
      ∃ x ∈ place e u, pair x y ∈ place (e.pair f) r := by
  rw [mem_place]
  simp only [S.model.mem_image]
  constructor
  · rintro ⟨_, ⟨_, hx, hr⟩, rfl⟩
    exact ⟨_, ⟨_, hx, rfl⟩, ⟨_, hr, Frame.pack_pair ..⟩⟩
  · rintro ⟨_, ⟨_, hx, rfl⟩, h⟩
    obtain ⟨_, hr, rfl⟩ := (pair_mem_place_left ..).mp h
    exact ⟨_, ⟨_, hx, hr⟩, rfl⟩

/-- Relational image. -/
def image (R X : Cut S) : Cut S :=
  of (fun y => ∃ x ∈ X, pair x y ∈ R) (by
    classical
    obtain ⟨K, ⟨r, rfl⟩, u, rfl⟩ := (R.ev_pair.and X.ev_place).exists
    exact valid_of_place _ _ (mem_place_image _ _ r u))

theorem mem_image : y ∈ R.image X ↔ ∃ x ∈ X, pair x y ∈ R := Iff.rfl

theorem place_image (r : S.pred (bip a b)) (u : S.pred a) :
    place f (S.image r u) = (place (e.pair f) r).image (place e u) :=
  ext (mem_place_image e f r u)

theorem mem_place_ker (r : S.pred (bip a b)) (x) :
    x ∈ place e (S.ker r) ↔ pair x 0 ∈ place (e.pair f) r := by
  rw [← f.pack_zero, pair_mem_place_right, mem_place]
  simp only [S.model.mem_ker]

/-- Kernel. -/
def ker (R : Cut S) : Cut S :=
  of (fun x => pair x 0 ∈ R) (by
    obtain ⟨a, b, e, f, r, rfl⟩ := R.exists_place_pair
    exact valid_of_place _ _ (mem_place_ker e f r))

@[simp] theorem mem_ker : x ∈ R.ker ↔ pair x 0 ∈ R := Iff.rfl

theorem place_ker (r : S.pred (bip a b)) :
    place e (S.ker r) = (place (e.pair f) r).ker :=
  ext (mem_place_ker e f r)

theorem mem_place_mulVal (r : S.pred (bip a b)) (y) :
    y ∈ place f (S.mulVal r) ↔ pair 0 y ∈ place (e.pair f) r := by
  rw [← e.pack_zero, pair_mem_place_left, mem_place]
  simp only [S.model.mem_mulVal]

/-- Multivalued part (outputs at zero). -/
def mulVal (R : Cut S) : Cut S :=
  of (fun y => pair 0 y ∈ R) (by
    obtain ⟨a, b, e, f, r, rfl⟩ := R.exists_place_pair
    exact valid_of_place _ _ (mem_place_mulVal e f r))

@[simp] theorem mem_mulVal : y ∈ R.mulVal ↔ pair 0 y ∈ R := Iff.rfl

theorem place_mulVal (r : S.pred (bip a b)) :
    place f (S.mulVal r) = (place (e.pair f) r).mulVal :=
  ext (mem_place_mulVal e f r)

theorem mem_place_rev (r : S.pred (bip a b)) (p) :
    p ∈ place (f.pair e) (S.rev r) ↔ pair p.snd p.fst ∈ place (e.pair f) r := by
  cases p using pair_induction
  rw [pair_mem_place, pair_mem_place, exists_comm]
  simp only [S.model.pair_mem_rev, snd_pair, fst_pair]
  apply exists_congr; intro; apply exists_congr; intro
  exact and_congr_right fun _ => and_comm

/-- Converse relation. -/
def rev (R : Cut S) : Cut S :=
  of (fun p => pair p.snd p.fst ∈ R) (by
    obtain ⟨a, b, e, f, r, rfl⟩ := R.exists_place_pair
    exact valid_of_place _ _ (mem_place_rev e f r))

theorem mem_rev : p ∈ R.rev ↔ pair p.snd p.fst ∈ R := Iff.rfl

theorem place_rev (r : S.pred (bip a b)) :
    place (f.pair e) (S.rev r) = (place (e.pair f) r).rev :=
  ext (mem_place_rev e f r)

@[simp] theorem pair_mem_rev : pair y x ∈ R.rev ↔ pair x y ∈ R := Iff.rfl

theorem mem_place_dom (r : S.pred (bip a b)) (x) :
    x ∈ place e (S.dom r) ↔ ∃ y, pair x y ∈ place (e.pair f) r := by
  rw [mem_place]
  simp [S.model.mem_dom, pair_mem_place]

/-- Domain. -/
def dom (R : Cut S) : Cut S :=
  of (fun x => ∃ y, pair x y ∈ R) (by
    obtain ⟨a, b, e, f, r, rfl⟩ := R.exists_place_pair
    exact valid_of_place _ _ (mem_place_dom e f r))

theorem mem_dom : x ∈ R.dom ↔ ∃ y, pair x y ∈ R := Iff.rfl

theorem place_dom (r : S.pred (bip a b)) :
    place e (S.dom r) = (place (e.pair f) r).dom :=
  ext (mem_place_dom e f r)

theorem mem_place_ran (r : S.pred (bip a b)) (y) :
    y ∈ place f (S.ran r) ↔ ∃ x, pair x y ∈ place (e.pair f) r := by
  rw [mem_place]
  simp [S.model.mem_ran, pair_mem_place]
  simp only [← exists_and_right]
  exact exists_comm

/-- Range. -/
def ran (R : Cut S) : Cut S :=
  of (fun y => ∃ x, pair x y ∈ R) (by
    obtain ⟨a, b, e, f, r, rfl⟩ := R.exists_place_pair
    exact valid_of_place _ _ (mem_place_ran e f r))

theorem mem_ran : y ∈ R.ran ↔ ∃ x, pair x y ∈ R := Iff.rfl

theorem place_ran (r : S.pred (bip a b)) :
    place f (S.ran r) = (place (e.pair f) r).ran :=
  ext (mem_place_ran e f r)

theorem mem_place_add (r t : S.pred (bip a b)) (p) :
    p ∈ place (e.pair f) (S.addGraph r t) ↔
      ∃ y z, pair p.fst y ∈ place (e.pair f) r ∧
        pair p.fst z ∈ place (e.pair f) t ∧ y + z = p.snd := by
  have h (u v) :
      S.model.mem (S.addGraph r t) (S.model.pair u v) ↔
        ∃ y z, S.model.mem r (S.model.pair u y) ∧
          S.model.mem t (S.model.pair u z) ∧ y + z = v := by
    simp [RawPP.addGraph, pp_chase]
    simp only [and_assoc, exists_and_left]
  cases p using pair_induction
  rw [pair_mem_place, fst_pair, snd_pair]
  simp only [h]
  constructor
  · rintro ⟨_, _, ⟨_, _, hr, ht, rfl⟩, rfl, rfl⟩
    exact ⟨_, _, ⟨_, hr, Frame.pack_pair ..⟩, ⟨_, ht, Frame.pack_pair ..⟩,
      (f.pack_add ..).symm⟩
  · rintro ⟨y, z, hR, hT, rfl⟩
    obtain ⟨u, y, hr, rfl, rfl⟩ := (pair_mem_place ..).mp hR
    obtain ⟨z, ht, rfl⟩ := (pair_mem_place_left ..).mp hT
    exact ⟨_, _, ⟨y, z, hr, ht, rfl⟩, rfl, f.pack_add ..⟩

instance : Add (Cut S) where
  add R T := of (fun p =>
    ∃ y z, pair p.fst y ∈ R ∧ pair p.fst z ∈ T ∧ y + z = p.snd) (by
      classical
      obtain ⟨K, ⟨r, rfl⟩, t, rfl⟩ := (R.ev_pair.and T.ev_pair).exists
      exact valid_of_place _ _ (mem_place_add _ _ r t))

theorem mem_add :
    p ∈ R + T ↔ ∃ y z, pair p.fst y ∈ R ∧ pair p.fst z ∈ T ∧ y + z = p.snd := Iff.rfl

theorem pair_mem_add :
    pair x y ∈ R + T ↔ ∃ u v, pair x u ∈ R ∧ pair x v ∈ T ∧ u + v = y := Iff.rfl

theorem place_add (r t : S.pred (bip a b)) :
    place (e.pair f) (S.addGraph r t) = place (e.pair f) r + place (e.pair f) t :=
  ext (mem_place_add e f r t)

theorem mem_place_neg (r : S.pred (bip a b)) (p) :
    p ∈ place (e.pair f) (S.negGraph r) ↔
      pair p.fst (-p.snd) ∈ place (e.pair f) r := by
  cases p using pair_induction
  rw [pair_mem_place, pair_mem_place, fst_pair, snd_pair]
  simp [RawPP.negGraph]
  apply exists_congr; intro _
  constructor
  · rintro ⟨v, hv, h₁, rfl⟩; exact ⟨_, hv, h₁, f.pack_neg v⟩
  · rintro ⟨v, hv, h₁, h₂⟩
    exact ⟨-v, by rwa [neg_neg], h₁, by rw [f.pack_neg, h₂, neg_neg]⟩

instance : Neg (Cut S) where
  neg R := of (fun p => pair p.fst (-p.snd) ∈ R) (by
    obtain ⟨a, b, e, f, r, rfl⟩ := R.exists_place_pair
    exact valid_of_place _ _ (mem_place_neg e f r))

theorem mem_neg : p ∈ -R ↔ pair p.fst (-p.snd) ∈ R := Iff.rfl

@[simp] theorem pair_mem_neg : pair x y ∈ -R ↔ pair x (-y) ∈ R := Iff.rfl

theorem place_neg (r : S.pred (bip a b)) :
    place (e.pair f) (S.negGraph r) = -place (e.pair f) r :=
  ext (mem_place_neg e f r)

instance : Sub (Cut S) := ⟨fun R T => R + -T⟩

theorem sub_def (R T : Cut S) : R - T = R + -T := rfl

theorem mem_place_diag (u : S.pred a) (p) :
    p ∈ place (e.pair e) (S.map (bip.lift (aid a) (aid a)) u) ↔
      p.fst ∈ place e u ∧ p.fst = p.snd := by
  cases p using pair_induction
  simp [mem_place, S.model.mem_map]
  constructor
  · rintro ⟨_, h, rfl, rfl⟩; exact ⟨⟨_, h, rfl⟩, rfl⟩
  · rintro ⟨⟨_, h, rfl⟩, rfl⟩; exact ⟨_, h, rfl, rfl⟩

/-- Diagonal on a cut. -/
def diag (X : Cut S) : Cut S :=
  of (fun p => p.fst ∈ X ∧ p.fst = p.snd) (by
    obtain ⟨a, e, u, rfl⟩ := X.exists_place
    exact valid_of_place _ _ (mem_place_diag e u))

@[simp] theorem mem_diag : p ∈ X.diag ↔ p.fst ∈ X ∧ p.fst = p.snd := Iff.rfl

theorem pair_mem_diag : pair x y ∈ X.diag ↔ x ∈ X ∧ x = y := Iff.rfl

theorem place_diag (u : S.pred a) :
    place (e.pair e) (S.map (bip.lift (aid a) (aid a)) u) = (place e u).diag :=
  ext (mem_place_diag e u)

theorem ext_pair (h : ∀ x y, pair x y ∈ X ↔ pair x y ∈ Y) : X = Y :=
  ext (forall_pair.mpr h)

theorem le_pair : X ≤ Y ↔ ∀ ⦃x y⦄, pair x y ∈ X → pair x y ∈ Y :=
  le_def.trans forall_pair

theorem prod_mono {X₁ X₂ Y₁ Y₂ : Cut S} (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂) :
    X₁.prod Y₁ ≤ X₂.prod Y₂ := fun _ h => ⟨hX h.1, hY h.2⟩

end Cut
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
