module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Solve
import Mathlib.Tactic.DeriveFintype

/-!
# Stock of core and wing copies
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Set

lemma Colors.merge {s t : Set ℕ} (hs : s.Finite) (ht : t.Finite) (d : Disjoint s t)
    {σ τ : Equiv.Perm ℕ} (e : Disjoint (σ '' s) (τ '' t)) :
    ∃ π : Equiv.Perm ℕ, EqOn π σ s ∧ EqOn π τ t := by
  let := ht.fintype
  obtain ⟨u, h, k⟩ := Colors.extend (hs.image σ)
    (σ.injective.comp (Subtype.val_injective (p := (· ∈ t))))
    (τ.injective.comp (Subtype.val_injective (p := (· ∈ t))))
    (fun x ⟨_, hi, hh⟩ => disjoint_left.mp d hi ((σ.injective hh).symm ▸ x.2))
    (fun x => disjoint_right.mp e ⟨_, x.2, rfl⟩)
  exact ⟨σ.trans u, fun _ hi => h ⟨_, hi, rfl⟩, fun i hi => k ⟨i, hi⟩⟩

abbrev Vertex := Fin 3

inductive Wing
| here : Vertex → Wing
| aux : Bool → Bool → Wing
deriving DecidableEq, Fintype

inductive Tile
| core : Vertex → Tile
| wing : Wing → Tile
deriving DecidableEq, Fintype

open Tile

variable {K L I : Type} [MetricSpace K] [Group K] [Fintype L]
variable {g : Grid K} {t : Tune g L}
variable {R : Type*} [Ring R] [Lab R]
variable {E : Input t R} {G : Web I t.d} [LinearOrder I]
variable {W : Arena E G} {η : ℝ} {S : Solution W η}

/-- Palettes. -/
def Solution.palette (S : Solution W η) : Tile → Set ℕ
  | .core _ => S.A.zone
  | .wing _ => S.side

/-- Disjoint placement of tiles. -/
structure Stock (S : Solution W η) where
  place : Tile → Equiv.Perm ℕ
  apart : Pairwise (fun i j => Disjoint (place i '' S.palette i) (place j '' S.palette j))

lemma Solution.stock (S : Solution W η) : Nonempty (Stock S) := by
  obtain ⟨p, -, -, h⟩ := Colors.copies finite_empty (S.A.fin.union S.star.finite)
    (empty_disjoint _) Tile
  have sub (i) : S.palette i ⊆ S.A.zone ∪ S.side := by
    cases i
    · exact subset_union_left
    · exact subset_union_right
  exact ⟨p, fun {i j} ne => (h ne).mono (image_mono (sub i)) (image_mono (sub j))⟩

def Solution.B (S : Solution W η) : Corner R :=
  ⟨S.side \ {S.y}, S.r, S.star.finite.sdiff, S.star.locR, S.star.idemR, S.star.posR⟩

namespace Stock
variable (P : Stock S)

def zone (i : Tile) := P.place i '' S.palette i

def tile : Tile → Corner R
  | .core v => S.A.move (P.place (core v))
  | .wing w => S.B.move (P.place (wing w))

lemma sub (i) : (P.tile i).zone ⊆ P.zone i := by
  cases i
  · exact Subset.rfl
  · exact image_mono sdiff_subset

lemma sep {i j} (ne : i ≠ j) : Disjoint (P.zone i) (P.zone j) := P.apart ne
lemma cw (v w) : Disjoint (P.zone (core v)) (P.zone (wing w)) := P.sep (by simp)

lemma pair_exists (v w) :
    ∃ π : Equiv.Perm ℕ, EqOn π (P.place (core v)) S.A.zone ∧
      EqOn π (P.place (wing w)) S.side :=
  Colors.merge S.A.fin S.star.finite S.star.apart (P.cw v w)

def pair (v w) := (P.pair_exists v w).choose

lemma pair_core (v w) : EqOn (P.pair v w) (P.place (core v)) S.A.zone :=
  (P.pair_exists v w).choose_spec.1

lemma pair_wing (v w) : EqOn (P.pair v w) (P.place (wing w)) S.side :=
  (P.pair_exists v w).choose_spec.2

def pin (w) := P.place (wing w) S.y

lemma pin_in (w) : P.pin w ∈ P.zone (wing w) := ⟨_, S.star.has, rfl⟩

lemma pin_inj : Function.Injective P.pin := fun w w' e => by
  by_contra ne
  exact disjoint_left.mp (P.sep (fun h => ne (Tile.wing.inj h))) (P.pin_in w) (e.symm ▸ P.pin_in w')

lemma pin_out (w i) : P.pin w ∉ (P.tile i).zone := by
  by_cases h : wing w = i
  · subst i
    rintro ⟨_, ⟨_, ne⟩, e⟩
    exact ne ((P.place _).injective e)
  · exact fun hw => disjoint_left.mp (P.sep h) (P.pin_in _) (P.sub i hw)

def cuts (J : Finset Tile) := J.inf (fun i => (P.tile i).cut)

def area (J : Finset Tile) : Set ℕ := {x | ∃ i ∈ J, x ∈ (P.tile i).zone}

lemma area_insert (i J) : P.area (insert i J) = (P.tile i).zone ∪ P.area J := by
  ext; simp [area]

lemma area_disjoint {i J} (h : i ∉ J) : Disjoint (P.zone i) (P.area J) :=
  disjoint_left.mpr fun _ hx ⟨j, hj, hy⟩ =>
    disjoint_left.mp (P.sep (fun (e : i = j) => h (e.symm ▸ hj))) hx (P.sub j hy)

lemma assembled (J) : ∃ A : Corner R, A.zone = P.area J ∧ A.cut = P.cuts J := by
  induction J using Finset.induction with
  | empty =>
    refine ⟨⟨∅, 1, finite_empty, Lab.on_one _, one_mul _, by simp⟩, ?_, ?_⟩
    · simp [area]
    · simp [Corner.cut, cuts]
  | insert i J h ih =>
    obtain ⟨B, hz, hc⟩ := ih
    have d : Disjoint (P.tile i).zone B.zone := hz.symm ▸
      (P.area_disjoint h).mono_left (P.sub i)
    refine ⟨(P.tile i).join B d, ?_, ?_⟩
    · rw [P.area_insert, ← hz]; rfl
    · rw [Corner.cut_join, hc, cuts, cuts, Finset.inf_insert]

def all := (P.assembled Finset.univ).choose

def U := P.all.cut

lemma all_area : P.all.zone = P.area Finset.univ := (P.assembled _).choose_spec.1
lemma all_cut : P.U = P.cuts Finset.univ := (P.assembled _).choose_spec.2

lemma le_U {V : Cut R} : V ≤ P.U ↔ ∀ i, V ≤ (P.tile i).cut := by
  rw [P.all_cut, cuts, Finset.le_inf_iff]; simp

lemma sub_tile (i) : P.U ≤ (P.tile i).cut := P.le_U.mp le_rfl i

lemma pin_outside (w) : P.pin w ∉ P.all.zone := by
  rw [P.all_area]; exact fun ⟨i, _, h⟩ => P.pin_out w i h

def site (v) := P.place (core v) ∘ S.s

lemma nice (v) : Nice W S.good P.all (P.site v) := by
  let i := core v
  let J := Finset.univ.erase i
  have e : insert i J = Finset.univ := Finset.insert_erase (Finset.mem_univ _)
  obtain ⟨B, bz, bc⟩ := P.assembled J
  have d : Disjoint (P.tile i).zone B.zone := bz.symm ▸
    (P.area_disjoint (Finset.notMem_erase i _)).mono_left (P.sub i)
  let A := (P.tile i).join B d
  have stage : Nice W S.good (P.tile i) (P.site v) := S.nice.move _
  have h : Nice W S.good A (P.site v) := stage.join d
  have z : P.all.zone = A.zone := by rw [P.all_area, ← e, P.area_insert, ← bz]; rfl
  have c : P.all.cut = A.cut := by
    change P.U = _
    rw [P.all_cut, ← e, cuts, Finset.inf_insert]
    exact (Corner.cut_join d).trans (by rw [bc]; rfl) |>.symm
  exact ⟨h.inj, fun j => z.symm ▸ h.mem j, fun hj ha => by
    rw [c]; exact h.low hj (z ▸ ha)⟩

def region (J : Finset Tile) : Set ℕ := {x | ∃ i ∈ J, x ∈ P.zone i}

lemma zone_sub {i J} (h : i ∈ J) : P.zone i ⊆ P.region J := fun _ x => ⟨_,h,x⟩

lemma amplify {f : R} {z : ℝ} (J) (loc : On (P.region J) f)
    (h : out f (P.cuts J) ≤ z * mass (P.cuts J)) :
    out f P.U ≤ z * mass P.U := by
  obtain ⟨A, az, ac⟩ := P.assembled J
  obtain ⟨B, bz, bc⟩ := P.assembled Jᶜ
  have d : Disjoint (P.region J) B.zone := by
    rw [bz]
    exact disjoint_left.mpr fun _ ⟨i, hi, hx⟩ =>
      disjoint_left.mp (P.area_disjoint (by simpa using hi)) hx
  have d' : Disjoint A.zone B.zone := by
    rw [az]; apply d.mono_left; exact fun _ ⟨i, hi, hx⟩ => ⟨i, hi, P.sub i hx⟩
  have e : (A.join B d').cut = P.U := by
    rw [Corner.cut_join, ac, bc, P.all_cut, cuts, cuts, cuts, ← Finset.inf_union]
    simp
  rw [← e, Corner.out_join d' (loc.mono (disjoint_left.mp d)), Corner.mass_join, ac, mul_left_comm z]
  exact mul_le_mul_of_nonneg_left h (Lab.rk_nn _)

def D (v w) := ren (P.pair v w) S.d

lemma D_on {v w s} (h : P.zone (core v) ⊆ s) (k : P.zone (wing w) ⊆ s) :
    On s (P.D v w) :=
  S.star.locD.move <| by
    rintro x (a|b)
    · rw [P.pair_core v w a]; exact h ⟨_,a,rfl⟩
    · rw [P.pair_wing v w b]; exact k ⟨_,b,rfl⟩

lemma ren_r (v w) : ren (P.pair v w) S.r = (P.tile (wing w)).p :=
  Lab.ren_eq (S.star.locR.mono sdiff_subset) (P.pair_wing v w)

lemma ren_A (v w) : ren (P.pair v w) S.A.p = (P.tile (core v)).p :=
  Lab.ren_eq S.A.on (P.pair_core v w)

def model (v w) := (P.tile (core v)).p * E.digit S.q (P.site v S.j) (P.pin w)

lemma error (v w) :
    out (P.D v w - P.model v w) P.U ≤ 20*g.ρ * mass P.U := by
  apply P.amplify {core v, wing w}
  · apply (P.D_on (P.zone_sub (by simp)) (P.zone_sub (by simp))).sub
    apply ((P.tile (core v)).on.mono ((P.sub _).trans (P.zone_sub (by simp)))).mul
    apply E.digit_on
    · exact ⟨core v, by simp, _, S.nice.mem S.j, rfl⟩
    · exact ⟨wing w, by simp, P.pin_in _⟩
  have h := S.error
  rw [← Cut.mass_move (P.pair v w), ← out.move (P.pair v w), map_sub, map_mul,
    E.ren_digit, P.pair_core v w (S.nice.mem _), P.pair_wing v w S.star.has, Cut.move_inf,
    Corner.cut, Cut.move_im, Cut.move_im, P.ren_r, P.ren_A] at h
  rw [cuts, Finset.inf_insert, Finset.inf_singleton]
  exact h

private lemma pair_twice (v) {w w'} (ne : w ≠ w') :
    ∃ τ : Equiv.Perm ℕ, EqOn τ (P.pair v w) (S.A.zone ∪ S.side) ∧
      EqOn (S.σ.trans τ) (P.pair v w') (S.A.zone ∪ S.side) := by
  let f := S.σ.symm.trans (P.pair v w')
  have d : Disjoint (P.pair v w '' (S.A.zone ∪ S.side)) (f '' (S.σ '' S.side)) := by
    have e : f '' (S.σ '' S.side) = P.pair v w' '' S.side := by
      rw [image_image]; simp [f]
    rw [e, image_union, (P.pair_core v w).image_eq, (P.pair_wing v w).image_eq,
      (P.pair_wing v w').image_eq, disjoint_union_left]
    exact ⟨P.cw v w', P.sep (by simpa using ne)⟩
  obtain ⟨τ,h,k⟩ := Colors.merge (S.A.fin.union S.star.finite) (S.star.finite.image _) S.star.fresh d
  refine ⟨τ,h,?_⟩
  rintro x (a|b)
  · rw [Equiv.trans_apply, S.star.fixed a, id_eq, h (Or.inl a), P.pair_core v w a, P.pair_core v w' a]
  · rw [Equiv.trans_apply, k ⟨_,b,rfl⟩]
    simp [f]

lemma star (v) {w w'} (ne : w ≠ w') :
    out (cm (P.D v w) (P.D v w')) P.U ≤ η * mass P.U := by
  let J : Finset Tile := {core v, wing w, wing w'}
  apply P.amplify J
  · have a : On (P.region J) (P.D v w) :=
      P.D_on (P.zone_sub (by simp [J])) (P.zone_sub (by simp [J]))
    have b : On (P.region J) (P.D v w') :=
      P.D_on (P.zone_sub (by simp [J])) (P.zone_sub (by simp [J]))
    exact (a.mul b).sub (b.mul a)
  obtain ⟨τ,h,k⟩ := P.pair_twice v ne
  have z := S.star.comm
  have r := (S.star.locR.mono sdiff_subset).mono (subset_union_right (s := S.A.zone))
  rw [← Cut.mass_move τ, ← out.cm_move τ, Cut.move_inf, Cut.move_inf,
    Cut.move_im, Cut.move_im, Cut.move_im, ← Lab.ren_trans, ← Lab.ren_trans,
    Lab.ren_eq S.star.locD h, Lab.ren_eq S.star.locD k,
    Lab.ren_eq (S.A.on.mono subset_union_left) h, Lab.ren_eq r h, Lab.ren_eq r k,
    P.ren_A, P.ren_r, P.ren_r, inf_assoc] at z
  unfold J
  rw [cuts, Finset.inf_insert, Finset.inf_insert, Finset.inf_singleton]
  exact z

end Stock
end OAI.NumberTheory.BSD.RADCOM.C08.Approx
