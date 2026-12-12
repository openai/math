module

public import OAI.AlgebraicGeometry.ZilberPink.Listing.OpenTests
public import OAI.AlgebraicGeometry.ZilberPink.Listing.Upper
import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.ShortInvariant
import OAI.AlgebraicGeometry.ZilberPink.AG.QBasics

/-!
# Recognizing special points

Search over budget and finite packet containing our point.
The gap lets us *positively* certify MT commutativity by a
near-period condition.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Listing

open OAI.NumberTheory.Transcendence Effective Geo
open AG Set Classical

open Groups (FI)

variable (T : Tile)

open Groups (TensorExpr)
open Period
open DegreeEstimates (Tuned Detects Gap Goal)
open Filter _root_.Topology

variable {T} {X : AffineSystem (T.ipow 1)} {e : TensorExpr}
variable (s : T.Spec) (h : X.Good) (t : Tuned T X)

variable {n m : ℕ}

include s in
lemma point_packet {x} (hx : T.special 1 {x}) (N : ℕ) :
    ∃ k ≥ N, ∃ Y : Set (T.Ext 1 Line), T.IntInput k Y ∧ Y.Finite ∧ x ∈ T.fst '' Y := by
  let z := T.pair (J := Line) x 0
  have q := qpt_pi_iff.mp (defined_singleton.mp (s.defined hx))
  have qz (i) : z i ∈ qbar := by
    rcases i with l|_
    · exact qpt_complex.mp (q l)
    · exact qbar.zero_mem
  obtain ⟨P,fin,hz,fz⟩ := finite_zero (fun i => ⟨z i,qz i⟩)
  obtain ⟨k,r⟩ := finite_cheap fin
  exact ⟨max k N, le_max_right _ _, _,
    ⟨P,fun _ hp => (r _ hp).mono (le_max_left ..),rfl⟩,
    fz.subset inter_subset_right,
    z, ⟨s.sub hx rfl,hz⟩, rfl⟩

include h t

lemma approximateSpecial_of_gap {p} (r : Gap T X e n m p)
    (a : ApproximateSpecial X e n m (X.V.P p)) : T.special 1 {X.place p} := by
  unfold ApproximateSpecial at a
  rw [weight_true X e p h, hodge_true X e p h rfl] at a
  obtain ⟨v,l,u,w,f⟩ := a
  have k := le_chord X e v (MumfordTate.keeps_iff_pan.mpr ⟨w,r v ((mem_scale ..).mp l) w f⟩)
  rw [isMulCommutative_iff_of_setLike] at u
  rw [t.cm, isMulCommutative_iff_of_setLike]
  exact fun _ ha _ hb => u _ (k ha) _ (k hb)

variable (w : MumfordTate.HasDetector X e)
include w

lemma eventually_mellow {p} (a : T.special 1 {X.place p}) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ l, ApproximateSpecial X e k l (X.V.P p) := by
  obtain ⟨v,u⟩ := w.exists_detector p
  obtain ⟨N,l⟩ := exists_nat_ge ‖v‖
  refine ⟨N,fun k lk l' => ?_⟩
  unfold ApproximateSpecial
  rw [weight_true X e p h, hodge_true X e p h rfl]
  obtain ⟨s',f⟩ := MumfordTate.keeps_iff_pan.mp u.toCuts.keeps
  refine ⟨v,(mem_scale ..).mpr (l.trans (by exact_mod_cast lk)),?_,s',sound X e v,f,?_⟩
  · rwa [chord_of X e v u.toCuts, ← t.cm]
  · rw [dist_self]; positivity

variable {f : ℕ → ℕ} (g : ∀ k, Goal T X e k (f k))
include s g

lemma point_test {p} (i : ZI p) (fin : p.Finite) :
    T.special 1 p ↔ ∃ k, ∃ Y : {Y : Set (T.Ext 1 Line) // Coded Y},
      T.IntInput k Y.1 ∧ Y.1.Finite ∧ p ⊆ T.fst '' Y.1 ∧
        hears X p (ApproximateSpecial X e k (f k)) := by
  obtain ⟨x,rfl⟩ := i.exists_singleton (dimZ_eq_zero.mpr fin)
  constructor
  · intro hx
    obtain ⟨j,hj⟩ := h.cover _ (t.base ▸ s.sub hx rfl)
    obtain ⟨N,u⟩ := eventually_mellow h t w ((h.section_lift _ _ hj).symm ▸ hx)
    obtain ⟨k,l,Y,inp,r,sub⟩ := point_packet s hx N
    exact ⟨k,⟨Y,⟨(inp.zc s).zk,inp.defined s⟩⟩,inp,r,
      singleton_subset_iff.mpr sub,j,x,hj,rfl,u k l _⟩
  · rintro ⟨k,Y,inp,r,sub,j,x',hj,rfl,a⟩
    obtain ⟨z,hz,rfl⟩ := sub rfl
    rw [← h.section_lift _ _ hj]
    exact approximateSpecial_of_gap h t ((g _).gap _ inp r z hz j hj) a

lemma recognize [ERep T.I] [Easy T.I]
    [ERep X.n] [Easy X.n] [ERep X.patch] [Easy X.patch]
    (c : Can (openTask X)) (hf : Eff f) : Can (recognizePointTask T) := by
  have := eff_image (T.qmorph_fst (r := 1) (J := Line))
  have := eff_packet s (J := Line)
  have := can_mellow X e h c
  eff_intro p sub i fin
  rw [point_test s h t w g i fin]
  eff

end OAI.AlgebraicGeometry.ZilberPink.Listing
