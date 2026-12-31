module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint.Book.Aligned
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint.Bundle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint.Raw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPAllot
import OAI.NumberTheory.Langlands.RawPP.Height.HeightZeros
import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomOps
import OAI.NumberTheory.Langlands.PP.Prod
import OAI.NumberTheory.Langlands.RawPP.Model.RelModel
import OAI.NumberTheory.Langlands.RawPP.Length.LengthVal

/-!
# Alignment via repeated coordinates
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Imprint

open Langlands

open Set
open scoped Langlands.Ac

section Lin

variable {S : Space} (K : S.Closed)
  {a b c : Mat}

private lemma rank_map_le (f : Mor a b) (p : S.pred a) :
    S.len (S.map f p) ≤ S.len p :=
  calc
    _ ≤ _ + _ := le_add_of_nonneg_left (S.rk_nonneg _)
    _ = _ := (S.len.add f p).symm

/-- Surjection *from* y to x. -/
private def Hit (K : S.Closed) (x : S.pred a) (y : S.pred b) : Prop :=
  ∃ r : S.pred (bip a b),
    K.mem r ∧ S.len r ≤ S.len y ∧ S.map bip.fst r = x ∧ S.map bip.snd r = y

variable {K} {x x' : S.pred a} {y : S.pred b} {z : S.pred c}

private lemma Hit.join (h : Hit K x y) (h' : Hit K x' z) :
    Hit K (x ⊔ x') (S.prod y z) := by
  obtain ⟨r, kr, lr, rfl, rfl⟩ := h
  obtain ⟨s, ks, ls, rfl, rfl⟩ := h'
  refine ⟨S.map (bip.map (aid _) bip.inl) r ⊔ S.map (bip.map (aid _) bip.inr) s,
    K.sup (K.map _ kr) (K.map _ ks), ?_, ?_, ?_⟩
  · rw [S.len.prod]
    refine ((le_add_of_nonneg_right (S.rk_nonneg _)).trans
      (S.len.sup_add_inf _ _).le).trans ?_
    exact add_le_add ((rank_map_le _ r).trans lr) ((rank_map_le _ s).trans ls)
  · rw [PP.map_sup, ← PP.map_seq, ← PP.map_seq, bip.map_fst, bip.map_fst]
    simp
  · rw [PP.map_sup, ← PP.map_seq, ← PP.map_seq, bip.map_snd, bip.map_snd,
      PP.map_seq, PP.map_seq, PP.prod_eq_sup]

variable {y w : S.pred a}

private lemma hit (kx : K.mem x) (ky : K.mem y) (kw : K.mem w)
    (hy : y ⊔ w = ⊤) (hx : x ⊓ w = ⊥) (l : S.len x = S.len y) :
    Hit K x y := by
  let r := S.prod x y ⊓ S.pre (bip.fst - bip.snd) w
  have kr : K.mem r := K.inf (K.inf (K.pre _ kx) (K.pre _ ky)) (K.pre _ kw)
  have nul : r ⊓ S.pre bip.snd ⊥ = ⊥ := by
    simp [pp_chase, r] at hx ⊢
    exact hx
  have full : S.map bip.fst r = x := by
    simp [pp_chase, r] at hy ⊢
    intro z
    refine ⟨fun ⟨_, ⟨hz, _⟩, _⟩ => hz, fun hz => ?_⟩
    obtain ⟨t, ht, u, hu, rfl⟩ := hy z
    exact ⟨t, ⟨hz, ht⟩, by simpa using hu⟩
  have len := S.len.map_of_inf_eq_bot _ _ nul
  have le := (S.le_prod_iff.mp (show r ≤ S.prod x y from inf_le_left)).2
  have e := eq_of_le_of_rk_ge le
    (l.ge.trans ((congrArg (fun p => S.len p) full).ge.trans ((rank_map_le _ _).trans len.ge)))
  rw [e] at len
  exact ⟨r, kr, len.ge, full, e⟩

end Lin

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

private lemma aux (j : ℝ) (s : Finset ℝ) {u : ℝ} (h : 0 ≤ u) :
    ∃ g : MP G ℝ, (∀ i ∈ g.support, i < j) ∧ g.mass = u ∧ Disjoint g.support s := by
  obtain ⟨i, hi, h'⟩ := (Set.Iio_infinite j).exists_notMem_finset s
  obtain ⟨q, hq⟩ := exists_profile_mass G h
  have e : (Finsupp.single i q).support ⊆ {i} := Finsupp.support_single_subset
  exact ⟨.single i q, fun _ x => Finset.mem_singleton.mp (e x) ▸ hi,
    (MP.mass_single i q).trans hq, Disjoint.mono_left e
      (Finset.disjoint_singleton_left.mpr h')⟩

variable (B : Book G)

/-- First coordinate. -/
private def head (p : PacketName) (f : MP G ℝ) : B.carrier.pred Mat.one :=
  B.carrier.map bip.fst (B.slot p f)

private def flat (p : PacketName) (j : ℝ) : B.carrier.Closed :=
  context B.carrier {p.wire} ⊓ (B.gauge j).zeros

private lemma aligned (hd : ∀ p f, B.slot p f = p.fill (head B p f)) : B.Aligned := by
  intro j p f hf mf
  let v := head B p
  let K := flat B p j
  have mem (g : MP G ℝ) (hg : ∀ i ∈ g.support, i < j) : K.mem (v g) :=
    K.map _ ⟨B.supports _ _, B.fresh _ _ _ hg⟩
  have union g b : v (g ⊔ b) = v g ⊔ v b := by
    simp only [v, head, B.union]
    exact PP.map_sup ..
  have wp := p.width_pos
  have w : 1 ≤ p.width := by unfold PacketName.width; linarith
  have len (g : MP G ℝ) (hg : g.mass ≤ p.width) :
      B.carrier.len (v g) = g.mass / p.width := by
    apply (eq_div_iff wp.ne').mpr
    rw [mul_comm, ← p.len_fill, ← hd, B.rank, min_eq_right hg]
  have top (g : MP G ℝ) (hg : g.mass = p.width) : v g = ⊤ :=
    eq_of_le_of_rk_ge le_top (show B.carrier.len ⊤ ≤ B.carrier.len (v g) by
      rw [len _ hg.le, hg, div_self wp.ne', B.carrier.len_one])
  have one (g : MP G ℝ) (hg : ∀ i ∈ g.support, i < j) (mg : g.mass = 1) :
      Hit K (v g) (v f) := by
    obtain ⟨h, hh, mh, d⟩ := aux (G := G) j (f.support ∪ g.support)
      (u := p.width - 1) (by linarith)
    rw [Finset.disjoint_union_right] at d
    refine hit (mem g hg) (mem f hf) (mem h hh) ?_ ?_ ?_
    · rw [← union]
      apply top
      rw [MP.mass_sup_epochs d.1.symm, mf, mh, add_sub_cancel]
    · apply Eq.symm; apply eq_of_le_of_rk_ge bot_le
      have k := B.carrier.len.sup_add_inf (v g) (v h)
      have e : (g ⊔ h).mass = p.width := by
        rw [MP.mass_sup_epochs d.2.symm, mg, mh, add_sub_cancel]
      rw [← union, len _ e.le, e, len g (by rwa [mg]), len h (by rw [mh]; linarith),
        ← add_div, mg, mh, add_sub_cancel] at k
      change B.carrier.len _ ≤ B.carrier.len _
      rw [B.carrier.len.bot]
      exact (add_eq_left.mp k).le
    · rw [len g (by rwa [mg]), len f (by rwa [mf]), mf, mg]
  have many n : ∃ g : MP G ℝ, g.mass = (n : ℕ) + (1 : ℝ) ∧
      Hit K (v g) (stack B.carrier (v f) n) := by
    induction n with
    | zero => exact ⟨f, by simpa using mf, one f hf mf⟩
    | succ n ih =>
      obtain ⟨g, mg, k⟩ := ih
      obtain ⟨h, hh, mh, d⟩ := aux (G := G) j g.support zero_le_one
      refine ⟨h ⊔ g, ?_, ?_⟩
      · rw [MP.mass_sup_epochs d, mg, mh]; push_cast; ring
      · rw [union]
        exact (one h hh mh).join k
  obtain ⟨g, mg, k⟩ := many (p.n + 1)
  have k' : Hit (a := Mat.one) K ⊤ (B.slot p f) := by
    rw [hd, ← top g (by rw [mg]; unfold PacketName.width; push_cast; ring)]
    exact k
  obtain ⟨r, kr, l, a, b⟩ := k'
  have m : B.carrier.len (B.slot p f) = 1 := by rw [B.rank, mf, min_eq_right w]
  refine ⟨m, r, kr.1, kr.2, le_antisymm (l.trans m.le) ?_, a, b⟩
  rw [← m, ← b]
  exact rank_map_le _ _

public theorem Book.aligned_of_embedding {S : Space} (F : B.carrier.NomEmb S)
    (h : ∀ p f, ∃ x, F (B.slot p f) = p.fill x) :
    B.Aligned := by
  have cp (y : B.carrier.pred Mat.one) (n : ℕ) :
      F (stack B.carrier y n) = stack S (F y) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [stack]
      erw [RawPP.Hom.app_prod, ih]
  refine aligned B (fun p f => F.injective ?_)
  obtain ⟨x, e⟩ := h p f
  have takeHead : F (head B p f) = x := by
    unfold head
    erw [RawPP.Hom.app_map, e]
    exact S.map_fst_prod x (stack S x p.n)
  rw [e]
  unfold PacketName.fill
  erw [cp, takeHead]

/-- In particular the hypothesis on f in Aligned is always inhabited. -/
public theorem has_fresh_unit_profile (j : ℝ) :
    ∃ f : MP G ℝ, (∀ i ∈ f.support, i < j) ∧ f.mass = 1 := by
  obtain ⟨f, h, e, -⟩ := aux (G := G) j ∅ zero_le_one
  exact ⟨f, h, e⟩

end Imprint
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
