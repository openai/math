module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Restr
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Mix
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import OAI.NumberTheory.Langlands.CutsGap

/-!
# Bin windows at a finite sample
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Strata

open scoped NNReal
open Set

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] {S : Space}

variable (G) in
structure Sample where
  cells : Finset (Cell G)
  disj : (cells : Set (Cell G)).PairwiseDisjoint Cell.set
  sym : Subgroup Sym
  finite : Finite sym

namespace Sample

variable (s : Sample G)

instance : Fintype s.sym := letI := s.finite; Fintype.ofFinite _

def wt : ℝ := (Fintype.card s.sym : ℝ)⁻¹

theorem wt_pos : 0 < s.wt := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

theorem avg_const (r : ℝ) : s.wt * ∑ _g : s.sym, r = r := by
  have : (Fintype.card s.sym : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  simp [wt, this]

def sub (b : Bin G) : Finset (Cell G) := by
  classical exact s.cells.filter fun c => c.set ⊆ b.set

theorem mem_sub {b : Bin G} {c : Cell G} :
    c ∈ s.sub b ↔ c ∈ s.cells ∧ c.set ⊆ b.set := by simp [sub]

def mass (b : Bin G) : ℝ := ∑ c : s.sub b, c.1.area

abbrev Idx (b : Bin G) := s.sym × s.sub b

def emb {b c : Bin G} (h : c ≤ b) (i : s.Idx c) : s.Idx b :=
  (i.1, ⟨i.2, by
    obtain ⟨m, hc⟩ := s.mem_sub.mp i.2.property
    exact s.mem_sub.mpr ⟨m, hc.trans (Bin.le_def.mp h)⟩⟩)

variable (L : Cell G → Layer S)

@[instance_reducible]
def piece (b : Bin G) (i : s.Idx b) : Layer S :=
  (L i.2).restr (S.rename i.1) (fun p => S.len_smul i.1 p)

@[instance_reducible]
def mix (b : Bin G) : Layer S := Mix.layer s.wt s.wt_pos (s.piece L b)

theorem scale (b : Bin G) (d) (h : ∀ c, (L c d).scale = c.area * d) :
    (s.mix L b d).scale = s.mass b * d := by
  change s.wt * ∑ i : s.Idx b, (L i.2 d).scale = _
  rw [Fintype.sum_prod_type]
  simp only [h, ← Finset.sum_mul, ← mul_assoc, s.avg_const, mass]

theorem sp (b : Bin G) (d) {a} (p : S.pred a) (i : s.Idx b) :
    (s.mix L b d).sp p i = (L i.2 d).sp ((i.1 : Sym) • p) := rfl

theorem gap (b : Bin G) (d) {a} (p q : (s.mix L b d).dst.pred a) :
    (s.mix L b d).dst.len.gap p q =
      s.wt * ∑ i : s.Idx b, (L i.2 d).dst.len.gap (p i) (q i) :=
  Mix.window_gap _ _ (fun i => s.piece L b i d) _ _

theorem bonus (b : Bin G) (d) {a} (p q : S.pred a) :
    (s.mix L b d).bonus p q =
      s.wt * ∑ g : s.sym, ∑ c : s.sub b, (L c d).bonus ((g : Sym) • p) ((g : Sym) • q) := by
  refine (Mix.bonus _ _ (fun i => s.piece L b i d) _ _).trans ?_
  rw [Fintype.sum_prod_type]
  exact congrArg _ (Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun c _ =>
    (L c d).restr_bonus (S.rename g) (fun p => S.len_smul g p) p q)

def proj (b : Bin G) (i : s.Idx b) (d) :
    (s.mix L b d).dst.Hom (L i.2 d).dst :=
  RawPP.proj (fun i : s.Idx b => (L i.2 d).dst.toRawPP) i

def res {b c : Bin G} (h : c ≤ b) : (s.mix L b).Hom (s.mix L c) where
  onDepth d := RawPP.Hom.pi fun i => s.proj L b (s.emb h i) d
  map_lift _ _ _ _ := rfl

theorem res_sp {b c : Bin G} (h : c ≤ b) (d) {a} (p : S.pred a) :
    s.res L h d ((s.mix L b d).sp p) = (s.mix L c d).sp p := rfl

theorem res_refl (b : Bin G) (d) {a} (p : (s.mix L b d).dst.pred a) :
    s.res L (le_refl b) d p = p := rfl

theorem res_trans {b c f : Bin G} (h : c ≤ b) (k : f ≤ c) (d) {a}
    (p : (s.mix L b d).dst.pred a) :
    s.res L k d (s.res L h d p) = s.res L (k.trans h) d p := rfl

def shift (g : s.sym) (b : Bin G) : (s.mix L b).Hom (s.mix L b) where
  onDepth d := RawPP.Hom.pi fun i => s.proj L b (i.1 * g, i.2) d
  map_lift _ _ _ _ := rfl

theorem shift_sp (g : s.sym) (b : Bin G) (d) {a} (p : S.pred a) :
    s.shift L g b d ((s.mix L b d).sp p) = (s.mix L b d).sp ((g : Sym) • p) :=
  funext fun i => congrArg _ (mul_smul (i.1 : Sym) (g : Sym) p)

theorem shift_res (g : s.sym) {b c : Bin G} (h : c ≤ b) (d) {a}
    (p : (s.mix L b d).dst.pred a) :
    s.shift L g c d (s.res L h d p) = s.res L h d (s.shift L g b d p) := rfl

theorem shift_gap (g : s.sym) (b : Bin G) (d) {a}
    (p q : (s.mix L b d).dst.pred a) :
    (s.mix L b d).dst.len.gap (s.shift L g b d p) (s.shift L g b d q) =
      (s.mix L b d).dst.len.gap p q := by
  rw [s.gap, s.gap]
  exact congrArg _ (Fintype.sum_equiv (Equiv.prodCongr (Equiv.mulRight g) (Equiv.refl _))
    _ _ (fun _ => rfl))

theorem res_gap_sum {K : Type} [Fintype K] (b : Bin G) (c : K → Bin G)
    (h : ∀ i, c i ≤ b) (hd : Pairwise fun i j => Disjoint (c i).set (c j).set)
    (d) {a} (p q : (s.mix L b d).dst.pred a) :
    ∑ i, (s.mix L (c i) d).dst.len.gap (s.res L (h i) d p) (s.res L (h i) d q)
      ≤ (s.mix L b d).dst.len.gap p q := by
  let e : (Σ i, s.Idx (c i)) → s.Idx b := fun x => s.emb (h x.1) x.2
  have inj : Function.Injective e := by
    rintro ⟨i, x⟩ ⟨j, y⟩ heq
    have hx : x.2.val = y.2.val :=
      congrArg (fun z : s.Idx b => z.2.val) heq
    have : i = j := by
      by_contra ne
      obtain ⟨v, hv⟩ := x.2.val.nonempty
      exact disjoint_left.mp (hd ne) ((s.mem_sub.mp x.2.property).2 hv)
        ((s.mem_sub.mp y.2.property).2 (hx ▸ hv))
    subst j
    have : x = y := Prod.ext (congrArg (fun z : s.Idx b => z.1) heq) (Subtype.ext hx)
    subst y; rfl
  simp only [s.gap, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ s.wt_pos.le
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.map (⟨e, inj⟩ : _ ↪ _)))
    (fun i _ _ => (L i.2 d).dst.mono.gap_nonneg (p i) (q i)))
  rw [Finset.sum_map, Fintype.sum_sigma]
  exact le_rfl

theorem res_gap {b c : Bin G} (h : c ≤ b) (d) {a} (p q : (s.mix L b d).dst.pred a) :
    (s.mix L c d).dst.len.gap (s.res L h d p) (s.res L h d q)
      ≤ (s.mix L b d).dst.len.gap p q := by
  simpa using s.res_gap_sum L b (fun _ : Unit => c) (fun _ => h)
    (fun _ _ n => False.elim (n (Subsingleton.elim _ _))) d p q

end Sample
end Strata
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
