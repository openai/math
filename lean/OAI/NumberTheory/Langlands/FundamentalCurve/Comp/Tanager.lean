module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Swan
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Tremolo

/-! Dye with vertical bins on each axis. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Toric Shutter
open scoped Ac

variable {B : Base} {L : ℝ} {G : Type} {Y : Yard B L} [Full B.R]
variable [Fintype G] {s : Shirt Y G} {ι : Type}
open MDS DyadRoot

lemma matches_grid {p : Nat.Primes} (o : p.val ≠ 2) (j : ℤ) (k : ℕ) :
    ∃ g : MulAut (grid k), ∀ z, Site.Matched p j (pin z) (pin (g z)) := by
  have c : Nat.Coprime (Nat.card (grid k)) p.val := by
    rw [card_grid]
    exact (Nat.coprime_primes Nat.prime_two p.prop |>.mpr (Ne.symm o)).pow_left _
  let g : MulAut (grid k) := ⟨powCoprime c,fun _ _ => mul_pow ..⟩
  have w z : pin (g z) = Site.frob p (pin z) := rfl
  have x m z : (Site.frob p)^[m] (pin z) = pin ((g^m) z) := by
    induction m generalizing z with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply,←w,ih,pow_succ]; rfl
  refine ⟨(g ^ (-j).toNat)⁻¹ * g ^ j.toNat,fun z => ?_⟩
  rw [Site.Matched,x,x,← MulAut.mul_apply,mul_inv_cancel_left]

variable {k n : ℕ} [Fintype (DyadRoot.grid k)] [NeZero n]

namespace Shirt.Valid
variable (d : s.Valid)

lemma penny_curl (i) (z : grid k) (j : Fin n) :
    d.Penny (fun I w => ((d.spindle I w i).curl z j).lit) := by
  have m := Thrifty.inf d.careful
    (d.packet i (pin z) (1 * notch k j.succ))
    (Thrifty.sup d.careful (d.packet i .infinity (1*(1/2^k-notch k j.castSucc)))
      (Thrifty.iSup d.careful (fun x : {x // x ≠ z} => d.packet i (pin x.val) (1/2^k))))
  have t I w : (d.spindle I w i).w = 1 := Rat.cast_one
  simp only [curl_lit,wick_lit,wick_dim,t]
  exact m

variable [ETape.StructureAPI]

abbrev wheel (e : ι ↪ ℕ) (I w) := (d.shed w e (Tax.tight I)).toRack

lemma penny_fluted [Fintype ι] (e : ι ↪ ℕ) (a : ι → Flute k n) :
    d.Penny (fun I w => ((d.wheel e I w).fluted k n).part a) := by
  have z := Thrifty.iInf d.careful d.top_penny
    (fun i => d.penny_curl (e i) (a i).1 (a i).2)
  exact z

variable [Fintype ι]

lemma fluted_motion (e : ι ↪ ℕ) (p I) {u w} (l : u ≤ w) (a : ι → Flute k n) :
    (s.erase p I u w).push (((d.wheel e I w).fluted k n).part a) ≤
      ((d.wheel e I u).fluted k n).part a := by
  have q (i) : Tune ((d.wheel e I w).ax i) ((d.wheel e I u).ax i)
      (.id _) (.id _) (Equiv.refl (grid k)) (s.erase p I u w) :=
    ⟨rfl,polished_id _, polished_id _,
     fun _ _ => d.packet_motion p I l _ _ _,fun _ => d.packet_motion p I l _ _ _⟩
  exact fluted_sends q a

lemma fluted_sub (e : ι ↪ ℕ) {I K : Box L} (w) (l : K ≤ I) (a : ι → Flute k n) :
    (s.inc I K w).push (((d.wheel e K w).fluted k n).part a) ≤
      ((d.wheel e I w).fluted k n).part a := by
  have q (i) : Tune ((d.wheel e K w).ax i) ((d.wheel e I w).ax i)
      (.id _) (.id _) (Equiv.refl (grid k)) (s.inc I K w) :=
    ⟨rfl,polished_id _, polished_id _,
     fun _ _ => Mor.push_le_iff.mpr (d.packet_res l ..).ge,
     fun _ => Mor.push_le_iff.mpr (d.packet_res l ..).ge⟩
  exact fluted_sends q a

end Shirt.Valid

variable (d : s.Valid) [Fintype ι] [ETape.StructureAPI]

def Rhyme (a c : ι → Flute k n) :=
  ∃ g : MulAut (grid k), c = fun j => (g (a j).1, (a j).2)

variable (k n)
namespace Bobbin

abbrev tanager (b : Bobbin s ι) (t : Shirt.Spool Y b.base) :
    Reed.Dye (b.stave d t) (ι → Flute k n) where
  shade I w := (d.wheel b.grid.index I (b.base+w)).fluted k n
  weight _ := 1 / Nat.card (ι → Flute k n)
  encounter := Rhyme

namespace Good

variable [ETape.DepthAPI] [B.Regular] [GroupingKit B.R] [∀ v : B.R.Place, v.canSpec.Good]
  {b : Bobbin s ι} (h : b.Good) (t : Shirt.Spool Y b.base)
include h

lemma tanager_rules : (b.tanager k n d t).Rules := by
  let r := d.wheel b.grid.index
  constructor
  · intro I w a
    have e := (r I (b.base+w)).fluted_rank (Rack.holds_top _) a
    rw [inf_top_eq,Sb.rk_top,div_eq_mul_one_div] at e
    exact e
  · intro a
    have e := h.thrift d t (d.penny_fluted b.grid.index a)
    exact e
  · intro p I u w a _ _ l
    rw [h.stave_rad d t p I l]
    exact d.fluted_motion _ p I (add_le_add le_rfl l) a
  · intro I K w a l _
    rw [h.stave_res d t w l]
    exact d.fluted_sub _ _ l _
  · intro p I w x y k big
    exact Rack.fluted_persists (fun i => h.polished d k big _ _ _ _ _)
  · intro p j I K w x y a o big c
    obtain ⟨g,l⟩ := matches_grid (show p.val ≠ 2 from by omega) j k
    have tune i : Tune ((r K (b.base+w)).ax i) ((r I (b.base+w)).ax i)
        ((B.prime p).canSpec.spMono x y (b.fabric d K (b.base+w)))
        ((B.prime p).canSpec.spMono x y (b.fabric d I (b.base+w)))
        g.toEquiv (b.cross d p x y I K (b.base+w)) :=
      ⟨rfl,h.polished d o big x y _ _ _,h.polished d o big x y _ _ _,
        fun z t => h.packet_cross d o big x y c _ _ (pin_dot _) (l z) _,
        fun t => h.packet_cross d o big x y c _ _ dot_inf (match_inf ..) _⟩
    exact ⟨_,⟨g,rfl⟩,fluted_sends tune a⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Good
