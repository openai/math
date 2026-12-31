module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.ClipBox
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Pair

/-!
# Slot artwork

If boxes in a slot have ranks proportional to mass and a split of
the frequency band covers the slot, frequency shutters resolve the
slot. Every box is a bin times an age prefix.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

open ArithmeticIntersections Shutter
variable {L : ℝ} {I : Box L}

variable {C : Ac} [Abel C] [Measured C] {X : C}

/-- Abstract slot. -/
structure Fresco (I : Box L) (X : C) where
  cell : Box L → Sb X
  mono {J K} : J ≤ K → K ≤ I → cell J ≤ cell K
  rate : ℝ
  rank {J} : J ≤ I → rk (cell J) = rate * J.mass
  top : cell I = ⊤
  cover (l h : FBand L) : l.lo = I.band.lo → h.hi = I.band.hi → l.hi = h.lo →
    cell (I.withBand l) ⊔ cell (I.withBand h) = ⊤

namespace Fresco
variable (f : Fresco I X) {x y h : ℝ}

/-- Cell corresponding to positive inputs. -/
def index (xy : coord I x < coord I y) (hh : 0 < h) : Box L :=
  ⟨⟨_,_,xy,(sub_le_sub (coord_hi ..) (coord_lo ..)).trans I.band.short⟩,h,hh⟩

lemma index_le (xy : coord I x < coord I y) (hh : 0 < h) (le : h ≤ I.age) :
    index xy hh ≤ I := ⟨⟨coord_lo .., coord_hi ..⟩,le⟩

def tile (x y h) :=
  if p : coord I x < coord I y ∧ 0 < h then f.cell (index p.1 p.2) else ⊥

lemma tile_cell (J : Box L) (lo : coord I x = J.band.lo)
    (hi : coord I y = J.band.hi) : f.tile x y J.age = f.cell J := by
  have lt : coord I x < coord I y := by rw [lo,hi]; exact J.band.lt
  rw [tile,dite_eq_left (And.intro lt J.pos)]
  exact congrArg f.cell (Box.ext (FBand.ext lo hi) rfl)

lemma tile_empty (e : coord I x = coord I y) (h) :
    f.tile x y h = ⊥ := by simp [tile,e]

lemma tile_zero (x y) : f.tile x y 0 = ⊥ := by simp [tile]

lemma tile_mono {x' y' h'}
    (l : coord I x' ≤ coord I x) (r : coord I y ≤ coord I y')
    (m : h ≤ h') (k : h' ≤ I.age) :
    f.tile x y h ≤ f.tile x' y' h' := by
  unfold tile
  split
  · rename_i p
    rw [dite_eq_left (And.intro (lt_of_le_of_lt l (p.1.trans_le r)) (p.2.trans_le m))]
    exact f.mono ⟨⟨l,r⟩,m⟩ (index_le _ _ k)
  · exact bot_le

lemma tile_rank (xy : coord I x ≤ coord I y) (n : 0 ≤ h) (k : h ≤ I.age) :
    rk (f.tile x y h) = f.rate*h*(coord I y - coord I x) := by
  rcases xy.eq_or_lt with e|p
  · rw [tile_empty f e,e,Sb.rk_bot]; simp
  rcases n.eq_or_lt with e|q
  · rw [←e,tile_zero,Sb.rk_bot]; simp
  rw [tile,dite_eq_left (And.intro p q),f.rank (index_le p q k), mul_assoc]
  rfl

private lemma low (x) : coord I I.band.lower ≤ coord I x :=
  (coord_left le_rfl).le.trans (coord_lo ..)
private lemma high (x) : coord I x ≤ coord I I.band.upper :=
  (coord_hi ..).trans (coord_right le_rfl).ge

lemma tile_full :
    f.tile I.band.lower I.band.upper I.age = ⊤ :=
  (f.tile_cell _ (coord_left le_rfl) (coord_right le_rfl)).trans f.top

lemma tile_cover (x) :
    f.tile I.band.lower x I.age ⊔ f.tile x I.band.upper I.age = ⊤ := by
  rcases (low (I:=I) x).eq_or_lt with e|l
  · rw [f.tile_empty e, f.tile_cell I (e.symm.trans (coord_left le_rfl))
      (coord_right le_rfl), f.top, bot_sup_eq]
  rcases (high (I:=I) x).eq_or_lt with e|r
  · rw [f.tile_empty e, f.tile_cell I (coord_left le_rfl)
      (e.trans (coord_right le_rfl)), f.top, sup_bot_eq]
  rw [tile,tile,dite_eq_left (And.intro l I.pos),dite_eq_left (And.intro r I.pos)]
  exact f.cover (index l I.pos).band (index r I.pos).band
    (coord_left le_rfl) (coord_right le_rfl) rfl

def pre (x : ℝ) : Shutter X where
  lit := f.tile I.band.lower x I.age
  dim := f.tile x I.band.upper I.age
  split := by
    refine ⟨disjoint_iff.mpr ((eq_of_le_of_rk_ge bot_le ?_).symm),
      codisjoint_iff.mpr (f.tile_cover _)⟩
    have r := rk_sup_add_rk_inf (f.tile I.band.lower x I.age)
      (f.tile x I.band.upper I.age)
    rw [f.tile_cover,← f.tile_full, f.tile_rank (low _) I.pos.le le_rfl,
      f.tile_rank (low _) I.pos.le le_rfl,f.tile_rank (high _) I.pos.le le_rfl] at r
    rw [Sb.rk_bot]
    linarith only [r]

lemma tile_lit (x) (k : h ≤ I.age) :
    f.tile x y h ≤ (f.pre y).lit :=
  f.tile_mono (low _) le_rfl k le_rfl
lemma tile_dim (y) (k : h ≤ I.age) :
    f.tile x y h ≤ (f.pre x).dim :=
  f.tile_mono le_rfl (high _) k le_rfl

lemma tile_div {z} (xy : coord I x ≤ coord I y) (yz : coord I y ≤ coord I z)
    (n : 0 ≤ h) (k : h ≤ I.age) :
    f.tile x y h ⊔ f.tile y z h = f.tile x z h := by
  refine eq_of_le_of_rk_ge (sup_le (f.tile_mono le_rfl yz le_rfl k)
    (f.tile_mono xy le_rfl le_rfl k)) ?_
  have bot := le_bot_iff.mp ((inf_le_inf (f.tile_lit x k)
    (f.tile_dim z k)).trans (f.pre y).lit_inf_dim.le)
  have r := rk_sup_add_rk_inf (f.tile x y h) (f.tile y z h)
  rw [bot,Sb.rk_bot,add_zero,f.tile_rank xy n k, f.tile_rank yz n k] at r
  rw [r,f.tile_rank (xy.trans yz) n k]
  exact le_of_eq (by ring)

omit [Measured C] in
private lemma split_l {a : Shutter X} {U V} (l : U ≤ a.lit) (r : V ≤ a.dim) :
    (U ⊔ V) ⊓ a.lit = U := by
  rw [sup_inf_assoc_of_le _ l,inf_comm]
  rw [le_bot_iff.mp ((inf_le_inf le_rfl r).trans a.lit_inf_dim.le),sup_bot_eq]

variable (r : Tax I)

def base : BaseGeo X where
  freq := r.freq
  positive := r.pos
  age u := f.tile I.band.lower I.band.upper (r.clock u)
  mono _ _ h := f.tile_mono le_rfl le_rfl (r.mono h) (r.le _)
  band :=
    { pre := f.pre
      mono := fun _ _ h =>
        ⟨f.tile_mono le_rfl (coord_mono I h) le_rfl le_rfl,
          f.tile_mono (coord_mono I h) le_rfl le_rfl le_rfl⟩
      bot := Shutter.ext
        (f.tile_empty ((coord_left le_rfl).trans (coord_left r.lo).symm) _)
        ((f.tile_cell I (coord_left r.lo) (coord_right le_rfl)).trans f.top)
      top := Shutter.ext
        ((f.tile_cell I (coord_left le_rfl) (coord_right r.hi)).trans f.top)
        (f.tile_empty ((coord_right r.hi).trans (coord_right le_rfl).symm) _) }
  keeps x u := by
    rw [← f.tile_div (low x) (high x) (r.nn u) (r.le u)]
    exact (keeps_le_lit (f.tile_lit _ (r.le u))).sup
      (keeps_le_dim (f.tile_dim _ (r.le u)))

lemma tile_bin (i : Strip) (n : 0 ≤ h) (k : h ≤ I.age) :
    f.tile I.band.lower I.band.upper h ⊓ ((f.base r).band.bin i).lit =
    f.tile i.lo i.hi h := by
  change _ ⊓ ((f.pre i.hi).lit ⊓ (f.pre i.lo).dim) = _
  rw [←inf_assoc, ←f.tile_div (low i.hi) (high _) n k,
    split_l (f.tile_lit _ k) (f.tile_dim _ k),
    ← f.tile_div (low i.lo) (coord_mono I i.ok) n k, sup_comm]
  exact split_l (a:=(f.pre i.lo)ᶜ) (f.tile_dim _ k) (f.tile_lit _ k)

lemma bin (i : Strip) :
    ((f.base r).band.bin i).lit = f.tile i.lo i.hi I.age := by
  rw [← f.tile_bin r i I.pos.le le_rfl, f.tile_full,top_inf_eq]

/-- Test a tile against a property, reducing to subboxes. -/
lemma tile_induction (x y h) (k : h ≤ I.age) (P : Sb X → Prop)
    (z : P ⊥) (w : ∀ J ≤ I, coord I x = J.band.lo → coord I y = J.band.hi →
      h = J.age → P (f.cell J)) :
    P (f.tile x y h) := by
  unfold tile
  split
  · exact w _ (index_le _ _ k) rfl rfl rfl
  · exact z

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Fresco
