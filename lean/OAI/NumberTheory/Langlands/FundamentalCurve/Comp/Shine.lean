module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Hank
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Gain
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Seam
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Tender

/-! Shining through a matched cone. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Toric
open scoped Ac

variable {B : Base} {L : ℝ} {G : Type} {Y : Yard B L} [Full B.R]
variable [Fintype G] {s : Shirt Y G} {ι : Type} [Fintype ι]

section
variable [Nonempty G] [Excess B.R] {S : SectorRay B G}
    [∀ i, (S.v i).canSpec.Good]
    {A C : B.R.Bundle} {f : Mor A.gen C.gen}

omit [Full B.R] in
lemma Bill.shine (u : Tuck S A C f) {X : A.Cut} {t k : ℝ}
    (b : Bill A X t) (g : S.Good) (m : f.Monic) (p : 0 ≤ k)
    (e : ∀ a, k < a → u.Earns X (-a)) :
    Bill C (f.push X) (t + k * A.rank) := by
  rw [bill_iff (u.bound.rational_push b.rat)]
  have r : rk X ≤ A.rank := (rk_mono le_top).trans (Sb.rk_top _).le
  have d := u.degree g m b.rat e
  have l := b.bound
  unfold Audit.charge at *
  linarith only [d,l,mul_le_mul_of_nonneg_left r p]

end

variable [ETape.StructureAPI] (d : s.Valid)
  {I : Box L} (r : Tax I) {w : ℝ} {C T : B.R.Bundle} (m : Motif C ι)

omit [ETape.StructureAPI] in
lemma Shirt.Valid.clean_price (n : 0 ≤ w) :
    Bill (d.clean I w) ⊤ (s.mass I * I.band.upper * (w + s.fare I.band.len * I.age)) := by
  have k := d.price I n
  rw [(d.rational I w).d_eq,EReal.toReal_coe] at k
  exact bill_top.mpr k

lemma Shirt.Valid.bill_match (e : ι ↪ ℕ) (wide : I.mass < w) (k : C.Neutral)
    {t p} (h : Bill ((Y.slot 1 I w).tensor C) (m.cut (Y.loom e 1 w r) t) p) :
    Bill ((d.clean I w).tensor C) (m.cut (d.shed w e r) t)
      (s.mass I * I.band.upper * (w + s.fare I.band.len * I.age) * C.rank + p) := by
  have inc : (d.clean I w).Integral _ (s.active I w).incl :=
    ⟨_,(d.rational I w).subbundle_map⟩
  have a := (d.clean_price (I.mass_pos.trans wide).le (I := I)).tensor (bill_zero k)
  rw [Sb.rk_top,zero_mul,add_zero,←amb_inf (d.clean I w) C,map_top,map_top,
    top_inf_eq] at a
  have q := bill_pre (inc.tensor C.integral_aid) (Y.debit_tensor 1 wide k) a h
  rw [top_inf_eq] at q
  erw [(d.closed w e r).peel.cut] at q
  exact q

namespace Bobbin
variable (b : Bobbin s ι) (e : IsoA C.gen T.gen)

abbrev heddle (w) := d.shed (b.base+w) b.grid.index r

/-- Same generic match in the translated bundles, changing the horizontal basis by e. -/
def iridescent (w t : ℝ) : ((b.fabric d I (b.base+w)).tensor T).Cut :=
  (aid _ ⊗ₐ e.hom).push (m.cut (b.heddle d r w) t)

variable [ETape.DepthAPI]

lemma grow (p : Nat.Primes) {u : ℝ} (l : u ≤ b.base+w) (t) :
    (s.grow p I l ⊗ₐ e.hom).push (m.cut (d.shed u b.grid.index r) t) =
      b.iridescent d r m e w t := by
  unfold iridescent heddle
  erw [←(d.peel p l b.grid.index r).cut_push m t,←Mor.seq_push]
  rw [tMap_seq_tMap,Mor.seq_aid,Mor.aid_seq]

lemma erase (p : Nat.Primes) {u : ℝ} (l : u ≤ w) (t) :
    (s.erase p I (b.base+u) (b.base+w) ⊗ₐ aid _).push (b.iridescent d r m e w t) =
      b.iridescent d r m e u t := by
  rw [←b.grow d r m e p (add_le_add (le_refl b.base) l),←Mor.seq_push]
  unfold iridescent heddle
  rw [tMap_seq_tMap,d.grow_erase,Mor.seq_aid]
  rfl

lemma lower {b} (h : Good b) {u t F} (l : u ≤ w)
    (k : Bill ((b.fabric d I (b.base+w)).tensor T) (b.iridescent d r m e w t) F) :
    Bill ((b.fabric d I (b.base+u)).tensor T) (b.iridescent d r m e u t) F := by
  have a := d.damped s.ray.r I h (add_le_add (le_refl b.base) l)
  rw [←b.erase d r m e s.ray.r l]
  exact k.move ((a.travels (quiet ..)).tensor T.integral_aid)
    (a.iso.iso.tensor (.refl _)).hom_isIso.monic

namespace Good
variable [Nonempty ι] [Nonempty G] [Excess B.R] [SectorTwist] [Grouping B.R]
  [∀ v : B.R.Place, v.canSpec.Good] {b} {e}

lemma gain (h : b.Good) (k : Seam s.ray C T e m.toRack b.center)
    (woven : m.Woven (d.shed w b.grid.index r))
    {t F} (p : Bill ((d.clean I w).tensor C) (m.cut (d.shed w b.grid.index r) t) F) :
    Bill ((b.fabric d I (b.base+w)).tensor T) (b.iridescent d r m e w t)
      (F + (s.loss I + I.band.upper * b.mesh)*(s.mass I * C.rank)) := by
  obtain ⟨v,f⟩ := k.tucked
  have y := I.band.upper_pos
  have a := I.pos
  have log : 0 < logPrime s.ray.r := Real.log_pos (by exact_mod_cast s.ray.r.prop.one_lt)
  have nn := h.size
  have sh := dazzle (h.glow d w r) f
  have rk' : ((d.clean I w).tensor C).rank = s.mass I * C.rank :=
    (B.R.rank_tensor ..).trans (congrArg (· * C.rank) (d.rank I w))
  rw [←b.grow d r m e s.ray.r (h.add w),←rk']
  exact p.shine ((h.ribbon d I w).tensor v) d.ray
    ((h.rise_iso d I w).iso.tensor e).hom_isIso.monic (by unfold Shirt.loss; positivity)
    (fun _ => sh.earns d.ray (fun _ _ => woven.stripe ..))
end Good
end Bobbin

omit [ETape.StructureAPI] [Full B.R] in
lemma mass_small (Y : Yard B L) (I : Box L) : I.mass < I.age := by
  have l := I.band.short.trans (Y.valid 1).short
  exact mul_lt_of_lt_one_right I.pos (l.trans_lt (by norm_num))

def Shirt.quote (s : Shirt Y G) (I : Box L) (d A x F mesh : ℝ) :=
  I.band.upper * (I.age * (1 + s.rate I.band.len) + mesh) +
    s.g * hankFee I.band.len (I.band.lower * I.age) x (radius d A x) F

namespace Bobbin.Good
variable [ETape.DepthAPI] [PNT.DiscBound] [SectorTwist] [Nonempty G] [Nonempty ι]
  [Excess B.R] [Grouping B.R] [∀ v : B.R.Place, v.canSpec.Good]
  {b : Bobbin s ι} {e : IsoA C.gen T.gen}

lemma quote (h : b.Good) (k : Seam s.ray C T e m.toRack b.center)
    (pos : 0 < C.rank) (rot : m.Rolls)
    (rl : r.freq.lo = I.band.lower) (rh : r.freq.hi ≤ 3 * I.band.lower)
    (woven : ∀ a, m.Woven (Y.loom b.grid.index a I.age r))
    {A x u F : ℝ} (l : (Fintype.card ι : ℝ)*A ≤ I.band.lower)
    (width : ∀ i, m.width i ≤ A) (p : 0 < x) (z : x ≤ A)
    (price : 0 < F)
    (low : ∀ t ≤ u+x, Bill C (m.span (Motif.root 1) t) (C.rank * F)) :
    ∃ t ∈ Set.Ioc u (u+x),
      Bill ((d.clean I I.age).tensor C) (m.cut (d.shed I.age b.grid.index r) t)
        (s.mass I * C.rank * s.quote I (Fintype.card ι) A x F b.mesh) ∧
      ∀ w ≤ I.age,
      Bill ((b.fabric d I (b.base+w)).tensor T) (b.iridescent d r m e w t)
        (s.mass I * C.rank * s.quote I (Fintype.card ι) A x F b.mesh) := by
  obtain ⟨t,ht,q⟩ := Y.hank _ r m rl rh (mass_small Y I) (by linarith [I.pos])
    k.neutral pos rot woven l width p z price low
  have orig := d.bill_match r m _ (mass_small Y I) k.neutral q
  have gp : 0 < s.g := Nat.cast_pos.mpr Nat.card_pos
  have eq : I.mass = s.mass I * s.g := (div_mul_cancel₀ _ gp.ne').symm
  have twisted := h.gain d r m k ((d.closed ..).peel.woven m (woven _)) orig
  rw [eq] at orig twisted
  have pen : 0 ≤ (s.loss I + I.band.upper * b.mesh)*(s.mass I * C.rank) := by
    unfold Shirt.loss Shirt.mass
    have := I.band.upper_pos
    have := I.pos
    have := I.mass_pos
    have := h.size
    have : 0 < logPrime s.ray.r := Real.log_pos (by exact_mod_cast s.ray.r.prop.one_lt)
    positivity
  refine ⟨t,ht,orig.weaken ((le_add_of_nonneg_right pen).trans ?_),
      fun w hw => lower d r m e h hw (twisted.weaken ?_)⟩ <;>
    unfold Shirt.quote Shirt.loss Shirt.rate <;>
    exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Good
