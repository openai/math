module

public import OAI.Geometry.PlaneColoring.Sixfold.Cut.Base
public import OAI.Geometry.PlaneColoring.Sixfold.Atlas.TileBridge

/-!
# Forbidding guides using the tile atlas

A tile may be matched after any symmetry. Compare:

* contexts with its positive/negative markers;
* ordinary/regular requirements;
* hit word on each side;
* supply mask on each side (from the cap on words there), against its
  banned bits.

This file proves the matching rules as forward implications. The generators
use them to deduce `Never`, certifying that the matches pass all tests.
The predicates are broken out for efficiency (e.g. can share a disjointness
test across matches).
-/

open OAI.Tactic

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Sixfold

namespace Cut.Matcher
open Words FiniteModel Fan

variable (d : Db) (A : Atlas)

/-- Header. All matches here use uniform ordinary/regular flags.
States the required context comparison in semantic form. -/
structure Site (r : Row) (s : Sy) (k : K) (n : J) (o b : Bool) : Prop where
  range : r < A.n
  count : A.count r = n
  ord : A.ord r ≠ 0 → o = true
  reg : A.reg r ≠ 0 → b = true
  markers (W) : d.fits k W →
    sub (A.pos r) (worldMark (s.world W)) ∧ disj (A.neg r) (worldMark (s.world W))

theorem site (r : Row) (s : Sy) (k l : K) (n : J) (o b : Bool) :
    d.Implies k l →
    r < A.n →
    A.count r = n →
    (A.ord r ≠ 0 → o = true) →
    (A.reg r ≠ 0 → b = true) →
    sub (A.pos r) (s.moveMark (d.pos l)) →
    sub (A.neg r) (s.moveMark (d.neg l)) →
    Site d A r s k n o b := by
  intro impl range count ord reg p q
  refine ⟨range, count, ord, reg, ?_⟩
  intro W hw
  have h := impl W hw
  rw [← s.moveMark_worldMark]
  exact ⟨p.trans ((s.sub_moveMark ..).mpr h.1),
    ((s.disj_moveMark ..).mpr h.2).mono_left q⟩

abbrev Key := BitVec 18

/-- Six slot bans together. -/
def bans (z : Key) : Supply :=
  slots fun i => A.bans.row (z ++ BitVec.ofNat 3 (staticNat i.val)).toNat

/-- Supply test: no word in the cap, moved, has any banned supply bits. -/
def Clear (s : Sy) (cap : S) (z : Key) : Prop :=
  ∀ v ∈ d.words cap, disj (supply (raw (s.wordPerm v))) (bans A z)

theorem clear (s : Sy) (cap : S) (u : U) (z : Key) :
    d.Upper cap u →
    disj (s.moveSupply (d.mask u)) (bans A z) →
    Clear d A s cap z := by
  intro upper hd v hv
  rw [← s.moveWord_raw, ← s.moveSupply_supply]
  exact hd.mono_left ((s.sub_moveSupply ..).mpr (upper v hv))

/-- Side test: hit word maps to the prescribed word; cap passes supply
test. j and t are *destination* phase/side indices. -/
def Half (r : Row) (s : Sy) (j : J) (t : Bool) (x : Side) : Prop :=
  (∀ w ∈ d.words x.1, raw (s.wordPerm w) = A.pick r j t) ∧
  Clear d A s x.2 (A.key r j t)

theorem half (r : Row) (s : Sy) (j : J) (t : Bool) (x : Side) (w : Raw) :
    d.One x.1 w →
    Clear d A s x.2 (A.key r j t) →
    s.moveWord w = A.pick r j t →
    Half d A r s j t x := by
  intro one cl h
  refine ⟨?_, cl⟩
  rw [show d.words x.1 = _ from one]
  rintro _ rfl
  simpa [← Sy.moveWord_raw] using h

/-! ### A sufficient condition to match after moving -/

variable {d A}

private def SideAt (A : Atlas) (r : Row) (j : J) (t : Bool) (X : Set Word) : Prop :=
  raw.symm (A.pick r j t) ∈ X ∧
  ∀ v ∈ X, disj (supply (raw v)) (bans A (A.key r j t))

private def Reading (A : Atlas) (r : Row) (s : Sy) (j : J) (W : World) (θ : ℝ) : Prop :=
  ∀ t, SideAt A r j t ((s.world W).plot.cl (s.angle θ) t)

private theorem read_side {r} {s : Sy} {j t x} (h : Half d A r s j (s.side t) x)
    {W : World} {θ} (hx : d.tether (W.plot.cl θ t) x) :
    SideAt A r j (s.side t) ((s.world W).plot.cl (s.angle θ) (s.side t)) := by
  constructor
  · obtain ⟨w, hw, hw'⟩ := hx.1
    rw [← h.1 w hw', raw.symm_apply_apply, s.cl]
    exact hw
  · intro v
    obtain ⟨w, rfl⟩ := s.wordPerm.surjective v
    rw [s.cl]
    exact fun hw => h.2 w (hx.2 hw)

private theorem read {r} {s : Sy} {j} {x : Tie}
    (l : Half d A r s j (s.side false) x.1)
    (h : Half d A r s j (s.side true) x.2)
    {W : World} {θ} (hx : d.tied W θ x) :
    Reading A r s j W θ := by
  intro t
  have : t = s.side false ∨ t = s.side true := by
    cases t <;> cases e : s.rev <;> simp [Sy.side,e]
  rcases this with rfl|rfl
  · exact read_side l hx.1
  · exact read_side h hx.2

private lemma bit_palette (x : Mark) (p : Mask) :
    bit x (palette p) ↔ x.getLsbD p.toNat := by
  rw [bit, palette, mask_paletteOf]

private lemma marker_test {r} {W : World}
    (hm : sub (A.pos r) (worldMark W) ∧ disj (A.neg r) (worldMark W))
    (p : Mask) (P : Prop) (h : bit (worldMark W) (palette p) ↔ P) :
    A.test r p P := by
  rw [Atlas.test, ← bit_palette, ← bit_palette, ← h]
  exact ⟨sub_mark.mp hm.1 _, disj_mark.mp hm.2 _⟩

private lemma hex_val (k : J) (hk : k < 6) :
    (k.toNat : Hex).val = k.toNat := by
  revert k; decide +kernel

private lemma read_field (w : Raw) (k : J) (hk : k < 6) :
    raw.symm w k.toNat = palette (Atlas.field w k) := by
  change palette (slot w _) = _
  congr 1
  have : (6#6 * k.setWidth 6).toNat = 6 * k.toNat := by
    revert k; decide +kernel
  rw [slot, staticNat_eq, hex_val k hk, Atlas.field, this]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_ushiftRight, Nat.zero_add]

private lemma banned {r j t} {X : Set Word} (h : SideAt A r j t X)
    {k : J} (hk : k < 6)
    (p : Mask) (hp : (A.ban r j t k).getLsbD p.toNat)
    {v : Word} (hv : v ∈ X) :
    ¬ (palette p = v k.toNat ∨ ∃ c, palette p = {c} ∧ c ∉ v k.toNat) := by
  rw [← bit_supply]
  have d' := (disj_slots.mp (h.2 v hv) k.toNat).symm
  rw [bans, slot_slots, staticNat_eq, hex_val k hk, BitVec.ofNat_toNat] at d'
  exact disj_mark.mp d' _ ((bit_palette ..).mpr hp)

/-- Destination phase index after possibly reversing orientation; also
the source-index lookup (involution). -/
def dst (rev : Bool) (n j : J) : J :=
  if rev then n-1-j else j

private lemma dst_inv : ∀ rev n j, dst rev n (dst rev n j) = j := by decide +kernel

private lemma dst_lt : ∀ rev n j, j < n → dst rev n j < n := by decide +kernel

private def Short (n : J) (θ : J → ℝ) : Prop :=
  ∀ i j, i < j → j < n → θ i < θ j ∧ θ j < θ i + 1

private lemma Short.move {n θ} (h : Short n θ) (s : Sy) :
    Short n (fun j => s.angle (θ (dst s.rev n j))) := by
  have flip : ∀ n i j, i < j → j < n → dst true n j < dst true n i := by decide +kernel
  intro i j hij hj
  simp only [Sy.angle]
  cases s.rev
  · simp only [dst, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨_,_⟩ := h i j hij hj
    constructor <;> linarith
  · simp only [↓reduceIte]
    obtain ⟨_,_⟩ := h _ _ (flip n i j hij hj) (dst_lt _ _ _ (Nat.lt_trans hij hj))
    constructor <;> linarith

private theorem Site.absurd {r} {s : Sy} {k n o b}
    (site : Site d A r s k n o b)
    (sound : A.Sound)
    {W : World} (fits : d.fits k W)
    (θ : J → ℝ) (count : 1 ≤ n ∧ n ≤ 5) (short : Short n θ)
    (ord : ∀ i, i < n → o = true → W.ord (θ i))
    (reg : ∀ i, i < n → b = true → ∃ v, W.plot (θ i) v)
    (reads : ∀ i, i < n → Reading A r s (dst s.rev n i) W (θ i)) :
    False := by
  have hsize := site.count
  subst n
  let φ (j : J) := s.angle (θ (dst s.rev (A.count r) j))
  have short' : Short (A.count r) φ := short.move s
  have read j (hj : j < A.count r) (t) :
      SideAt A r j t ((s.world W).plot.cl (φ j) t) := by
    have h := reads _ (dst_lt s.rev _ _ hj) t
    rw [dst_inv] at h
    exact h
  apply sound (s.world W) r φ (fun j t => raw.symm (A.pick r j t))
  have hm := site.markers W fits
  refine {
    range := site.range
    steps := count
    increasing := fun i j hij hj => (short' i j hij hj).1
    span := ?_
    sample := fun j hj t => (read j hj t).1
    eligible := ?_
    res := ?_
    ord := ?_
    reg := ?_
    pick := fun _ _ _ k hk _ => read_field _ k hk
    all := ?_
    ban := ?_ }
  · intro j hj
    rcases eq_or_ne j 0 with rfl | h
    · linarith
    · exact (short' 0 j ((show ∀ j : J, j ≠ 0 → 0 < j by decide) j h) hj).2
  · intro p hp
    apply marker_test hm
    apply bit_worldMark_letters
    rw [palette_card]
    exact hp.2
  · intro p hp
    apply marker_test hm
    rw [show palette (~~~p) = (palette p)ᶜ from paletteOf_not p]
    apply bit_worldMark_r
    rw [palette_card,hp]
    rfl
  · intro j hj h
    apply (s.ord ..).2
    exact ord _ (dst_lt _ _ _ hj) (site.ord (by intro h0; simp [h0] at h))
  · intro j hj h
    obtain ⟨v,hv⟩ := reg _ (dst_lt s.rev _ _ hj) (site.reg (by intro h0; simp [h0] at h))
    exact ⟨s.wordPerm v, (s.plot ..).2 hv⟩
  · intro j hj t k hk c hc h v hv
    by_contra hm
    exact banned (read j hj t) hk _ h hv (.inr ⟨_,palette_single hc,hm⟩)
  · intro j hj t k hk a _ h v hv hv'
    exact banned (read j hj t) hk _ h hv (.inl hv'.symm)

/-! ### Finish denial -/

variable (d A)

theorem single_phase (sound : A.Sound) (r : Row) (s : Sy) (g : G) (k : K) (o b : Bool) (x : Tie) :
    d.Single g k o b →
    Site d A r s k 1 o b →
    Half d A r s 0 (s.side false) x.1 →
    Half d A r s 0 (s.side true) x.2 →
    d.Never g x := by
  intro guide site l h W θ follows hx
  unfold Db.Single at guide
  obtain ⟨fit,ord,reg,_⟩ := follows
  rw [guide] at fit ord reg
  refine site.absurd sound fit (fun _ => θ) (by decide) ?_
    (fun _ _ => ord) (fun _ _ => reg) ?_
  · intro i j hij hj
    exfalso
    exact (show ∀ i j : J, i < j → ¬ j < 1 by decide) i j hij hj
  · intro i hi
    rw [(show ∀ b i, i < 1 → dst b 1 i = 0 by decide) s.rev i hi]
    exact read l h hx

theorem two_phase (sound : A.Sound) (r : Row) (s : Sy) (g : G) (k : K) (x y : Tie) :
    d.Double g k x →
    Site d A r s k 2 false false →
    Half d A r s (dst s.rev 2 0) (s.side false) x.1 →
    Half d A r s (dst s.rev 2 0) (s.side true) x.2 →
    Half d A r s (dst s.rev 2 1) (s.side false) y.1 →
    Half d A r s (dst s.rev 2 1) (s.side true) y.2 →
    d.Never g y := by
  intro guide site xl xr yl yr W θ follows hy
  unfold Db.Double at guide
  obtain ⟨fit,_,_,past⟩ := follows
  rw [guide] at fit past
  obtain ⟨α,h1,h2,hx⟩ : ∃ α, α < θ ∧ θ < α+1 ∧ d.tied W α x := past
  have edge : ∀ i j : J, i < j → j < 2 → i = 0 ∧ j = 1 := by decide
  refine site.absurd sound fit (fun i => if i = 0 then α else θ)
    (by decide) ?_ (by simp) (by simp) ?_
  · intro i j hij hj
    obtain ⟨rfl,rfl⟩ := edge i j hij hj
    exact ⟨h1,h2⟩
  · intro i hi
    rcases (show ∀ i : J, i < 2 → i = 0 ∨ i = 1 by decide) i hi with rfl|rfl
    · exact read xl xr hx
    · exact read yl yr hy

theorem three_phase (sound : A.Sound) (r : Row) (s : Sy) (g : G) (k : K) (x y z : Tie) :
    d.Triple g k x y →
    Site d A r s k 3 false false →
    Half d A r s (dst s.rev 3 0) (s.side false) x.1 →
    Half d A r s (dst s.rev 3 0) (s.side true) x.2 →
    Half d A r s (dst s.rev 3 1) (s.side false) y.1 →
    Half d A r s (dst s.rev 3 1) (s.side true) y.2 →
    Half d A r s (dst s.rev 3 2) (s.side false) z.1 →
    Half d A r s (dst s.rev 3 2) (s.side true) z.2 →
    d.Never g z := by
  intro guide site xl xr yl yr zl zr W θ follows hz
  unfold Db.Triple at guide
  obtain ⟨fit,_,_,past⟩ := follows
  rw [guide] at fit past
  obtain ⟨α,β,h1,h2,h3,hx,hy⟩ :
      ∃ α β, α < β ∧ β < θ ∧ θ < α+1 ∧ d.tied W α x ∧ d.tied W β y := past
  have edge : ∀ i j : J, i < j → j < 3 →
      i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 2 := by decide
  refine site.absurd sound fit (fun i => if i = 0 then α else if i = 1 then β else θ)
    (by decide) ?_ (by simp) (by simp) ?_
  · intro i j hij hj
    rcases edge i j hij hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨h1,h2.trans h3⟩
    · exact ⟨h1.trans h2,h3⟩
    · exact ⟨h2,h3.trans (show α+1 < β+1 by linarith)⟩
  · intro i hi
    have vertices : ∀ i : J, i < 3 → i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases vertices i hi with rfl|rfl|rfl
    · exact read xl xr hx
    · exact read yl yr hy
    · exact read zl zr hz

end Cut.Matcher
