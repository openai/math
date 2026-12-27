module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable.TateSeed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable.Suspension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Tape

/-!
# Pad lines

Choice in each bidegree of nonnegative weight.
Mergers by matching generators; coherent by uniqueness.

We construct each from a suspension and a power of
the seed Tate line. In weight zero we keep track of
a compatible suspension for use in handling shifts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside

namespace Pad

abbrev d (p : Pad) := p.pt.1
abbrev w (p : Pad) := p.pt.2

instance : Add Pad where
  add p q := ⟨p.pt+q.pt,add_nonneg p.ok q.ok⟩

@[simp] lemma pt_add (p q : Pad) : (p+q).pt = p.pt + q.pt := rfl

def shift (i : ℤ) : Pad := ⟨(i,0),le_rfl⟩

instance : Zero Pad := ⟨shift 0⟩

@[simp] lemma pt_zero : (0 : Pad).pt = 0 := rfl

end Pad

namespace Stable

/-- Specifying three pads with sum relation. -/
def Fuse (p q r : Pad) := p.pt + q.pt = r.pt

variable {p q r : Pad}

lemma Fuse.d (h : Fuse p q r) : p.d + q.d = r.d := congrArg Prod.fst h
lemma Fuse.w (h : Fuse p q r) : p.w + q.w = r.w := congrArg Prod.snd h
lemma Fuse.symm (h : Fuse p q r) : Fuse q p r := (add_comm ..).trans h
lemma fuse_zero (p : Pad) : Fuse p 0 p := add_zero _
lemma fuse_add (p q : Pad) : Fuse p q (p+q) := rfl


open CategoryTheory CategoryTheory.Category MonoidalCategory

namespace Stock

/-- Suspension object. -/
abbrev dom (i) := (𝟙_ Obj).raise i

def power : ℕ → Obj
| 0 => 𝟙_ Obj
| n+1 => power n ⊗ seed.object

lemma line_power (n) : Nonempty (Line (power n) n n) := by
  induction n with
  | zero => exact ⟨Suspension.unit.line⟩
  | succ n ih =>
    rw [Nat.cast_succ]
    obtain ⟨l⟩ := ih
    exact ⟨l.tensor seed.line⟩

lemma mul_power (m n) : Nonempty ((power m ⊗ power n) ≅ power (m+n)) := by
  induction n with
  | zero => exact ⟨ρ_ _⟩
  | succ n ih =>
    obtain ⟨e⟩ := ih
    exact ⟨(α_ (power m) (power n) seed.object).symm ≪≫ whiskerRightIso e _⟩

def normal (p : Pad) : Obj := dom (p.d-p.w) ⊗ power p.w.toNat

lemma mul_normal (h : Fuse p q r) : Nonempty ((normal p ⊗ normal q) ≅ normal r) := by
  obtain ⟨s⟩ := ((Suspension.shift (p.d-p.w)).tensor (Suspension.shift (q.d-q.w))).rel
    (Suspension.shift (r.d-r.w)) (by rw [← h.d,← h.w]; abel)
  have k := mul_power p.w.toNat q.w.toNat
  rw [← Int.toNat_add p.ok q.ok, h.w] at k
  obtain ⟨t⟩ := k
  exact ⟨⟨tensorμ .., tensorδ .., tensorμ_tensorδ .., tensorδ_tensorμ ..⟩ ≪≫ (s ⊗ᵢ t)⟩

structure Choice (p : Pad) where
  obj : Obj
  line : Line obj p.d p.w
  like : Nonempty (obj ≅ normal p)
  via : p.w = 0 → ∃ s : Suspension obj p.d, s.line.gen = line.gen

lemma choice_exists (p : Pad) : Nonempty (Choice p) := by
  by_cases h : p.w = 0
  · let s := Suspension.shift p.d
    have iso : Nonempty (dom p.d ≅ normal p) := by
      rw [normal,h,sub_zero]
      exact ⟨(ρ_ _).symm⟩
    exact ⟨⟨_,s.line.adjust rfl h.symm,iso,fun _ => ⟨s,(Line.gen_adjust ..).symm⟩⟩⟩
  obtain ⟨l⟩ := line_power p.w.toNat
  rw [Int.toNat_of_nonneg p.ok] at l
  exact ⟨⟨normal p, ((Suspension.shift _).line.tensor l).adjust
    (sub_add_cancel ..) (zero_add _), ⟨Iso.refl _⟩, fun e => (h e).elim⟩⟩

noncomputable opaque choice (p : Pad) : Choice p := Classical.choice (choice_exists p)

end Stock

def L (p : Pad) := (Stock.choice p).obj

def line (p) : Line (L p) p.d p.w := (Stock.choice p).line

def gen (p) : (L p).BQ := (line p).gen

lemma degree (p) : (L p).BQ.Deg p.d (gen p) := (line p).degree


lemma suspension_exists (i : ℤ) :
    ∃ s : Suspension (L (Pad.shift i)) i, s.line.gen = gen (Pad.shift i) :=
  (Stock.choice (Pad.shift i)).via rfl

@[no_expose] def suspension (i) : Suspension (L (Pad.shift i)) i :=
  (suspension_exists i).choose

lemma gen_suspension (i) : (suspension i).line.gen = gen (Pad.shift i) :=
  (suspension_exists i).choose_spec

def seedPad : Pad := ⟨(1,1),by decide⟩

lemma seed_iso : Nonempty (L seedPad ≅ seed.object) := by
  obtain ⟨e⟩ := (Stock.choice seedPad).like
  obtain ⟨s⟩ := (Suspension.shift 0).rel Suspension.unit rfl
  exact ⟨e ≪≫ whiskerRightIso s _ ≪≫ λ_ _ ≪≫ λ_ _⟩

lemma zero_iso : Nonempty (L 0 ≅ 𝟙_ Obj) :=
  (suspension 0).rel Suspension.unit rfl

/-! ## Merge -/

lemma merge_exists (h : Fuse p q r) :
    ∃ e : L p ⊗ L q ≅ L r, see e.hom (gen r) = pair _ _ (gen p) (gen q) := by
  obtain ⟨e⟩ := (Stock.choice p).like
  obtain ⟨f⟩ := (Stock.choice q).like
  obtain ⟨g⟩ := (Stock.choice r).like
  obtain ⟨m⟩ := Stock.mul_normal h
  obtain ⟨k,hk⟩ := ((line p).tensor (line q)).match_gen (line r)
    ⟨(e ⊗ᵢ f) ≪≫ m ≪≫ g.symm⟩
  exact ⟨k,hk.trans (Line.gen_tensor ..)⟩

@[no_expose] def merge (h : Fuse p q r) : L p ⊗ L q ≅ L r :=
  (merge_exists h).choose

lemma see_merge (h : Fuse p q r) :
    see (merge h).hom (gen r) = pair _ _ (gen p) (gen q) :=
  (merge_exists h).choose_spec

lemma merge_assoc {u v w} (hu : Fuse p q u) (hv : Fuse q r v)
    (a : Fuse u r w) (b : Fuse p v w) :
    (merge hu).hom ▷ L r ≫ (merge a).hom =
      (α_ (L p) (L q) (L r)).hom ≫ L p ◁ (merge hv).hom ≫ (merge b).hom := by
  refine (((line p).tensor (line q)).tensor (line r)).ext (line w)
    (by rw [hu.d,a.d]) ?_
  change see _ (gen w) = see _ (gen w)
  simp only [see_comp,CM.comp_apply,see_merge,see_pairR,see_pairL,see_assoc]

lemma merge_braid (a : Fuse p q r) (b : Fuse q p r) :
    (β_ (L p) (L q)).hom ≫ (merge b).hom = tw (q.d * p.d) (merge a).hom := by
  refine ((line p).tensor (line q)).ext (line r) a.d ?_
  change see _ (gen r) = see _ (gen r)
  rw [see_comp,CM.comp_apply,see_merge, see_braid_deg (degree _) (degree _),
    map_tw, ← see_merge a]
  unfold tw; split <;> rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable
