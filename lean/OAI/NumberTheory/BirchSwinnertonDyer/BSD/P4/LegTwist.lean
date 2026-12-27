module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Exp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistControl

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Leg

open BSD _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P2 Real

/-- Radius of the log-frequency breaks. -/
def rad (x : Leg) : ℝ :=
  (insert 0 x.jump.support).sup' (by simp) abs

theorem rad_nonneg (x : Leg) : 0 ≤ x.rad :=
  (by rw [abs_zero] : (0:ℝ) ≤ |(0:ℝ)|).trans (Finset.le_sup' abs (Finset.mem_insert_self ..))

variable {x y : Leg} {a b : ℝ}

theorem abs_le_rad (h : a ∈ x.jump.support) : |a| ≤ x.rad :=
  Finset.le_sup' abs (Finset.mem_insert_of_mem h)

theorem rad_le (h : 0 ≤ a) (h' : ∀ b ∈ x.jump.support, |b| ≤ a) : x.rad ≤ a := by
  apply Finset.sup'_le
  intro b hb
  rcases Finset.mem_insert.mp hb with rfl|hb
  · simpa
  exact h' b hb

@[simp] theorem rad_neg (x : Leg) : (-x).rad = x.rad := by simp [rad]

theorem rad_add (x y : Leg) : (x+y).rad ≤ max x.rad y.rad := by
  refine rad_le (le_max_of_le_left x.rad_nonneg) ?_
  intro b h
  rcases Finset.mem_union.mp (Finsupp.support_add h) with h|h
  · exact le_max_of_le_left (abs_le_rad h)
  · exact le_max_of_le_right (abs_le_rad h)

theorem rad_band (a b : ℝ) : (band a b).rad ≤ max |a| |b| := by
  refine rad_le (by positivity) ?_
  intro t h
  rcases Finset.mem_insert.mp (support_band _ _ h) with rfl | h
  · exact le_max_left _ _
  rw [Finset.mem_singleton.mp h]
  exact le_max_right _ _

theorem rad_shift (a : ℝ) (x : Leg) : (shift a x).rad ≤ x.rad + |a| := by
  apply rad_le (add_nonneg x.rad_nonneg (abs_nonneg _))
  intro b h
  rw [Finsupp.mem_support_iff, jump_shift, ← Finsupp.mem_support_iff] at h
  rw [← sub_add_cancel b a]
  exact (abs_add_le _ _).trans (add_le_add (abs_le_rad h) le_rfl)

instance : Mass Leg ℝ := ⟨⟨charge, charge_strictMono.monotone⟩⟩

@[simp] theorem mass_eq_charge (x : Leg) : P2.mass x = x.charge := rfl

instance : Controls Leg where
  controlled u f := (∃ n, ∀ i, (f i).budget ≤ n) ∧ Lin u (fun i => (f i).rad)
  const u x := ⟨⟨_,fun _ => le_rfl⟩, Lin.const u x.rad⟩
  add := by
    rintro _ _ f g ⟨⟨n,hn⟩,hr⟩ ⟨⟨m,hm⟩,hs⟩
    refine ⟨⟨n+m, fun i => (budget_add _ _).trans (Nat.add_le_add (hn i) (hm i))⟩,
      (hr.max hs).of_le' (fun i => ?_)⟩
    rw [abs_of_nonneg (rad_nonneg _)]
    exact rad_add _ _
  neg := by
    rintro _ _ f ⟨⟨n,hn⟩,hr⟩
    exact ⟨⟨n,by simpa⟩, by simpa⟩
  ite := by
    rintro _ _ f g p _ ⟨⟨n,hn⟩,hr⟩ ⟨⟨m,hm⟩,hs⟩
    refine ⟨⟨max n m, fun i => ?_⟩, (hr.ite p hs).congr (fun i => ?_)⟩ <;> dsimp only
    · split
      · exact le_max_of_le_left (hn i)
      · exact le_max_of_le_right (hm i)
    split <;> rfl
  reindex := by
    rintro _ _ _ _ f p hp ⟨⟨n,hn⟩,hr⟩
    exact ⟨⟨n, fun i => hn _⟩, (hr.comp p).mono hp⟩

variable {I : Type} {u : I → ℝ} {f : I → Leg}

theorem controlled_iff : Controlled u f ↔
    (∃ n, ∀ i, (f i).budget ≤ n) ∧ Lin u (fun i => (f i).rad) := .rfl

theorem controlled_band {s t : I → ℝ} (hs : Lin u s) (ht : Lin u t) :
    Controlled u (fun i => band (s i) (t i)) :=
  ⟨⟨1, fun i => by rw [budget_band]; split <;> decide⟩,
    (hs.abs.max ht.abs).of_le' (fun _ => (abs_of_nonneg (rad_nonneg _)).le.trans (rad_band _ _))⟩

theorem controlled_shift {s : I → ℝ} (hs : Lin u s) (hf : Controlled u f) :
    Controlled u (fun i => shift (s i) (f i)) :=
  ⟨by simpa using (controlled_iff.mp hf).1, (hf.2.add hs.abs).of_le' fun _ =>
    (abs_of_nonneg (rad_nonneg _)).le.trans (rad_shift _ _)⟩

theorem controlled_fee (hf : Controlled u f) : ExpLin u (fun i => (f i).fee) := by
  obtain ⟨⟨n,hn⟩,hr⟩ := controlled_iff.mp hf
  refine ((ExpLin.const u (n:ℝ)).mul (hr.exp.add hr.exp)).of_le' (fun i => ?_)
  rw [abs_of_nonneg (fee_nonneg _)]
  exact (fee_le (fun a h => le_trans (le_abs_self a) (abs_le_rad h))).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hn i)) (by positivity))

instance : ControlsMass Leg where
  mass_control hf := (controlled_fee hf).of_le' fun _ => abs_charge_le _

/-- A controlled band of leg twists. -/
def cband {s t : I → ℝ} (hs : Lin u s) (ht : Lin u t) : Ctrl u Leg :=
  ⟨_, controlled_band hs ht⟩

@[simp] theorem cband_apply {s t : I → ℝ} (hs : Lin u s) (ht : Lin u t) (i : I) :
    cband hs ht i = band (s i) (t i) := rfl

theorem decomposition_pad {n : ℕ} (hn : x.budget ≤ n) :
    ∃ s t : Fin n → ℝ, ∑ j, band (s j) (t j) = x ∧
      ∀ j, |s j| ≤ x.rad ∧ |t j| ≤ x.rad ∧ (0 ≤ x → s j ≤ t j) := by
  let l := x.pieces ++ List.replicate (n - x.budget) (0,0)
  have H : ∃ g : Fin n → ℝ × ℝ, List.ofFn g = l := by
    have hl : l.length = n := by simp [l, Nat.add_sub_of_le hn]
    generalize l = m at *
    subst n
    exact ⟨_, List.ofFn_get _⟩
  obtain ⟨g,hg⟩ := H
  refine ⟨fun j => (g j).1, fun j => (g j).2, ?_, ?_⟩
  · have hb : bands (List.ofFn g) = x := by
      rw [hg]
      simpa [l, bands] using bands_pieces x
    rwa [bands, List.map_ofFn, List.sum_ofFn] at hb
  · intro j
    have hm : g j ∈ l := by rw [← hg]; simp
    rcases List.mem_append.mp hm with hm|hm
    · obtain ⟨hs,ht,_,hp⟩ := pieces_spec hm
      exact ⟨abs_le_rad hs, abs_le_rad ht, fun h => (hp h).le⟩
    · simp [(List.mem_replicate.mp hm).2, rad_nonneg]

theorem ctrl_decomposition (x : Ctrl u Leg) :
    ∃ (n : ℕ) (s t : Fin n → I → ℝ) (hs : ∀ j, Lin u (s j)) (ht : ∀ j, Lin u (t j)),
      ∑ j, cband (hs j) (ht j) = x ∧
      ∀ j i, |s j i| ≤ (x i).rad ∧ |t j i| ≤ (x i).rad ∧
        (0 ≤ x i → s j i ≤ t j i) := by
  obtain ⟨⟨n,hn⟩,hr⟩ := controlled_iff.mp x.controlled
  choose s t hst using fun i => decomposition_pad (hn i)
  refine ⟨n, fun j i => s i j, fun j i => t i j,
    fun j => hr.of_le' (fun i => ((hst i).2 j).1),
    fun j => hr.of_le' (fun i => ((hst i).2 j).2.1), ?_, fun j i => (hst i).2 j⟩
  refine Ctrl.ext (funext fun i => ?_)
  simpa using (hst i).1

end BSD.P4.Leg

namespace BSD.P4

open P2

/-- Twist domain including horizontal legs. `L` is either `Leg` for individual
axes, or `Ctrl u Leg` for families. -/
@[ext]
structure LegTwist (I : Type*) (P : Type*) (S : Type*) (L : Type*)
    [AddCommGroup S] [PartialOrder S] [SeamFlip S] where
  twist : Twist I P S
  leg : I → L

namespace LegTwist

variable {I J P S L : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S]

def prodEquiv : LegTwist I P S L ≃ (Twist I P S × (I → L)) where
  toFun x := (x.twist, x.leg)
  invFun p := ⟨p.1,p.2⟩

instance [PartialOrder P] [PartialOrder L] : PartialOrder (LegTwist I P S L) :=
  { PartialOrder.lift prodEquiv prodEquiv.injective with
    le := fun x y => x.twist ≤ y.twist ∧ x.leg ≤ y.leg }

theorem le_def [PartialOrder P] [PartialOrder L] {x y : LegTwist I P S L} :
    x ≤ y ↔ x.twist ≤ y.twist ∧ x.leg ≤ y.leg := Iff.rfl

variable [AddCommGroup P] [AddCommGroup L]

instance : Zero (LegTwist I P S L) := ⟨⟨0,0⟩⟩
instance : Add (LegTwist I P S L) :=
  ⟨fun x y => ⟨x.twist+y.twist, x.leg+y.leg⟩⟩
instance : Sub (LegTwist I P S L) :=
  ⟨fun x y => ⟨x.twist-y.twist, x.leg-y.leg⟩⟩
instance : Neg (LegTwist I P S L) :=
  ⟨fun x => ⟨-x.twist,-x.leg⟩⟩
instance : SMul ℕ (LegTwist I P S L) :=
  ⟨fun n x => ⟨n • x.twist, n • x.leg⟩⟩
instance : SMul ℤ (LegTwist I P S L) :=
  ⟨fun n x => ⟨n • x.twist, n • x.leg⟩⟩

instance : AddCommGroup (LegTwist I P S L) :=
  prodEquiv.injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

section
variable (x y : LegTwist I P S L)

@[simp] theorem twist_zero : (0 : LegTwist I P S L).twist = 0 := rfl
@[simp] theorem leg_zero : (0 : LegTwist I P S L).leg = 0 := rfl
@[simp] theorem twist_add : (x+y).twist = x.twist + y.twist := rfl
@[simp] theorem leg_add : (x+y).leg = x.leg + y.leg := rfl
@[simp] theorem twist_sub : (x-y).twist = x.twist - y.twist := rfl
@[simp] theorem leg_sub : (x-y).leg = x.leg - y.leg := rfl
@[simp] theorem twist_neg : (-x).twist = -x.twist := rfl
@[simp] theorem leg_neg : (-x).leg = -x.leg := rfl
@[simp] theorem twist_nsmul (n : ℕ) : (n • x).twist = n • x.twist := rfl
@[simp] theorem leg_nsmul (n : ℕ) : (n • x).leg = n • x.leg := rfl
@[simp] theorem twist_zsmul (n : ℤ) : (n • x).twist = n • x.twist := rfl
@[simp] theorem leg_zsmul (n : ℤ) : (n • x).leg = n • x.leg := rfl

end

section
variable [PartialOrder P] [PartialOrder L]

instance [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [IsOrderedAddMonoid L] :
    IsOrderedAddMonoid (LegTwist I P S L) where
  add_le_add_left _ _ h z :=
    ⟨add_le_add_left h.1 z.twist, add_le_add_left h.2 z.leg⟩

/-- Include ordinary twists. -/
def plain : Twist I P S →+o LegTwist I P S L where
  toFun d := ⟨d,0⟩
  map_zero' := rfl
  map_add' _ _ := LegTwist.ext rfl (zero_add _).symm
  monotone' := fun _ _ h => ⟨h,le_rfl⟩

def legs : (I → L) →+o LegTwist I P S L where
  toFun l := ⟨0,l⟩
  map_zero' := rfl
  map_add' _ _ := LegTwist.ext (zero_add _).symm rfl
  monotone' := fun _ _ h => ⟨le_rfl,h⟩

variable (d : Twist I P S) (l : I → L)

@[simp] theorem twist_plain : (plain (L := L) d).twist = d := rfl
@[simp] theorem leg_plain : (plain (L := L) d).leg = 0 := rfl
@[simp] theorem twist_legs : (legs (P := P) (S := S) l).twist = 0 := rfl
@[simp] theorem leg_legs : (legs (P := P) (S := S) l).leg = l := rfl

open scoped Classical

def oneLeg (i : I) : L →+o LegTwist I P S L where
  toFun q := legs (fun j => if j=i then q else 0)
  map_zero' := LegTwist.ext rfl (by ext; simp)
  map_add' _ _ := by
    simp only [← map_add]; congr 1
    funext j; simp only [Pi.add_apply]; split <;> simp
  monotone' := by
    intro a b h
    change legs _ ≤ legs _
    refine legs.monotone' ?_
    intro j
    dsimp
    split <;> simp [h]

@[simp] theorem twist_oneLeg (i : I) (q : L) :
    (oneLeg (P := P) (S := S) i q).twist = 0 := rfl
@[simp] theorem leg_oneLeg (i : I) (q : L) (j : I) :
    (oneLeg (P := P) (S := S) i q).leg j = if j=i then q else 0 := rfl

end

def restrict (d : LegTwist I P S L) (f : J → I) :
    LegTwist J P S L :=
  ⟨d.twist.restrict f, d.leg ∘ f⟩

omit [AddCommGroup P] [AddCommGroup L] in
@[simp] theorem twist_restrict (d : LegTwist I P S L) (f : J → I) :
    (restrict d f).twist = d.twist.restrict f := rfl
omit [AddCommGroup P] [AddCommGroup L] in
@[simp] theorem leg_restrict (d : LegTwist I P S L) (f : J → I) :
    (restrict d f).leg = d.leg ∘ f := rfl

def extend (d : LegTwist I P S L) (f : I ↪ J) :
    LegTwist J P S L :=
  ⟨d.twist.extend f, Function.extend f d.leg 0⟩

@[simp] theorem twist_extend (d : LegTwist I P S L) (f : I ↪ J) :
    (extend d f).twist = d.twist.extend f := rfl
@[simp] theorem leg_extend (d : LegTwist I P S L) (f : I ↪ J) :
    (extend d f).leg = Function.extend f d.leg 0 := rfl

def base (r : P) :
    LegTwist I P S L :=
  ⟨Twist.base r, 0⟩

omit [AddCommGroup P] in
@[simp] theorem twist_base (r : P) :
    (base r : LegTwist I P S L).twist = Twist.base r := rfl
omit [AddCommGroup P] in
@[simp] theorem leg_base (r : P) :
    (base r : LegTwist I P S L).leg = 0 := rfl

def inflate (r : P) (f : I ↪ J) (d : LegTwist I P S L) :
    LegTwist J P S L :=
  ⟨d.twist.inflate r f, Function.extend f d.leg 0⟩

@[simp] theorem twist_inflate (r : P) (f : I ↪ J) (d : LegTwist I P S L) :
    (inflate r f d).twist = d.twist.inflate r f := rfl
@[simp] theorem leg_inflate (r : P) (f : I ↪ J) (d : LegTwist I P S L) :
    (inflate r f d).leg = Function.extend f d.leg 0 := rfl

def boxplus (r : P) (d e : LegTwist I P S L) :
    LegTwist I P S L :=
  ⟨d.twist.boxplus r e.twist, d.leg + e.leg⟩

@[simp] theorem twist_boxplus (r : P) (d e : LegTwist I P S L) :
    (boxplus r d e).twist = d.twist.boxplus r e.twist := rfl
@[simp] theorem leg_boxplus (r : P) (d e : LegTwist I P S L) :
    (boxplus r d e).leg = d.leg + e.leg := rfl

def live (r : P) (d : LegTwist I P S L) : Set I :=
  d.twist.live r ∪ Function.support d.leg

end LegTwist
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
