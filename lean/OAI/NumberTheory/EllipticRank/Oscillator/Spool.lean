module
public import OAI.NumberTheory.EllipticRank.Oscillator.Wing

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Butterfly
open Square Station.Scope NSA Growth HX HX.Obj HX.Swatch Dice
set_option synthInstance.maxSize 4096

open scoped Classical
variable {z : Station} {p : z.Scope} {n : ℕˢ}

namespace Dice

/-- The endpoint of this lane (row x, key y, time k). -/
@[internal] def dest (x : Dice n) (k : ℕˢ) : Dice n ⟶ᵢ Dice n :=
  ★(fun y i => (x i ^^ y i) ^^ (if i.val < k then y i else false))

theorem dest_eq (x y : Dice n) (k) : dest x k y = turn (turn x y) (fore y k) := by
  standardize; rfl

@[simp] theorem dest_zero (x y : Dice n) : dest x 0 y = turn x y := by
  rw [dest_eq,fore_zero,turn_comm,turn_blank]

@[simp] theorem dest_end (x y : Dice n) : dest x n y = x := by
  rw [dest_eq,fore_end,turn_assoc,turn_self,turn_comm,turn_blank]

theorem dest_lo (x y : Dice n) (k) (e : plain y k) :
    dest x (k+1) y = dest x k y := by rw [dest_eq,fore_plain _ _ e,dest_eq]

theorem dest_hi (x y : Dice n) (k) (e : ¬ plain y k) :
    dest x (k+1) y = dest (switch k x) k y := by
  rw [dest_eq,fore_busy _ _ e,dest_eq]
  unfold switch
  rw [← turn_assoc,turn_comm (turn x y), ← turn_assoc]

end Dice

namespace Wing
variable (w : Wing p n)

/-- Working backwards from endpoint masks. -/
@[internal] def warp (M : z.intGrid) (k : ℕˢ) (x : Dice n) : z.intGrid :=
  ★[d := dest x k,K := w.key,H := w.hoist](
    Matrix.of fun i j =>
      let σ := H (tumblerBits (d (K i)))
      M (σ i) (σ j))

variable {M : z.intGrid}

theorem warp_val (k x i j) :
    w.warp M k x i j =
      tuneGrid z (w.hoist (tumbler (dest x k (w.key i)))) M i j := by
  rw [tuneGrid_val]
  standardize; rfl

theorem warp_price (a : p.Affordable M) (k x) : p.Affordable (w.warp M k x) := by
  have r : ∀ i, ∃ N, p.Affordable N ∧ ∀ j, w.warp M k x i j = N i j :=
    fun _ => ⟨_,a.tune _,fun _ => w.warp_val ..⟩
  generalize w.warp M k x = W at *
  standardize with r
  intro i
  obtain ⟨N,g,h⟩ := r i
  simpa only [Glaze.pushZ,Matrix.map_apply,h] using g i

theorem warp_last (x) : w.warp M n x = tuneGrid z (w.hoist (tumbler x)) M :=
  z.grid_ext fun i j => by rw [warp_val,dest_end]

def Cable (R : Dice n → Prop) (M : z.intGrid) :=
  ∀ i j, M i j ≠ 0 → w.key i = w.key j ∧ i ∈ w.core ∧ j ∈ w.core ∧ R (w.key i)

variable {R : Dice n → Prop}

theorem warp_key (c : w.Cable R M) (k x i j) (e : w.warp M k x i j ≠ 0) :
    w.key i = w.key j ∧ R (turn (dest x k (w.key i)) (w.key i)) := by
  rw [warp_val,tuneGrid_val] at e
  obtain ⟨q,h,g,l⟩ := c _ _ e
  rw [w.core_eq] at h g
  rw [w.key_eq _ _ h,tumbler_apply] at q l
  rw [w.key_eq _ _ g,tumbler_apply] at q
  exact ⟨(turn_inv _).injective q,l⟩

theorem warp_comm (c : w.Cable R M) (a : p.Affordable M)
    (s : IPred z.coords) (split : ∀ i j, w.key i = w.key j → (i ∈ s ↔ j ∈ s))
    (b k x) :
    p.digit b (w.warp M k x) * p.shade s = p.shade s * p.digit b (w.warp M k x) := by
  have q := w.warp_price a k x
  rw [shade, p.digit_left (z.slat_thin _) q,p.digit_right q (z.slat_thin _)]
  refine congrArg _ (z.grid_ext fun i j => ?_)
  rw [z.slat_left,z.slat_right]
  by_cases e : w.warp M k x i j = 0
  · simp [e]
  rw [split i j (w.warp_key c k x i j e).1]

theorem warp_match (c : w.Cable R M) (a : p.Affordable M)
    (s : IPred z.coords) (split : ∀ i j, w.key i = w.key j → (i ∈ s ↔ j ∈ s))
    (b k x y) (e : ∀ i, i ∈ s → dest x (k+1) (w.key i) = dest y k (w.key i)) :
    p.digit b (w.warp M (k+1) x) * p.shade s = p.digit b (w.warp M k y) * p.shade s := by
  rw [w.warp_comm c a s split,w.warp_comm c a s split _ k]
  simp only [shade,p.digit_left (z.slat_thin _) (w.warp_price a _ _)]
  refine congrArg _ (z.grid_ext fun i j => ?_)
  rw [z.slat_left,z.slat_left]
  split
  next h => rw [warp_val,warp_val,e i h]
  rfl

abbrev Win (A : Seed p n) (U : p.tape.Sub) := w.rig.Impression A.val U

variable [Testable (Dice n)] {A B : Seed p n} {U V : p.tape.Sub}

/-- Transfer between impressions under comparison on the support addresses. -/
theorem carry (h : w.Win A U) (g : w.Win B V) (c : w.Cable R M)
    (e : ∀ x, R x → A.val.val x ≤ B.val.val x)
    (a : p.Affordable M) (b) :
    (p.digit b M).image U ≤ V := by
  have t (k i j) (q : w.key i = w.key j) : i ∈ w.tag k ↔ j ∈ w.tag k := by
    rw [mem_tag,mem_tag,q]
  refine Rig.Impression.route h g _ (fun k => ⟨fun x => p.digit b (w.warp M k x),by legal⟩)
    (by legal)
    (fun k x => w.warp_comm c a _ (t k) b k x)
    (fun k x => w.warp_match c a _ (t k) b k x x fun i r => dest_lo _ _ _ ((w.mem_tag ..).mp r))
    ?_ ?_ ?_
  · intro k x
    have d := w.warp_match c a (otherSide (w.tag k))
      (fun i j q => by simp only [other_mem,t k i j q])
      b k x (switch k x) (fun i r => dest_hi _ _ _ (by rwa [other_mem,mem_tag] at r))
    rw [shade_other] at d
    exact d
  · intro x
    change p.digit b M * (w.belt (tumbler x)).hom = _ * p.digit b (w.warp M n x)
    rw [warp_last]
    exact digit_tune a _ b
  · intro x
    change (p.digit b (w.warp M 0 x)).image _ ≤ _
    by_cases good : R x
    · exact (A.property x _ (w.warp_price a _ _) (fun _ _ _ => rfl) b).trans (e x good)
    have v : w.warp M 0 x = 0 := z.grid_ext fun i j => by
      rw [z.intGrid_zero]
      by_contra q
      have r := (w.warp_key c 0 x i j q).2
      rw [dest_zero,turn_assoc,turn_self,turn_comm,turn_blank] at r
      exact good r
    rw [v,digit_zero]
    refine Hom.image_le_iff.mpr fun _ _ => ?_
    simp

theorem button (h : w.Win A U) : p.Buttoned w.key U :=
  w.solid.test fun _ a q => w.carry h h (R:=fun _ => True)
    (fun i j n => let ⟨v,g,r⟩ := q i j n; ⟨v,g,r,trivial⟩) (fun _ _ => le_rfl) a

theorem shade_rel (h : w.Win A U) (g : w.Win B V) (s : IPred z.coords)
    (e : ∀ i, i ∈ s → i ∈ w.core → A.val.val (w.key i) ≤ B.val.val (w.key i)) :
    (p.shade s).image U ≤ V := by
  let t : IPred z.coords := ★[c := w.core](fun i => s i ∧ c i)
  have r (i) : i ∈ t ↔ i ∈ s ∧ i ∈ w.core := by standardize; rfl
  have v : p.shade s = p.shade t :=
    w.solid.shade_eq fun i q => by simp [r,q]
  rw [v]
  refine w.carry h g (R:=fun x => A.val.val x ≤ B.val.val x) ?_ (fun _ l => l)
    (p.thin_affordable (z.slat_thin t)) false
  intro i j n
  rw [z.slat_val,r] at n
  split at n
  next q =>
    obtain ⟨rfl,a,b⟩ := q
    exact ⟨rfl,b,b,e _ a b⟩
  exact (n rfl).elim

end Wing
end OAI.NumberTheory.RankCircuits.Butterfly
