module

public import OAI.Geometry.PlaneColoring.Cover.Sectors.Window
public import OAI.Geometry.PlaneColoring.Cover.FourfoldSplitting
public import OAI.Geometry.PlaneColoring.Cover.TieSignatures

/-!
# Seats

A seat is a candidate narrow arc at a crown, chosen by one of the
two possible choices of sign. Here we give basic facts about them,
in particular locating N ties on the slot boundaries and deriving
an oriented sector rule.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Cover

variable (H : Cover)

structure Seat (x : ℂ) where
  S : H.Sectors x
  four : S.n = 4
  i : ℤ
  color : S.color i ∈ H.narrow x

variable {H} {x y : ℂ} {a b : Color}

namespace Seat
variable (k : H.Seat x)

def A := k.S.color k.i
def B := k.S.color (k.i+2)
def J (b : Bool) := k.S.color (k.i+Sectors.step b)
def slot := k.S.slot k.four k.i

include k
theorem crown : H.Crown x := k.S.crown
theorem Amem : k.A ∈ H.narrow x := k.color

end Seat

variable [H.SignatureRules]

theorem Crown.split (hx : H.Crown x) : H.Split x (H.narrow x) (H.wide x) :=
  ⟨hx.narrow_card,hx.wide_card,hx.narrow_union,hx.narrow_disjoint,hx.wide_blocker⟩

variable [H.Good] [H.HasParity]

theorem Crown.seated (hx : H.Crown x) : Nonempty (H.Seat x) := by
  obtain ⟨S⟩ := hx.exists_sectors
  obtain ⟨a,ha⟩ := hx.narrow_blocker.letter.nonempty
  obtain ⟨i,rfl⟩ := S.mem_iff.mp (hx.narrow_subset ha)
  exact ⟨⟨S,S.n_eq.trans hx.card_four,i,ha⟩⟩

theorem Sectors.blocker_eq (S : H.Sectors x) {p : Palette} (hp : H.Blocker x p)
    {i : ℤ} (hi : S.color i ∈ p) : p = {S.color i,S.color (i+2)} := by
  by_contra ne
  have h4 := S.crown.card_four
  exact Finset.disjoint_left.mp
    (HasParity.four_matching H x h4 _ _ hp (S.blocker_four (S.n_eq.trans h4) i) ne)
      hi (by simp)

theorem Crown.diagonal_signs (hx : H.Crown x)
    (hd : dist x y = 1) (hp : H.Blocker x {a,b})
    (ha : a ∈ H.M y) (hb : b ∈ H.M y) :
    H.Near x y a ↔ ¬ H.Near x y b := by
  obtain ⟨S⟩ := hx.exists_sectors
  obtain ⟨i,rfl⟩ := (S.mem_iff (a := a)).mp (hp.subset (by simp))
  have eq : b = S.color (i+2) :=
    (pal_pair_eq_pair.mp (S.blocker_eq hp (by simp))).elim And.right
      (fun ⟨e,e'⟩ => e'.trans e)
  subst b
  rcases S.slot_signs (S.n_eq.trans hx.card_four)
      ⟨hd,S.mem _,ha⟩ ⟨hd,S.mem _,hb⟩ with ⟨-,na,fb⟩|⟨-,fa,nb⟩

  · exact iff_of_true na (fun nb => nb.not_far fb)
  · exact iff_of_false (fun na => na.not_far fa) (not_not.mpr nb)

namespace Seat
variable (k : H.Seat x)

theorem narrow : H.narrow x = {k.A,k.B} :=
  k.S.blocker_eq k.crown.narrow_blocker k.color

theorem Bmem : k.B ∈ H.narrow x := by rw [k.narrow]; simp

def flip : H.Seat x := ⟨k.S,k.four,k.i+2,k.Bmem⟩

theorem opposite : k.slot.Opposite k.flip.slot :=
  k.S.slot_opposite k.four _

theorem flip_A : k.flip.A = k.B := rfl

theorem flip_J (b : Bool) : k.flip.J b = k.J (!b) := by
  cases b
  · change k.S.color (k.i+2+1) = k.S.color (k.i+(-1))
    rw [show k.i+2+1=k.i+(-1)+4 by omega,k.S.color_period k.four]
  · change k.S.color (k.i+2+(-1)) = k.S.color (k.i+1)
    congr 1; omega

theorem wide : H.wide x = {k.J true,k.J false} := by
  have he : H.Edge x (k.J true) k.A := by
    change H.Edge x (k.S.color (k.i+(-1))) (k.S.color k.i)
    simpa using k.S.edge (k.i+(-1))
  have hm : k.J true ∈ H.wide x := (k.crown.split.symm k.crown).of_edge he.symm k.Amem
  simpa [J,Sectors.step,show k.i+(-1)+2=k.i+1 by omega] using
    k.S.blocker_eq (i := k.i+(-1)) k.crown.wide_blocker hm

include k

theorem exists_J (ha : a ∈ H.wide x) : ∃ b, k.J b = a := by
  rw [k.wide,Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with h|h <;> exact ⟨_,h.symm⟩

theorem signs (hd : dist x y = 1) (hs : H.narrow x ⊆ H.M y) :
    y-x ∈ k.slot.ran ∧ H.Near x y k.A ∧ H.Far x y k.B
    ∨ -(y-x) ∈ k.slot.ran ∧ H.Far x y k.A ∧ H.Near x y k.B :=
  k.S.slot_signs k.four ⟨hd,k.S.mem _,hs k.Amem⟩ ⟨hd,k.S.mem _,hs k.Bmem⟩

theorem slots (hd : dist x y = 1) (hs : H.narrow x ⊆ H.M y) :
    y-x ∈ k.slot.ran ∨ -(y-x) ∈ k.slot.ran :=
  (k.signs hd hs).imp And.left And.left

theorem side (hd : dist x y = 1) (hs : H.narrow x ⊆ H.M y)
    (hz : y-x ∈ k.slot.ran) : H.Near x y k.A ∧ H.Far x y k.B :=
  ((k.signs hd hs).resolve_right (fun h => k.slot.not_neg hz h.1)).2

/-- Pin data for an N endpoint: slot side and corresponding tangent. -/
structure Pin (y : ℂ) (b : Bool) : Prop where
  at_tip : ray (k.slot.tip b) = y-x
  positive : H.NPos x y →
    H.narrow y = {k.A,k.J b} ∧
      ∃ t, H.Hull x k.A t ∧ ray t = (y-x) * ray (Sectors.turn b)
  negative : ¬H.NPos x y →
    H.narrow y = {k.B,k.J (!b)} ∧
      ∃ t, H.Hull x k.B t ∧ ray t = -(y-x) * ray (Sectors.turn b)

variable [H.TieRules]

private theorem common_A (nt : H.NTie x y) {z : ℂ}
    (hA : k.A ∈ H.narrow y) (hz : z ∈ k.slot.ran)
    (hor : (z = y-x ∧ H.Near x y k.A) ∨ (z = -(y-x) ∧ ¬ H.Near x y k.A)) :
    ∃ b, ray (k.slot.tip b) = z ∧ H.narrow y = {k.A,k.J b} ∧
      ∃ t, H.Hull x k.A t ∧ ray t = z * ray (Sectors.turn b) := by
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (nt.symm.corner.ge.trans' (by decide))
  obtain ⟨hc,hc'⟩ := Finset.mem_inter.mp hc
  obtain ⟨b,rfl⟩ := k.exists_J hc'

  have he := nt.leftC.split.edge k.Amem hc'
  have eq := Palette.eq_pair nt.rightC.narrow_card hA hc he.ne
  have hs := nt.symm.toCTie.opposite (eq ▸ nt.rightC.narrow_blocker) he.left he.right
  rw [nt.symm.toCTie.near_symm, nt.symm.toCTie.near_symm] at hs
  have contact : H.Contact x y (k.J b) := ⟨nt.dist_eq,he.right,nt.rightC.narrow_subset hc⟩
  have hu : -z ∈ (k.S.front (k.i+Sectors.step b)).ran := by
    rcases hor with (⟨rfl,h⟩|⟨rfl,h⟩)
    · exact k.S.front_far ((k.crown.signed contact).resolve_left (hs.mp h))
    · rw [neg_neg]; exact k.S.front_near (not_not.mp (mt hs.mpr h))
  obtain ⟨ht,hf⟩ := k.S.slot_touch k.four hz hu
  exact ⟨b,ht,eq,_,k.S.front_tangent k.i b,by rw [ray_add,hf]⟩

theorem pin (nt : H.NTie x y) (hz : y-x ∈ k.slot.ran) : ∃ b, k.Pin y b := by
  obtain ⟨hA,hB⟩ := k.side nt.dist_eq nt.left_sub hz
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (nt.n_meet.ge.trans' (by decide))
  have pos := nt.pos_iff ha
  obtain ⟨ha,ha'⟩ := Finset.mem_inter.mp ha
  rw [k.narrow,Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl
  · obtain ⟨b,ht,h⟩ := k.common_A nt ha' hz (.inl ⟨rfl,hA⟩)
    exact ⟨b,ht,fun _ => h,fun hn => (hn (pos.mpr hA)).elim⟩
  · have hf : -(y-x) ∈ k.flip.slot.ran := by rwa [k.opposite.ran,neg_neg]
    obtain ⟨b,ht,h⟩ := k.flip.common_A nt ha' hf (.inr ⟨rfl,fun h => h.not_far hB⟩)
    rw [k.opposite.tips] at ht
    rw [k.flip_A,k.flip_J] at h
    exact ⟨b,neg_inj.mp ht, fun hp => ((pos.mp hp).not_far hB).elim,fun _ => h⟩

theorem pin_of_tip (nt : H.NTie x y) {b} (ht : ray (k.slot.tip b) = y-x) :
    k.Pin y b := by
  obtain ⟨c,hc⟩ := k.pin nt ⟨_,k.slot.tip_mem b,ht⟩
  rwa [k.slot.tip_inj (ht.trans hc.at_tip.symm)]

end Seat
end OAI.Geometry.PlaneColoring.Cover
