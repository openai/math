module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutRect
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSupports
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutAxis

/-!
# Tensoring with bare keys on disjoint support
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open scoped Pointwise

variable {s t : Set Wire}

private theorem Key.eq_zero {k : Key} (hk : k ∈ zone s) {w} (hw : w ∉ s) :
    k.1 w = 0 :=
  by_contra fun hn => hw (hk (Finsupp.mem_support_iff.mpr hn))

theorem Key.zone_add {k l : Key} (hk : k ∈ zone s) (hl : l ∈ zone s) :
    k + l ∈ zone s := by
  intro w hw
  have h : k.1 w + l.1 w ≠ 0 := Finsupp.mem_support_iff.mp hw
  by_contra hn
  rw [eq_zero hk hn, eq_zero hl hn, add_zero] at h
  exact h rfl

theorem DirectKeys.zone (h : Disjoint s t) :
    DirectKeys (Key.zone s) (Key.zone t ∩ {k | k.2 = 0}) := by
  rintro ⟨a,b⟩ ⟨ha,hb,hb0 : b.2 = 0⟩ ⟨c,d⟩ ⟨hc,hd,hd0 : d.2 = 0⟩ (e : a+b=c+d)
  suffices b = d by subst d; cases add_right_cancel e; rfl
  refine Prod.ext (Finsupp.ext fun w => ?_) (hb0.trans hd0.symm)
  by_cases hw : w ∈ t
  · have hn : w ∉ s := fun hs => Set.disjoint_left.mp h hs hw
    have ew : a.1 w + b.1 w = c.1 w + d.1 w :=
      congrArg (fun x => x.1 w) e
    simpa [Key.eq_zero ha hn, Key.eq_zero hc hn] using ew
  rw [Key.eq_zero hb hw, Key.eq_zero hd hw]

section
variable {a b : Mat} {e : Frame a} {f : Frame b}

def DirectKeys.frame (h : DirectKeys e.range f.range) : Frame (Mat.prod a b) :=
  ⟨⟨e.cross f, by
    have hm i : e.across f i ∈ e.range ×ˢ f.range := by
      rw [← e.range_across f]
      exact Set.mem_range_self i
    exact fun i j hij => (e.across f).injective (h (hm i) (hm j) hij)⟩⟩

theorem Cut.tensor_place_of {S : PP Mat} (h : DirectKeys e.range f.range)
    (p : S.pred a) (q : S.pred b) :
    place e p ⊗ᵤ place f q = place h.frame (S.rect p q) :=
  tensor_place ..

end

variable {A : Type} [CommRing A] [LinearOrder A] {S : MobilePP A}
    {X X' Y Y' Z : Cut S}

theorem Apart.directKeys (d : Apart X Y) (b : Y.Bare) : DirectKeys X.keys Y.keys := by
  obtain ⟨_,_,hs,ht,hx,hy,d⟩ := d
  exact (DirectKeys.zone d).mono (Cut.in_iff.mp (hx.zone hs))
    (Cut.in_iff.mp ((hy.zone ht).inter b))

theorem Apart.exists_direct (d : Apart X Y) (b : Y.Bare) :
    ∃ (a c : Mat) (e : Frame a) (f : Frame c) (p : S.pred a) (q : S.pred c),
      X = Cut.place e p ∧ Y = Cut.place f q ∧ DirectKeys e.range f.range ∧ Apart p q := by
  obtain ⟨_,_,_,rfl,h⟩ := X.in_keys.exists_frame
  obtain ⟨_,_,_,rfl,k⟩ := Y.in_keys.exists_frame
  exact ⟨_,_,_,_,_,_,rfl,rfl,(d.directKeys b).mono h k,d.of_place.symm.of_place.symm⟩

namespace Cut

theorem inf_tensor_inf (b : Y.Bare) (b' : Y'.Bare) (d : Apart (X,X') (Y,Y')) :
    (X ⊓ X') ⊗ᵤ (Y ⊓ Y') = (X ⊗ᵤ Y) ⊓ (X' ⊗ᵤ Y') := by
  have d₁ := (d.fst.supK d.snd).symm
  exact inf_tensor_inf_of ((X ⊔ X').in_keys.of_le le_sup_left)
    ((Y ⊔ Y').in_keys.of_le le_sup_left) ((X ⊔ X').in_keys.of_le le_sup_right)
    ((Y ⊔ Y').in_keys.of_le le_sup_right) ((d₁.fst.supK d₁.snd).symm.directKeys (b.sup b'))

theorem inf_tensor (b : Y.Bare) (d : Apart Y X) (d' : Apart Y X') :
    (X ⊓ X') ⊗ᵤ Y = (X ⊗ᵤ Y) ⊓ (X' ⊗ᵤ Y) := by
  have h := (d.prod d').symm
  simpa using inf_tensor_inf b b (h.prod h)

theorem tensor_inf (b : Y.Bare) (b' : Y'.Bare) (d : Apart X Y) (d' : Apart X Y') :
    X ⊗ᵤ (Y ⊓ Y') = (X ⊗ᵤ Y) ⊓ (X ⊗ᵤ Y') := by
  have h := (d.prod d').symm
  simpa using inf_tensor_inf b b' (h.prod h).symm

private theorem zone_two (hs : Local s) (h : Supports s (X,Y)) :
    (X.keys : Set Key) + Y.keys ⊆ Key.zone s := by
  rintro _ ⟨k,hk,l,hl,rfl⟩
  exact Key.zone_add (in_iff.mp ((supports_prod.mp h).1.zone hs) hk)
    (in_iff.mp ((supports_prod.mp h).2.zone hs) hl)

theorem tensor_assoc (b : Y.Bare) (c : Z.Bare) (d : Apart X Y) (e : Apart X Z)
    (f : Apart Y Z) :
    X ⊗ᵤ Y ⊗ᵤ Z = X ⊗ᵤ (Y ⊗ᵤ Z) := by
  refine tensor_assoc_of X.in_keys Y.in_keys Z.in_keys (d.directKeys b) ?_ (f.directKeys c) ?_
  · obtain ⟨_,_,hs,ht,h,k,D⟩ := (e.symm.prod f.symm).symm
    exact (DirectKeys.zone D).mono (zone_two hs h) (in_iff.mp ((k.zone ht).inter c))
  · obtain ⟨_,_,hs,ht,h,k,D⟩ := d.prod e
    refine (DirectKeys.zone D).mono (in_iff.mp (h.zone hs)) (Set.subset_inter (zone_two ht k) ?_)
    rintro _ ⟨l,hl,m,hm,rfl⟩
    change l.2 + m.2 = 0
    rw [show l.2 = 0 from in_iff.mp b hl, show m.2 = 0 from in_iff.mp c hm, add_zero]

theorem tensor_right_comm (b : Y.Bare) (c : Z.Bare) (d : Apart X Y) (e : Apart X Z)
    (f : Apart Y Z) :
    X ⊗ᵤ Y ⊗ᵤ Z = X ⊗ᵤ Z ⊗ᵤ Y := by
  rw [tensor_assoc b c d e f, tensor_assoc c b e d f.symm, tensor_comm Y Z]

end Cut
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
