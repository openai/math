module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Relay
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Cover

/-!
# The shuttle exact square

If g,h are a CRT pair then their shifts make a strict Mayer–Vietoris square
on any finite regular slot. This persists on removing costs from both shifts:

* Suppose shifts g,h factor as p·A, q·B with p,q nonnegative shifts
  (through operators of weight g−p, h−q, respectively).
* Then A,B commute after multiplying by p (hence by g) or by q
  (hence h), so commute.
* Joint injectivity and joint surjectivity are clear.
* If Bx=Ay then h(px)=g(qy), thus px=gz, qy=hz. To check x=Az,
  multiply by g=A·p (immediate) and by h (hx=q·Bx=A(qy)). Similarly y=Bz.

Such division comes from relay data at a single cut, without regularity
requirements for the larger system involving p and q.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F : Fabric R D} {K : Set D} {a b c g h d e f w : D}
  {A : Op F F K a} {B : Op F F K b}

namespace Op.Relay

-- Interchange A with any B after further shift by g.
lemma braid (ha : A.Relay g) (B : Op F F K b)
    (i : d+a ≤ e) (j : d+b ≤ f) (k : e+b ≤ w) (l : f+a ≤ w) (x) :
    let u : w ≤ w+g := le_add_of_nonneg_right ha.nonneg
    (F.up K u).f ((B.map k).f ((A.map i).f x)) =
      (F.up K u).f ((A.map l).f ((B.map j).f x)) := by
  let p := g-a
  have inc (s) : s ≤ s+p := le_add_of_nonneg_right (sub_nonneg.mpr ha.cost)
  have m : w+p+a ≤ w+g := by simp [p, ← add_sub_assoc]
  have k' : e+p+b ≤ w+p := (add_right_comm ..).le.trans (add_le_add_left k p)
  have i' : d+g ≤ e+p := by simpa [p, add_assoc] using add_le_add_left i p
  have l' : f+g ≤ w+p := by simpa [p, add_assoc] using add_le_add_left l p
  have fac (z) :
      (A.map m).f ((F.up K (inc w)).f z) =
      (F.up K (le_add_of_nonneg_right ha.nonneg)).f z := by
    rw [A.pre_apply, ha.map _ le_rfl]
  dsimp only
  rw [← fac, ← fac, B.post_apply, ← B.pre_apply (inc e) k', A.post_apply, A.post_apply,
    ha.map _ i', ha.map _ l', B.pre_apply, B.post_apply]

private lemma patch (ha : A.Relay g) (hb : B.Relay h) (hc : F.CRT g h)
    (hK : K.Finite) (hr : F.Reg K)
    {x : F.slot K (d+a)} {y : F.slot K (d+b)} {z : F.slot K d} (hw : w = d+a+b)
    (he : (B.map hw.symm.le).f x =
      (A.map ((add_right_comm ..).le.trans hw.symm.le)).f y)
    (hx : (F.up K (le_add_of_nonneg_right ha.nonneg)).f z =
      (F.up K (add_le_add_right ha.cost d)).f x)
    (hy : (F.up K (le_add_of_nonneg_right hb.nonneg)).f z =
      (F.up K (add_le_add_right hb.cost d)).f y) :
    (A.map le_rfl).f z = x := by
  subst w
  apply (hc.square hK hr _).ext
  · rw [A.post_apply, ← A.pre_apply (le_add_of_nonneg_right ha.nonneg)
      (add_right_comm ..).le, hx, A.pre_apply, ha.map _ le_rfl]
  · rw [A.post_apply, ← A.pre_apply (le_add_of_nonneg_right hb.nonneg)
      (add_right_comm ..).le, hy, A.pre_apply, ← A.post_apply (add_right_comm ..).le
        (add_le_add_right hb.cost _), ← he, B.post_apply, hb.map _ le_rfl]

lemma mv (ha : A.Relay g) (hb : B.Relay h) (hc : F.CRT g h)
    (hK : K.Finite) (hr : F.Reg K) (d : D) :
    MV (A.map (le_refl (d+a))) (B.map le_rfl) (B.map le_rfl)
      (A.map (add_right_comm ..).le) where
  inj hx hy := by
    apply (hc.square hK hr d).inj
    · rw [← ha.map (add_le_add_right ha.cost d) le_rfl,
        ← A.post_apply le_rfl (add_le_add_right ha.cost d), hx, map_zero]
    · rw [← hb.map (add_le_add_right hb.cost d) le_rfl,
        ← B.post_apply le_rfl (add_le_add_right hb.cost d), hy, map_zero]
  comm x := (hc.square hK hr _).ext (ha.braid ..) (hb.braid ..).symm
  glue {x y} he := by
    have k := add_le_add (add_le_add_right ha.cost d) hb.cost
    have l : d+b+g ≤ d+g+h :=
      (add_right_comm ..).le.trans (add_le_add_right hb.cost _)
    obtain ⟨z,hx,hy⟩ := (hc.square hK hr d).glue
      (b := (F.up K (add_le_add_right ha.cost d)).f x)
      (c := (F.up K (add_le_add_right hb.cost d)).f y) (by
        rw [up_up, up_up, ← hb.map k (add_le_add_left (add_le_add_right ha.cost d) h),
          ← B.post_apply le_rfl k, he, A.post_apply, ha.map _ l])
    exact ⟨z, ha.patch hb hc hK hr rfl he hx hy,
      hb.patch ha hc.symm hK hr (add_right_comm ..) he.symm hy hx⟩
  split z := by
    let w := d+a+b
    have i : w-h-g ≤ w-h := sub_le_self _ ha.nonneg
    have j : w-h-g ≤ w-g := sub_le_sub_right (sub_le_self _ hb.nonneg) g
    obtain ⟨x,y,rfl⟩ := (hc.mv hK hr i j (sub_le_self _ hb.nonneg)
      (sub_le_self _ ha.nonneg) (by simp) (by rw [sub_right_comm]; simp) (by simp)).split z
    have i' : w-h ≤ d+a := sub_le_iff_le_add.mpr (add_le_add_right hb.cost _)
    have j' : w-g ≤ d+b := sub_le_iff_le_add.mpr
      ((add_right_comm ..).le.trans (add_le_add_right ha.cost _))
    refine ⟨(F.up K i').f x,(F.up K j').f y, ?_⟩
    rw [B.pre_apply, A.pre_apply, hb.map _ (sub_add_cancel w h).le,
      ha.map _ (sub_add_cancel w g).le]

end Op.Relay

lemma Shuttle.mv (h : F.Shuttle c a b) (hK : K.Finite) (hr : F.Reg K) (hc : c ∈ K) :
    ∃ (A : Op F F K a) (B : Op F F K b), ∀ d : D,
      MV (A.map (le_refl (d+a))) (B.map le_rfl) (B.map le_rfl)
        (A.map (add_right_comm ..).le) := by
  obtain ⟨p,g,q,h,left,right,crt,rfl,rfl⟩ := h
  have ha := (left.monic.relay_ok left.guard).cut (Set.singleton_subset_iff.mpr hc)
  have hb := (right.monic.relay_ok right.guard).cut (Set.singleton_subset_iff.mpr hc)
  exact ⟨_, _, ha.mv hb crt hK hr⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
