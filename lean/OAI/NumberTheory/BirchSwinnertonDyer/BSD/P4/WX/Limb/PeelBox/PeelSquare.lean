module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PeelSee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.WeftRes

/-!
# Local test for exterior product formulas

In a fixed split window where two triples of families are captured,
a square is compatible with exterior comparison iff pointwise
it is given by the corresponding peeled maps.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.PeelBox
open P2 Log _root_.CategoryTheory CategoryTheory

variable {C : Context} {W : WX C} {L M : W.Limb} {g : Glass C.R}
variable {x x' : L.wx.Box} {y y' : M.wx.Box} {z z' : W.Box}
variable (b : PeelBox L M x y z) (b' : PeelBox L M x' y' z')

section
variable {X X' Y Y' Z Z' : W.α → Dress C}
variable (hx : x.CapturesG g X) (hy : y.CapturesG g Y) (hz : z.CapturesG g Z)
variable (hx' : x'.CapturesG g X') (hy' : y'.CapturesG g Y') (hz' : z'.CapturesG g Z')
variable {i : x.secG g ⟶ x'.secG g} {j : y.secG g ⟶ y'.secG g} {k : z.secG g ⟶ z'.secG g}

lemma square_iff_vp :
    b.Square b' hx.sound.blank hy.sound.blank hz.sound.blank
      hx'.sound.blank hy'.sound.blank hz'.sound.blank i j k ↔
    hz.rep.send hz'.rep k = (b.vpIso hx hy hz).inv ≫
      (b.apart.tensorG g).map (hx.rep.send hx'.rep i) (hy.rep.send hy'.rep j) ≫
        (b'.vpIso hx' hy' hz').hom := by
  rw [Square, ← (hx.rep.day hy.rep (b.apart.tensorG g)).send_inj hz'.rep,
    RepBy.send_comp _ (hx'.rep.day hy'.rep _) _,
    RepBy.day_send,(b'.vpIso_rel hx' hy' hz').send,
    RepBy.send_comp _ hz.rep _, (b.vpIso_rel hx hy hz).send, Iso.eq_inv_comp, eq_comm]

lemma square_iff_captures :
    b.Square b' hx.sound.blank hy.sound.blank hz.sound.blank
      hx'.sound.blank hy'.sound.blank hz'.sound.blank i j k ↔ ∀ p : W.α,
    (hz.sees p).send (hz'.sees p) k =
      ((X p).peelG (Y p) (Z p) g).map ((X' p).peelG (Y' p) (Z' p) g)
        ((hx.sees p).send (hx'.sees p) i) ((hy.sees p).send (hy'.sees p) j) := by
  rw [square_iff_vp b b' hx hy hz hx' hy' hz', VP.Hom.ext_iff]
  refine forall_congr' (fun p => ?_)
  rw [← b.vpIso_peelG hx hy hz, ← b'.vpIso_peelG hx' hy' hz',
      ← hx.send_raw hx', ← hy.send_raw hy', ← hz.send_raw hz']
  rfl

end

variable {X X' Y Y' Z Z' : Dress C} {p : W.α}

lemma square_iff_seesG (one : Subsingleton W.α)
    (hx : x.SeesG g p X) (hy : y.SeesG g p Y) (hz : z.SeesG g p Z)
    (hx' : x'.SeesG g p X') (hy' : y'.SeesG g p Y') (hz' : z'.SeesG g p Z')
    {i j k} :
    b.Square b' hx.blank hy.blank hz.blank hx'.blank hy'.blank hz'.blank i j k ↔
    hz.send hz' k = (X.peelG Y Z g).map (X'.peelG Y' Z' g) (hx.send hx' i) (hy.send hy' j) := by
  rw [b.square_iff_captures b'
    (.of_sees (W := L.wx) one hx) (.of_sees (W := M.wx) one hy) (.of_sees one hz)
    (.of_sees (W := L.wx) one hx') (.of_sees (W := M.wx) one hy') (.of_sees one hz')]
  exact ⟨fun h => h p, fun h t => by rw [one.elim t p]; exact h⟩

lemma square_iff_sees (one : Subsingleton W.α)
    (hx : x.Sees p X) (hy : y.Sees p Y) (hz : z.Sees p Z)
    (hx' : x'.Sees p X') (hy' : y'.Sees p Y') (hz' : z'.Sees p Z')
    {i j k} :
    b.Square b' hx.blank hy.blank hz.blank hx'.blank hy'.blank hz'.blank i j k ↔
    hz.send hz' k = (X.peel Y Z).map (X'.peel Y' Z') (hx.send hx' i) (hy.send hy' j) :=
  b.square_iff_seesG b' one hx hy hz hx' hy' hz'

lemma eq_map (one : Subsingleton W.α)
    (hx : x.Sees p X) (hy : y.Sees p Y) (hz : z.Sees p Z)
    (hx' : x'.Sees p X') (hy' : y'.Sees p Y') (hz' : z'.Sees p Z')
    {i : x.sec ⟶ x'.sec} {j : y.sec ⟶ y'.sec} {k : z.sec ⟶ z'.sec}
    {u : X.raw ⟶ X'.raw} {v : Y.raw ⟶ Y'.raw} {w : Z.raw ⟶ Z'.raw}
    (hi : hx.send hx' i = u) (hj : hy.send hy' j = v) (hk : hz.send hz' k = w)
    (h : b.Square b' hx.blank hy.blank hz.blank hx'.blank hy'.blank hz'.blank i j k) :
    w = (X.peel Y Z).map (X'.peel Y' Z') u v := by
  subst u v w
  exact (b.square_iff_sees b' one hx hy hz hx' hy' hz').mp h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.PeelBox
