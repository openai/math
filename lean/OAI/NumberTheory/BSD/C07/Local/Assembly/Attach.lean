module

public import OAI.NumberTheory.BSD.C07.Local.Assembly.Side
public import OAI.NumberTheory.BSD.Cat.TensPi
import OAI.NumberTheory.BSD.Cat.TensPiBasic

/-!
# Attaching both sides to the loft

On the lower faces of the cube attach the sheet in p copies,
on upper faces in one copy with translated box.
-/

-- Local workaround to avoid costly instance searches over Kalg.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open RankCircuits.EC (Geo)

open ShaFiniteness Stage Obj Sheet

open RankCircuits EC
open scoped Quaternion

variable {S : ArithSys} {E : Geo} {p : goodPrimes E}
variable {ω : ((S.goodEnv E).place p).Eval}

abbrev Pitch (p : Nat.Primes) := Fin p.val

namespace Beacon

variable (b : Beacon S E p ω)

section
variable {x x' z z' : ℚ}
variable (hx : 0 < x) (hz : 0 < z) (hx' : 0 < x') (hz' : 0 < z')

private theorem lx (e : z = z') {s} (hs : s ∈ marks E (ax.w (x'-x))) :
    Sq (b.twin.left hx hz).hom (b.twin.left hx' hz').hom
      (b.twin.Z.act _ _ s) (Hom.piMap fun _ => b.march ax _ _ s) := by
  subst z'
  exact ⟨b.twin.left_act hx hx' hz hs⟩

private theorem rz (e : x = x') {s} (hs : s ∈ marks E (az.w (z'-z))) :
    Sq (b.twin.right hx hz).hom (b.twin.right hx' hz').hom
      (b.twin.Z.act _ _ s) (b.march az _ _ s) := by
  subst x'
  exact ⟨b.twin.right_act hx hz hz' hs⟩

private theorem ly (e : x = x') (f : z = z') :
    Sq (b.twin.left hx hz).hom (b.twin.left hx' hz').hom
      (slide b.twin.Z.eval _ _) (Hom.piMap fun _ => slide b.horiz _ _) := by
  subst x' z'
  rw [slide_refl, slide_refl]; exact Sq.hid _

private theorem ry (e : x = x') (f : z = z') :
    Sq (b.twin.right hx hz).hom (b.twin.right hx' hz').hom
      (slide b.twin.Z.eval _ _) (slide b.horiz _ _) := by
  subst x' z'
  rw [slide_refl, slide_refl]; exact Sq.hid _

end

abbrev left {a} (ha : Hot a) :
    b.roof.obj a ≅ₒ b.pt.D.copies (Pitch p) (b.horiz (loftL p a)) :=
  b.twin.left (ha _) (ha _)

abbrev right {a} (ha : Hot a) :
    b.roof.obj a ≅ₒ b.horiz (loftR p a) :=
  b.twin.right (ha _) (ha _)

variable {g : Grid E}

theorem left_sq (h : g.J = {ay,ax})
    {i a c s} (ha : Hot a) (hc : Hot c) (m : g.Move i a c s) :
    Sq (b.left ha).hom (b.left hc).hom (b.roof.op i a c s)
      (Hom.piMap fun _ => (b.beam ax (loftL p)).op i a c s) := by
  have hi : i = ay ∨ i = ax := by simpa [h] using m.mem
  rcases hi with rfl | rfl
  · rw [b.roof_y, b.beam_y]
    exact b.ly (ha _) (ha _) (hc _) (hc _) (m.axis _ y_ne_x.symm) (m.axis _ y_ne_z.symm)
  · rw [b.roof_off y_ne_x.symm, b.beam_h port_x]
    exact b.lx (ha _) (ha _) (hc _) (hc _) (m.axis _ x_ne_z.symm) m.mark

theorem right_sq (h : g.J = {ay,az})
    {i a c s} (ha : Hot a) (hc : Hot c) (m : g.Move i a c s) :
    Sq (b.right ha).hom (b.right hc).hom (b.roof.op i a c s)
      ((b.beam az (loftR p)).op i a c s) := by
  have hi : i = ay ∨ i = az := by simpa [h] using m.mem
  rcases hi with rfl | rfl
  · rw [b.roof_y, b.beam_y]
    exact b.ry (ha _) (ha _) (hc _) (hc _) (m.axis _ y_ne_x.symm) (m.axis _ y_ne_z.symm)
  · rw [b.roof_off y_ne_z.symm, b.beam_h port_z]
    exact b.rz (ha _) (ha _) (hc _) (hc _) (m.axis _ x_ne_z) m.mark

variable [RFClosed] {κ : Type} [Finite κ] (D : Kit S E ⊤ κ) (v : Veil κ)

abbrev pitL (a : Addr) := b.pit D v (a ay) (loftL p a)
abbrev pitR (a : Addr) := b.pit D (v.shift p) (a ay) (loftR p a)
abbrev lo := b.side D v ax (loftL p)
abbrev hi := b.side D (v.shift p) az (loftR p)

def linkL {a} (ha : Hot a) :
    (b.room D v).obj a ≅ₒ b.pt.D.copies (Pitch p) (b.pitL D v a) :=
  ((Iso.refl _).tens (b.left ha)).trans (tensPi _ _)

theorem linkL_sq {a c} (ha : Hot a) (hc : Hot c)
    (y : (v.pole b D).obj (a ay) ⟶ₒ (v.pole b D).obj (c ay))
    {u : b.roof.obj a ⟶ₒ b.roof.obj c}
    {t : b.horiz (loftL p a) ⟶ₒ b.horiz (loftL p c)}
    (h : Sq (b.left ha).hom (b.left hc).hom u (Hom.piMap fun _ => t)) :
    Sq (b.linkL D v ha).hom (b.linkL D v hc).hom (y ⊗ₕ u)
      (Hom.piMap fun _ => y ⊗ₕ t) :=
  ((Sq.vid y).tens h).vert (tensPi_sq y (fun _ => t))

def attachL (w : g.Warm) (e : g.J = {ay,ax}) :
    IsoOn g (b.room D v) (Sheet.copies (Pitch p) (b.lo D v)) where
  iso ha := b.linkL D v (w.hot ha)
  sq {i a c s} m :=
    b.linkL_sq D v (w.hot m.src) (w.hot m.tgt) ((tall ay (v.pole b D)).op i a c s)
      (b.left_sq e (w.hot m.src) (w.hot m.tgt) m)

theorem lampL {a} (ha : Hot a) (s : Set Phase) :
    Sq (b.linkL D v ha).hom (b.linkL D v ha).hom
      (prism ay b.roof (v.lower b D) s a)
      (copiesEnd (Pitch p) (b.lamp D v ax (loftL p) s) a) :=
  b.linkL_sq D v ha ha ((v.lower b D (a ay)).proj s) (t := Obj.id _) (.hid _)

variable [SlotAPI]

def linkR {a} (ha : Hot a) :
    (b.room D v).obj a ≅ₒ b.pitR D v a :=
  (v.step b D _).tens (b.right ha)

theorem step_sq {i a c s} (m : g.Move i a c s) :
    Sq (v.step b D (a ay)).hom (v.step b D (c ay)).hom
      ((tall ay (v.pole b D)).op i a c s)
      ((tall ay ((v.shift p).pole b D)).op i a c s) := by
  by_cases h : i = ay
  · subst i
    rw [tall_y, tall_y]
    exact v.step_op b D ..
  rw [tall_off _ _ h, tall_off _ _ h, m.axis _ (Ne.symm h), slide_refl, slide_refl]
  exact Sq.hid _

def attachR (w : g.Warm) (e : g.J = {ay,az}) :
    IsoOn g (b.room D v) (b.hi D v) where
  iso ha := b.linkR D v (w.hot ha)
  sq m := (b.step_sq D v m).tens (b.right_sq e (w.hot m.src) (w.hot m.tgt) m)

theorem lampR {a} (ha : Hot a) (s : Set Phase) :
    Sq (b.linkR D v ha).hom (b.linkR D v ha).hom
      (prism ay b.roof (v.upper b D) s a)
      (b.lamp D (v.shift p) az (loftR p) s a) :=
  Sq.tens ⟨(v.step_lamp b D (a ay)).square s⟩ (.hid _)

end Beacon
end OAI.NumberTheory.BSD.C07.Local
